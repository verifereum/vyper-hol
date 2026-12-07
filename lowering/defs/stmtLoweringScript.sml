(*
 * Statement Lowering: Vyper statements → Venom IR instructions
 *
 * TOP-LEVEL:
 *   compile_stmt       — compile a single statement
 *   compile_stmts      — compile a list of statements
 *
 * Helper:
 *   compile_if         — if/else multi-block control flow
 *   compile_for_range  — for-range loop (5-block CFG)
 *   compile_assert     — assertion with revert
 *   compile_return     — return value or stop
 *
 * Mirrors Python codegen: vyper/codegen_venom/stmt.py:Stmt
 * Phase 1 scope: primitive types only (uint256, int256, int128, bool, address, bytes32)
 *)

Theory stmtLowering
Ancestors
  exprLowering context compileEnv venomInst abiEncoder dretShapeDefs vyperExprEffects
Libs
  monadsyntax pairLib

(* ===== Target Compilation ===== *)

(* ===== Statement Compilation ===== *)

(* Loop context: tracks break/continue targets *)
Datatype:
  loop_ctx =
    NoLoop
  | InLoop string string   (* break_label, continue_label *)
End

(* ===== Log args: evaluate all exprs first, then split ===== *)
(* CRITICAL: All log args must be evaluated in AST order first, then split
   into indexed (topics) and non-indexed (data). This matches Python which
   evaluates all args before splitting. *)

(* Evaluate all log arg expressions in AST order.
   Returns (operand, source-layout type) pairs preserving AST order.
   An aggregate operand points into memory: save its value when a later
   argument can modify memory or storage, as Python's codegen does
   (later_expressions_can_mutate_memory_or_storage). *)
Definition compile_log_save_arg_def:
  compile_log_save_arg cenv src_ty op es =
    if is_word_type src_ty \/ ~exprs_can_mutate cenv es then return op
    else compile_materialize_vv cenv src_ty (StackValue src_ty op)
End

Definition compile_log_eval_all_def:
  compile_log_eval_all cenv [] = return ([] : (operand # type) list) ∧
  compile_log_eval_all cenv (e::es) =
    (let arg_ty = expr_type e in
     do v <- lower_value compile_expr cenv arg_ty e;
        saved <- compile_log_save_arg cenv (lowered_value_type cenv e) v es;
        rest <- compile_log_eval_all cenv es;
        return ((saved, lowered_value_type cenv e) :: rest)
     od)
Termination
  WF_REL_TAC `measure (λ(cenv,es). LENGTH es)`
End

(* Split already-evaluated operands into indexed topics and non-indexed data.
   indexed_flags: bool list parallel to evaluated ops. *)
Definition split_log_ops_def:
  split_log_ops [] [] = ([] : ('a # bool) list,
                          [] : ('a # type) list) ∧
  split_log_ops ((op, ty) :: rest) (T :: flags) =
    (let (topics, data) = split_log_ops rest flags in
     let is_bs = is_bytestring_type ty in
     ((op, is_bs) :: topics, data)) ∧
  split_log_ops ((op, ty) :: rest) (F :: flags) =
    (let (topics, data) = split_log_ops rest flags in
     (topics, (op, ty) :: data)) ∧
  split_log_ops _ _ = ([], [])
End

Theorem every_split_log_ops:
  !ops flags P. EVERY (P o FST) ops ==>
    EVERY (P o FST) (FST (split_log_ops ops flags)) /\
    EVERY (P o FST) (SND (split_log_ops ops flags))
Proof
  recInduct split_log_ops_ind >>
  simp[split_log_ops_def] >> rpt strip_tac >>
  pairarg_tac >> gvs[] >> metis_tac[]
QED

(* Hash indexed topic operands (bytestrings need keccak256).
   Input: list of (operand, is_bytestring) *)
Definition compile_log_topic_ops_def:
  compile_log_topic_ops [] = return ([] : operand list) ∧
  compile_log_topic_ops (x :: rest) =
    do topic_op <- compile_encode_log_topic (FST x) (SND x);
       rest_ops <- compile_log_topic_ops rest;
       return (topic_op :: rest_ops)
    od
Termination
  WF_REL_TAC `measure (λops. LENGTH ops)`
End

(* Read each saved topic at its physical layout, after all arguments have
   been captured. Hash a bytestring before reading the next topic. *)
Definition compile_log_saved_topics_def:
  compile_log_saved_topics cenv [] = return ([] : operand list) ∧
  compile_log_saved_topics cenv ((vv,is_bs) :: rest) =
    do op <- unwrap_value cenv vv;
       topic <- compile_encode_log_topic op is_bs;
       topics <- compile_log_saved_topics cenv rest;
       return (topic :: topics)
    od
End

(* Store already-evaluated data operands into the declared field layouts.
   Python retains both the expected event-field type and arg_vv.typ. Checked
   widening can change memory strides/capacity even when ABI types agree. *)
Definition compile_log_store_data_def:
  compile_log_store_data cenv [] [] buf_op offset = return () ∧
  compile_log_store_data cenv (x :: rest) (arg_ty :: arg_types) buf_op offset =
    (let v = FST x in let src_ty = SND x in
     let mem_size = type_memory_bytes cenv arg_ty in
     do (* Python's tuple-data lowering keeps the explicit base-plus-offset
           operation even for offset zero; retain it for identical IR shape. *)
        dst <- emit_op ADD [buf_op; Lit (n2w offset)];
        compile_store_memory cenv v dst arg_ty src_ty;
        compile_log_store_data cenv rest arg_types buf_op (offset + mem_size)
     od) ∧
  compile_log_store_data cenv _ _ buf_op offset = emit_void INVALID []
Termination
  WF_REL_TAC `measure (λ(cenv,ops,tys,buf,off). LENGTH ops)` >> simp[]
End

(* Convert assignment target to expression for location inference *)
Definition target_to_expr_def:
  target_to_expr (NameTarget id) = Name NoneT id ∧
  target_to_expr (TopLevelNameTarget nsid) =
    TopLevelName NoneT nsid ∧
  target_to_expr (SubscriptTarget bt idx) =
    Subscript NoneT (target_to_expr bt) idx ∧
  target_to_expr (AttributeTarget bt fld) =
    Attribute NoneT (target_to_expr bt) fld
End

(* ===== Revert with Reason ===== *)
(* Emit revert with Error(string) encoding.
   Error(string) selector: 0x08c379a0
   Buffer layout: buf+0: selector word, buf+32: ABI-encoded (string,) tuple.
   Final revert from buf+28 with length 4 + encoded_len.
   Mirrors Python: vyper/codegen_venom/stmt.py:_revert_with_reason *)
Definition compile_revert_with_reason_def:
  compile_revert_with_reason cenv msg_vv msg_type msg_mem_size =
    (* Vyper restricts reasons to strings.  Spell out the pinned encoder's
       singleton-dynamic-tuple path instead of evaluating the full recursive
       ABI encoder: Error(string) is selector || abi_encode((message,)). *)
    let buf_size = 64 + msg_mem_size in
    do buf_alloc <- compile_alloc_buffer buf_size;
       let buf_op = buf_alloc.buf_operand in
       do emit_void MSTORE [buf_op; Lit (0x08c379a0w : bytes32)];
          payload_buf <- emit_op ADD [buf_op; Lit 32w];
          tuple_alloc <- compile_alloc_buffer msg_mem_size;
          let tuple_buf = tuple_alloc.buf_operand in
          do msg_op <- unwrap_value cenv msg_vv;
             msg_copy_len <- emit_op MLOAD [msg_op];
             (* ceil32: and(add(len, 31), not 31) *)
             msg_copy_mask <- emit_op NOT [Lit 31w];
             msg_copy_rounded0 <- emit_op ADD [msg_copy_len; Lit 31w];
             msg_copy_rounded <- emit_op AND
               [msg_copy_rounded0; msg_copy_mask];
             msg_copy_size <- emit_op ADD [msg_copy_rounded; Lit 32w];
             emit_void MCOPY [tuple_buf; msg_op; msg_copy_size];
             size_alloc <- compile_alloc_buffer 32;
             let size_ref = size_alloc.buf_operand in
             do emit_void MSTORE [size_ref; Lit 32w];
                src_ptr <- emit_op ADD [tuple_buf; Lit 0w];
                head_ptr <- emit_op ADD [payload_buf; Lit 0w];
                dynamic_offset <- emit_op MLOAD [size_ref];
                tail_ptr <- emit_op ADD [payload_buf; dynamic_offset];
                msg_len <- emit_op MLOAD [src_ptr];
                rounded0 <- emit_op ADD [msg_len; Lit 31w];
                rounded <- emit_op AND
                  [rounded0;
                   Lit (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0w : bytes32)];
                tail_end <- emit_op ADD [tail_ptr; rounded];
                emit_void MSTORE [tail_end; Lit 0w];
                copy_len <- emit_op ADD [Lit 32w; msg_len];
                emit_void MCOPY [tail_ptr; src_ptr; copy_len];
                mask <- emit_op NOT [Lit 31w];
                rounded1 <- emit_op ADD [msg_len; Lit 31w];
                rounded2 <- emit_op AND [rounded1; mask];
                encoded_item_len <- emit_op ADD [rounded2; Lit 32w];
                emit_void MSTORE [head_ptr; dynamic_offset];
                new_size <- emit_op ADD [dynamic_offset; encoded_item_len];
                emit_void MSTORE [size_ref; new_size];
                encoded_len <- emit_op MLOAD [size_ref];
                revert_offset <- emit_op ADD [buf_op; Lit 28w];
                revert_len <- emit_op ADD [Lit 4w; encoded_len];
                emit_inst REVERT [revert_offset; revert_len] []
             od
          od
       od
    od
End

(* Preserve the location until the Error tuple buffer has been allocated.
   The literal shortcut emits the same bytelike-literal IR as Expr.lower. *)
Definition compile_reason_message_def:
  compile_reason_message cenv (Literal (BaseT (StringT max_len)) (StringL s)) =
    do buf <- compile_bytelike_literal (MAP (n2w o ORD) s) max_len;
       return (LocatedValue (BaseT (StringT (LENGTH s))) (base_ptr buf))
    od /\
  compile_reason_message cenv reason_e =
    compile_expr cenv (expr_type reason_e) reason_e
End

(* ===== Revert with Custom Error ===== *)
(* Revert with selector || abi_encode(args) of a declared custom error.
   Snapshot the checked arguments in declaration order, using the same
   per-value snapshots as external-call arguments with no trailing operands.
   Encode at the saved layouts behind the declared selector word. The revert
   starts at buf+28, where the four selector bytes begin.
   Mirrors Python: vyper/codegen_venom/stmt.py:_revert_with_custom_error *)
Definition compile_revert_with_custom_error_def:
  compile_revert_with_custom_error cenv (CustomError id positional kwargs) =
    let arg_es = custom_error_exprs (CustomError id positional kwargs) in
    case cenv.ce_error_info (nsid_to_string id) of
      NONE => emit_inst INVALID [] []
    | SOME params =>
        let arg_types = MAP (lowered_value_type cenv) arg_es in
        do args <- compile_ext_call_args compile_expr cenv [] arg_types arg_es;
           buf_alloc <- compile_alloc_buffer
             (abi_size_bound cenv.ce_struct_fields (TupleT arg_types) + 32);
           buf <- return buf_alloc.buf_operand;
           emit_void MSTORE
             [buf; Lit (n2w (cenv.ce_method_id (SND id) (MAP SND params)))];
           if NULL arg_es then
             do revert_offset <- emit_op ADD [buf; Lit 28w];
                emit_inst REVERT [revert_offset; Lit 4w] []
             od
           else
             do payload_buf <- emit_op ADD [buf; Lit 32w];
                encoded_len <- compile_abi_encode_values_to_buf cenv payload_buf
                  (ZIP (args,arg_types));
                revert_offset <- emit_op ADD [buf; Lit 28w];
                revert_len <- emit_op ADD [Lit 4w; encoded_len];
                emit_inst REVERT [revert_offset; revert_len] []
             od
        od
End

(* ===== Internal Return ===== *)
(* Pinned frontend convention (VYPER_PIN cd74ce4f57e3771aeeab8f061fa3be45bfe8a29c,
   vyper/codegen_venom/stmt.py:_lower_internal_return): ordinary RET operands
   are the user values followed by the separate return PC.  A dynamic DRET is
   [Lit dynamic_count] ++ ordinary values ++ flattened (pointer,size) pairs in
   source order ++ [return_pc], with dynamic_count > 0.  The count and return
   PC are raw control operands, not user return values.  DRET lowering copies
   the dynamic ranges with MCOPY, so the resolved frontend policy must reject a
   target without CapMcopy before this raw form is emitted.

   returns_count: number of stack-returned user values.
   return_pc: operand holding the separate return address.
   return_buf: SOME ptr for memory return, NONE otherwise. *)
(* ===== Load Tuple Elements for Stack Return ===== *)
(* Load n elements from a memory pointer, each at 32-byte intervals.
   Returns list of loaded operands.
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_internal_return tuple case *)
(* Load tuple elements from memory. Returns list of operands.
   Uses type_memory_bytes per element for proper stride.
   For word types: MLOAD the value.
   For complex types: computes pointer (base + offset).
   Python: offset += elem_typ.memory_bytes_required per element.
   NOTE: returns_stack_count guarantees ≤ MAX_STACK_RETURNS and all word,
   so for stack-returned tuples all elements are word-type. Complex elements
   always use memory return (returns_count = 0). *)
Definition compile_load_tuple_elements_def:
  compile_load_tuple_elements cenv base_op [] offset = return [] ∧
  compile_load_tuple_elements cenv base_op (ty :: tys) offset =
    (let elem_size = type_memory_bytes cenv ty in
     do elem_ptr <- emit_op ADD [base_op; Lit (n2w offset)];
        val_op <- emit_op MLOAD [elem_ptr];
        rest <- compile_load_tuple_elements cenv base_op tys
                  (offset + elem_size);
        return (val_op :: rest)
     od)
End

Definition mk_dret_operands_def:
  mk_dret_operands (ordinary : operand list)
                   (dynamic : (operand # operand) list) return_pc =
    if 0 < LENGTH dynamic /\ LENGTH dynamic < dimword(:256) then
      SOME (Lit (n2w (LENGTH dynamic)) ::
            ordinary ++
            FLAT (MAP (\p. [FST p; SND p]) dynamic) ++
            [return_pc])
    else NONE
End

Theorem mk_dret_dynamic_payload_length:
  LENGTH (FLAT (MAP (\p. [FST p; SND p]) dynamic)) =
  2 * LENGTH dynamic
Proof
  Induct_on `dynamic` >> simp[]
QED

Theorem mk_dret_operands_parse:
  mk_dret_operands ordinary dynamic return_pc = SOME ops ==>
  parse_dret_shape (mk_inst id DRET ops outs) =
    SOME (LENGTH ordinary, LENGTH dynamic)
Proof
  simp[mk_dret_operands_def, parse_dret_shape_def, mk_inst_def,
       mk_dret_dynamic_payload_length] >>
  strip_tac >> gvs[] >>
  simp[mk_dret_dynamic_payload_length]
QED

Theorem mk_dret_operands_zero[simp]:
  mk_dret_operands ordinary [] return_pc = NONE
Proof
  simp[mk_dret_operands_def]
QED

Theorem mk_dret_operands_overflow:
  dimword(:256) <= LENGTH dynamic ==>
  mk_dret_operands ordinary dynamic return_pc = NONE
Proof
  simp[mk_dret_operands_def]
QED
Definition compile_mcopy_guard_def:
  compile_mcopy_guard cenv (supported : unit compiler) =
    if cenv.ce_target CapMcopy then supported
    else emit_inst INVALID [] []
End

Theorem compile_mcopy_guard_supported[simp]:
  cenv.ce_target CapMcopy ==>
  compile_mcopy_guard cenv supported = supported
Proof
  simp[compile_mcopy_guard_def]
QED

Theorem compile_mcopy_guard_unsupported[simp]:
  ~cenv.ce_target CapMcopy ==>
  compile_mcopy_guard cenv supported = emit_inst INVALID [] []
Proof
  simp[compile_mcopy_guard_def]
QED

Definition compile_internal_return_def:
  compile_internal_return cenv ret_val return_pc returns_count
                          ret_type src_type elem_types return_buf =
    if returns_count > 0 then
      (* Stack return: pass ret_val(s) on stack *)
      case ret_val of
        NONE => emit_inst RET [return_pc] []
      | SOME val_op =>
          if elem_types = [] then
            (* Single value: RET val, return_pc *)
            emit_inst RET [val_op; return_pc] []
          else
            (* Tuple/struct, even of one member (Python: tuple_items): load
               each element from memory, pass all on stack.  A stack return
               of a tuple-like type has only word members (from
               returns_stack_count), so all elements are 32 bytes. *)
            do elems <- compile_load_tuple_elements cenv val_op
                          elem_types 0;
               emit_inst RET (elems ++ [return_pc]) []
            od
    else
      (* Memory return: copy into the caller-provided buffer, then return only
         to the saved PC.  This includes bytes/string values, whose typed copy
         uses their runtime length, matching Python Context.store_memory. *)
      case return_buf of
        SOME buf_op =>
          (case ret_val of
             NONE => emit_inst RET [return_pc] []
           | SOME val_op =>
               do compile_store_memory cenv val_op buf_op ret_type src_type;
                  emit_inst RET [return_pc] []
               od)
      | NONE => emit_inst RET [return_pc] []
End

(* ===== External Return ===== *)
(* Return a Bytes[INF]/String[INF] value: the buffer is sized at run time as
   the 32-byte tuple head plus the value's padded bytestring, with Python's
   checked arithmetic, then dynamically allocated.
   Mirrors Python: vyper/codegen_venom/stmt.py:_emit_external_runtime_sized_return
   (bytestring_runtime_size, checked_add, dalloca). *)
Definition compile_external_inf_return_def:
  compile_external_inf_return val_op (ret_enc_info:abi_enc_info) =
    do (len, padded) <- compile_bytestring_rounded_len val_op;
       wrapped <- emit_op LT [padded; len];
       ok <- emit_op ISZERO [wrapped];
       emit_void ASSERT [ok];
       payload <- compile_safe_add padded (Lit 32w) (BaseT (UintT 256));
       size <- compile_safe_add (Lit 32w) payload (BaseT (UintT 256));
       buf_op <- compile_alloc_dynamic size;
       encoded_len <- compile_abi_encode_to_buf buf_op val_op ret_enc_info;
       emit_inst RETURN [buf_op; encoded_len] []
    od
End

(* Lower external function return with ABI encoding.
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_external_return *)
Definition compile_external_return_def:
  compile_external_return ret_val is_prim_word is_raw_return
                          (ret_enc_info:abi_enc_info)
                          max_return_size is_nonreentrant nkey use_transient is_view =
    (* Nonreentrant unlock (view functions skip) *)
    do (if is_nonreentrant then compile_nonreentrant_unlock nkey use_transient is_view
        else return ());
       (case ret_val of
          NONE => emit_inst STOP [] []
        | SOME val_op =>
            if is_raw_return then
              (* Raw return: val is ptr to [length][data] *)
              do return_len <- emit_op MLOAD [val_op];
                 return_offset <- emit_op ADD [val_op; Lit 32w];
                 emit_inst RETURN [return_offset; return_len] []
              od
            else if is_prim_word then
              (* Primitive word: direct mstore + return 32 bytes *)
              do buf_op_alloc <- compile_alloc_buffer 32;
                 buf_op <- return buf_op_alloc.buf_operand;
                 emit_void MSTORE [buf_op; val_op];
                 emit_inst RETURN [buf_op; Lit 32w] []
              od
            else
              (* Complex: ABI encode to buffer, RETURN encoded_len bytes.
                 Mirrors Python: vyper/codegen_venom/stmt.py:lower_Return → vyper/codegen_venom/context.py:Context.return_external
                 Uses compile_abi_encode_to_buf for proper ABI encoding. *)
              do buf_op_alloc <- compile_alloc_buffer max_return_size;
                 buf_op <- return buf_op_alloc.buf_operand;
                 encoded_len <-
                   compile_abi_encode_to_buf buf_op val_op ret_enc_info;
                 emit_inst RETURN [buf_op; encoded_len] []
              od)
    od
End

(* ===== Assign Value ===== *)
(* Dispatch assign by location and type.

   Mirrors Python: vyper/codegen_venom/stmt.py:_assign_value *)
(* Store value to target with location-aware dispatch.
   For memory-to-memory complex types, stages through temp buffer for
   overlap safety. Skips staging when source was not originally in memory
   (e.g., materialized from storage → fresh buffer, no aliasing possible).
   Mirrors Python: vyper/codegen_venom/stmt.py:_assign_value + _copy_complex_type
   NOTE: val_op is assumed to be a memory pointer for complex types.
   Callers use lower_value (unwrap_value handles materialization). *)
(* src_loc: source data_location option (for staging decision).
   SOME LocMemory means source is in memory → may alias destination.
   NONE means stack/computed value → no aliasing possible.
   Mirrors Python: src_vv.location (None for stack, DataLocation.X for located).
   A complex value goes to storage or transient storage by compile_store_slots,
   which writes only the live words of its DynArrays and bytestrings.
   Mirrors Python: vyper/codegen_venom/context.py:Context.store_variable *)
Definition compile_assign_value_def:
  compile_assign_value cenv dst_op dst_loc val_op is_prim_word
                       (src_loc : data_location option)
                       (dst_ty : type) (src_ty : type) mem_size =
    (* An immutable bytestring target gets only the words its runtime length
       covers: compile_store_immutable_bytestring.
       Mirrors Python: stmt.py _store_complex_type (vyperlang/vyper#5332). *)
    case dst_loc of
      LocMemory =>
        if is_prim_word then emit_void MSTORE [dst_op; val_op]
        else if src_loc = SOME LocMemory then
          (* Both memory: stage through temp buffer for overlap safety.
             Python: flat copy src→tmp (preserving src layout), then
             typed copy tmp→dst (converting layout if needed).
             Mirrors Python: vyper/codegen_venom/stmt.py:_copy_complex_type + _store_complex_type *)
          let src_mem_size = type_memory_bytes cenv src_ty in
          do tmp_op_alloc <- compile_alloc_buffer src_mem_size;
             tmp_op <- return tmp_op_alloc.buf_operand;
             (* Step 1: flat copy src→tmp (preserving src layout) *)
             compile_copy_memory tmp_op val_op src_mem_size;
             compile_store_memory cenv tmp_op dst_op dst_ty src_ty
          od
        else
          compile_store_memory cenv val_op dst_op dst_ty src_ty
    | LocStorage =>
        (* Normalize source layout when types differ (non-bytestring).
           Storage/transient only understand destination layout, so convert
           src→dst layout in memory first.
           Mirrors Python: vyper/codegen_venom/stmt.py:_store_complex_type normalization *)
        do val_op' <-
             (if ¬is_prim_word ∧ dst_ty ≠ src_ty
                 ∧ ¬(is_bytestring_type dst_ty ∧ is_bytestring_type src_ty) then
                do norm_alloc <- compile_alloc_buffer mem_size;
                   compile_store_memory_typed cenv
                     norm_alloc.buf_operand dst_ty val_op src_ty;
                   return norm_alloc.buf_operand
                od
              else return val_op);
           if is_prim_word then emit_void SSTORE [dst_op; val_op']
           else compile_store_slots cenv val_op' dst_op dst_ty F
        od
    | LocTransient =>
        do val_op' <-
             (if ¬is_prim_word ∧ dst_ty ≠ src_ty
                 ∧ ¬(is_bytestring_type dst_ty ∧ is_bytestring_type src_ty) then
                do norm_alloc <- compile_alloc_buffer mem_size;
                   compile_store_memory_typed cenv
                     norm_alloc.buf_operand dst_ty val_op src_ty;
                   return norm_alloc.buf_operand
                od
              else return val_op);
           if is_prim_word then emit_void TSTORE [dst_op; val_op']
           else compile_store_slots cenv val_op' dst_op dst_ty T
        od
    | LocCode =>
        do val_op' <-
             (if ¬is_prim_word ∧ dst_ty ≠ src_ty
                 ∧ ¬(is_bytestring_type dst_ty ∧ is_bytestring_type src_ty) then
                do norm_alloc <- compile_alloc_buffer mem_size;
                   compile_store_memory_typed cenv
                     norm_alloc.buf_operand dst_ty val_op src_ty;
                   return norm_alloc.buf_operand
                od
              else return val_op);
           if is_prim_word then
             compile_imm_store_word cenv.ce_imm_alloca dst_op val_op'
           else if is_bytestring_type dst_ty then
             compile_store_immutable_bytestring cenv.ce_imm_alloca val_op' dst_op
           else if mem_size ≤ 32 then
             do loaded <- emit_op MLOAD [val_op'];
                compile_imm_store_word cenv.ce_imm_alloca dst_op loaded
             od
           else compile_imm_store_words cenv.ce_imm_alloca val_op' dst_op
                  ((mem_size + 31) DIV 32) 0
        od
    | LocCalldata =>
        (* Calldata is read-only — store is invalid *)
        do emit_inst INVALID [] [];
           return ()
        od
End

(* ===== Tuple unpack: two-pass for overlap safety ===== *)
(* Pass 1: load all elements from source.
   For word types: MLOAD the value.
   For complex types: compute pointer to element (base + offset).
   Uses type_memory_bytes per element for proper stride.
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_tuple_unpack pass 1 *)
Definition compile_tuple_load_all_def:
  compile_tuple_load_all cenv src_op [] offset = return [] ∧
  compile_tuple_load_all cenv src_op (ty :: tys) offset =
    (let mem_size = type_memory_bytes cenv ty in
     do src_elem <- emit_op ADD [src_op; Lit (n2w offset)];
        elem_op <- compile_load_memory src_elem (is_word_type ty);
        rest_ops <- compile_tuple_load_all cenv src_op tys
                      (offset + mem_size);
        return (elem_op :: rest_ops)
     od)
End

(* Store a single value to a target at a given location.
   Dispatches store opcode based on location.
   Mirrors Python: ctx.ptr_store dispatching by location. *)
Definition compile_store_at_loc_def:
  compile_store_at_loc imm dst_op val_op NONE =
    emit_void MSTORE [dst_op; val_op] ∧
  compile_store_at_loc imm dst_op val_op (SOME LocMemory) =
    emit_void MSTORE [dst_op; val_op] ∧
  compile_store_at_loc imm dst_op val_op (SOME LocStorage) =
    emit_void SSTORE [dst_op; val_op] ∧
  compile_store_at_loc imm dst_op val_op (SOME LocTransient) =
    emit_void TSTORE [dst_op; val_op] ∧
  compile_store_at_loc imm dst_op val_op (SOME LocCode) =
    (* Code location: use ISTORE for immutables in constructor context *)
    compile_imm_store_word imm dst_op val_op ∧
  compile_store_at_loc imm dst_op val_op (SOME LocCalldata) =
    (* Calldata is read-only — emit INVALID *)
    emit_void INVALID []
End

(* Pass 2: store loaded values to targets.
   Uses compile_get_target_ptr for full target support (storage, subscript, etc.).
   Dispatches by element type: word types use compile_store_at_loc (single store),
   complex types use compile_assign_value (multi-word location-aware copy).
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_tuple_unpack pass 2 *)
(* Store unpacked tuple elements to targets.
   src_tys: types from the RHS tuple (source element types).
   Each target may have a different declared type (dst_ty from get_target_ptr).
   Tuple elements are memory pointers → src_loc = SOME LocMemory.
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_tuple_unpack pass 2 *)
Definition compile_tuple_store_all_def:
  compile_tuple_store_all cenv [] [] [] = return () ∧
  compile_tuple_store_all cenv (src_ty :: src_tys) (BaseTarget bt :: targets) (val_op :: vals) =
    do result <- compile_get_target_ptr compile_expr cenv bt;
       dst_op <- return (FST result);
       loc_opt <- return (FST (SND result));
       dst_ty_opt <- return (SND (SND result));
       dst_loc <- return (case loc_opt of SOME l => l | NONE => LocMemory);
       (* dst_ty from target, falls back to src_ty if unknown *)
       dst_ty <- return (case dst_ty_opt of SOME (ValPT t) => t | _ => src_ty);
       is_prim <- return (is_word_type dst_ty);
       mem_sz <- return (type_memory_bytes cenv dst_ty);
       src_is_word <- return (is_word_type src_ty);
       dst_is_word <- return is_prim;
       (if src_is_word then
          if dst_is_word then compile_store_at_loc cenv.ce_imm_alloca dst_op val_op loc_opt
          else emit_void INVALID []
        else
          compile_assign_value cenv dst_op dst_loc val_op is_prim
                        NONE dst_ty src_ty mem_sz);
       compile_tuple_store_all cenv src_tys targets vals
    od ∧
  (* Non-BaseTarget element: emit INVALID (shouldn't occur in valid AST) *)
  compile_tuple_store_all cenv (_ :: tys) (_ :: targets) (_ :: vals) =
    do emit_void INVALID [];
       compile_tuple_store_all cenv tys targets vals
    od ∧
  compile_tuple_store_all cenv _ _ _ = return ()
End

(* Two-pass tuple unpack: load ALL values first, then store ALL.
   This ensures a, b = b, a works correctly (no aliasing issues).
   Stage memory views with complex members to prevent aliasing corruption.
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_tuple_unpack *)
Definition compile_tuple_unpack_def:
  compile_tuple_unpack cenv ty may_stage targets src_op =
    let elem_types = (case ty of
        TupleT tys => tys
      | StructT nsid =>
          MAP (FST o SND) (get_struct_fields cenv.ce_struct_fields (nsid_to_string nsid))
      | _ => REPLICATE (LENGTH targets) (BaseT (UintT 256))) in
    let has_complex = (may_stage ∧ EXISTS (λt. ¬is_word_type t) elem_types) in
    let total_mem = SUM (MAP (type_memory_bytes cenv) elem_types) in
    if has_complex /\ total_mem > 0 /\
       ~cenv.ce_target CapMcopy then
      (* Reject before allocation or MCOPY-dependent staging. *)
      emit_inst INVALID [] []
    else
      do staged_op <-
           (if has_complex /\ total_mem > 0 then
              do staged_buf <- compile_alloc_buffer total_mem;
                 staged_ptr <- return staged_buf.buf_operand;
                 emit_void MCOPY [staged_ptr; src_op; Lit (n2w total_mem)];
                 return staged_ptr
              od
            else return src_op);
         vals <- compile_tuple_load_all cenv staged_op elem_types 0;
         compile_tuple_store_all cenv elem_types targets vals
      od
End

(* ===== Range Loop Bound Checks ===== *)
(* Emit bound checks for dynamic range loops.
   For signed types: assert start <= end using SGT.
   For unsigned: assert start <= end using GT.
   Also assert rounds <= rounds_bound.
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_range_loop bound checks *)
Definition compile_range_bound_checks_def:
  compile_range_bound_checks start_op end_op rounds_op rounds_bound
                             is_signed =
    do (* Check start <= end *)
       invalid_order <-
         (if is_signed then emit_op SGT [start_op; end_op]
          else emit_op GT [start_op; end_op]);
       valid_order <- emit_op ISZERO [invalid_order];
       emit_void ASSERT [valid_order];
       (* Check rounds <= rounds_bound *)
       invalid_rounds <- emit_op GT [rounds_op; Lit (n2w rounds_bound)];
       valid_rounds <- emit_op ISZERO [invalid_rounds];
       emit_void ASSERT [valid_rounds]
    od
End

(* ===== Iter Loop Element Copy ===== *)
(* Copy element from array to loop variable, location-aware.
   For memory: single mload/mcopy depending on size.
   For storage/transient: the slot-to-memory word-copy loop.
   loc: source data_location (LocMemory, LocStorage, LocTransient, etc.)
   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_iter_loop body element copy *)
(* Copy one for-loop element from source to loop variable (in memory).
   Dispatches by source location and element type.

   For memory complex types with type mismatch: uses compile_store_memory_typed
   for layout-aware copy (e.g., DynArray[Bytes[540]] → Bytes[704]).
   For memory bytestrings: uses compile_store_bytestring for runtime-length copy.
   For calldata/code >32B: uses CALLDATACOPY/CODECOPY (not MCOPY).

   Mirrors Python: vyper/codegen_venom/stmt.py:_lower_iter_loop element copy dispatch *)
Definition compile_iter_elem_copy_def:
  compile_iter_elem_copy cenv elem_ptr item_ptr elem_size
                         loc is_slot_addressed
                         (target_ty : type) (elem_ty : type) =
    if is_slot_addressed then
      (* Always the word-copy loop, a single slot included, as Python's
         slot_to_memory *)
      do compile_slot_to_memory elem_ptr item_ptr elem_size loc;
         return ()
      od
    else if loc ≠ LocMemory then
      (* Non-memory, byte-addressed: calldata/code/immutables.
         For ≤32B, single load+mstore. For >32B, location-specific bulk copy.
         Mirrors Python: self.ctx.copy_to_memory(dst, elem_addr, elem_size, location) *)
      if elem_size ≤ 32 then
        do val_op <- compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc elem_ptr;
           emit_void MSTORE [item_ptr; val_op]
        od
      else
        (case loc of
           LocCalldata =>
             emit_void CALLDATACOPY [item_ptr; elem_ptr; Lit (n2w elem_size)]
         | LocCode =>
             compile_imm_copy_to_memory cenv.ce_is_ctor cenv.ce_imm_alloca
               elem_ptr item_ptr ((elem_size + 31) DIV 32) 0
         | _ =>
             compile_copy_memory item_ptr elem_ptr elem_size)
    else if is_word_type target_ty then
      (* Memory, primitive word: mload + mstore *)
      do val_op <- emit_op MLOAD [elem_ptr];
         emit_void MSTORE [item_ptr; val_op]
      od
    else
      compile_store_memory cenv elem_ptr item_ptr target_ty elem_ty
End

(* infer_array_location defined in exprLoweringScript.
   type_memory_bytes, elem_size_in_location, is_bytestring_type in compileEnvScript.
   (shared between compile_expr, for-iter loops, and typed copy) *)

(* NOTE: is_word_type deleted — unified with is_word_type in compileEnv *)

(* Bring a local or loop variable into scope at its declaration, returning
   the environment for the rest of its block.  With ce_alloca_locals it gets a
   fresh pointer variable for an allocation of its declared type's size,
   which emit_local_alloca then emits; else it keeps whatever ce_vars holds
   for its name.  A name re-declared in a disjoint block thus gets that
   block's allocation, type and capacity.
   Mirrors Python: Context.new_variable, which rebinds the name.  Python keeps
   an If branch's names after the If; dropping them at the end of the block
   is the same for well-typed code, which cannot use them there. *)
Definition declare_local_def:
  declare_local (cenv : compile_env) id ty =
    let cenv' =
      cenv with
        <| ce_var_type updated_by (id =+ SOME ty);
           ce_dynarray_capacity updated_by
             (case ty of ArrayT _ (Dynamic n) => (id =+ n) | _ => I) |> in
    if cenv.ce_alloca_locals then
      let mem_size = type_memory_bytes cenv ty in
      do ptr <- fresh_var;
         return (cenv' with ce_vars updated_by
                   (λm. m |+ (id, PtrVar (Var ptr) mem_size)))
      od
    else return cenv'
End

(* The ALLOCA of a declared local, at its declaration: it binds the pointer
   variable declare_local gave the local to a fresh region of its size. *)
Definition emit_local_alloca_def:
  emit_local_alloca (cenv : compile_env) id =
    case FLOOKUP cenv.ce_vars id of
      SOME (PtrVar (Var ptr_name) mem_size) =>
        emit_inst ALLOCA [Lit (n2w mem_size)] [ptr_name]
    | _ => return ()
End

(* Return expressions have already been evaluated when this action runs.
   Both internal return forms must release the guard before RET, matching
   stmt.py _lower_internal_return at VYPER_PIN. *)
Definition compile_return_unlock_def:
  compile_return_unlock cenv =
    let (is_nonreentrant, nkey, use_transient, is_view) = cenv.ce_nonreentrant in
    if is_nonreentrant then
      compile_nonreentrant_unlock nkey use_transient is_view
    else return ()
End

(* The environment after a statement's own declaration, if it makes one.
   Loop variables are declared by the loop, for its body only. *)
Definition declare_stmt_local_def:
  declare_stmt_local cenv (AnnAssign id vtyp _) = declare_local cenv id vtyp ∧
  declare_stmt_local cenv _ = return cenv
End

Definition compile_internal_return_from_env_def:
  compile_internal_return_from_env cenv ty src_ty val_op rpc =
    do compile_return_unlock cenv;
       ret_buf <-
         (case cenv.ce_return_buf of
            SOME (MemLoc rbuf_off _) =>
              do buf_ptr <- emit_op MLOAD [Lit (n2w rbuf_off)];
                 return (SOME buf_ptr)
              od
          | SOME (PtrVar buf_ptr _) => return (SOME buf_ptr)
          | _ => return NONE);
       elem_types <- return (case ty of
           TupleT tys => tys
         | StructT nsid =>
             MAP (FST o SND) (get_struct_fields cenv.ce_struct_fields
                                (nsid_to_string nsid))
         | _ => []);
       compile_internal_return cenv (SOME val_op) rpc
         cenv.ce_returns_count ty src_ty elem_types ret_buf
    od
End

(* Empty bytes and dynamic arrays need only a zero length word. Empty string
   literals still use the ordinary bytelike copy, as in _is_empty_value. *)
Definition is_empty_value_expr_def:
  is_empty_value_expr (Builtin _ (MakeArray (SOME _) _) []) = T ∧
  is_empty_value_expr (Literal _ (BytesL [])) = T ∧
  is_empty_value_expr (TypeBuiltin _ Empty _ _) = T ∧
  is_empty_value_expr _ = F
End

Definition has_length_word_def:
  has_length_word (ArrayT elem (Dynamic n)) = T ∧
  has_length_word ty = is_bytestring_type ty
End

Definition target_in_slot_storage_def:
  target_in_slot_storage cenv (NameTarget _) = F ∧
  target_in_slot_storage cenv (TopLevelNameTarget nsid) =
    (case FLOOKUP cenv.ce_module_vars nsid of
       SOME (StorageLoc _) => T
     | SOME (TransientLoc _) => T
     | _ => F) ∧
  target_in_slot_storage cenv (SubscriptTarget bt _) = target_in_slot_storage cenv bt ∧
  target_in_slot_storage cenv (AttributeTarget bt _) = target_in_slot_storage cenv bt
End

Definition is_slot_aggregate_def:
  is_slot_aggregate (ArrayT _ (Fixed _)) = T ∧
  is_slot_aggregate (TupleT _) = T ∧
  is_slot_aggregate (StructT _) = T ∧
  is_slot_aggregate _ = F
End

(* Reduced Name/Attribute/Subscript expressions can alias tuple targets. *)
Definition is_memory_view_def:
  is_memory_view (Name _ _) = T ∧
  is_memory_view (TopLevelName _ _) = T ∧
  is_memory_view (Attribute _ _ _) = T ∧
  is_memory_view (Subscript _ _ _) = T ∧
  is_memory_view _ = F
End

Definition target_argument_overlap_def:
  target_argument_overlap mods target e =
    let reads = nonconstant_reads mods (expr_accesses mods (target_to_expr target)) in
    let effects = expr_accesses mods e in
    reads ≠ [] ∧ (any_written reads effects ∨ MEM RiskyAcc effects)
End

Definition stage_extend_source_def:
  stage_extend_source cenv src src_ty elem_ty =
    let elem_size = type_memory_bytes cenv elem_ty in
    do len <- emit_op MLOAD [src];
       size <- emit_op MUL [len; Lit (n2w elem_size)];
       total <- emit_op ADD [Lit 32w; size];
       scratch <- compile_alloc_dynamic total;
       (if src_ty = elem_ty then
          compile_copy_memory_dynamic scratch src total
        else
          do len' <- emit_op MLOAD [src];
             emit_void MSTORE [scratch; len'];
             src_data <- emit_op ADD [src; Lit 32w];
             dst_data <- emit_op ADD [scratch; Lit 32w];
             loop <- begin_slot_loop "typed_elem_copy" len';
             let i = Var (FST loop) in
             do src_off <- emit_op MUL [i; Lit (n2w (type_memory_bytes cenv src_ty))];
                dst_off <- emit_op MUL [i; Lit (n2w elem_size)];
                src_elem <- emit_op ADD [src_data; src_off];
                dst_elem <- emit_op ADD [dst_data; dst_off];
                compile_store_memory_typed cenv dst_elem elem_ty src_elem src_ty;
                end_slot_loop loop
             od
          od);
       return scratch
    od
End

Definition compile_extend_array_def:
  compile_extend_array cenv dst loc elem_ty cap src_ty src_vv =
    let ctor = cenv.ce_is_ctor in
    let imm = cenv.ce_imm_alloca in
    let elem_size = elem_size_in_location cenv loc elem_ty in
    do src <- unwrap_value cenv src_vv;
       staged <- stage_extend_source cenv src src_ty elem_ty;
       dst_len <- compile_ptr_load ctor imm loc dst;
       src_len <- emit_op MLOAD [staged];
       total <- emit_op ADD [dst_len; src_len];
       fits <- emit_op LT [total; Lit (n2w (SUC cap))];
       emit_void ASSERT [fits];
       src_data <- emit_op ADD [staged; Lit 32w];
       dst_data <- emit_op ADD [dst; Lit (n2w (word_scale loc))];
       off <- emit_op MUL [dst_len; Lit (n2w elem_size)];
       dst_start <- emit_op ADD [dst_data; off];
       (case loc of
          LocStorage => compile_copy_elements_to_slots cenv src_data dst_start elem_ty src_len F
        | LocTransient => compile_copy_elements_to_slots cenv src_data dst_start elem_ty src_len T
        | LocMemory => do bytes <- emit_op MUL [src_len; Lit (n2w elem_size)];
                          compile_copy_memory_dynamic dst_start src_data bytes
                       od
        | LocCode => do
            words <- emit_op MUL [src_len; Lit (n2w (elem_size DIV 32))];
            loop <- begin_slot_loop "m2i_dyn" words;
            loop_off <- emit_op MUL [Var (FST loop); Lit 32w];
            src_ptr <- emit_op ADD [src_data; loop_off];
            dst_ptr <- emit_op ADD [dst_start; loop_off];
            v <- emit_op MLOAD [src_ptr];
            compile_ptr_store ctor imm LocCode dst_ptr v;
            end_slot_loop loop
          od
        | LocCalldata => emit_void INVALID []);
       compile_ptr_store ctor imm loc dst total
    od
End

Definition compile_stmt_def:
  (* Pass: no-op *)
  compile_stmt cenv lctx ty (Pass : stmt) = return () ∧

  (* Expression statement: compile for side effects, discard result.
     Use expr_type e, not function return type ty. *)
  compile_stmt cenv lctx ty (Expr e) =
    do compile_expr cenv (expr_type e) e;
       return ()
    od ∧

  (* AnnAssign: variable declaration with initialization.
     compile_stmts has already declared the variable (declare_local); its
     ALLOCA is emitted here.
     Dispatches to compile_assign_value for proper complex type handling.
     dst_ty = vtyp (declared type), src_ty = expr_type e (expression type).
     These may differ for subtype assignments (e.g. Bytes[540] → Bytes[704]).
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_AnnAssign → _assign_value *)
  compile_stmt cenv lctx ty (AnnAssign id vtyp e) =
    (let src_ty = lowered_value_type cenv e in
     let empty_value = (has_length_word vtyp ∧ is_empty_value_expr e) in
     do emit_local_alloca cenv id;
        src_vv <- compile_expr cenv (expr_type e) e;
        val_op <- (if empty_value then return (Lit 0w)
                   else unwrap_value cenv src_vv);
        src_loc <- return (vv_location src_vv);
        (case FLOOKUP cenv.ce_vars id of
           SOME (MemLoc offset _) =>
             if empty_value then emit_void MSTORE [Lit (n2w offset); Lit 0w]
             else
             let is_prim = is_word_type vtyp in
             let mem_size = type_memory_bytes cenv vtyp in
             compile_assign_value cenv (Lit (n2w offset)) LocMemory val_op
                                  is_prim src_loc vtyp src_ty mem_size
         | SOME (PtrVar ptr_op _) =>
             if empty_value then emit_void MSTORE [ptr_op; Lit 0w]
             else
             let is_prim = is_word_type vtyp in
             let mem_size = type_memory_bytes cenv vtyp in
             compile_assign_value cenv ptr_op LocMemory val_op
                                  is_prim src_loc vtyp src_ty mem_size
         | _ =>
             (* Unsupported: AnnAssign without its preallocated memory binding. *)
             emit_void INVALID [])
     od) ∧

  (* Assign: store to target (memory, storage, transient, code).
     Evaluate RHS to a value/location, then the target pointer, then unwrap
     the RHS. When the target's indices can modify memory or storage, the
     RHS value is frozen first (a word read at once, a composite copied to
     a fresh temporary) so the store sees the value from before those
     effects, as the source semantics reads it (vyperlang/vyper#5282).
     dst_ty from compile_get_target_ptr (target's declared type),
     src_ty from expr_type e (expression's type). These may differ
     for subtype assignments (e.g., DynArray[Bytes[540]] → DynArray[Bytes[704]]).
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_Assign with _assign_value *)
  compile_stmt cenv lctx ty (Assign (BaseTarget bt) e) =
    (if is_empty_value_expr e ∧
        (has_length_word (expr_type e) ∨
         (is_slot_aggregate (expr_type e) ∧ target_in_slot_storage cenv bt))
     then
       do tgt_result <- compile_get_target_ptr compile_expr cenv bt;
          let (dst, loc, pt) = tgt_result in
          let dst_ty = case pt of SOME (ValPT t) => t | _ => expr_type e in
          if has_length_word dst_ty then
            compile_store_at_loc cenv.ce_imm_alloca dst (Lit 0w) loc
          else
            compile_store_empty_slots cenv dst dst_ty
              (if loc = SOME LocTransient then TSTORE else SSTORE)
       od
     else
     let src_ty = lowered_value_type cenv e in
     do src_vv0 <- compile_expr cenv (expr_type e) e;
        src_vv <- (if expr_can_mutate cenv (target_to_expr bt) then
                     compile_snapshot_vv cenv T (vv_with_type src_ty src_vv0)
                   else return src_vv0);
        tgt_result <- compile_get_target_ptr compile_expr cenv bt;
        dst_op <- return (FST tgt_result);
        dst_loc_opt <- return (FST (SND tgt_result));
        dst_ty_opt <- return (SND (SND tgt_result));
        val_op <- unwrap_value cenv src_vv;
        src_loc <- return (vv_location src_vv);
        (* dst_ty: target's declared type. Falls back to src_ty if unknown. *)
        dst_ty <- return (case dst_ty_opt of SOME (ValPT t) => t | _ => src_ty);
        is_prim <- return (is_word_type dst_ty);
        mem_size <- return (type_memory_bytes cenv dst_ty);
        (case dst_loc_opt of
           SOME loc => compile_assign_value cenv dst_op loc val_op is_prim
                        src_loc dst_ty src_ty mem_size
         | NONE =>
             (* Unsupported: unresolved assignment targets must not disappear. *)
             emit_void INVALID [])
     od) ∧

  (* AugAssign: load + binop + store.
     Handles memory, storage, transient and constructor immutable targets.
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_AugAssign *)
  compile_stmt cenv lctx ty (AugAssign target_ty bt bop e) =
    do tgt_result <- compile_get_target_ptr compile_expr cenv bt;
       dst_op <- return (FST tgt_result);
       dst_loc_opt <- return (FST (SND tgt_result));
       (* Python order: get_target → load current → eval RHS → binop → store *)
       (case dst_loc_opt of
          NONE =>
            (* Unsupported: unresolved augmented-assignment target. *)
            emit_void INVALID []
        | SOME loc =>
            do load_opc <- return (case loc of
                                      LocStorage => SLOAD
                                    | LocTransient => TLOAD
                                    | _ => MLOAD);
               store_opc <- return (case loc of
                                       LocStorage => SSTORE
                                     | LocTransient => TSTORE
                                     | _ => MSTORE);
               cur_op <- (if loc = LocCode then
                            compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc dst_op
                          else emit_op load_opc [dst_op]);
               rhs_op <- lower_value compile_expr cenv target_ty e;
               res_op <- compile_binop bop cur_op rhs_op target_ty NONE
                           (if bop = Exp then expr_int_literal e else NONE);
               (if loc = LocCode then
                  compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca loc dst_op res_op
                else emit_void store_opc [dst_op; res_op])
            od)
    od ∧

  (* Assert: evaluate condition, handle failure.
     Four cases: bare assert, UNREACHABLE, with a reason string, or with a
     custom error.
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_Assert, _assert_with_reason *)
  compile_stmt cenv lctx ty (Assert cond_e AssertBare) =
    (* Bare assert: revert 0,0 on failure *)
    do cond_op <- lower_value compile_expr cenv (BaseT BoolT) cond_e;
       ok_lbl <- fresh_label "assert_ok";
       fail_lbl <- fresh_label "assert_fail";
       emit_inst JNZ [cond_op; Label ok_lbl; Label fail_lbl] [];
       new_block fail_lbl;
       emit_inst REVERT [Lit 0w; Lit 0w] [];
       new_block ok_lbl;
       return ()
    od ∧
  compile_stmt cenv lctx ty (Assert cond_e AssertUnreachable) =
    (* UNREACHABLE: INVALID opcode on failure *)
    do cond_op <- lower_value compile_expr cenv (BaseT BoolT) cond_e;
       ok_lbl <- fresh_label "assert_ok";
       fail_lbl <- fresh_label "assert_fail";
       emit_inst JNZ [cond_op; Label ok_lbl; Label fail_lbl] [];
       new_block fail_lbl;
       emit_inst INVALID [] [];
       new_block ok_lbl;
       return ()
    od ∧
  compile_stmt cenv lctx ty (Assert cond_e (AssertReason reason_e)) =
    (* Assert with reason: compile reason, encode Error(string), revert *)
    do cond_op <- lower_value compile_expr cenv (BaseT BoolT) cond_e;
       ok_lbl <- fresh_label "assert_ok";
       fail_lbl <- fresh_label "assert_fail";
       emit_inst JNZ [cond_op; Label ok_lbl; Label fail_lbl] [];
       new_block fail_lbl;
       reason_ty <- return (expr_type reason_e);
       msg_mem_size <- return (type_memory_bytes cenv reason_ty);
       msg_op <- compile_reason_message cenv reason_e;
       compile_revert_with_reason cenv msg_op reason_ty msg_mem_size;
       new_block ok_lbl;
       return ()
    od ∧
  compile_stmt cenv lctx ty (Assert cond_e (AssertCustomError err)) =
    (* Assert with a custom error: revert with its selector and ABI-encoded
       arguments on failure *)
    do cond_op <- lower_value compile_expr cenv (BaseT BoolT) cond_e;
       ok_lbl <- fresh_label "assert_ok";
       fail_lbl <- fresh_label "assert_fail";
       emit_inst JNZ [cond_op; Label ok_lbl; Label fail_lbl] [];
       new_block fail_lbl;
       compile_revert_with_custom_error cenv err;
       new_block ok_lbl;
       return ()
    od ∧

  (* Snapshot in AST order before reading topics or writing the ABI data.
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_Log. *)
  compile_stmt cenv lctx ty (Log event_id args) =
    (let event_name = nsid_to_string event_id in
     case cenv.ce_event_info event_name of
       NONE => emit_inst INVALID [] []
     | SOME (event_hash_value, _, indexed_flags) =>
         let arg_types = MAP (lowered_value_type cenv) args in
         do saved <- compile_ext_call_args compile_expr cenv [] arg_types args;
            log_split <- return (split_log_ops (ZIP (saved,arg_types)) indexed_flags);
            raw_topics <- return (FST log_split);
            data_rows <- return (SND log_split);
            topic_ops <- compile_log_saved_topics cenv raw_topics;
            all_topics <- return (Lit (n2w event_hash_value) :: topic_ops);
            n_topics <- return (LENGTH all_topics);
            if NULL data_rows then
              (* Python builder.log stores LOG operands in physical stack
                 order: topic_count, reversed topics, size, offset. *)
              emit_inst (LOG : opcode)
                (Lit (n2w n_topics) :: REVERSE all_topics ++ [Lit 0w; Lit 0w]) []
            else
              do abi_buf_alloc <- compile_alloc_buffer
                   (abi_size_bound cenv.ce_struct_fields (TupleT (MAP SND data_rows)));
                 abi_buf <- return abi_buf_alloc.buf_operand;
                 encoded_len <-
                   compile_abi_encode_values_to_buf cenv abi_buf data_rows;
                 emit_inst (LOG : opcode)
                   (Lit (n2w n_topics) :: REVERSE all_topics ++
                      [encoded_len; abi_buf]) []
              od
         od) ∧


  (* Raise: revert with optional reason.
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_Raise
     Four cases: bare raise (revert 0,0), UNREACHABLE (INVALID),
     with reason (Error(string) encoding), or a custom error (its selector
     and ABI-encoded arguments). *)
  compile_stmt cenv lctx ty (Raise RaiseBare) =
    emit_inst REVERT [Lit 0w; Lit 0w] [] ∧
  compile_stmt cenv lctx ty (Raise RaiseUnreachable) =
    emit_inst INVALID [] [] ∧
  compile_stmt cenv lctx ty (Raise (RaiseReason reason_e)) =
    (let reason_ty = expr_type reason_e in
     let msg_mem_size = type_memory_bytes cenv reason_ty in
     do msg_op <- compile_reason_message cenv reason_e;
        compile_revert_with_reason cenv msg_op reason_ty msg_mem_size
     od) ∧
  compile_stmt cenv lctx ty (Raise (RaiseCustomError err)) =
    compile_revert_with_custom_error cenv err ∧

  (* Internal returns use RET; constructor returns jump to their epilogue;
     external returns unlock and STOP, as in Python's lower_Return. *)
  compile_stmt cenv lctx ty (Return NONE) =
    (case cenv.ce_return_pc of
       SOME (MemLoc rpc_off _) =>
         (* Internal: ret to return_pc *)
          do compile_return_unlock cenv;
             rpc <- emit_op MLOAD [Lit (n2w rpc_off)];
            emit_inst RET [rpc] []
         od
      | SOME (PtrVar rpc _) =>
          do compile_return_unlock cenv;
             emit_inst RET [rpc] []
          od
     | _ =>
       (case cenv.ce_ctor_exit_label of
          SOME exit_lbl => emit_inst JMP [Label exit_lbl] []
        | NONE =>
         (* External: nonreentrant unlock + STOP *)
         let (is_nonreentrant, nkey, use_transient, is_view) =
           cenv.ce_nonreentrant in
         do (if is_nonreentrant then
               compile_nonreentrant_unlock nkey use_transient is_view
             else return ());
            emit_inst STOP [] []
         od)) ∧

  (* Return (SOME e): compile value, dispatch internal vs external.
     Mirrors Python: vyper/codegen_venom/stmt.py:lower_Return.
     Internal functions: uses compile_internal_return with returns_count from cenv.
     External functions: uses compile_external_return with ABI encoding. *)
  compile_stmt cenv lctx ty (Return (SOME e)) =
    do val_op <- lower_value compile_expr cenv ty e;
       (case cenv.ce_return_pc of
          SOME (MemLoc rpc_off _) =>
            do rpc <- emit_op MLOAD [Lit (n2w rpc_off)];
               compile_internal_return_from_env cenv ty
                 (lowered_value_type cenv e) val_op rpc
            od
        | SOME (PtrVar rpc _) =>
            compile_internal_return_from_env cenv ty (lowered_value_type cenv e)
              val_op rpc
        | _ =>
          if is_inf_bytestring_type ty then
            (* Bytes[INF]/String[INF]: a raw return returns the value in
               place; otherwise the value is encoded at its bounded source
               layout into a run-time-sized buffer.  Mirrors Python's
               _lower_external_return INF cases. *)
            if cenv.ce_raw_return then
              let (is_nonreentrant, nkey, use_transient, is_view) =
                cenv.ce_nonreentrant in
              compile_external_return (SOME val_op) F T
                cenv.ce_ret_enc_info cenv.ce_max_return_size
                is_nonreentrant nkey use_transient is_view
            else
              do compile_return_unlock cenv;
                 compile_external_inf_return val_op
                   (type_to_abi_enc_info cenv.ce_struct_fields cenv
                      (TupleT [lowered_value_type cenv e]))
              od
          else
            (* Compatible bounded returns can be encoded at their physical
               layout, as in Python's _lower_external_return. *)
            let is_prim = is_word_type ty in
            let src_ty = lowered_value_type cenv e in
            let use_src_layout =
              (¬cenv.ce_raw_return ∧ ¬is_prim ∧ src_ty ≠ ty ∧
               vyperTypeSystem$arg_type_fits src_ty ty) in
            let needs_normalize =
              (¬is_prim ∧
               ¬(is_bytestring_type ty ∧ is_bytestring_type src_ty) ∧
               src_ty ≠ ty ∧ ¬use_src_layout) in
            let nr_info = cenv.ce_nonreentrant in
            let is_nonreentrant = FST nr_info in
            let nkey = FST (SND nr_info) in
            let use_transient = FST (SND (SND nr_info)) in
            let is_view = SND (SND (SND nr_info)) in
            do ret_op <-
                 (if needs_normalize then
                    let norm_size = type_memory_bytes cenv ty in
                    do norm_buf <- compile_alloc_buffer norm_size;
                       norm_ptr <- return norm_buf.buf_operand;
                       compile_store_memory_typed cenv norm_ptr ty val_op src_ty;
                       return norm_ptr
                    od
                  else return val_op);
               (* Raw returns unlock, then copy into a fresh typed temporary
                  before RETURN, as Python's do_raw_return branch does. *)
               if cenv.ce_raw_return then
                 let raw_src_ty = (if needs_normalize then ty else src_ty) in
                 do (if is_nonreentrant then
                       compile_nonreentrant_unlock nkey use_transient is_view
                     else return ());
                    raw_buf <- compile_alloc_buffer (type_memory_bytes cenv ty);
                    compile_store_memory_typed cenv raw_buf.buf_operand ty
                      ret_op raw_src_ty;
                    compile_external_return (SOME raw_buf.buf_operand) is_prim T
                      cenv.ce_ret_enc_info cenv.ce_max_return_size
                      F nkey use_transient is_view
                 od
               else
                 let sf = cenv.ce_struct_fields in
                 let enc_ty =
                   if vyperABI$needs_external_call_wrap src_ty ∧
                      is_abi_dynamic sf src_ty
                   then TupleT [src_ty] else src_ty in
                 compile_external_return (SOME ret_op) is_prim F
                   (if use_src_layout then type_to_abi_enc_info sf cenv enc_ty
                    else cenv.ce_ret_enc_info)
                   (if use_src_layout then abi_size_bound sf enc_ty
                    else cenv.ce_max_return_size)
                   is_nonreentrant nkey use_transient is_view
            od)
    od ∧

  (* Append: dynarray append — location-aware.
     Delegates to compile_dynarray_append for correct opcode dispatch.
     Mirrors Python: expr.py _lower_dynarray_append *)
  compile_stmt cenv lctx ty (Append target val_e) =
    (do ref <- compile_target_reference compile_expr cenv target;
     let (result, ancestors) = ref in
     let target_op = FST result in
     let loc = (case FST (SND result) of SOME l => l | NONE => LocMemory) in
     let elem_ty = (case SND (SND result) of
                      SOME (ValPT (ArrayT t _)) => t | _ => BaseT (UintT 256)) in
     let is_prim = is_word_type elem_ty in
     let capacity = (case SND (SND result) of
                        SOME (ValPT (ArrayT _ (Dynamic n))) => n | _ => 0) in
     let ws = word_scale loc in
     let elem_size = elem_size_in_location cenv loc elem_ty in
     do val_op_raw <- lower_value compile_expr cenv elem_ty val_e;
        (if target_argument_overlap cenv.ce_modules target val_e then
           compile_recheck_target cenv ancestors else return ());
        (* Stage complex elements through temp buffer to guard against aliasing
           (e.g., arr.append(arr[0])). MemoryCopyElisionPass elides when safe.
           Mirrors Python: if not elem_typ._is_prim_word: stage through temp_buf *)
        staged_val <-
          (if is_prim then return val_op_raw
           else
             let mem_sz = type_memory_bytes cenv elem_ty in
             do tmp_alloc <- compile_alloc_buffer mem_sz;
                compile_store_memory cenv val_op_raw tmp_alloc.buf_operand
                                     elem_ty (lowered_value_type cenv val_e);
                return tmp_alloc.buf_operand
             od);
        src_elem_ty <- return (if is_prim then lowered_value_type cenv val_e
                               else elem_ty);
        compile_dynarray_append cenv target_op staged_val ws elem_size
                                     elem_ty src_elem_ty
                                     capacity is_prim loc
     od od) ∧

  compile_stmt cenv lctx ty (Extend target src_e) =
    (do ref <- compile_target_reference compile_expr cenv target;
        let ((dst, loc, pt), ancestors) = ref in
        case (loc, pt, lowered_value_type cenv src_e) of
          (SOME l, SOME (ValPT (ArrayT elem_ty (Dynamic cap))), ArrayT src_ty _) =>
            do src_vv <- compile_expr cenv (expr_type src_e) src_e;
               (if target_argument_overlap cenv.ce_modules target src_e then
                  compile_recheck_target cenv ancestors else return ());
               compile_extend_array cenv dst l elem_ty cap src_ty src_vv
            od
        | _ => emit_void INVALID []
     od) ∧

  (* Assign with TupleTarget: tuple unpacking.
     Mirrors Python: vyper/codegen_venom/stmt.py:_lower_tuple_unpack
     First evaluate RHS, then assign each element to its target. *)
  compile_stmt cenv lctx ty (Assign (TupleTarget targets) e) =
    (let src_ty = lowered_value_type cenv e in
     do src_vv <- compile_expr cenv (expr_type e) e;
        src_op <- unwrap_value cenv src_vv;
        compile_tuple_unpack cenv src_ty
          (is_memory_view e ∧ vv_location src_vv = SOME LocMemory) targets src_op
     od) ∧

  (* If: multi-block control flow *)
  compile_stmt cenv lctx ty (If cond_e then_body else_body) =
    do cond_op <- lower_value compile_expr cenv (BaseT BoolT) cond_e;
       then_lbl <- fresh_label "then";
       else_lbl <- fresh_label "else";
       exit_lbl <- fresh_label "if_exit";
       emit_inst JNZ [cond_op; Label then_lbl; Label else_lbl] [];
       (* Then branch — only JMP to exit if not already terminated (e.g. by Return) *)
       new_block then_lbl;
       compile_stmts cenv lctx ty then_body;
       cs_after_then <- comp_get;
       then_terminated <- return (block_is_terminated cs_after_then);
       emit_jmp_if_not_terminated exit_lbl;
       (* Else branch — same terminator check *)
       new_block else_lbl;
       compile_stmts cenv lctx ty else_body;
       cs_after_else <- comp_get;
       else_terminated <- return (block_is_terminated cs_after_else);
       emit_jmp_if_not_terminated exit_lbl;
       (* Exit block: only needed if at least one branch is non-terminated.
          Mirrors Python: vyper/codegen_venom/stmt.py:L488-494 *)
       if ¬then_terminated ∨ ¬else_terminated then
         do new_block exit_lbl; return () od
       else return ()
    od ∧

  (* For: range loop — for id in range(start, end) with bound n
     Creates 5-block CFG: entry → cond → body → incr → exit
     In the Vyper AST: For id typ (Range start end) n body
     Handles both static and dynamic ranges, signed and unsigned.
     For nonliteral source endpoints: rounds = end - start, assert start <= end,
     assert rounds <= bound (including when bound is zero).
     For two literal source endpoints: no runtime checks — relies on type checker
     having validated start <= end at compile time. Loop uses EQ termination
     (counter != end_val), matching Python exactly.
     PRECONDITION (static ranges): start <= end for unsigned, start <=_s end for
     signed. If violated, the loop would run ~2^256 iterations until fuel exhausts.
     Vyper's type checker guarantees this for static ranges (both are literals).
     Mirrors Python: vyper/codegen_venom/stmt.py:_lower_range_loop *)
  compile_stmt cenv lctx ty (For id fty (Range start_e end_e) bound body) =
    (let is_signed = is_signed_type fty in
     do start_op <- lower_value compile_expr cenv fty start_e;
        end_op <- lower_value compile_expr cenv fty end_e;
        body_cenv <- declare_local cenv id fty;
        emit_local_alloca body_cenv id;
        entry_lbl <- fresh_label "for_entry";
        cond_lbl <- fresh_label "for_cond";
        body_lbl <- fresh_label "for_body";
        incr_lbl <- fresh_label "for_incr";
        exit_lbl <- fresh_label "for_exit";
        (* Jump to entry *)
        emit_inst JMP [Label entry_lbl] [];
        (* Entry: initialize counter, bound checks for dynamic ranges *)
        new_block entry_lbl;
        counter_var <- fresh_var;
        emit_inst ASSIGN [start_op] [counter_var];
        (* Python always materializes end_val as start + rounds.  For a
           statically bounded range the front end has provided literal ends,
           so fold only the subtraction which computes rounds; retain the ADD
           in Venom IR for identical stack planning. *)
        rounds <-
          (case (start_e, end_e) of
             (Literal _ (IntL start_n), Literal _ (IntL end_n)) =>
               return (Lit (i2w end_n - i2w start_n))
           | _ => emit_op SUB [end_op; start_op]);
        (case (start_e, end_e) of
           (Literal _ (IntL _), Literal _ (IntL _)) => return ()
         | _ => compile_range_bound_checks start_op end_op rounds bound is_signed);
        end_val <- emit_op ADD [start_op; rounds];
        emit_inst JMP [Label cond_lbl] [];
        (* Cond: check counter != end *)
        new_block cond_lbl;
        done_op <- emit_op EQ [Var counter_var; end_val];
        emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
        (* Body: store counter to loop var, execute body *)
        new_block body_lbl;
        (case FLOOKUP body_cenv.ce_vars id of
           SOME (MemLoc offset _) =>
             emit_void MSTORE [Lit (n2w offset); Var counter_var]
         | SOME (PtrVar ptr_op _) =>
             emit_void MSTORE [ptr_op; Var counter_var]
         | _ =>
             (* Unsupported: a range loop variable requires a memory binding. *)
             emit_void INVALID []);
        compile_stmts body_cenv (InLoop exit_lbl incr_lbl) ty body;
        (* Only JMP to incr if body didn't terminate (e.g. via break/return) *)
        emit_jmp_if_not_terminated incr_lbl;
        (* Incr: counter = counter + 1 *)
        new_block incr_lbl;
        new_counter <- emit_op ADD [Var counter_var; Lit 1w];
        emit_inst ASSIGN [new_counter] [counter_var];
        emit_inst JMP [Label cond_lbl] [];
        (* Exit block *)
        new_block exit_lbl;
        return ()
     od) ∧

  (* For: iter loop — for id in array
     Creates 5-block CFG: entry → cond → body → incr → exit
     Location-aware: handles memory, storage, transient, code, calldata.
     The iterable's shape, length and element type come from its type
     (DynArray: a length word, checked against the capacity in the entry
     block; SArray: the static count), its location from its compiled
     value, and the element size from the element type, all as Python's
     array_typ and array_vv.location.  The loop variable is allocated after
     the iterable is evaluated and its length loaded.
     word_scale: 1 for storage/transient, 32 for memory/code/calldata
     is_slot_addressed: T for storage/transient
     For a storage or transient array the interpreter also reads element i from
     its slot at the start of iteration i, and re-reads a DynArray's length
     there when the cond block does (for_rereads_length). For other
     locations it copies the array before iterating, while the lowering reads
     elements from source on each iteration. If the loop body modifies the source
     array, the two disagree. Vyper's type checker forbids mutation of the iterated
     array during the loop, so this is correct for well-typed programs.
     Correctness theorem needs precondition: loop body does not modify arr_e.
     Mirrors Python: vyper/codegen_venom/stmt.py:_lower_iter_loop *)
  compile_stmt cenv lctx ty (For id fty (Array arr_e) bound body) =
    (let arr_ty = expr_type arr_e in
     let is_dynamic = (case arr_ty of ArrayT _ (Dynamic _) => T | _ => F) in
     let count = (case arr_ty of ArrayT _ (Dynamic n) => n
                               | ArrayT _ (Fixed n) => n
                               | _ => 0) in
     let arr_elem_ty = (case arr_ty of ArrayT et _ => et | _ => fty) in
     do arr_vv <- compile_expr cenv arr_ty arr_e;
        arr_op <- return (vv_operand arr_vv);
        loc <- return (case vv_location arr_vv of SOME l => l
                                                | NONE => LocMemory);
        (* Load array length *)
        len_op <-
          (if is_dynamic then compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc arr_op
           else return (Lit (n2w count)));
        body_cenv <- declare_local cenv id fty;
        emit_local_alloca body_cenv id;
        entry_lbl <- fresh_label "iter_entry";
        cond_lbl <- fresh_label "iter_cond";
        body_lbl <- fresh_label "iter_body";
        incr_lbl <- fresh_label "iter_incr";
        exit_lbl <- fresh_label "iter_exit";
        (* Jump to entry *)
        emit_inst JMP [Label entry_lbl] [];
        (* Entry: initialize index = 0 *)
        new_block entry_lbl;
        idx_var <- fresh_var;
        emit_inst ASSIGN [Lit 0w] [idx_var];
        (* Bound check for DynArrays: length <= capacity *)
        (if is_dynamic then
           do invalid <- emit_op GT [len_op; Lit (n2w count)];
              valid <- emit_op ISZERO [invalid];
              emit_void ASSERT [valid]
           od
         else return ());
        emit_inst JMP [Label cond_lbl] [];
        (* Cond: check index == length.  A storage or transient DynArray whose
           body can reach a state-changing call also stops once the index
           reaches its current length, since a re-entrant call may shrink it
           (GH 3185, vyperlang/vyper#5346). *)
        new_block cond_lbl;
        at_end <- emit_op EQ [Var idx_var; len_op];
        done_op <-
          (if is_dynamic ∧ is_slot_addressed loc ∧
              stmts_contain_writeable_call cenv.ce_modules body then
             do cur_len <- compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc arr_op;
                in_bounds <- emit_op LT [Var idx_var; cur_len];
                past_end <- emit_op ISZERO [in_bounds];
                emit_op OR [at_end; past_end]
             od
           else return at_end);
        emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
        (* Body: compute element address, copy to loop var, execute body *)
        new_block body_lbl;
        (* offset_base: skip length word for DynArray *)
        offset_base <- return (if is_dynamic then word_scale loc else 0);
        idx_offset <-
          emit_op MUL [Var idx_var;
                       Lit (n2w (elem_size_in_location cenv loc arr_elem_ty))];
        total_offset <-
          (if offset_base > 0 then
             emit_op ADD [Lit (n2w offset_base); idx_offset]
           else return idx_offset);
        elem_ptr <- emit_op ADD [arr_op; total_offset];
        (* Copy element to loop variable (in memory).
           target_ty = fty (loop variable type), elem_ty = array value_type.
           These can differ (e.g., for x: Bytes[704] in arr where
           arr: DynArray[Bytes[540], 10]).
           Mirrors Python: store_memory(elem_addr, dst, target_type,
                            src_typ=array_typ.value_type) *)
        (case FLOOKUP body_cenv.ce_vars id of
           SOME (MemLoc off _) =>
             compile_iter_elem_copy cenv elem_ptr (Lit (n2w off))
               (elem_size_in_location cenv loc arr_elem_ty)
               loc (is_slot_addressed loc) fty arr_elem_ty
         | SOME (PtrVar ptr_op _) =>
             compile_iter_elem_copy cenv elem_ptr ptr_op
               (elem_size_in_location cenv loc arr_elem_ty)
               loc (is_slot_addressed loc) fty arr_elem_ty
         | _ =>
             (* Unsupported: an iteration variable requires a memory binding. *)
             emit_void INVALID []);
        compile_stmts body_cenv (InLoop exit_lbl incr_lbl) ty body;
        (* Only JMP to incr if body didn't terminate *)
        emit_jmp_if_not_terminated incr_lbl;
        (* Incr: index = index + 1 *)
        new_block incr_lbl;
        new_idx <- emit_op ADD [Var idx_var; Lit 1w];
        emit_inst ASSIGN [new_idx] [idx_var];
        emit_inst JMP [Label cond_lbl] [];
        (* Exit block *)
        new_block exit_lbl;
        return ()
     od) ∧

  (* Break: jump to loop exit *)
  compile_stmt cenv (InLoop exit_lbl _) ty Break =
    emit_inst JMP [Label exit_lbl] [] ∧

  (* Continue: jump to loop increment *)
  compile_stmt cenv (InLoop _ incr_lbl) ty Continue =
    emit_inst JMP [Label incr_lbl] [] ∧

  (* Catch-all for unsupported statements: emit INVALID *)
  compile_stmt cenv lctx ty _ =
    do emit_inst INVALID [] [];
       return ()
    od ∧

  (* Compile a list of statements.
     Skips dead code after terminating statements (return, raise, break, continue).
     A declaration's binding lasts for the rest of the list, its block.
     Mirrors Python: vyper/codegen_venom/stmt.py:_lower_body with is_terminated check *)
  compile_stmts cenv lctx ty [] = return () ∧
  compile_stmts cenv lctx ty (s::ss) =
    do cs <- comp_get;
       if block_is_terminated cs then return ()
       else
         do cenv' <- declare_stmt_local cenv s;
            compile_stmt cenv' lctx ty s;
            compile_stmts cenv' lctx ty ss
         od
    od
Termination
  WF_REL_TAC `measure (λx. case x of
    INL (cenv, lctx, ty, s) => 2 * stmt_size s + 2
  | INR (cenv, lctx, ty, ss) => 2 * list_size stmt_size ss + 1)`
End
