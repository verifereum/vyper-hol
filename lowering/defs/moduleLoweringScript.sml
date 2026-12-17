(*
 * Module-Level Lowering: selector dispatch, external/internal functions,
 * constructor, deploy code
 *
 * TOP-LEVEL:
 *   compile_selector_dispatch_linear — O(n) linear selector matching
 *   compile_selector_dispatch_sparse — O(1) binary search on selectors
 *   compile_selector_dispatch_dense  — O(1) dense jumptable dispatch
 *   compile_internal_function       — internal function with PARAM/RET
 *   compile_entry_checks           — calldatasize + payable checks
 *   compile_constructor_epilogue   — deploy: copy runtime + RETURN
 *   compile_simple_deploy           — deploy without constructor
 *   compile_external_entry_points  — entry points for external fn w/ kwargs
 *   compile_decode_args             — unified arg decode (calldata / data section)
 *   compile_register_positional_args — wrapper: calldata positional args
 *   compile_register_constructor_args — wrapper: data section constructor args
 *
 * Mirrors Python: ~/vyper/vyper/codegen_venom/module.py
 *)

Theory moduleLowering
Ancestors
  stmtLowering exprLowering context abiEncoder compileEnv venomInst
  jumptableUtils
Libs
  monadsyntax

(* SELECTOR_BYTES = 4, SELECTOR_SHIFT_BITS = 224 *)

Definition compile_selector_case_def:
  compile_selector_case method_id sel match_lbl match_body =
    do match_op <- emit_op EQ [method_id; Lit (n2w sel)];
       next_lbl <- fresh_label "next";
       emit_inst JNZ [match_op; Label match_lbl; Label next_lbl] [];
       new_block match_lbl;
       match_body;
       new_block next_lbl;
       return ()
    od
End

(* Iterate through selectors, emit comparison + conditional jump *)
Definition compile_selector_checks_def:
  compile_selector_checks method_id [] = return () ∧
  compile_selector_checks method_id ((sel, fn_label)::rest) =
    do match_lbl <- fresh_label "match";
       compile_selector_case method_id sel match_lbl
         (emit_inst JMP [Label fn_label] []);
       compile_selector_checks method_id rest
    od
End

(* ===== Linear Selector Dispatch ===== *)
Definition compile_linear_dispatch_prefix_def:
  compile_linear_dispatch_prefix fallback_lbl =
    do cds <- emit_op CALLDATASIZE [];
       has_sel <- emit_op LT [cds; Lit 4w];
       has_sel2 <- emit_op ISZERO [has_sel];
       dispatch_lbl <- fresh_label "dispatch";
       emit_inst JNZ [has_sel2; Label dispatch_lbl; Label fallback_lbl] [];
       new_block dispatch_lbl;
       raw <- emit_op CALLDATALOAD [Lit 0w];
       emit_op SHR [Lit 224w; raw]
    od
End

Definition compile_selector_dispatch_linear_def:
  compile_selector_dispatch_linear selectors fallback_lbl =
    do method_id <- compile_linear_dispatch_prefix fallback_lbl;
       compile_selector_checks method_id selectors;
       emit_inst JMP [Label fallback_lbl] []
    od
End

(* ===== Sparse Bucket Linear Search ===== *)
Definition compile_sparse_bucket_search_def:
  compile_sparse_bucket_search method_id_var [] fallback_lbl =
    emit_inst JMP [Label fallback_lbl] [] ∧
  compile_sparse_bucket_search method_id_var
      ((selector, func_lbl, has_trailing_zeroes) :: rest) fallback_lbl =
    do match_lbl <- fresh_label "match";
       next_lbl <- fresh_label "next_check";
       is_match <- emit_op EQ [method_id_var; Lit (n2w selector)];
       final_match <-
         (if has_trailing_zeroes then
            do cds <- emit_op CALLDATASIZE [];
               too_small <- emit_op LT [cds; Lit 4w];
               has_cd <- emit_op ISZERO [too_small];
               emit_op AND [has_cd; is_match]
            od
          else return is_match);
       emit_inst JNZ [final_match; Label match_lbl; Label next_lbl] [];
       new_block match_lbl;
       emit_inst JMP [Label func_lbl] [];
       new_block next_lbl;
       compile_sparse_bucket_search method_id_var rest fallback_lbl
    od
End

(* Create bucket blocks at the given labels. *)
Definition create_bucket_blocks_def:
  create_bucket_blocks method_id_var [] [] fallback_lbl = return () ∧
  create_bucket_blocks method_id_var (lbl::lbls)
      ((_, selectors) :: rest) fallback_lbl =
    do new_block lbl;
       compile_sparse_bucket_search method_id_var selectors fallback_lbl;
       create_bucket_blocks method_id_var lbls rest fallback_lbl
    od ∧
  create_bucket_blocks _ _ _ _ = return ()
End

(* The pin's sparse buckets: mk_buckets' buckets in its order, each holding
   its selectors in their order.
   Mirrors Python: vyper/codegen/jumptable_utils.py:_mk_buckets *)
Definition sparse_buckets_def:
  sparse_buckets (selectors : (num # string # bool) list) n_buckets =
    MAP (λ(bid, _). (bid, FILTER (λ(sel,_,_). sel MOD n_buckets = bid) selectors))
        (mk_buckets (MAP FST selectors) n_buckets)
End

Definition sparse_bucket_label_def:
  sparse_bucket_label (bid:num) = "selector_bucket_" ++ toString bid
End

(* ===== Sparse Jumptable Dispatch ===== *)
Definition compile_selector_dispatch_sparse_def:
  compile_selector_dispatch_sparse selectors bucket_count fallback_lbl =
    do cds <- emit_op CALLDATASIZE [];
       has_sel <- emit_op LT [cds; Lit 4w];
       has_sel2 <- emit_op ISZERO [has_sel];
       dispatch_lbl <- fresh_label "dispatch";
       emit_inst JNZ [has_sel2; Label dispatch_lbl; Label fallback_lbl] [];
       new_block dispatch_lbl;
       raw <- emit_op CALLDATALOAD [Lit 0w];
       method_id <- emit_op SHR [Lit 224w; raw];
       if bucket_count ≤ 1 then
         do compile_selector_checks method_id
              (MAP (λ(sel,lbl,_). (sel,lbl)) selectors);
            emit_inst JMP [Label fallback_lbl] []
         od
       else
         let buckets = sparse_buckets selectors bucket_count in
         let bucket_lbls = MAP (sparse_bucket_label o FST) buckets in
         let full_target_list = GENLIST (λi.
               if MEM i (MAP FST buckets) then sparse_bucket_label i
               else fallback_lbl) bucket_count in
         do bucket_id <- emit_op Mod [method_id; Lit (n2w bucket_count)];
            hdr_offset <- emit_op MUL [bucket_id; Lit 2w];
            base_addr <- emit_op OFFSET [Lit 0w; Label "selector_buckets"];
            hdr_loc <- emit_op ADD [base_addr; hdr_offset];
            (* Python copies the 2-byte header into the last bytes of a
               zeroed 32-byte scratch buffer and loads it as a word. *)
            buf <- compile_alloc_buffer 32;
            emit_void MSTORE [buf.buf_operand; Lit 0w];
            dst <- emit_op ADD [buf.buf_operand; Lit 30w];
            emit_void CODECOPY [dst; hdr_loc; Lit 2w];
            jumpdest <- emit_op MLOAD [buf.buf_operand];
            emit_inst DJMP
              (jumpdest :: MAP (λl. Label l) full_target_list) [];
            emit_data_section "selector_buckets";
            FOLDL (λm lbl. do m; emit_data_item (DataLabel lbl) od)
                  (return ()) full_target_list;
            create_bucket_blocks method_id bucket_lbls
              buckets fallback_lbl
         od
    od
End

(* Emit data sections for dense dispatch from precomputed bucket info.
   entry_info: method_id -> (label, min_calldatasize, is_nonpayable). *)
Definition emit_dense_data_sections_def:
  emit_dense_data_sections ([] : dense_bucket list) _ _ = return () ∧
  emit_dense_data_sections (db :: rest) fn_metadata_bytes entry_info =
    let sorted_mids = method_ids_image_order db.db_method_ids db.db_magic in
    do (* Emit per-bucket data section *)
       emit_data_section ("bucket_" ++ toString db.db_id);
       FOLDL (λm mid.
         do m;
            let (lbl, min_cds, is_np) = entry_info mid in
            let metadata_val = min_cds + (if is_np then 1 else 0) in
            let b0 = (mid DIV (2 ** 24)) MOD 256 in
            let b1 = (mid DIV (2 ** 16)) MOD 256 in
            let b2 = (mid DIV (2 ** 8)) MOD 256 in
            let b3 = mid MOD 256 in
            do emit_data_item (DataBytes [n2w b0; n2w b1; n2w b2; n2w b3]);
               emit_data_item (DataLabel lbl);
               emit_data_item (DataBytes (GENLIST (λi.
                 n2w ((metadata_val DIV
                       (2 ** ((fn_metadata_bytes - 1 - i) * 8))) MOD 256))
                 fn_metadata_bytes))
            od
         od)
         (return ()) sorted_mids;
       emit_dense_data_sections rest fn_metadata_bytes entry_info
    od
End

(* ===== Dense Jumptable Dispatch ===== *)
Definition compile_selector_dispatch_dense_def:
  compile_selector_dispatch_dense selectors bucket_count
                                  fn_metadata_bytes
                                  dense_buckets
                                  (entry_info : num -> string # num # bool)
                                  entry_point_labels fallback_lbl =
    let sz_bucket_header = 5 in
    let bits_magic = 24 in
    let func_info_size = 4 + 2 + fn_metadata_bytes in
    let fn_metadata_mask = n2w (2 ** (fn_metadata_bytes * 8) - 1) : bytes32 in
    let calldatasize_mask = n2w (2 ** (fn_metadata_bytes * 8) - 2) : bytes32 in
    let label_bits_offset = fn_metadata_bytes * 8 in
    let method_id_bits_offset = (fn_metadata_bytes + 2) * 8 in
    do cds <- emit_op CALLDATASIZE [];
       has_sel <- emit_op LT [cds; Lit 4w];
       has_sel2 <- emit_op ISZERO [has_sel];
       dispatch_lbl <- fresh_label "dispatch";
       emit_inst JNZ [has_sel2; Label dispatch_lbl; Label fallback_lbl] [];
       new_block dispatch_lbl;
       raw <- emit_op CALLDATALOAD [Lit 0w];
       method_id <- emit_op SHR [Lit 224w; raw];
       (* Step 1: bucket_id = method_id % n_buckets *)
       bucket_id <- emit_op Mod [method_id; Lit (n2w bucket_count)];
       (* Step 2: load 5-byte bucket header via CODECOPY *)
       hdr_offset <- emit_op MUL [bucket_id; Lit (n2w sz_bucket_header)];
       base_addr <- emit_op OFFSET [Lit 0w; Label "BUCKET_HEADERS"];
       hdr_loc <- emit_op ADD [base_addr; hdr_offset];
       emit_void CODECOPY [Lit 27w; hdr_loc; Lit (n2w sz_bucket_header)];
       hdr_info <- emit_op MLOAD [Lit 0w];
       (* Extract header fields *)
       shifted_for_loc <- emit_op SHR [Lit 8w; hdr_info];
       bucket_location <- emit_op AND [Lit 0xFFFFw; shifted_for_loc];
       bucket_magic <- emit_op SHR [Lit 24w; hdr_info];
       bucket_size <- emit_op AND [Lit 0xFFw; hdr_info];
       (* Step 3: func_id = ((method_id * magic) >> BITS_MAGIC) % size *)
       magic_product <- emit_op MUL [bucket_magic; method_id];
       shifted_mp <- emit_op SHR [Lit (n2w bits_magic); magic_product];
       func_id <- emit_op Mod [shifted_mp; bucket_size];
       (* Step 4: load function info via CODECOPY *)
       fi_offset <- emit_op MUL [func_id; Lit (n2w func_info_size)];
       fi_location <- emit_op ADD [bucket_location; fi_offset];
       emit_void CODECOPY [Lit (n2w (32 - func_info_size));
                           fi_location; Lit (n2w func_info_size)];
       func_info <- emit_op MLOAD [Lit 0w];
       (* Step 5: extract and verify fields *)
       is_nonpayable <- emit_op AND [Lit 1w; func_info];
       expected_calldatasize <- emit_op AND [Lit calldatasize_mask; func_info];
       shifted_for_lbl <- emit_op SHR [Lit (n2w label_bits_offset); func_info];
       function_label <- emit_op AND [Lit 0xFFFFw; shifted_for_lbl];
       function_method_id <- emit_op SHR
         [Lit (n2w method_id_bits_offset); func_info];
       (* Verify method_id and calldatasize *)
       cd_enough <- emit_op CALLDATASIZE [];
       cds_valid <- emit_op GT [cd_enough; Lit 3w];
       mid_correct <- emit_op EQ [function_method_id; method_id];
       should_continue <- emit_op AND [cds_valid; mid_correct];
       should_fallback <- emit_op ISZERO [should_continue];
       check_lbl <- fresh_label "check_passed";
       emit_inst JNZ [should_fallback; Label fallback_lbl;
                       Label check_lbl] [];
       new_block check_lbl;
       (* Assert entry conditions *)
       callvalue_op <- emit_op CALLVALUE [];
       bad_callvalue <- emit_op MUL [is_nonpayable; callvalue_op];
       bad_cds <- emit_op LT [cd_enough; expected_calldatasize];
       failed <- emit_op OR [bad_callvalue; bad_cds];
       ok <- emit_op ISZERO [failed];
       emit_void ASSERT [ok];
       (* Step 6: DJMP to function label *)
       emit_inst DJMP (function_label :: MAP (λl. Label l) entry_point_labels)
                 [];
       (* Step 7: Emit data sections *)
       let sorted_buckets = QSORT (λb1 b2. b1.db_id ≤ b2.db_id)
                                   dense_buckets in
       do emit_data_section "BUCKET_HEADERS";
          FOLDL (λm db.
            do m;
               let magic_hi = (db.db_magic DIV 256) MOD 256 in
               let magic_lo = db.db_magic MOD 256 in
               do emit_data_item (DataBytes [n2w magic_hi; n2w magic_lo]);
                  emit_data_item (DataLabel ("bucket_" ++ toString db.db_id));
                  emit_data_item (DataBytes [n2w (LENGTH db.db_method_ids)])
               od
            od)
            (return ()) sorted_buckets;
          emit_dense_data_sections sorted_buckets fn_metadata_bytes entry_info
       od
    od
End

(* ===== Argument Decoding (unified) ===== *)
(* Convert either representation of a memory-backed variable to the operand
   consumed by ABI decoding.  Other variable locations are not decode buffers. *)
Definition var_location_decode_operand_def:
  var_location_decode_operand (MemLoc offset _) = SOME (Lit (n2w offset)) ∧
  var_location_decode_operand (PtrVar ptr_op _) = SOME ptr_op ∧
  var_location_decode_operand _ = NONE
End

Definition var_location_memory_size_def:
  var_location_memory_size (MemLoc _ size) = SOME size ∧
  var_location_memory_size (PtrVar _ size) = SOME size ∧
  var_location_memory_size _ = NONE
End

(* A dynamic calldata argument's location must not be below the start of the
   argument tuple; constructor arguments read with other opcodes keep no
   guard.  Mirrors Python: module.py _get_abi_arg_ptr. *)
Definition compile_abi_arg_ptr_guard_def:
  compile_abi_arg_ptr_guard load_opc actual_src parent =
    if load_opc = CALLDATALOAD then
      do below <- emit_op LT [actual_src; parent];
         ok <- emit_op ISZERO [below];
         emit_void ASSERT [ok]
      od
    else return ()
End

Definition compile_decode_args_def:
  compile_decode_args cenv [] _ _ _ _ = return () ∧
  compile_decode_args cenv ((name, is_prim, is_dynamic, abi_size, dec_info)::rest)
                      offset load_opc hi_op base_adj =
    if is_prim then
      let clamp_info = (case dec_info of DecPrimWord c => c | _ => NoClamp) in
      do (* _getelemptr_abi always materializes parent + static_offset,
            including a zero parent and zero static offset. *)
         src <- emit_op ADD
           [Lit (n2w base_adj); Lit (n2w (offset - base_adj))];
         val_op <- emit_op load_opc [src];
         compile_abi_clamp_basetype val_op clamp_info;
         (case FLOOKUP cenv.ce_vars name of
            SOME loc =>
              (case var_location_decode_operand loc of
                 SOME dst => emit_void MSTORE [dst; val_op]
               | NONE => return ())
          | NONE => return ());
         compile_decode_args cenv rest (offset + abi_size) load_opc hi_op base_adj
      od
    else if is_dynamic then
      (case FLOOKUP cenv.ce_vars name of
         SOME loc =>
           (case var_location_decode_operand loc of
              SOME dst =>
                do static_src <- emit_op ADD
                     [Lit (n2w base_adj); Lit (n2w (offset - base_adj))];
                   offset_val <- emit_op load_opc [static_src];
                   actual_src <- emit_op ADD [Lit (n2w base_adj); offset_val];
                   compile_abi_arg_ptr_guard load_opc actual_src
                     (Lit (n2w base_adj));
                   compile_abi_decode_to_buf dst actual_src load_opc (Lit 0w)
                     (if load_opc = CALLDATALOAD then Lit 0w else hi_op)
                     dec_info;
                   compile_decode_args cenv rest (offset + abi_size)
                     load_opc hi_op base_adj
                od
            | NONE => compile_decode_args cenv rest (offset + abi_size)
                        load_opc hi_op base_adj)
       | NONE => compile_decode_args cenv rest (offset + abi_size)
                   load_opc hi_op base_adj)
    else
      (case FLOOKUP cenv.ce_vars name of
         SOME loc =>
           (case var_location_decode_operand loc of
              SOME dst =>
                (* offset is already absolute for external calldata.  Rebuild
                   it from the tuple base exactly as pinned Vyper's
                   _getelemptr_abi does, without adding base_adj twice. *)
                do src <- emit_op ADD
                          [Lit (n2w base_adj);
                           Lit (n2w (offset - base_adj))];
                   compile_abi_decode_to_buf dst src load_opc (Lit 0w)
                     (if load_opc = CALLDATALOAD then Lit 0w else hi_op)
                     dec_info;
                   compile_decode_args cenv rest (offset + abi_size)
                     load_opc hi_op base_adj
                od
            | NONE => compile_decode_args cenv rest (offset + abi_size)
                        load_opc hi_op base_adj)
       | NONE => compile_decode_args cenv rest (offset + abi_size)
                   load_opc hi_op base_adj)
End

(* ===== Internal Function ===== *)
(* Emit PARAMs in declaration order, interleaving stack and memory params.
   Returns (updated_cenv, next_param_idx). *)
Definition compile_internal_params_def:
  compile_internal_params cenv [] (idx:num) = return (cenv, idx) ∧
  compile_internal_params cenv ((name, is_stack)::rest) idx =
    do param_op <- emit_op PARAM [Lit (n2w idx)];
       if is_stack then
         do (case FLOOKUP cenv.ce_vars name of
               SOME (MemLoc offset _) =>
                 emit_void MSTORE [Lit (n2w offset); param_op]
             | _ => return ());
            compile_internal_params cenv rest (idx + 1)
         od
       else
         let mem_size = (case FLOOKUP cenv.ce_vars name of
                           SOME (MemLoc _ sz) => sz | _ => 0) in
         let cenv' = cenv with ce_vars updated_by
                       (λm. m |+ (name, PtrVar param_op mem_size)) in
         compile_internal_params cenv' rest (idx + 1)
    od
End

(* Internal entry parameters must be declared as one contiguous prefix.  Keep
   declaration separate from environment/materialization effects so callers can
   append the return-PC declaration before emitting any stores. *)
Definition compile_internal_param_decls_def:
  compile_internal_param_decls [] (idx:num) = return ([], idx) /\
  compile_internal_param_decls ((name, is_stack)::rest) idx =
    do param_op <- emit_op PARAM [Lit (n2w idx)];
       rest_result <- compile_internal_param_decls rest (idx + 1);
       return ((name, is_stack, param_op) :: FST rest_result,
               SND rest_result)
    od
End

Definition materialize_internal_params_def:
  materialize_internal_params cenv [] = return cenv /\
  materialize_internal_params cenv ((name, is_stack, param_op)::rest) =
    if is_stack then
      (case FLOOKUP cenv.ce_vars name of
         SOME (MemLoc _ mem_size) =>
           do ptr <- emit_op ALLOCA [Lit (n2w mem_size)];
              emit_void MSTORE [ptr; param_op];
              materialize_internal_params
                (cenv with ce_vars updated_by
                   (λvars. vars |+ (name, PtrVar ptr mem_size))) rest
           od
       | _ => materialize_internal_params cenv rest)
    else
      let mem_size = (case FLOOKUP cenv.ce_vars name of
                        SOME (MemLoc _ sz) => sz | _ => 0) in
      let cenv' = cenv with ce_vars updated_by
                    (\m. m |+ (name, PtrVar param_op mem_size)) in
      materialize_internal_params cenv' rest
End

(* ===== Constructor ===== *)
Definition compile_constructor_epilogue_def:
  compile_constructor_epilogue runtime_size immutables_len immutables_buf =
    let rt_size_op = (Lit (n2w runtime_size) : operand) in
    let total_size = runtime_size + immutables_len in
    if immutables_len > 0 then
      do deploy_buf <- emit_op ALLOCA [Lit (n2w total_size)];
         imm_dst <- emit_op ADD [deploy_buf; rt_size_op];
         emit_void MCOPY [imm_dst; immutables_buf;
                          Lit (n2w immutables_len)];
         emit_void CODECOPY
           [deploy_buf; Label "runtime_begin"; rt_size_op];
         emit_inst RETURN [deploy_buf; Lit (n2w total_size)] []
      od
    else
      do buf_alloc <- compile_alloc_buffer runtime_size;
         buf <- return buf_alloc.buf_operand;
         emit_void CODECOPY
           [buf; Label "runtime_begin"; Lit (n2w runtime_size)];
         emit_inst RETURN [buf; Lit (n2w runtime_size)] []
      od
End

(* ===== Simple Deploy (no constructor) ===== *)
Definition compile_simple_deploy_def:
  compile_simple_deploy runtime_size immutables_len =
    let total_size = runtime_size + immutables_len in
    do buf_alloc <- compile_alloc_buffer total_size;
       buf <- return buf_alloc.buf_operand;
       emit_void CODECOPY
         [buf; Label "runtime_begin"; Lit (n2w total_size)];
       emit_inst RETURN [buf; Lit (n2w total_size)] []
    od
End

(* ===== Kwargs Handling ===== *)

(* One descriptor (name, pointer, type, default) is shared by allocation,
   entry initialization and common-body registration. The size is derived
   from the type in the same compile environment, never from an SSA operand. *)
Definition compile_create_kwarg_allocas_def:
  compile_create_kwarg_allocas cenv [] = return [] ∧
  compile_create_kwarg_allocas cenv ((name, ty, default_e)::rest) =
    do buf <- compile_alloc_buffer (type_memory_bytes cenv ty);
       rest_vars <- compile_create_kwarg_allocas cenv rest;
       return ((name, buf.buf_operand, ty, default_e) :: rest_vars)
    od
End

(* Init kwargs: from calldata or from default expression. *)
Definition compile_init_kwargs_def:
  compile_init_kwargs cenv [] _ _ _ = return () ∧
  compile_init_kwargs cenv ((name, alloca_ptr, kwarg_type, default_e)::rest)
                      calldata_offset kwargs_from_calldata hi_op =
    if kwargs_from_calldata > 0 then
      (* calldata_offset is an absolute head position (including selector).
         Only dynamic head words contain an offset relative to byte 4.
         Immutable calldata uses the pinned decoder's unbounded sentinel. *)
      let dec_info = type_to_abi_dec_info cenv.ce_struct_fields cenv kwarg_type in
      let abi_sz = abi_embedded_static_size cenv.ce_struct_fields kwarg_type in
       do (* _getelemptr_abi materializes the selector base plus the static
             head offset even for a primitive word. Keep that ADD in the IR. *)
          head <- emit_op ADD [Lit 4w; Lit (n2w (calldata_offset - 4))];
          src <- (if is_abi_dynamic cenv.ce_struct_fields kwarg_type then
                    do relative <- emit_op CALLDATALOAD [head];
                       actual <- emit_op ADD [Lit 4w; relative];
                       compile_abi_arg_ptr_guard CALLDATALOAD actual (Lit 4w);
                       return actual
                    od
                  else return head);
         compile_abi_decode_to_buf alloca_ptr src CALLDATALOAD (Lit 0w) (Lit 0w)
           dec_info;
         compile_init_kwargs cenv rest (calldata_offset + abi_sz)
                             (kwargs_from_calldata - 1) hi_op
      od
    else
      do default_val <- lower_value compile_expr cenv kwarg_type default_e;
         (if is_word_type kwarg_type then
            emit_void MSTORE [alloca_ptr; default_val]
          else if is_bytestring_type kwarg_type then
            compile_store_bytestring default_val alloca_ptr
          else
            let default_ty = lowered_value_type cenv default_e in
            if same_memory_layout cenv default_ty kwarg_type then
              emit_void MCOPY [alloca_ptr; default_val;
                               Lit (n2w (type_memory_bytes cenv kwarg_type))]
            else
              compile_store_memory_typed cenv alloca_ptr kwarg_type
                default_val default_ty);
         compile_init_kwargs cenv rest calldata_offset 0 hi_op
      od
End

(* Generate entry point for kwargs: init kwargs, jump to common body. *)
Definition compile_entry_point_kwargs_def:
  compile_entry_point_kwargs cenv kwarg_vars calldata_offset
                             kwargs_from_calldata common_label =
    do compile_init_kwargs cenv kwarg_vars calldata_offset
                            kwargs_from_calldata (Lit 0w);
       emit_inst JMP [Label common_label] []
    od
End

(* Register pre-allocated kwarg allocas as variables. Pure function. *)
Definition compile_register_kwarg_vars_def:
  compile_register_kwarg_vars (cenv : compile_env) [] = cenv ∧
  compile_register_kwarg_vars cenv ((name, kw_ptr, ty, default_e)::rest) =
    compile_register_kwarg_vars
      (cenv with ce_vars := cenv.ce_vars |+
        (name, PtrVar kw_ptr (type_memory_bytes cenv ty))) rest
End

(* ===== Calldata / Data-Section Arg Wrappers ===== *)

Definition compile_register_abi_arg_def:
  compile_register_abi_arg cenv name is_prim is_dynamic dec_info
                           mem_size offset load_opc hi_op base_adj =
    let parent = Lit (n2w base_adj) in
    do head_ptr <- emit_op ADD [parent; Lit (n2w (offset - base_adj))];
       src <-
         (if is_dynamic /\ ~is_prim then
            do offset_val <- emit_op load_opc [head_ptr];
               actual_src <- emit_op ADD [parent; offset_val];
               compile_abi_arg_ptr_guard load_opc actual_src parent;
               return actual_src
            od
          else return head_ptr);
       buf <- compile_alloc_buffer mem_size;
       let dst = buf.buf_operand in
       let info = if is_prim then
                    DecPrimWord (case dec_info of DecPrimWord c => c | _ => NoClamp)
                  else dec_info in
       do compile_abi_decode_to_buf dst src load_opc (Lit 0w) hi_op info;
          return (cenv with ce_vars updated_by
            (\m. m |+ (name, PtrVar dst mem_size)))
       od
    od
End

Definition compile_register_positional_args_def:
  compile_register_positional_args cenv [] _ = return cenv ∧
  compile_register_positional_args cenv
      ((name, is_prim, is_dynamic, abi_size, dec_info)::rest) calldata_offset =
    (case FLOOKUP cenv.ce_vars name of
       SOME loc =>
         (case var_location_memory_size loc of
            SOME mem_size =>
              do cenv' <- compile_register_abi_arg cenv name is_prim is_dynamic
                   dec_info mem_size calldata_offset CALLDATALOAD (Lit 0w) 4;
                 compile_register_positional_args cenv' rest
                   (calldata_offset + abi_size)
              od
          | NONE => compile_register_positional_args cenv rest
                      (calldata_offset + abi_size))
     | NONE => compile_register_positional_args cenv rest
                 (calldata_offset + abi_size))
End

Definition compile_register_constructor_args_def:
  compile_register_constructor_args cenv [] _ _ = return cenv ∧
  compile_register_constructor_args cenv
      ((name, is_prim, is_dynamic, abi_size, dec_info)::rest)
      data_offset data_size =
    (case FLOOKUP cenv.ce_vars name of
       SOME loc =>
         (case var_location_memory_size loc of
            SOME mem_size =>
              do cenv' <- compile_register_abi_arg cenv name is_prim is_dynamic
                   dec_info mem_size data_offset DLOAD (Lit (n2w data_size)) 0;
                 compile_register_constructor_args cenv' rest
                   (data_offset + abi_size) data_size
              od
          | NONE => compile_register_constructor_args cenv rest
                      (data_offset + abi_size) data_size)
     | NONE => compile_register_constructor_args cenv rest
                 (data_offset + abi_size) data_size)
End

(* ===== Local Variable Materialization ===== *)

(* Collect lexical memory locals in source order, one entry per declaration.
   build_compile_env uses the list for the locals' types and dynamic array
   capacities; each declaration gets its own ALLOCA (declare_local), matching
   Python Context.new_variable. *)
Definition collect_locals_def:
  collect_locals ([] : stmt list) = ([] : (string # type) list) /\
  collect_locals (AnnAssign id ty _ :: rest) =
    (id, ty) :: collect_locals rest /\
  collect_locals (If _ then_stmts else_stmts :: rest) =
    collect_locals then_stmts ++
    collect_locals else_stmts ++
    collect_locals rest /\
  collect_locals (For id ty _ _ for_body :: rest) =
    (id, ty) :: collect_locals for_body ++ collect_locals rest /\
  collect_locals (_ :: rest) = collect_locals rest
End

(* ===== Guarded Body ===== *)
Definition compile_guarded_body_def:
  compile_guarded_body cenv is_nonreentrant nkey use_transient
                       is_view body ret_type =
    do (if is_nonreentrant then
          compile_nonreentrant_lock nkey use_transient is_view
        else return ());
       compile_stmts cenv NoLoop
         (case ret_type of SOME t => t | NONE => BaseT BoolT) body;
       cs <- comp_get;
       if block_is_terminated cs then return ()
       else
         do (if is_nonreentrant then
               compile_nonreentrant_unlock nkey use_transient is_view
             else return ());
            (case ret_type of
               SOME _ => emit_inst INVALID [] []
             | NONE => emit_inst STOP [] [])
         od
    od
End

(* ===== External Function Body ===== *)
Definition compile_external_function_body_def:
  compile_external_function_body cenv positional_args
                                 is_nonreentrant nkey use_transient
                                 is_view body ret_type =
    do cenv' <- compile_register_positional_args cenv positional_args 4;
       compile_guarded_body cenv' is_nonreentrant nkey use_transient
                             is_view body ret_type
    od
End

(* ===== Fallback Function Body ===== *)
Definition compile_fallback_body_def:
  compile_fallback_body cenv is_payable is_nonreentrant nkey use_transient
                        is_view body ret_type =
    do (if ¬is_payable then
          do cv <- emit_op CALLVALUE [];
             no_value <- emit_op ISZERO [cv];
             emit_void ASSERT [no_value]
          od
        else return ());
       compile_guarded_body cenv is_nonreentrant nkey use_transient
                            is_view body ret_type
    od
End

(* ===== Internal Function Generation ===== *)
Definition compile_internal_function_def:
  compile_internal_function cenv params
                                 has_return_buf is_nonreentrant
                                 nkey use_transient is_view
                                 is_ctor_context immutables_len
                                 body ret_type =
    do (* Declare the complete physical entry prefix before any materialization. *)
       return_buf_var <-
         (if has_return_buf then
            do param_op <- emit_op PARAM [Lit 0w];
               return (SOME param_op)
            od
          else return NONE);
       param_idx_start <- return (if has_return_buf then 1 else 0);
       params_result <- compile_internal_param_decls params param_idx_start;
       captured_params <- return (FST params_result);
       next_idx <- return (SND params_result);
       (* The return PC is a physical entry slot but not a user argument.
          Match VenomBuilder.retpc_param by naming it with the dedicated
          opcode while retaining HOL's explicit physical index. *)
       return_pc <- emit_op RETPC_PARAM [Lit (n2w next_idx)];
       (* Keep physical entry pseudos a prefix, then establish the base before
          any parameter allocation or store. *)
       imm_opt <-
         (if is_ctor_context /\ immutables_len > 0 then
            do alloc_result <- compile_fixed_region_with_id immutables_len;
               return (SOME (SND alloc_result).buf_operand)
            od
          else return NONE);
       (* Return-buffer and return-PC parameters are already stack operands;
          Python records them directly instead of round-tripping through the
          abstract memory slots used while constructing the compile env. *)
       cenv1 <- return
         (cenv with
            <| ce_return_buf :=
                 (case (return_buf_var, cenv.ce_return_buf) of
                    (SOME param_op, SOME (MemLoc _ sz)) =>
                      SOME (PtrVar param_op sz)
                  | _ => cenv.ce_return_buf);
               ce_return_pc := SOME (PtrVar return_pc 0) |>);
       (* Stack-passed user parameters are materialized before the temporary
          stack-return region, matching Context.new_variable ordering. *)
       cenv2 <- materialize_internal_params cenv1 captured_params;
       (* Python allocates a temporary return-value region even when stack
          returns make that region dead.  Keep the ALLOCA at this exact point;
          concretization and code generation preserve its observable shape. *)
       (case ret_type of
          SOME ret_ty =>
            if cenv.ce_returns_count > 0 then
              do compile_alloc_buffer (type_memory_bytes cenv ret_ty);
                 return ()
              od
            else return ()
        | NONE => return ());
       (* Nonreentrant lock *)
       (if is_nonreentrant then
          compile_nonreentrant_lock nkey use_transient is_view
        else return ());
       (* Compile body *)
       (* Declaration-site ALLOCAs apply in both runtime and constructor
          internal functions; preserve the constructor's immutable base too. *)
       compile_stmts
         (cenv2 with <| ce_imm_alloca := imm_opt; ce_alloca_locals := T |>) NoLoop
         (case ret_type of SOME t => t | NONE => BaseT BoolT) body;
       cs <- comp_get;
       (if block_is_terminated cs then return ()
        else
          do (if is_nonreentrant then
                compile_nonreentrant_unlock nkey use_transient is_view
              else return ());
             (case ret_type of
                NONE => emit_inst RET [return_pc] []
              | SOME _ => emit_inst INVALID [] [])
          od);
       return ()
    od
End

(* ===== Entry Checks ===== *)
Definition compile_entry_checks_def:
  compile_entry_checks min_calldata_size is_payable =
    do (if ¬is_payable then
          do cv <- emit_op CALLVALUE [];
             no_value <- emit_op ISZERO [cv];
             emit_void ASSERT [no_value]
          od
        else return ());
       if min_calldata_size > 4 then
         do cds <- emit_op CALLDATASIZE [];
            enough <- emit_op LT [cds; Lit (n2w min_calldata_size)];
            ok <- emit_op ISZERO [enough];
            emit_void ASSERT [ok]
         od
       else return ()
    od
End

(* ===== Generate External Function Bodies ===== *)
Definition compile_external_fn_body_def:
  compile_external_fn_body (cenv, pos_args, min_cds,
                            is_payable, is_nr, nkey, use_trans,
                            is_view, body, ret_type) =
    do compile_entry_checks min_cds is_payable;
       compile_external_function_body cenv pos_args
         is_nr nkey use_trans is_view body ret_type
    od
End

Definition compile_external_fn_bodies_def:
  compile_external_fn_bodies [] = return () ∧
  compile_external_fn_bodies ((entry_lbl, package) :: rest) =
    do new_block entry_lbl;
       compile_external_fn_body package;
       compile_external_fn_bodies rest
    od
End

Definition compile_linear_fn_checks_def:
  compile_linear_fn_checks method_id [] external_fns = return () /\
  compile_linear_fn_checks method_id ((sel,lbl)::rest) external_fns =
    do (case ALOOKUP external_fns lbl of
          NONE => return ()
        | SOME package =>
            compile_selector_case method_id sel lbl
              (compile_external_fn_body package));
       compile_linear_fn_checks method_id rest external_fns
    od
End

(* ===== Generate Internal Function Bodies ===== *)
Definition compile_internal_fn_bodies_def:
  compile_internal_fn_bodies [] = return () ∧
  compile_internal_fn_bodies ((fn_lbl, cenv, params, has_ret_buf,
                               is_nr, nkey, use_trans, is_view,
                               is_ctor, imm_len,
                               body, ret_type) :: rest) =
    do new_block fn_lbl;
       compile_internal_function cenv params has_ret_buf
         is_nr nkey use_trans is_view
         is_ctor imm_len body ret_type;
       compile_internal_fn_bodies rest
    od
End

(* ===== Generate Runtime ===== *)
Definition compile_generate_runtime_def:
  compile_generate_runtime selectors external_fns internal_fns
                           (fallback_fn : (compile_env # bool # bool # num #
                                           bool # bool # stmt list #
                                           type option) option)
                           dispatch_strategy
                           bucket_count fn_metadata_bytes
                           dense_buckets
                           (entry_info : num -> string # num # bool) =
    let linear_sels = MAP (λ(sel,lbl,_). (sel,lbl)) selectors in
    do fallback_lbl <- fresh_label "fallback";
       (* Selector dispatch *)
       (case dispatch_strategy of
          Sparse =>
            do compile_selector_dispatch_sparse selectors
                 bucket_count fallback_lbl;
               compile_external_fn_bodies external_fns
            od
        | Dense =>
            let entry_lbls = MAP (λ(_,lbl,_). lbl) selectors in
            do compile_selector_dispatch_dense selectors
                 bucket_count fn_metadata_bytes
                 dense_buckets entry_info entry_lbls fallback_lbl;
               compile_external_fn_bodies external_fns
            od
        | Linear =>
            do method_id <- compile_linear_dispatch_prefix fallback_lbl;
               compile_linear_fn_checks method_id linear_sels external_fns;
               emit_inst JMP [Label fallback_lbl] []
            od);
       (* Fallback block *)
       new_block fallback_lbl;
       (case fallback_fn of
          NONE => compile_empty_revert
        | SOME (fb_cenv, fb_payable, fb_nonreentrant, fb_nkey,
                fb_transient, fb_view, fb_body, fb_ret_type) =>
            compile_fallback_body fb_cenv fb_payable fb_nonreentrant fb_nkey
                                  fb_transient fb_view fb_body fb_ret_type);
       (* Runtime internal functions have no static immutable reservation. *)
       _ <- compile_internal_fn_bodies internal_fns;
       return ()
    od
End

(* ===== Generate Deploy ===== *)
Definition compile_generate_deploy_def:
  compile_generate_deploy has_constructor runtime_size immutables_len
                           constructor_args data_size
                           ctor_internal_fns
                           cenv body is_payable is_nonreentrant
                           nkey use_transient =
    if has_constructor then
      do (* Payable check *)
         (if ¬is_payable then
            do cv <- emit_op CALLVALUE [];
               no_val <- emit_op ISZERO [cv];
               emit_void ASSERT [no_val]
            od
          else return ());
         (* Establish the base of the globally reserved immutable region. *)
         imm_alloca <-
           (if immutables_len > 0 then
              do alloc_result <- compile_fixed_region_with_id immutables_len;
                 return (SND alloc_result).buf_operand
              od
            else return (Lit 0w));
         (* Register constructor args from DATA section. *)
         cenv' <- compile_register_constructor_args
           (cenv with ce_imm_alloca :=
             (if immutables_len > 0 then SOME imm_alloca else NONE))
           constructor_args 0 data_size;
         (* Nonreentrant lock *)
         (if is_nonreentrant then
             let (_,_,_,is_view) = cenv.ce_nonreentrant in
             compile_nonreentrant_lock nkey use_transient is_view
          else return ());
         exit_lbl <- fresh_label "ctor_exit";
         (* Early returns and fallthrough share the unlock and epilogue. *)
         compile_stmts (cenv' with ce_ctor_exit_label := SOME exit_lbl)
           NoLoop NoneT body;
         cs <- comp_get;
         (if block_is_terminated cs then return ()
          else emit_inst JMP [Label exit_lbl] []);
         new_block exit_lbl;
         (if is_nonreentrant then
            let (_,_,_,is_view) = cenv.ce_nonreentrant in
            compile_nonreentrant_unlock nkey use_transient is_view
          else return ());
         compile_constructor_epilogue runtime_size immutables_len imm_alloca;
         (* Internal functions: generated regardless of constructor termination *)
         compile_internal_fn_bodies ctor_internal_fns
      od
    else
      do compile_simple_deploy runtime_size immutables_len;
         return ()
      od
End

(* ===== Common Function Body ===== *)
Definition compile_common_function_body_def:
  compile_common_function_body cenv positional_args kwarg_vars
                                is_nonreentrant nkey use_transient
                                is_view body ret_type =
    let cenv1 = compile_register_kwarg_vars cenv kwarg_vars in
    do cenv2 <- compile_register_positional_args cenv1 positional_args 4;
       compile_guarded_body cenv2 is_nonreentrant nkey use_transient
                            is_view body ret_type
    od
End

(* Each entry point: checks + kwarg init + JMP to common body. *)
Definition compile_external_entry_points_def:
  compile_external_entry_points [] _ _ _ _ = return () ∧
  compile_external_entry_points
    ((sel, fn_label, min_cds, is_payable, kwargs_from_calldata)::rest)
    cenv kwarg_vars calldata_offset common_label =
    do new_block fn_label;
       compile_entry_checks min_cds is_payable;
       compile_init_kwargs cenv kwarg_vars calldata_offset
                            kwargs_from_calldata (Lit 0w);
       emit_inst JMP [Label common_label] [];
       compile_external_entry_points rest cenv kwarg_vars calldata_offset
                                      common_label
    od
End

(* Grouped linear dispatch leaves the legacy package/API unchanged. *)
Datatype:
  external_common = <|
    ec_env : compile_env;
    ec_pos_args : (string # bool # bool # num # abi_dec_info) list;
    ec_common_label : string;
    ec_nonreentrant : bool;
    ec_nkey : num;
    ec_transient : bool;
    ec_view : bool;
    ec_payable : bool;
    ec_body : stmt list;
    ec_return : type option
  |>
End

Datatype:
  external_group =
    ExternalSingle (num # string # bool)
      (string # compile_env #
       (string # bool # bool # num # abi_dec_info) list # num #
       bool # bool # num # bool # bool # stmt list # type option)
  | ExternalDefaults external_common
      ((num # string # num # num) list)
      ((string # type # expr) list) num
End

Datatype:
  external_job =
    ExternalLegacyJob
      (string # compile_env #
       (string # bool # bool # num # abi_dec_info) list # num #
       bool # bool # num # bool # bool # stmt list # type option)
  | ExternalCommonJob external_common ((string # operand # type # expr) list)
End

(* Entries are already in ABI-prefix order. The match label belongs to the
   entry, while next-comparison labels use the compiler's fresh supply. *)
Definition compile_group_entries_def:
  compile_group_entries method_id [] common kwvars head_offset = return () /\
  compile_group_entries method_id ((sel,lbl,min_cds,k)::rest)
                        common kwvars head_offset =
    do compile_selector_case method_id sel lbl
         (do compile_entry_checks min_cds common.ec_payable;
             compile_entry_point_kwargs common.ec_env kwvars head_offset k
                                        common.ec_common_label
          od);
       compile_group_entries method_id rest common kwvars head_offset
    od
End

Definition compile_external_groups_def:
  compile_external_groups method_id [] = return [] /\
  compile_external_groups method_id
      (ExternalSingle (sel,lbl,tz) (entry_lbl,package)::rest) =
    do compile_selector_case method_id sel lbl
         (compile_external_fn_body package);
       compile_external_groups method_id rest
    od /\
  compile_external_groups method_id
      (ExternalDefaults common entries specs head_offset::rest) =
    do kwvars <- compile_create_kwarg_allocas common.ec_env specs;
       compile_group_entries method_id entries common kwvars head_offset;
       jobs <- compile_external_groups method_id rest;
       return (ExternalCommonJob common kwvars::jobs)
    od
End

Definition compile_group_dispatch_linear_def:
  compile_group_dispatch_linear groups fallback_lbl =
    do method_id <- compile_linear_dispatch_prefix fallback_lbl;
       jobs <- compile_external_groups method_id groups;
       emit_inst JMP [Label fallback_lbl] [];
       return jobs
    od
End

Definition compile_external_jobs_def:
  compile_external_jobs [] = return () /\
  compile_external_jobs (ExternalLegacyJob package::rest) =
    do compile_external_fn_bodies [package];
       compile_external_jobs rest
    od /\
  compile_external_jobs (ExternalCommonJob common kwvars::rest) =
    do new_block common.ec_common_label;
       compile_common_function_body common.ec_env common.ec_pos_args kwvars
         common.ec_nonreentrant common.ec_nkey common.ec_transient
         common.ec_view common.ec_body common.ec_return;
       compile_external_jobs rest
    od
End

(* The grouped path uses exactly the same fallback and internal-body builders
   as the legacy runtime, but defers the shared bodies past the dispatch. *)
Definition compile_generate_grouped_runtime_def:
  compile_generate_grouped_runtime groups internal_fns fallback_fn =
    do fallback_lbl <- fresh_label "fallback";
       jobs <- compile_group_dispatch_linear groups fallback_lbl;
       compile_external_jobs jobs;
       new_block fallback_lbl;
       (case fallback_fn of
          NONE => compile_empty_revert
        | SOME (fb_cenv, fb_payable, fb_nr, fb_nkey, fb_trans, fb_view,
                fb_body, fb_ret) =>
            compile_fallback_body fb_cenv fb_payable fb_nr fb_nkey fb_trans
                                  fb_view fb_body fb_ret);
       _ <- compile_internal_fn_bodies internal_fns;
       return ()
    od
End

Definition external_group_selectors_def:
  external_group_selectors (ExternalSingle selector package) = [selector] /\
  external_group_selectors (ExternalDefaults common entries specs offset) =
    MAP (\(sel,lbl,min_cds,k). (sel,lbl,sel MOD 256 = 0)) entries
End

Definition grouped_selectors_def:
  grouped_selectors groups = FLAT (MAP external_group_selectors groups)
End

(* Regression boundary for internal bodies, including constructor callees:
   declaration reserves a pointer; emission at that declaration binds it to
   an ALLOCA rather than a literal slot. *)
Theorem internal_declaration_alloca:
  MAP (\inst. inst.inst_opcode)
    (SND ((do env <- declare_local (cenv with ce_alloca_locals := T)
                       id (BaseT (UintT 256));
              emit_local_alloca env id od) cs)).cs_current_insts =
  MAP (\inst. inst.inst_opcode) cs.cs_current_insts ++ [ALLOCA]
Proof
  simp[declare_local_def, emit_local_alloca_def, type_memory_bytes_def,
       finite_mapTheory.FLOOKUP_UPDATE, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_var_def, emitHelperTheory.emit_inst_def, fresh_id_def,
       emit_def, mk_inst_def, listTheory.MAP_APPEND]
QED
