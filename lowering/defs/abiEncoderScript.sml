(*
 * ABI Encoder/Decoder Definitions
 *
 * TOP-LEVEL:
 *   compile_abi_encode_static   — encode primitive word type
 *   compile_abi_decode_static   — decode primitive word type
 *   compile_abi_encode_to_buf   — recursive dispatcher for ABI encoding
 *   compile_abi_decode_to_buf   — recursive dispatcher for ABI decoding
 *   compile_abi_encode_child    — encode dynamic child with offset tracking
 *   compile_abi_encode_dyn_array_loop — loop-based dynarray encode for nested types
 *   compile_abi_decode_dyn_array_loop — loop-based dynarray decode for nested types
 *   compile_abi_decode_complex  — decode complex type (tuple/struct/sarray)
 *
 * ABI encoding lays out values as:
 *   - Static types: 32 bytes each, in order
 *   - Dynamic types: 32-byte offset pointer, then data in tail region
 *
 * Mirrors Python: ~/vyper/vyper/codegen_venom/abi/abi_encoder.py
 *                 ~/vyper/vyper/codegen_venom/abi/abi_decoder.py
 *                 ~/vyper/vyper/codegen_venom/builtins/abi.py
 *)

Theory abiEncoder
Ancestors
  emitHelper context compileEnv venomInst
Libs
  monadsyntax

(* NOTE: abi_type_info record deleted — was never instantiated.
   ABI dynamic/static dispatch uses is_abi_dynamic from compileEnv. *)

(* ===== ABI Validation / Clamping ===== *)
(* abi_clamp, abi_enc_info, abi_dec_info datatypes are defined in compileEnv
   to avoid circular dependencies. They are inherited via Ancestors. *)

(* int_clamp: validate integer is in range.
   Signed: signextend(val) == val (canonical two's complement)
   Unsigned: val >> bits == 0 (no high bits set)
   Mirrors Python: abi/abi_decoder.py int_clamp *)
Definition compile_abi_int_clamp_def:
  compile_abi_int_clamp val_op bits is_signed =
    if is_signed then
      let bytes_minus_1 = bits DIV 8 - 1 in
      do canonical <- emit_op SIGNEXTEND
           [Lit (n2w bytes_minus_1); val_op];
         eq_op <- emit_op EQ [val_op; canonical];
         emit_void ASSERT [eq_op]
      od
    else
      do shifted <- emit_op SHR [Lit (n2w bits); val_op];
         ok <- emit_op ISZERO [shifted];
         emit_void ASSERT [ok]
      od
End

(* bytes_clamp: validate bytesM has zero padding in low bits.
   BytesM is left-aligned, so low (32-m)*8 bits must be zero.
   Check: assert iszero(val << (m * 8))
   Mirrors Python: abi/abi_decoder.py bytes_clamp *)
Definition compile_abi_bytes_clamp_def:
  compile_abi_bytes_clamp val_op m =
    let shift_bits = m * 8 in
    do shifted <- emit_op SHL [Lit (n2w shift_bits); val_op];
       ok <- emit_op ISZERO [shifted];
       emit_void ASSERT [ok]
    od
End

(* clamp_basetype: dispatch validation based on type.
   Mirrors Python: abi/abi_decoder.py clamp_basetype *)
Definition compile_abi_clamp_basetype_def:
  compile_abi_clamp_basetype val_op NoClamp = return () ∧
  compile_abi_clamp_basetype val_op (IntClamp bits is_signed) =
    compile_abi_int_clamp val_op bits is_signed ∧
  compile_abi_clamp_basetype val_op (BytesMClamp m) =
    compile_abi_bytes_clamp val_op m ∧
  compile_abi_clamp_basetype val_op BoolClamp =
    do shifted <- emit_op SHR [Lit 1w; val_op];
       ok <- emit_op ISZERO [shifted];
       emit_void ASSERT [ok]
    od
End

(* zero_pad: zero-pad bytestring data to 32-byte boundary.
   Mirrors Python: abi/abi_encoder.py _zero_pad (post #4916)
   Writes exactly `count` zero bytes using CALLDATACOPY from CALLDATASIZE
   (guaranteed out-of-bounds calldata source of zeros). *)
Definition compile_abi_zero_pad_def:
  compile_abi_zero_pad bytez_ptr length count =
    do data_end <- emit_op ADD [bytez_ptr; Lit 32w];
       pad_ptr <- emit_op ADD [data_end; length];
       cds <- emit_op CALLDATASIZE [];
       emit_void CALLDATACOPY [pad_ptr; cds; count]
    od
End

(* needs_clamp: does a decoded ABI value need validation?
   Pure function — no state. *)
Definition needs_clamp_def:
  needs_clamp NoClamp = F ∧
  needs_clamp (IntClamp _ _) = T ∧
  needs_clamp (BytesMClamp _) = T ∧
  needs_clamp BoolClamp = T
End

(* Recursive validation classification. Static aggregates can use a bulk copy
   only when every recursively contained member needs no clamp. Dynamicness is
   checked separately by the caller. *)
Definition dec_info_needs_clamp_def:
  dec_info_needs_clamp (DecPrimWord c) = needs_clamp c ∧
  dec_info_needs_clamp (DecBytestring n) = T ∧
  dec_info_needs_clamp (DecDynArray ei a m d c) = T ∧
  dec_info_needs_clamp (DecComplex d elems) = dec_infos_need_clamp elems ∧
  dec_infos_need_clamp [] = F ∧
  dec_infos_need_clamp ((ei,a,m)::rest) =
    (dec_info_needs_clamp ei ∨ dec_infos_need_clamp rest)
End

(* An empty fixed array has no payload to read, even when its ABI type is
   dynamic. Its parent still validates and advances past the ABI head slot. *)
Definition dec_info_needs_offset_def:
  dec_info_needs_offset (DecPrimWord c) = F /\
  dec_info_needs_offset (DecBytestring n) = T /\
  dec_info_needs_offset (DecDynArray ei a m d n) = T /\
  dec_info_needs_offset (DecComplex d elems) = (d /\ elems <> [])
End

(* ===== Element Pointer Navigation ===== *)
(* Static aggregates of words also need no ABI validation.  Pinned Python's
   abi_decoder.needs_clamp recurses through tuple/struct/array members before
   selecting the dynamic-array bulk-copy path. *)
Definition abi_dec_needs_clamp_def:
  abi_dec_needs_clamp (DecPrimWord clamp) = needs_clamp clamp /\
  abi_dec_needs_clamp (DecBytestring max_len) = T /\
  abi_dec_needs_clamp (DecDynArray elem abi_sz mem_sz is_dyn count) = T /\
  abi_dec_needs_clamp (DecComplex is_dyn elems) =
    (is_dyn \/ EXISTS (λ(info, abi_sz, mem_sz). abi_dec_needs_clamp info) elems)
Termination
  WF_REL_TAC `measure abi_dec_info_size`
End

(* Python _get_element_ptr always materializes the member pointer with ADD,
   including the first member at offset zero. *)
Definition compile_get_element_ptr_def:
  compile_get_element_ptr parent_ptr (offset:num) =
    emit_op ADD [parent_ptr; Lit (n2w offset)]
End

Definition compile_get_dynarray_elem_ptr_def:
  compile_get_dynarray_elem_ptr parent_ptr idx_op elem_size =
    do data_ptr <- emit_op ADD [parent_ptr; Lit 32w];
       offset <- emit_op MUL [idx_op; Lit (n2w elem_size)];
       emit_op ADD [data_ptr; offset]
    od
End

(* ===== ABI Encode (static types) ===== *)
Definition compile_abi_encode_static_def:
  compile_abi_encode_static dst src =
    do val_op <- emit_op MLOAD [src];
       emit_void MSTORE [dst; val_op];
       return (Lit 32w)
    od
End

(* ===== ABI Decode (standalone helpers) ===== *)
Definition compile_abi_decode_static_def:
  compile_abi_decode_static src_op dst_op load_opc clamp_fn =
    do val_op <- emit_op load_opc [src_op];
       clamp_fn val_op;
       emit_void MSTORE [dst_op; val_op]
    od
End

(* ===== Dynamic arrays with static elements ===== *)
(* Pinned Python emits a loop even when a dynamic array's element encoding is
   static.  This remains bytecode-observable after the O1 pipeline.  Static
   element encodings arising from type_to_abi_enc_info are primitive words or
   fixed-size copies, so this helper needs no recursion through the general
   encoder. *)
Definition compile_abi_encode_static_info_def:
  compile_abi_encode_static_info dst src AbiPrimWord =
    compile_abi_encode_static dst src /\
  compile_abi_encode_static_info dst src (AbiCopy mem_size) =
    (do emit_void MCOPY [dst; src; Lit (n2w mem_size)];
        return (Lit (n2w mem_size))
     od) /\
  compile_abi_encode_static_info dst src _ = return (Lit 0w)
End

Definition compile_abi_encode_dyn_static_loop_def:
  compile_abi_encode_dyn_static_loop (dst:operand) (src:operand)
      (elem_info:abi_enc_info) (elem_abi_sz:num) (elem_mem_sz:num)
      (len_op:operand) =
    do i_ptr_alloc <- compile_alloc_buffer 32;
       let i_ptr = i_ptr_alloc.buf_operand in
       do emit_void MSTORE [i_ptr; Lit 0w];
          hdr_lbl <- fresh_label "enc_dyn_hdr";
          body_lbl <- fresh_label "enc_dyn_body";
          exit_lbl <- fresh_label "enc_dyn_exit";
          emit_inst JMP [Label hdr_lbl] [];
          new_block hdr_lbl;
          i_op <- emit_op MLOAD [i_ptr];
          cmp <- emit_op LT [i_op; len_op];
          done_op <- emit_op ISZERO [cmp];
          emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
          new_block body_lbl;
          i_op2 <- emit_op MLOAD [i_ptr];
          src_data <- emit_op ADD [src; Lit 32w];
          src_off <- emit_op MUL [i_op2; Lit (n2w elem_mem_sz)];
          child_src <- emit_op ADD [src_data; src_off];
          dst_data <- emit_op ADD [dst; Lit 32w];
          static_off <- emit_op MUL [i_op2; Lit (n2w elem_abi_sz)];
          child_dst <- emit_op ADD [dst_data; static_off];
          compile_abi_encode_static_info child_dst child_src elem_info;
          new_i <- emit_op ADD [i_op2; Lit 1w];
          emit_void MSTORE [i_ptr; new_i];
          emit_inst JMP [Label hdr_lbl] [];
          new_block exit_lbl;
          len_exit <- emit_op MLOAD [src];
          payload_size <- emit_op MUL [len_exit; Lit (n2w elem_abi_sz)];
          emit_op ADD [Lit 32w; payload_size]
       od
    od
End

(* ===== Recursive ABI Encode Dispatcher ===== *)
(* Mutual recursion: child/to_buf/complex_elems/dyn_loop.
   Mirrors Python: abi/abi_encoder.py *)
Definition compile_abi_encode_child_def:
  compile_abi_encode_child (dst:operand) child_ptr child_info
                           (is_dyn:bool) (static_ofst:num)
                           (dyn_ofst_ptr:operand) =
    (* Python _encode_child computes static_loc with b.add before branching,
       even when static_ofst is zero. *)
    (do static_loc <- emit_op ADD [dst; Lit (n2w static_ofst)];
        if ¬is_dyn then
          compile_abi_encode_to_buf static_loc child_ptr child_info
        else
          do dyn_ofst <- emit_op MLOAD [dyn_ofst_ptr];
             child_dst <- emit_op ADD [dst; dyn_ofst];
             child_len <-
               compile_abi_encode_to_buf child_dst child_ptr child_info;
             emit_void MSTORE [static_loc; dyn_ofst];
             new_dyn <- emit_op ADD [dyn_ofst; child_len];
             emit_void MSTORE [dyn_ofst_ptr; new_dyn];
             return child_len
          od
     od) ∧

  compile_abi_encode_to_buf (dst:operand) (src:operand)
                            AbiPrimWord =
    (compile_abi_encode_static dst src) ∧

  compile_abi_encode_to_buf dst src (AbiBytestring max_len) =
    (do len_op <- emit_op MLOAD [src];
        (* Pinned Vyper pre-zeros the final payload word, then copies only the
           length word and live data.  The copy overwrites the meaningful
           prefix while leaving the trailing ABI padding zeroed. *)
        ceil_arg <- emit_op ADD [Lit 31w; len_op];
        last_word_offset <- emit_op AND
          [Lit 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w;
           ceil_arg];
        last_word_ptr <- emit_op ADD [dst; last_word_offset];
        emit_void MSTORE [last_word_ptr; Lit 0w];
        copy_len <- emit_op ADD [Lit 32w; len_op];
        emit_void MCOPY [dst; src; copy_len];
        (* Python rebuilds the rounded length for the returned ABI size with
           ceil32: and(add(len, 31), not 31), plus 32. *)
        mask <- emit_op NOT [Lit 31w];
        ceil_arg2 <- emit_op ADD [len_op; Lit 31w];
        rounded_len <- emit_op AND [ceil_arg2; mask];
        emit_op ADD [rounded_len; Lit 32w]
     od) ∧

  compile_abi_encode_to_buf dst src (AbiCopy mem_size) =
    (do emit_void MCOPY [dst; src; Lit (n2w mem_size)];
        return (Lit (n2w mem_size))
     od) ∧

  compile_abi_encode_to_buf dst src
    (AbiDynArray elem_info elem_abi_sz elem_mem_sz elem_is_dyn) =
    (do (* Python gives every dynamic-array encode its own parent dynamic
           offset cell, even though this entry point starts it at zero. *)
        parent_dyn_alloc <- compile_alloc_buffer 32;
        let parent_dyn_ptr = parent_dyn_alloc.buf_operand in
        do emit_void MSTORE [parent_dyn_ptr; Lit 0w];
           len_op <- emit_op MLOAD [src];
           emit_void MSTORE [dst; len_op];
           encoded_size <-
             (if ¬elem_is_dyn then
                compile_abi_encode_dyn_static_loop dst src elem_info
                  elem_abi_sz elem_mem_sz len_op
              else
                compile_abi_encode_dyn_loop
                  dst src elem_info elem_abi_sz elem_mem_sz len_op);
           parent_dyn <- emit_op MLOAD [parent_dyn_ptr];
           new_parent_dyn <- emit_op ADD [parent_dyn; encoded_size];
           emit_void MSTORE [parent_dyn_ptr; new_parent_dyn];
           emit_op MLOAD [parent_dyn_ptr]
        od
     od) ∧

  compile_abi_encode_to_buf dst src (AbiComplex []) =
    (return (Lit 0w)) ∧

  compile_abi_encode_to_buf dst src (AbiComplex elems) =
    (let static_size = SUM (MAP (λ(_, abi_sz:num, _, _). abi_sz) elems) in
     let has_dynamic = EXISTS (λ(_, _, _, is_dyn). is_dyn) elems in
     if has_dynamic then
       do dyn_ptr_alloc <- compile_alloc_buffer 32;
          let dyn_ptr = dyn_ptr_alloc.buf_operand in
          do emit_void MSTORE [dyn_ptr; Lit (n2w static_size)];
             compile_abi_encode_complex_elems dst src elems
               (0:num) (0:num) dyn_ptr;
             emit_op MLOAD [dyn_ptr]
          od
       od
     else
       do compile_abi_encode_complex_elems dst src elems (0:num)
            (0:num) (Lit 0w);
          return (Lit (n2w static_size))
       od) ∧

  compile_abi_encode_complex_elems (dst:operand) (src:operand) []
    (_ :num) (_ :num) (dyn_ptr:operand) =
    (return (Lit 0w)) ∧
  compile_abi_encode_complex_elems dst src
    ((ei, abi_sz, mem_sz, is_dyn)::rest) (src_offset:num) (head_offset:num)
    (dyn_ptr:operand) =
    (do (* Python _get_element_ptr emits ADD for every tuple/struct member. *)
        elem_src <- emit_op ADD [src; Lit (n2w src_offset)];
        compile_abi_encode_child dst elem_src ei is_dyn
                                 head_offset dyn_ptr;
        compile_abi_encode_complex_elems dst src rest
          (src_offset + mem_sz) (head_offset + abi_sz) dyn_ptr
     od) ∧

  compile_abi_encode_dyn_loop (dst:operand) (src:operand)
    (elem_info:abi_enc_info) (elem_abi_sz:num) (elem_mem_sz:num)
    (len_op:operand) =
    do i_ptr_alloc <- compile_alloc_buffer 32;
       let i_ptr = i_ptr_alloc.buf_operand in
       do emit_void MSTORE [i_ptr; Lit 0w];
          dyn_ptr_alloc <- compile_alloc_buffer 32;
          let dyn_ptr = dyn_ptr_alloc.buf_operand in
          do init_dyn <- emit_op MUL [len_op; Lit (n2w elem_abi_sz)];
             emit_void MSTORE [dyn_ptr; init_dyn];
             hdr_lbl <- fresh_label "enc_dyn_hdr";
             body_lbl <- fresh_label "enc_dyn_body";
             exit_lbl <- fresh_label "enc_dyn_exit";
             emit_inst JMP [Label hdr_lbl] [];
             new_block hdr_lbl;
             i_op <- emit_op MLOAD [i_ptr];
             cmp <- emit_op LT [i_op; len_op];
             done_op <- emit_op ISZERO [cmp];
             emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
             new_block body_lbl;
             i_op2 <- emit_op MLOAD [i_ptr];
             src_data <- emit_op ADD [src; Lit 32w];
             src_off <- emit_op MUL [i_op2; Lit (n2w elem_mem_sz)];
             child_src <- emit_op ADD [src_data; src_off];
             dst_data <- emit_op ADD [dst; Lit 32w];
             head_off <- emit_op MUL [i_op2; Lit (n2w elem_abi_sz)];
             head_pos <- emit_op ADD [dst_data; head_off];
             dyn_ofst <- emit_op MLOAD [dyn_ptr];
             child_dst <- emit_op ADD [dst_data; dyn_ofst];
             child_len <-
               compile_abi_encode_to_buf child_dst child_src elem_info;
             emit_void MSTORE [head_pos; dyn_ofst];
             new_dyn <- emit_op ADD [dyn_ofst; child_len];
             emit_void MSTORE [dyn_ptr; new_dyn];
             new_i <- emit_op ADD [i_op2; Lit 1w];
             emit_void MSTORE [i_ptr; new_i];
             emit_inst JMP [Label hdr_lbl] [];
             new_block exit_lbl;
             emit_op MLOAD [src];
             final_dyn <- emit_op MLOAD [dyn_ptr];
             emit_op ADD [Lit 32w; final_dyn]
          od
       od
    od
Termination
  WF_REL_TAC `inv_image ($< LEX $<)
    (λx. case x of
       INL (dst,cp,ci,isDyn,soff,dop) => (abi_enc_info_size ci, 2)
     | INR (INL (dst,src,info)) => (abi_enc_info_size info, 1)
     | INR (INR (INL (dst,src,elems,so,ho,dp))) =>
         (list_size (pair_size abi_enc_info_size
           (pair_size (λx. x) (pair_size (λx. x) bool_size))) elems, 0)
     | INR (INR (INR (dst,src,ei,asz,msz,lo))) =>
         (abi_enc_info_size ei, 2))`
End

(* ===== Recursive ABI Decode Dispatcher ===== *)

(* ===== Decode positions and bounds ===== *)

(* The decoder reads its source at ADD [base_op; pos], or at pos itself when
   base_op = Lit 0w.  Every caller passes base_op = Lit 0w: calldata and
   code positions are addresses, and a memory decode gets the absolute
   pointer into its buffer, as pinned Vyper does.  hi_op is the end of the
   readable source (Lit 0w: no bound); for memory it is an absolute pointer
   too. *)
Definition compile_abi_dec_addr_def:
  compile_abi_dec_addr base_op pos_op =
    if base_op = Lit 0w then return pos_op
    else emit_op ADD [base_op; pos_op]
End

(* Reject wrapped or out-of-bounds ranges before bounded calldata or code
   reads. *)
Definition compile_abi_decode_range_check_def:
  compile_abi_decode_range_check start_op end_op hi_op =
    do wrapped <- emit_op LT [end_op; start_op];
       no_wrap <- emit_op ISZERO [wrapped];
       oob <- emit_op GT [end_op; hi_op];
       in_bounds <- emit_op ISZERO [oob];
       ok <- emit_op AND [no_wrap; in_bounds];
       emit_void ASSERT [ok]
    od
End

(* A bounded memory decode checks only that the item ends within the source:
   assert end <= hi.  Mirrors Python: abi/abi_decoder.py clamp_bytestring,
   clamp_dyn_array and _decode_complex for bounded types, which load the
   length or count word before checking it. *)
Definition compile_abi_decode_end_check_def:
  compile_abi_decode_end_check end_op hi_op =
    do oob <- emit_op GT [end_op; hi_op];
       in_bounds <- emit_op ISZERO [oob];
       emit_void ASSERT [in_bounds]
    od
End

(* ===== Recursive ABI Decode Dispatcher ===== *)

(* Get ABI element position, following offset indirection for dynamic
   types.  Mirrors Python: abi/abi_decoder.py _getelemptr_abi *)
Definition compile_getelemptr_abi_def:
  compile_getelemptr_abi src_op is_dyn abi_offset load_opc base_op hi_op =
    do (* Pinned Vyper emits the pointer ADD even for offset zero. *)
       head_ptr <- emit_op ADD [src_op; Lit (n2w abi_offset)];
       if ¬is_dyn then
         return head_ptr
       else
         do head_addr <- compile_abi_dec_addr base_op head_ptr;
            offset_val <- emit_op load_opc [head_addr];
            actual_ptr <- emit_op ADD [src_op; offset_val];
            (if hi_op = Lit 0w then return ()
             else
               do underflow <- emit_op LT [actual_ptr; src_op];
                  above <- emit_op GT [actual_ptr; hi_op];
                  bad <- emit_op OR [underflow; above];
                  ok <- emit_op ISZERO [bad];
                  emit_void ASSERT [ok]
               od);
            return actual_ptr
         od
    od
End

(* Offset indirection + bounds check for dynamic elements in decode loop. *)
Definition compile_abi_decode_dyn_elem_ptr_def:
  compile_abi_decode_dyn_elem_ptr load_opc base_op elem_src src_data hi_op
                                  elem_abi_sz =
    do elem_addr <- compile_abi_dec_addr base_op elem_src;
       off_val <- emit_op load_opc [elem_addr];
       ptr <- emit_op ADD [src_data; off_val];
       (* Python abi_decoder._decode_dyn_array: NONE means immutable
          calldata/code. Lit 0w is the compile-time NONE sentinel, not a
          runtime zero bound.  A memory element gets parent <= ptr <= hi
          (Vyper's fix for GHSA-mjxq-g4r3-cvjf); its own clamp checks where it
          ends.  A bounded code element also
          gets a footprint check. *)
       (if hi_op = Lit 0w then return ()
        else
          do underflow <- emit_op LT [ptr; src_data];
             above <- emit_op GT [ptr; hi_op];
             bad <- emit_op OR [underflow; above];
             ok <- emit_op ISZERO [bad];
             emit_void ASSERT [ok];
             if load_opc = MLOAD then return ()
             else
               do eend <- emit_op ADD [ptr; Lit (n2w elem_abi_sz)];
                  compile_abi_decode_range_check ptr eend hi_op
               od
          od);
       return ptr
    od
End

(* Recursive ABI decode dispatcher + helpers.
   Mirrors Python: abi/abi_decoder.py *)
Definition compile_abi_decode_to_buf_def:
  compile_abi_decode_to_buf (dst:operand) (src_op:operand) (load_opc:opcode)
                            (base_op:operand) (hi_op:operand)
                            (DecPrimWord clamp_info) =
    (do src_addr <- compile_abi_dec_addr base_op src_op;
        compile_abi_decode_static src_addr dst load_opc
          (λval_op. compile_abi_clamp_basetype val_op clamp_info)
     od) ∧

  compile_abi_decode_to_buf dst src_op load_opc base_op hi_op
                            (DecBytestring max_len) =
    (do (* A bounded code decode checks the head word is in bounds before
           reading it (extends the vyper#5127 INF guards).  Memory follows
           pinned Vyper's clamp_bytestring: it loads the length first. *)
        data_start <-
          (if hi_op = Lit 0w \/ load_opc = MLOAD then return (Lit 0w)
           else do head_end <- emit_op ADD [src_op; Lit 32w];
                   compile_abi_decode_range_check src_op head_end hi_op;
                   return head_end
                od);
        src_addr <- compile_abi_dec_addr base_op src_op;
        len_op <- emit_op load_opc [src_addr];
        too_long <- emit_op GT [len_op; Lit (n2w max_len)];
        ok <- emit_op ISZERO [too_long];
        emit_void ASSERT [ok];
        (if hi_op = Lit 0w then return ()
         else if load_opc = MLOAD then
           do head_end <- emit_op ADD [src_op; Lit 32w];
              item_end <- emit_op ADD [head_end; len_op];
              compile_abi_decode_end_check item_end hi_op
           od
         else
           do data_end <- emit_op ADD [data_start; len_op];
              compile_abi_decode_range_check data_start data_end hi_op
           od);
        if load_opc = MLOAD then
          (* From memory, reload the length and copy only the payload after
             zeroing the last data word, as vyper#5333 does: the payload can
             end near the end of the source buffer. *)
          do len2 <- emit_op MLOAD [src_addr];
             copy_sz <- emit_op ADD [Lit 32w; len2];
             mask <- emit_op NOT [Lit 31w];
             len_up <- emit_op ADD [len2; Lit 31w];
             data_sz <- emit_op AND [len_up; mask];
             last_word <- emit_op ADD [dst; data_sz];
             emit_void MSTORE [last_word; Lit 0w];
             emit_void MCOPY [dst; src_addr; copy_sz]
          od
        else
          (* ABI and Vyper bytestring layouts coincide.  From calldata or
             code, Python copies the complete fixed-size memory buffer,
             including the length word and padded payload. *)
          let copy_size = 32 + 32 * ((max_len + 31) DIV 32) in
          (case load_opc of
             CALLDATALOAD =>
               emit_void CALLDATACOPY [dst; src_op; Lit (n2w copy_size)]
           | DLOAD =>
               emit_void DLOADBYTES [dst; src_op; Lit (n2w copy_size)]
           | _ =>
               emit_void MCOPY [dst; src_op; Lit (n2w copy_size)])
     od) ∧

  compile_abi_decode_to_buf dst src_op load_opc base_op hi_op
    (DecDynArray elem_info elem_abi_sz elem_mem_sz elem_is_dyn max_count) =
    (do data_start <-
          (if hi_op = Lit 0w \/ load_opc = MLOAD then return (Lit 0w)
           else do head_end <- emit_op ADD [src_op; Lit 32w];
                   compile_abi_decode_range_check src_op head_end hi_op;
                   return head_end
                od);
        src_addr <- compile_abi_dec_addr base_op src_op;
        clamp_cnt <- emit_op load_opc [src_addr];
        too_many <- emit_op GT [clamp_cnt; Lit (n2w max_count)];
        ok <- emit_op ISZERO [too_many];
        emit_void ASSERT [ok];
        (* Pinned Vyper omits payload-end checks for immutable calldata/code
           (represented by Lit 0w), but retains them for bounded memory,
           where clamp_dyn_array checks only the end, after the load. *)
        (if hi_op = Lit 0w then return ()
         else if load_opc = MLOAD then
           do payload_sz <- emit_op MUL [clamp_cnt; Lit (n2w elem_abi_sz)];
              payload_len <- emit_op ADD [payload_sz; Lit 32w];
              item_end <- emit_op ADD [src_op; payload_len];
              compile_abi_decode_end_check item_end hi_op
           od
         else
           do payload_sz <- emit_op MUL [clamp_cnt; Lit (n2w elem_abi_sz)];
              payload_end <- emit_op ADD [data_start; payload_sz];
              compile_abi_decode_range_check data_start payload_end hi_op
           od);
        (* Python reloads the count after clamping. *)
        cnt <- emit_op load_opc [src_addr];
        emit_void MSTORE [dst; cnt];
        let can_bulk_copy =
          (¬elem_is_dyn ∧ ¬dec_info_needs_clamp elem_info) in
        if can_bulk_copy then
          do copy_sz <- emit_op MUL [cnt; Lit (n2w elem_mem_sz)];
             src_data <- emit_op ADD [src_op; Lit 32w];
             src_data_addr <- compile_abi_dec_addr base_op src_data;
             dst_data <- emit_op ADD [dst; Lit 32w];
             (case load_opc of
                CALLDATALOAD =>
                  emit_void CALLDATACOPY [dst_data; src_data_addr; copy_sz]
              | DLOAD =>
                  emit_void DLOADBYTES [dst_data; src_data_addr; copy_sz]
              | _ =>
                  emit_void MCOPY [dst_data; src_data_addr; copy_sz])
          od
        else
          do i_ptr_alloc <- compile_alloc_buffer 32;
             let i_ptr = i_ptr_alloc.buf_operand in
             do emit_void MSTORE [i_ptr; Lit 0w];
                compile_abi_decode_dyn_loop dst src_op load_opc base_op hi_op
                  elem_info elem_abi_sz elem_mem_sz
                  i_ptr cnt
             od
          od
     od) ∧

  compile_abi_decode_to_buf dst src_op load_opc base_op hi_op
                            (DecComplex is_dyn_complex elems) =
    (let static_sz = FOLDR (λ(_, abi_sz:num, _:num) acc. abi_sz + acc) 0 elems in
     (* Lit 0w represents Python's NONE bound.  External calldata has already
        been size-checked by the dispatcher, so pinned Vyper omits this guard. *)
     if hi_op = Lit 0w then
       compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op
         elems 0 0
     else
       do item_end <- emit_op ADD [src_op; Lit (n2w static_sz)];
          (if load_opc = MLOAD then compile_abi_decode_end_check item_end hi_op
           else compile_abi_decode_range_check src_op item_end hi_op);
          compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op
            elems 0 0
       od) ∧

  compile_abi_decode_complex_elems (dst:operand) (src_op:operand)
    (load_opc:opcode) (base_op:operand) (hi_op:operand)
    ([] : (abi_dec_info # num # num) list) (_ : num) (_ : num) =
    (return () : unit compiler) ∧
  compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op
    ((ei, abi_sz, mem_sz)::rest) abi_offset vyper_offset =
    (let is_dyn = dec_info_needs_offset ei in
     do elem_src <-
          compile_getelemptr_abi src_op is_dyn abi_offset load_opc base_op
            hi_op;
        elem_dst <- emit_op ADD [dst; Lit (n2w vyper_offset)];
        compile_abi_decode_to_buf elem_dst elem_src
                       load_opc base_op hi_op ei;
        compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op
          rest (abi_offset + abi_sz) (vyper_offset + mem_sz)
     od) ∧

  compile_abi_decode_dyn_loop (dst:operand) (src_op:operand)
    (load_opc:opcode) (base_op:operand) (hi_op:operand)
    (elem_info:abi_dec_info) (elem_abi_sz:num) (elem_mem_sz:num)
    (i_ptr:operand) (cnt:operand) =
    (let is_dyn_elem = dec_info_needs_offset elem_info in
     do hdr_lbl <- fresh_label "dec_dyn_hdr";
        body_lbl <- fresh_label "dec_dyn_body";
        exit_lbl <- fresh_label "dec_dyn_exit";
    emit_inst JMP [Label hdr_lbl] [];
        new_block hdr_lbl;
        i_op <- emit_op MLOAD [i_ptr];
        (* Reload across the loop header exactly as pinned Python does. *)
        src_addr <- compile_abi_dec_addr base_op src_op;
        cnt_hdr <- emit_op load_opc [src_addr];
        cmp <- emit_op LT [i_op; cnt_hdr];
        done_op <- emit_op ISZERO [cmp];
        emit_inst JNZ [done_op; Label exit_lbl; Label body_lbl] [];
        new_block body_lbl;
        i_op2 <- emit_op MLOAD [i_ptr];
        src_data <- emit_op ADD [src_op; Lit 32w];
        src_off <- emit_op MUL [i_op2; Lit (n2w elem_abi_sz)];
        elem_src <- emit_op ADD [src_data; src_off];
        actual_src <-
          (if is_dyn_elem then
             compile_abi_decode_dyn_elem_ptr load_opc base_op elem_src
               src_data hi_op elem_abi_sz
           else return elem_src);
        dst_data <- emit_op ADD [dst; Lit 32w];
        dst_off <- emit_op MUL [i_op2; Lit (n2w elem_mem_sz)];
        elem_dst <- emit_op ADD [dst_data; dst_off];
        compile_abi_decode_to_buf elem_dst actual_src
                     load_opc base_op hi_op elem_info;
        new_i <- emit_op ADD [i_op2; Lit 1w];
        emit_void MSTORE [i_ptr; new_i];
        emit_inst JMP [Label hdr_lbl] [];
        new_block exit_lbl;
        return ()
     od)
Termination
  WF_REL_TAC `inv_image ($< LEX $<)
    (λx. case x of
       INL (dst,src,lopc,bop,hi,info) => (abi_dec_info_size info, 1)
     | INR (INL (dst,src,lopc,bop,hi,elems,ao,vo)) =>
         (list_size (pair_size abi_dec_info_size
           (pair_size (λx. x) (λ(x:num). x))) elems, 0)
     | INR (INR (dst,src,lopc,bop,hi,ei,asz,msz,ip,cnt)) =>
         (abi_dec_info_size ei, 2))`
End
