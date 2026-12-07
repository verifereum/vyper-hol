(*
 * Test-only copy of the bounded ABI decoder in the pinned Vyper compiler's
 * emission order, for the swapped native parity check
 * (compilerNativeEmitScript.sml, second emission; see README.md).
 *
 * Nothing here is proved or used by the lowering: the second emission runs
 * the native compiler with compile_abi_decode_to_buf replaced by
 * pin_order_decode_entry, so the contracts whose bytes differ only through
 * the bounded decode (decoder_divergent, the decode-guards export rows) must
 * then match the pinned bytes exactly.  The abi_decode builtin is copied as
 * well (pin_order_lower_abi_decode, in lower_abi_decode's place), since it
 * forms the end of the data before its size check.
 *
 * pin_order_decode_main_fingerprint is the md5 of the main definitions this
 * copy replaces, as the emitter prints them: when main's decoder changes,
 * the swapped runner fails until the copy is brought in step and the
 * fingerprint refreshed.
 *)
Theory decodePinOrder
Ancestors
  abiEncoder builtinAbi
Libs
  monadsyntax

(* The decoder equations in the tag emission order. *)
Definition pin_order_decode_end_check_def:
  pin_order_decode_end_check end_op hi_op =
    do oob <- emit_op GT [end_op; hi_op];
       in_bounds <- emit_op ISZERO [oob];
       emit_void ASSERT [in_bounds]
    od
End

Definition pin_order_decode_ptr_bound_def:
  pin_order_decode_ptr_bound ptr_op parent_op hi_op =
    do underflow <- emit_op LT [ptr_op; parent_op];
       above <- emit_op GT [ptr_op; hi_op];
       bad <- emit_op OR [underflow; above];
       ok <- emit_op ISZERO [bad];
       emit_void ASSERT [ok]
    od
End

Definition pin_order_getelemptr_abi_def:
  pin_order_getelemptr_abi src_op is_dyn abi_offset load_opc base_op hi_op =
    do (* Pinned Vyper emits the pointer ADD even for offset zero. *)
       head_ptr <- emit_op ADD [src_op; Lit (n2w abi_offset)];
       if ¬is_dyn then
         return head_ptr
       else
         do head_addr <- compile_abi_dec_addr base_op head_ptr;
            offset_val <- emit_op load_opc [head_addr];
            actual_ptr <- emit_op ADD [src_op; offset_val];
            (if hi_op = Lit 0w then return ()
             else pin_order_decode_ptr_bound actual_ptr src_op hi_op);
            return actual_ptr
         od
    od
End

Definition pin_order_decode_dyn_elem_ptr_def:
  pin_order_decode_dyn_elem_ptr load_opc base_op elem_src src_data hi_op
                                  elem_abi_sz =
    do elem_addr <- compile_abi_dec_addr base_op elem_src;
       off_val <- emit_op load_opc [elem_addr];
       ptr <- emit_op ADD [src_data; off_val];
       (* Python abi_decoder._decode_dyn_array: NONE means immutable
          calldata/code. Lit 0w is the compile-time NONE sentinel, not a
          runtime zero bound.  A memory element's own clamp checks where it
          ends; a bounded code element also gets a footprint check. *)
       (if hi_op = Lit 0w then return ()
        else
          do pin_order_decode_ptr_bound ptr src_data hi_op;
             if load_opc = MLOAD then return ()
             else
               do eend <- emit_op ADD [ptr; Lit (n2w elem_abi_sz)];
                  compile_abi_decode_range_check ptr eend hi_op
               od
          od);
       return ptr
    od
End

Definition pin_order_decode_to_buf_def:
  pin_order_decode_to_buf (dst:operand) (src_op:operand) (load_opc:opcode)
                            (base_op:operand) (hi_op:operand)
                            (DecPrimWord clamp_info) =
    (do src_addr <- compile_abi_dec_addr base_op src_op;
        compile_abi_decode_static src_addr dst load_opc
          (λval_op. compile_abi_clamp_basetype val_op clamp_info)
     od) ∧

  pin_order_decode_to_buf dst src_op load_opc base_op hi_op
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
              pin_order_decode_end_check item_end hi_op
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

  pin_order_decode_to_buf dst src_op load_opc base_op hi_op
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
              pin_order_decode_end_check item_end hi_op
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

  pin_order_decode_to_buf dst src_op load_opc base_op hi_op
                            (DecComplex is_dyn_complex elems) =
    (let static_sz = FOLDR (λ(_, abi_sz:num, _:num) acc. abi_sz + acc) 0 elems in
     (* Lit 0w represents Python's NONE bound.  External calldata has already
        been size-checked by the dispatcher, so pinned Vyper omits this guard. *)
     if hi_op = Lit 0w then
       compile_abi_decode_complex_elems dst src_op load_opc base_op hi_op
         elems 0 0
     else
       do item_end <- emit_op ADD [src_op; Lit (n2w static_sz)];
          (if load_opc = MLOAD then pin_order_decode_end_check item_end hi_op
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
          pin_order_getelemptr_abi src_op is_dyn abi_offset load_opc base_op
            hi_op;
        elem_dst <- emit_op ADD [dst; Lit (n2w vyper_offset)];
        pin_order_decode_to_buf elem_dst elem_src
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
             pin_order_decode_dyn_elem_ptr load_opc base_op elem_src
               src_data hi_op elem_abi_sz
           else return elem_src);
        dst_data <- emit_op ADD [dst; Lit 32w];
        dst_off <- emit_op MUL [i_op2; Lit (n2w elem_mem_sz)];
        elem_dst <- emit_op ADD [dst_data; dst_off];
        pin_order_decode_to_buf elem_dst actual_src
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

(* compile_abi_decode_to_buf's interface on main: a memory source (base_op
   not Lit 0w) is read at positions from base_op, bounded by the payload size
   hi_op, and its callers pass src_op = Lit 0w.  The copy, like the pinned
   compiler, reads from the absolute pointer base_op up to the absolute end
   base_op + hi_op. *)
Definition pin_order_decode_entry_def:
  pin_order_decode_entry dst src_op load_opc base_op hi_op info =
    if base_op = Lit 0w then
      pin_order_decode_to_buf dst src_op load_opc base_op hi_op info
    else
      do end_op <- emit_op ADD [base_op; hi_op];
         pin_order_decode_to_buf dst base_op load_opc (Lit 0w) end_op info
      od
End

Definition pin_order_lower_abi_decode_def:
  pin_order_lower_abi_decode data_op dec_info abi_min_size abi_max_size output_size =
    do (* Load length from data pointer *)
       data_len <- emit_op MLOAD [data_op];
       (* Data starts after length word *)
       data_ptr <- emit_op ADD [data_op; Lit 32w];
       (* The decode reads up to the end of the data. *)
       hi <- emit_op ADD [data_ptr; data_len];
       (* Python specializes an exact-size interval to one equality. *)
       (if abi_min_size = abi_max_size then
          do valid <- emit_op EQ [data_len; Lit (n2w abi_min_size)];
             emit_void ASSERT [valid]
          od
        else
          do (* Validate: min <= len <= max *)
             lt_min <- emit_op LT [data_len; Lit (n2w abi_min_size)];
             ge_min <- emit_op ISZERO [lt_min];
             gt_max <- emit_op GT [data_len; Lit (n2w abi_max_size)];
             le_max <- emit_op ISZERO [gt_max];
             valid <- emit_op AND [ge_min; le_max];
             emit_void ASSERT [valid]
          od);
       (* Allocate output buffer *)
       out_buf_alloc <- compile_alloc_buffer output_size;
       out_buf <- return out_buf_alloc.buf_operand;
       (* Decode ABI data into output buffer, from data_ptr up to hi. *)
       pin_order_decode_to_buf out_buf data_ptr MLOAD (Lit 0w) hi dec_info;
       return out_buf
    od
End

Definition pin_order_decode_main_fingerprint_def:
  pin_order_decode_main_fingerprint = "8KZ/P6+KrPoedrPrzUChWQ"
End
