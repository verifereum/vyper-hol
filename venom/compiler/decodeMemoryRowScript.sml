Theory decodeMemoryRow
Ancestors
  decodeAbortDefs ptrDiscipline unitMemInv unitTransformDefs
  contextCodegenRel venomExecSemantics venomInst venomState venomWf
  list pair words finite_map pred_set

(* The execution and relocation checks share the same syntactic anchor. *)

Definition decode_abort_prefix_at_with_def:
  decode_abort_prefix_at_with anchor fn bb (s:venom_state) <=>
    if s.vs_inst_idx < LENGTH bb.bb_instructions /\
       MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
    then
      ?m s' out.
        anchor fn bb s.vs_inst_idx m /\
        step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK s' /\
        (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
        !v. pure_decode_run
              (TAKE (m - s.vs_inst_idx)
                 (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
              (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
    else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s
End

Theorem decode_abort_prefix_at_with_o1:
  decode_abort_prefix_at_with (\func bb. read_window_anchored bb.bb_instructions) fn = decode_abort_prefix_at
Proof
  simp[FUN_EQ_THM, decode_abort_prefix_at_with_def, decode_abort_prefix_at_def]
QED

Definition in_decode_abort_prefix_with_def:
  in_decode_abort_prefix_with anchor (fn:ir_function) (s:venom_state) <=>
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         decode_abort_prefix_at_with anchor fn bb s
End

Theorem in_decode_abort_prefix_with_o1:
  in_decode_abort_prefix_with (\func bb. read_window_anchored bb.bb_instructions) = in_decode_abort_prefix
Proof
  simp[FUN_EQ_THM, in_decode_abort_prefix_with_def, in_decode_abort_prefix_def, decode_abort_prefix_at_with_o1]
QED

Definition decode_read_at_with_def:
  decode_read_at_with anchor (fn:ir_function) inst (s:venom_state) <=>
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
    ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         get_instruction bb s.vs_inst_idx = SOME inst /\
         decode_abort_prefix_at_with anchor fn bb s
End

Theorem decode_read_at_with_o1:
  decode_read_at_with (\func bb. read_window_anchored bb.bb_instructions) = decode_read_at
Proof
  simp[FUN_EQ_THM, decode_read_at_with_def, decode_read_at_def, decode_abort_prefix_at_with_o1]
QED

Definition inst_mem_ok_in_fn_with_def:
  inst_mem_ok_in_fn_with anchor fn inst s <=>
    inst_mem_below_frontiers inst s \/
    (?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          revert_forward_at bb s.vs_inst_idx) \/
    decode_read_at_with anchor fn inst s
End

Theorem inst_mem_ok_in_fn_with_o1:
  inst_mem_ok_in_fn_with (\func bb. read_window_anchored bb.bb_instructions) = inst_mem_ok_in_fn
Proof
  simp[FUN_EQ_THM, inst_mem_ok_in_fn_with_def, inst_mem_ok_in_fn_def, decode_read_at_with_o1]
QED

Definition raw_mem_ok_with_def:
  raw_mem_ok_with anchor (ctx:venom_context) (fn:ir_function) inst s <=>
    s.vs_alloca_next < dimword (:256) /\ inst_mem_ok_in_fn_with anchor fn inst s /\
    dalloca_no_wrap inst s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp
End

Theorem raw_mem_ok_with_o1:
  raw_mem_ok_with (\func bb. read_window_anchored bb.bb_instructions) = raw_mem_ok
Proof
  simp[FUN_EQ_THM, raw_mem_ok_with_def, raw_mem_ok_def, inst_mem_ok_in_fn_with_o1]
QED

Definition decode_prefix_reloc_ok_with_def:
  decode_prefix_reloc_ok_with anchor G tn fn s <=>
    ?bb.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      !reloc t.
        (!v b sz. FLOOKUP G v = SOME (b, sz) ==>
                  (reloc v = b \/ reloc v + sz < dimword (:256)) /\
                  (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
        (!u v b sz.
           FLOOKUP G u = SOME (b, sz) /\ FLOOKUP G v = SOME (b, sz) /\ 0 < sz ==>
           reloc u = reloc v) /\
        (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
             lookup_var v t =
               OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
        (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
             IS_SOME (lookup_var v t)) /\
        t.vs_labels = s.vs_labels /\
        t.vs_call_ctx = s.vs_call_ctx /\
        t.vs_returndata = s.vs_returndata /\
        t.vs_code = s.vs_code /\
        t.vs_data_section = s.vs_data_section ==>
        if s.vs_inst_idx < LENGTH bb.bb_instructions /\
           MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
               [MLOAD; ILOAD; SHA3]
        then
          ?m t' out.
            anchor fn bb s.vs_inst_idx m /\
            step_inst_base (EL s.vs_inst_idx bb.bb_instructions) t = OK t' /\
            (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
            !v. pure_decode_run
                  (TAKE (m - s.vs_inst_idx)
                     (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
                  (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
        else pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) t
End

Theorem decode_prefix_reloc_ok_with_o1:
  decode_prefix_reloc_ok_with (\func bb. read_window_anchored bb.bb_instructions) = decode_prefix_reloc_ok
Proof
  simp[FUN_EQ_THM, decode_prefix_reloc_ok_with_def, decode_prefix_reloc_ok_def]
QED

Definition decode_stop_with_def:
  decode_stop_with anchor G tn fn s <=>
    in_decode_abort_prefix_with anchor fn s /\ decode_prefix_reloc_ok_with anchor G tn fn s /\
    !bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
         lookup_block s.vs_current_bb fn.fn_blocks = SOME bb
End

Theorem decode_stop_with_o1:
  decode_stop_with (\func bb. read_window_anchored bb.bb_instructions) = decode_stop
Proof
  simp[FUN_EQ_THM, decode_stop_with_def, decode_stop_def, in_decode_abort_prefix_with_o1, decode_prefix_reloc_ok_with_o1]
QED

Definition ptr_discipline_with_def:
  ptr_discipline_with anchor (lo:num) ctx vs <=>
    lo <= vs.vs_alloca_next /\
    ?P. EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
          ctx.ctx_functions /\
        !stk PG G tn fn inst s.
          frame_reachable_while (\G tn fn inst s. ~decode_stop_with anchor G tn fn s)
            vs ctx stk PG G tn fn inst s ==>
          (ptr_state_ok lo G tn fn inst s \/ decode_stop_with anchor G tn fn s) /\
          allocas_from lo s /\
          (ctx_has_dalloca ctx ==> allocas_below_fmp s)
End

Theorem ptr_discipline_with_o1:
  ptr_discipline_with (\func bb. read_window_anchored bb.bb_instructions) = ptr_discipline
Proof
  simp[FUN_EQ_THM, ptr_discipline_with_def, ptr_discipline_def, decode_stop_with_o1]
QED

Definition static_mem_ok_with_def:
  static_mem_ok_with anchor eom (ctx:venom_context) (fn:ir_function) inst s <=>
    dalloca_no_wrap inst s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
    (in_revert_forward fn s \/
     decode_read_at_with anchor fn inst s \/
     EVERY (\(off,len). len = 0 \/ off + len <= eom \/
                        w2n s.vs_initial_fmp <= off)
       (inst_mem_ranges inst s))
End

Theorem static_mem_ok_with_o1:
  static_mem_ok_with (\func bb. read_window_anchored bb.bb_instructions) = static_mem_ok
Proof
  simp[FUN_EQ_THM, static_mem_ok_with_def, static_mem_ok_def, decode_read_at_with_o1]
QED

Definition lowered_mem_ok_with_def:
  lowered_mem_ok_with anchor eom fmp (ctx:venom_context) (fn:ir_function) inst s <=>
    in_revert_forward fn s \/
    decode_read_at_with anchor fn inst s \/
    EVERY (\(off,len). len = 0 \/ off + len <= eom \/ fmp <= off)
      (inst_mem_ranges inst s)
End

Theorem lowered_mem_ok_with_o1:
  lowered_mem_ok_with (\func bb. read_window_anchored bb.bb_instructions) = lowered_mem_ok
Proof
  simp[FUN_EQ_THM, lowered_mem_ok_with_def, lowered_mem_ok_def, decode_read_at_with_o1]
QED
