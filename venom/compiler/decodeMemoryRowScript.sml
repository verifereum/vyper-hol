Theory decodeMemoryRow
Ancestors
  o2DecodeAnchor decodeAbortDefs ptrDiscipline unitMemInv unitTransformDefs
  contextCodegenRel venomExecSemantics venomInst venomState venomWf
  list pair words finite_map pred_set

(* The execution and relocation checks share the same syntactic anchor. *)

Theorem decode_abort_prefix_at_with_o1:
  decode_abort_prefix_at_with (\func bb. read_window_anchored bb.bb_instructions) fn = decode_abort_prefix_at
Proof
  simp[FUN_EQ_THM, decode_abort_prefix_at_with_def, decode_abort_prefix_at_def]
QED

Theorem in_decode_abort_prefix_with_o1:
  in_decode_abort_prefix_with (\func bb. read_window_anchored bb.bb_instructions) = in_decode_abort_prefix
Proof
  simp[FUN_EQ_THM, in_decode_abort_prefix_with_def, in_decode_abort_prefix_def, decode_abort_prefix_at_with_o1]
QED

Theorem decode_read_at_with_o1:
  decode_read_at_with (\func bb. read_window_anchored bb.bb_instructions) = decode_read_at
Proof
  simp[FUN_EQ_THM, decode_read_at_with_def, decode_read_at_def, decode_abort_prefix_at_with_o1]
QED

Theorem inst_mem_ok_in_fn_with_o1:
  inst_mem_ok_in_fn_with (\func bb. read_window_anchored bb.bb_instructions) = inst_mem_ok_in_fn
Proof
  simp[FUN_EQ_THM, inst_mem_ok_in_fn_with_def, inst_mem_ok_in_fn_def, decode_read_at_with_o1]
QED

Theorem raw_mem_ok_with_o1:
  raw_mem_ok_with (\func bb. read_window_anchored bb.bb_instructions) = raw_mem_ok
Proof
  simp[FUN_EQ_THM, raw_mem_ok_with_def, raw_mem_ok_def, inst_mem_ok_in_fn_with_o1]
QED

Theorem decode_prefix_reloc_ok_with_o1:
  decode_prefix_reloc_ok_with (\func bb. read_window_anchored bb.bb_instructions) = decode_prefix_reloc_ok
Proof
  simp[FUN_EQ_THM, decode_prefix_reloc_ok_with_def, decode_prefix_reloc_ok_def]
QED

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
