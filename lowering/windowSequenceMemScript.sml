(* Exact straight-line window execution with memory-safe continuation. *)
Theory windowSequenceMem
Ancestors
  abiEncoderWindowSequence memContinuation fragExecMem fragExec
  exprLoweringProps emitHelperProps memSafeRun venomState

Theorem window_seq_mem_fragment[local]:
  window_seq st st' s t /\
  (ctx_has_dalloca ctx ==>
    !pre i post u.
      emitted_insts st st' = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
      dalloca_no_wrap i u /\
      (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i u)) /\
  run_inst_seq_mem_ok (emitted_insts st st') s ==>
  frag_exec_mem ctx st st' (\u. u = s)
    (\u. u = (t with vs_inst_idx := LENGTH st'.cs_current_insts)) (K F)
Proof
  strip_tac >> irule frag_exec_mem_run_inst_seq >>
  fs[window_seq_def, inst_extends_def] >> rpt strip_tac >> gvs[]
  >- metis_tac[]
  >- metis_tac[] >>
  disj1_tac >> qexists_tac `t` >> simp[]
QED

Theorem window_seq_mem_cont:
  window_seq st st' s t /\
  (ctx_has_dalloca ctx ==>
    !pre i post u.
      emitted_insts st st' = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
      dalloca_no_wrap i u /\
      (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i u)) /\
  run_inst_seq_mem_ok (emitted_insts st st') s /\
  fn_has_code st st' func /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  mem_cont_sim ctx func s (t with vs_inst_idx := LENGTH st'.cs_current_insts)
Proof
  strip_tac >>
  drule_all window_seq_mem_fragment >>
  disch_then assume_tac >>
  drule mem_cont_sim_from_fragment >>
  disch_then (qspec_then `s` mp_tac) >> simp[]
QED
