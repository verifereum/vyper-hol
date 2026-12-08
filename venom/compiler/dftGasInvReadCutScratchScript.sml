Theory dftGasInvReadCutScratch
Ancestors
  dftGasInvMemoryObservation

Definition read_cut_vars_agree_stmt_def:
  read_cut_vars_agree_stmt <=>
  !C C' initial orc p d fn' inst t.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn sS bb bb'. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc initial C p d fn inst sS /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    sS.vs_current_bb = t.vs_current_bb /\
    sS.vs_initial_fmp = t.vs_initial_fmp /\
    sS.vs_outcomes = t.vs_outcomes /\ sS.vs_requests = t.vs_requests /\
    !v. ((?y. MEM y (TAKE sS.vs_inst_idx bb.bb_instructions) /\ MEM v y.inst_outputs) <=>
         (?y. MEM y (TAKE t.vs_inst_idx bb'.bb_instructions) /\ MEM v y.inst_outputs)) ==>
        eval_operand (Var v) sS = eval_operand (Var v) t
End
