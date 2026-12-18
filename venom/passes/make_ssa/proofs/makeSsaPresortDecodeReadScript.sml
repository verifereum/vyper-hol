Theory makeSsaPresortDecodeRead
Ancestors
  makeSsaReadWindow makeSsaCurrentLockstep makeSsaDefs venomWf
  cfgWf irSupply o1PassLift decodeAbortDefs
Libs makeSsaDecodeWindowLib

Theorem make_ssa_presort_decode_read:
  wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  ctx_bisim C C' /\
  current_lockstep_rel fn fn' A renamed H events T (inst,u) sg (inst',t) /\
  decode_read_at fn inst u ==> decode_read_at fn' inst' t
Proof
  makeSsaDecodeWindowLib.decode_window_tac rf_phase_certificate_indexed
    rf_current_decode_slot rf_live_decode_window
QED
