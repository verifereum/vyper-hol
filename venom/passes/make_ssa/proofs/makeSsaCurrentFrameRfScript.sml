(*
 * MakeSSA's memory frame simulation preserves the revert-forward
 * and decode-read exemptions.
 *)
Theory makeSsaCurrentFrameRf
Ancestors
  makeSsaCurrentPlacementDefs
  o1PassLift makeSsaDefs venomWf cfgWf irSupply o1PassContract
  makeSsaPresortFrameRf makeSsaPresortLockstep
  makeSsaPresortNamedCertificate makeSsaOrderFrameSim makeSsaOrderCtx
  simplifyCfgSimTools

Theorem make_ssa_current_fn_frame_sim_rf:
  ctx_bisim C C' /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  frame_sim_rf L C C' fn fn'
Proof
  strip_tac >>
  `?fn0 A H events. fn' = ordered_fn fn0 /\
    wf_function fn0 /\ fn_inst_wf fn0 /\ wf_ssa fn0 /\
    current_structural_certificate s fn fn0 s' A H events` by
    (irule make_ssa_current_fn_presort_wf_ssa >> fs[make_ssa_precondition_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  drule_all make_ssa_presort_entry_shape >> strip_tac >>
  drule_all make_ssa_presort_frame_sim_rf >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `C'`, `D` |-> `C'`, `fn` |-> `fn0`]
    make_ssa_order_frame_sim) >> simp[] >>
  metis_tac[frame_sim_rf_trans]
QED
