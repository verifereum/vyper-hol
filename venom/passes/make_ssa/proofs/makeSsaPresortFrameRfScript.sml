Theory makeSsaPresortFrameRf
Ancestors
  makeSsaPresortLockstep makeSsaPresortDecodeRead makeSsaPresortRf
  makeSsaRfTransport makeSsaCurrentLockstep makeSsaCurrentLockstepRf
  o1PassLift o1FrameLockstep o1PassContract makeSsaDefs venomWf
  cfgWf venomInst irSupply unitShapeDefs list
  makeSsaCurrentPlacementDefs

Theorem make_ssa_presort_frame_sim_rf:
  ctx_bisim C C' /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  current_structural_certificate s fn fn' s' A H events /\
  fn_entry_label fn' = fn_entry_label fn /\ first_block_no_phi fn' ==>
  frame_sim_rf L C C' fn fn'
Proof
  strip_tac >>
  `all_reachable fn` by fs[make_ssa_precondition_def] >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  drule_all make_ssa_presort_phi_context >> strip_tac >>
  `lockstep_sim L C C' fn fn' (make_ssa_pos fn fn')
      (current_lockstep_rel fn fn' A renamed H events)` by
    (irule make_ssa_presort_lockstep_sim >> metis_tac[]) >>
  irule lockstep_frame_sim_rf >>
  qexistsl [`current_lockstep_rel fn fn' A renamed H events`, `make_ssa_pos fn fn'`] >>
  qpat_assum `lockstep_sim _ _ _ _ _ _ _`
    (fn th => PURE_REWRITE_TAC [th, AND_CLAUSES]) >>
  conj_tac
  >- (rpt strip_tac >> simp[make_ssa_pos_def] >>
      drule_all make_ssa_presort_rf_certificate >> strip_tac >>
      drule_all rf_phase_certificate_at >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> irule make_ssa_presort_decode_read >>
      fs[make_ssa_precondition_def] >> metis_tac[]) >>
  rpt strip_tac >> irule frame_reach_lockstep_rel >> metis_tac[]
QED
