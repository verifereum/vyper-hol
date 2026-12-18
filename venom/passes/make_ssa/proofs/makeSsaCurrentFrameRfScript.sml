(*
 * MakeSSA's memory frame simulation preserves the revert-forward
 * and decode-read exemptions.
 *)
Theory makeSsaCurrentFrameRf
Ancestors
  makeSsaCurrentPlacementDefs
  o1PassLift makeSsaDefs venomWf cfgWf venomInst irSupply
  unitShapeDefs o1PassContract o1FrameLockstep makeSsaCurrentLockstep
  makeSsaCurrentLockstepRf makeSsaCurrentRevertForward makeSsaReadWindow

Theorem make_ssa_current_fn_frame_sim_rf:
  ctx_bisim C C' /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  frame_sim_rf L C C' fn fn'
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  drule_all make_ssa_lockstep_phi_context >> strip_tac >>
  `lockstep_sim L C C' fn fn' (make_ssa_pos fn fn')
      (current_lockstep_rel fn fn' A renamed H events)` by
    (irule current_lockstep_sim >> metis_tac[]) >>
  irule lockstep_frame_sim_rf >>
  qexistsl [`current_lockstep_rel fn fn' A renamed H events`, `make_ssa_pos fn fn'`] >>
  qpat_assum `lockstep_sim _ _ _ _ _ _ _`
    (fn th => PURE_REWRITE_TAC [th, AND_CLAUSES]) >>
  conj_tac
  >- (rpt strip_tac >> simp[make_ssa_pos_def] >>
      drule_all make_ssa_current_fn_revert_forward_at >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> irule make_ssa_current_fn_decode_read >>
      fs[make_ssa_precondition_def] >> metis_tac[]) >>
  rpt strip_tac >> irule frame_reach_lockstep_rel >> metis_tac[]
QED
