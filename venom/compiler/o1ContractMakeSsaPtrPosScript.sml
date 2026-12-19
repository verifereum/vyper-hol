Theory o1ContractMakeSsaPtrPos
Ancestors
  makeSsaCurrentPlacementDefs
  makeSsaCurrentLockstep makeSsaDefs makeSsaCurrentProps
  makeSsaCurrentCfg makeSsaCurrentRevertForward o1FrameLockstep
  ptrDiscipline contextCodegenRel o1PassContract venomWf venomInst
  o1ContractMakeSsaSrcOpcodes cfgTransform venomExecProofs makeSsaCurrentInduct

(* The lockstep relation puts the paired state at make_ssa_pos, where
   the preserved forwarding pair witnesses in_revert_forward. *)
Theorem make_ssa_lockstep_revert:
  lockstep_sim L C C' fn fn' (make_ssa_pos fn fn') R /\
  R T (inst,s) sg (inst',s') /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn t fn /\ ir_supply_inst_ok t /\
  make_ssa_current_fn t fn = (fn',t') ==>
  (in_revert_forward fn s ==> in_revert_forward fn' s')
Proof
  strip_tac >> drule_all lockstep_rel >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, fn_labels_def] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn'.fn_blocks)` by
    metis_tac[make_ssa_current_fn_labels] >>
  `?bb'. lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'` by
    (gvs[active_inst_def, state_rel_def] >>
     metis_tac[MEM_lookup_block]) >>
  rw[in_revert_forward_def] >>
  drule_all make_ssa_current_fn_revert_forward_at >> strip_tac >>
  gvs[state_rel_def, make_ssa_pos_def] >> metis_tac[]
QED
