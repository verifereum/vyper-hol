Theory makeSsaPresortLockstep
Ancestors
  o1FrameLockstep o1PassLift makeSsaDefs venomWf cfgWf venomInst
  irSupply unitShapeDefs o1PassContract venomState stateFrame
  venomExecSemantics venomExecProps venomExecProofs contextCodegenRel
  list rich_list makeSsaCurrentCutInv makeSsaCurrentWfSsa
  o1MakeSsaCfg o1MakeSsaFormats makeSsaCurrentLockstep
  makeSsaCurrentLockstepShape makeSsaCurrentSourceCuts makeSsaOrder
  analysisSimProofsBase rangeAnalysisProofs venomInstProofs venomInstProofs1
  makeSsaCurrentPlacementDefs

Theorem make_ssa_presort_phi_context:
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  entry_block fn = SOME eb /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  current_structural_certificate s fn fn0 s' A H events ==>
  ?renamed.
    current_wf_phi_context s fn renamed s' A H events /\
    fn0 = fn with fn_blocks :=
      simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed
Proof
  rewrite_tac[current_wf_precleanup_certificate_stages] >> strip_tac >>
  qexists_tac `renamed` >> simp[] >>
  irule current_wf_phi_context_intro >> fs[make_ssa_precondition_def] >>
  metis_tac[]
QED

Theorem make_ssa_presort_entry_shape:
  make_ssa_current_fn s fn = (fn',s') /\
  fn' = fn0 with fn_blocks := MAP make_ssa_order_block fn0.fn_blocks /\
  wf_function fn /\ first_block_no_preds fn /\ first_block_no_phi fn ==>
  fn_entry_label fn0 = fn_entry_label fn /\ first_block_no_phi fn0
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all make_ssa_current_fn_first_block_no_phi >> strip_tac >>
  drule o1MakeSsaCfgTheory.make_ssa_current_fn_entry_label >> strip_tac >>
  Cases_on `fn0.fn_blocks` >- gvs[wf_function_def, fn_has_entry_def,
    fn_entry_label_def, entry_block_def, NULL_EQ] >>
  gvs[fn_entry_label_def, entry_block_def, first_block_no_phi_def,
      makeSsaOrderTheory.make_ssa_order_block_label,
      makeSsaOrderTheory.make_ssa_order_block_every_inst]
QED

Theorem make_ssa_presort_entry_states:
  fn_entry_label fn' = fn_entry_label fn /\
  first_block_no_phi fn /\ first_block_no_phi fn' /\
  fn_entry_state fn st /\ enters_block fn' st post' ==>
  enters_block fn st st /\ post' = st
Proof
  strip_tac >>
  `fn_entry_state fn' st` by gvs[fn_entry_state_def] >>
  `?bb. lookup_block st.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (gvs[fn_entry_state_def, fn_entry_label_def, entry_block_def,
         first_block_no_phi_def, AllCaseEqs()] >>
     Cases_on `fn.fn_blocks` >> gvs[lookup_block_def, FIND_thm]) >>
  `?bb'. lookup_block st.vs_current_bb fn'.fn_blocks = SOME bb' /\
    EVERY (\i. i.inst_opcode <> PHI) bb'.bb_instructions` by
    (gvs[fn_entry_state_def, fn_entry_label_def, entry_block_def,
         first_block_no_phi_def, AllCaseEqs()] >>
     Cases_on `fn'.fn_blocks` >> gvs[lookup_block_def, FIND_thm]) >>
  `st.vs_inst_idx = 0` by fs[fn_entry_state_def] >>
  metis_tac[enters_block_no_phi]
QED

Theorem make_ssa_presort_lockstep_entry[local]:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  ctx_bisim C C' /\ fn_entry_label fn' = fn_entry_label fn /\ first_block_no_phi fn' /\
  fn_entry_state fn st /\ enters_block fn' st post' /\ active_inst fn' inst' post' ==>
  ?p inst post sg. enters_block fn st post /\
    current_lockstep_rel fn fn' A renamed H events p (inst,post) sg (inst',post')
Proof
  strip_tac >>
  `wf_function fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    fs[current_wf_phi_context_def] >>
  drule_all make_ssa_presort_entry_states >> strip_tac >>
  qpat_x_assum `post' = st` SUBST_ALL_TAC >>
  `?eb. entry_block fn = SOME eb` by
    (fs[fn_entry_state_def, fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
     Cases_on `fn.fn_blocks` >> gvs[]) >>
  drule_all current_phi_context_entry_cut >> strip_tac >>
  `st.vs_current_bb = eb.bb_label /\ st.vs_inst_idx = 0` by
    (Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_state_def, fn_entry_label_def, entry_block_def]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule current_phi_context_output_distinct >> simp[]) >>
  `0 < LENGTH eb.bb_instructions` by metis_tac[active_inst_at_lookup] >>
  `active_inst fn (EL 0 eb.bb_instructions) st` by
    (irule (iffRL active_inst_at_lookup) >>
     conj_tac >- fs[wf_function_def, fn_labels_def] >>
     qexists_tac `eb` >> simp[]) >>
  qexistsl_tac [`T`, `EL 0 eb.bb_instructions`, `st`, `FEMPTY`] >> simp[] >>
  `FEMPTY = current_cut_sg fn A renamed H events st.vs_current_bb st.vs_inst_idx` by gvs[] >>
  pop_assum SUBST1_TAC >> irule current_lockstep_paired_intro >> simp[] >>
  gvs[]
QED

Theorem make_ssa_presort_lockstep_sim:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  ctx_bisim C C' /\ fn_entry_label fn' = fn_entry_label fn /\ first_block_no_phi fn' ==>
  lockstep_sim L C C' fn fn' (make_ssa_pos fn fn')
    (current_lockstep_rel fn fn' A renamed H events)
Proof
  strip_tac >> rewrite_tac[lockstep_sim_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all current_lockstep_rel_boundary >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> irule make_ssa_presort_lockstep_entry >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> irule current_lockstep_unpaired_step >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> irule current_lockstep_paired_ok >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all (cj 2 current_lockstep_paired_steps) >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all (cj 3 current_lockstep_paired_steps) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> irule current_lockstep_invoke_return >> metis_tac[]
QED

Theorem make_ssa_presort_frame_lockstep:
  ctx_bisim C C' /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  current_structural_certificate s fn fn0 s' A H events /\
  fn_entry_label fn0 = fn_entry_label fn /\ first_block_no_phi fn0 ==>
  frame_lockstep L C C' fn fn0 (make_ssa_pos fn fn0)
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  drule_all make_ssa_presort_phi_context >> strip_tac >>
  rewrite_tac[frame_lockstep_def] >> conj_tac >- simp[] >>
  qexists_tac `current_lockstep_rel fn fn0 A renamed H events` >>
  irule make_ssa_presort_lockstep_sim >> metis_tac[]
QED
