Theory fmpStageFmpStepsDallocaMarkFresh
Ancestors
  fmpStageReclaimSound fmpStageFmpStepsRetpcErasedLive fmpSourceErasedPoint
  fmpRestoreErase fmpRestoreEraseShape fmpRestoreEraseProps
  fmpStepStack fmpStepAnalysis fmpStepSupply
  o1PassContract contextCodegenRel passSimulationProofs
  cfgWf venomWf venomExecProofs venomInst rich_list list

Theorem fmp_dalloca_retained_marks_fresh[local]:
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = DALLOCA /\
  (EL k bb.bb_instructions).inst_outputs = [out] /\
  df_at NONE states bb.bb_label k = SOME st /\
  MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos fn live env
    (bb.bb_label,k) (EL k bb.bb_instructions) st) /\
  EVERY (\v. ~MEM v (fn_ir_vars fn)) fresh ==>
  EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions)) (fresh ++ [out])
Proof
  strip_tac >>
  drule_all fmp_stage_out_not_kept >> strip_tac >>
  drule_all fmp_reclaim_states_stack >> strip_tac >>
  `EVERY (\v. v <> out) st.frs_stack` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule fmp_pop_at_every >> strip_tac >>
  `EVERY (fmp_dalloca_output fn) (SND (fmp_pop_at infos fn live env
    (bb.bb_label,k) (EL k bb.bb_instructions) st))` by
    (irule (cj 2 fmp_pop_at_every) >> simp[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  `fmp_dalloca_output fn v` by metis_tac[] >>
  gvs[fmp_dalloca_output_def, irSupplyTheory.fn_ir_vars_member, venomInstTheory.fn_insts_def,
      fn_insts_blocks_MEM, MEM_FLAT, MEM_MAP] >> metis_tac[]
QED

Theorem fmp_dalloca_erased_retained_marks_fresh:
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  active_inst fn inst s /\ inst.inst_opcode = DALLOCA /\
  inst.inst_outputs = [out] /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states s.vs_current_bb
    (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
  MAP (\r. r.fr_mark) regions =
    SND (fmp_pop_at infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env
      (s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx) inst st) /\
  EVERY (\v. ~MEM v (fn_ir_vars fn)) fresh ==>
  EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions)) (fresh ++ [out])
Proof
  strip_tac >>
  drule_all fmp_source_erased_active >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    simp[fmp_strip_wf_function] >>
  `ssa_form (strip_dalloca_restores fn)` by
    (irule ssa_form_sublist >> qexists_tac `fn` >>
     simp[strip_dalloca_restores_insts, FILTER_sublist]) >>
  `all_reachable (strip_dalloca_restores fn)` by
    (qpat_assum `wf_function fn` (fn wf =>
       qpat_assum `all_reachable fn` mp_tac >>
       PURE_REWRITE_TAC [all_reachable_def, fn_reachable_def,
                         fmp_strip_entry_label, MATCH_MP fmp_strip_cfg wf]) >>
     simp[NoAsms, strip_dalloca_restores_def, MEM_MAP, PULL_EXISTS]) >>
  `MEM eb (strip_dalloca_restores fn).fn_blocks /\ eb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  `inst.inst_opcode <> SETFMP` by simp[] >>
  `fmp_erased_index bb.bb_instructions s.vs_inst_idx < LENGTH eb.bb_instructions /\
    EL (fmp_erased_index bb.bb_instructions s.vs_inst_idx) eb.bb_instructions = inst` by
    (qpat_assum `inst.inst_opcode <> SETFMP ==> _` drule >> disch_then ACCEPT_TAC) >>
  `EVERY (\v. ~MEM v (fn_ir_vars (strip_dalloca_restores fn))) fresh` by
    (qpat_assum `EVERY (\v. ~MEM v (fn_ir_vars fn)) fresh` mp_tac >>
     simp[NoAsms, EVERY_MEM] >> metis_tac[fmp_strip_ir_vars_subset]) >>
  mp_tac (Q.INST [`fn` |-> `strip_dalloca_restores fn`,
    `bb` |-> `eb`, `k` |-> `fmp_erased_index bb.bb_instructions s.vs_inst_idx`,
    `live` |-> `liveness_analyze (strip_dalloca_restores fn)`]
    fmp_dalloca_retained_marks_fresh) >>
  map_every (fn tm => qpat_assum tm (pure_rewrite_tac o single))
    [`eb.bb_label = s.vs_current_bb`,
     `EL (fmp_erased_index bb.bb_instructions s.vs_inst_idx) eb.bb_instructions = inst`] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
