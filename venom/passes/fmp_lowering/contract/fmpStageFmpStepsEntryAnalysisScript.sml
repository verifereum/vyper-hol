Theory fmpStageFmpStepsEntryAnalysis
Ancestors
  fmpStageRel fmpStageReclaimFresh fmpReclaimProps fmpLowerDefs
  fmpRestoreErase fmpRestoreEraseShape fmpLowerReclaimPlan
  venomPassDispatcher
  fmpReclaimDefs venomInst

Triviality fmp_stage_root_reclaim_plan:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) ==>
  ?plan. analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
           (strip_dalloca_restores fn) = SOME plan
Proof
  strip_tac >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    gvs[fmp_stage_root_def, strip_dalloca_restores_def, AllCaseEqs()] >>
  qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
  simp[fmp_stage_lowered_def, fmp_lower_function_with_info_def] >>
  Cases_on `analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
              (strip_dalloca_restores fn)` >>
  simp[AllCaseEqs()]
QED

Theorem fmp_stage_root_analyses:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (lbl,rp) ==>
  ?env states.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states
Proof
  strip_tac >> drule_all fmp_stage_root_reclaim_plan >> strip_tac >>
  drule analyze_fmp_reclaims_candidate >> strip_tac >>
  metis_tac[fmp_reclaim_states_has_bases]
QED

Theorem fmp_stage_entry_analysis:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_root infos ctx fn = SOME (lbl,0) /\
  wf_function fn /\ fn_entry_label fn = SOME lbl ==>
  ?env states st.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    df_at NONE states lbl 0 = SOME st /\ st.frs_stack = []
Proof
  strip_tac >> drule_all fmp_stage_root_analyses >> strip_tac >>
  drule_all fmp_stage_root_reclaim_plan >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    gvs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `?ebb. entry_block (strip_dalloca_restores fn) = SOME ebb /\
         ebb.bb_label = lbl` by
    metis_tac[fmp_strip_entry_label, fn_entry_label_def, optionTheory.OPTION_MAP_EQ_SOME] >>
  drule_all reclaim_fresh_entry >> strip_tac >> metis_tac[]
QED
