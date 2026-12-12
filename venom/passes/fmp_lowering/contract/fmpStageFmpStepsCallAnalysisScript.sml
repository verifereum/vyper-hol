Theory fmpStageFmpStepsCallAnalysis
Ancestors
  fmpStageRel fmpStageControl fmpStageControlLayout fmpStageReclaimFresh fmpRestoreEraseShape
  fmpRestoreErase fmpLowerDefs fmpReclaimDefs fmpLowerReclaimPlan fmpStepLayout
  venomInst venomWf list finite_map

Theorem fmp_call_pending_root:
  fmp_stage_lowered infos ctx runner fn fn' /\
  ~fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
  ?users pc tail bb rest plan states env.
    split_fmp_entry fn = SOME (FmpEntryLayout users pc tail) /\
    fn.fn_blocks = bb::rest /\ rl = bb.bb_label /\ rp = SUC (LENGTH users) /\
    analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
      (strip_dalloca_restores fn) = SOME plan /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env
Proof
  strip_tac >>
  qpat_assum `fmp_stage_root _ _ _ = SOME _`
    (strip_assume_tac o SRULE [fmp_stage_root_def, AllCaseEqs()]) >>
  Cases_on `FLOOKUP infos fn.fn_name` >> fs[] >>
  drule fmp_control_rewrite >> disch_then (qspec_then `x` mp_tac) >>
  simp[] >> strip_tac >>
  drule_all fmp_root_retpc >> strip_tac >>
  drule analyze_fmp_reclaims_candidate >> strip_tac >>
  `?env. fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env` by
    gvs[fmp_reclaim_states_def, AllCaseEqs()] >>
  Cases_on `retpc` >> gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >> metis_tac[]
QED

Theorem fmp_call_initial_analysis:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn /\
  ~fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
  0 < rp /\ fn_entry_label fn = SOME rl /\
  ?env states st.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    df_at NONE states rl 0 = SOME st /\ st.frs_stack = []
Proof
  strip_tac >> drule_all fmp_call_pending_root >> strip_tac >> gvs[] >>
  `wf_function (strip_dalloca_restores fn)` by
    simp[fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `entry_block (strip_dalloca_restores fn) = SOME
        (bb with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions)` by
    simp[entry_block_def, fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  drule_all reclaim_fresh_entry >> strip_tac >>
  fs[fn_entry_label_def, entry_block_def] >> metis_tac[]
QED
