Theory fmpStageFmpStepsRestorePosition
Ancestors
  venomPassDispatcher
  fmpStageRel fmpStageControlLayout fmpStepReclaim
  fmpStageFmpStepsRestoreIdle fmpAnalysisProps fmpLowerProps fmpLowerDefs
  fmpAnalysisDefs fmpReclaimDefs fmpStepLayout finite_map list venomInst
  fmpRestoreErase fmpRestoreEraseEntry fmpRestoreErasePlan fmpRestoreEraseShape
  callLayoutDefs indexedLists alist

Theorem fmp_scan_dalloca_needs:
  MEM inst insts /\ inst.inst_opcode = DALLOCA ==>
  (fmp_scan_insts insts).fi_needs_fmp
Proof
  Induct_on `insts` >> simp[fmp_scan_insts_def, fmp_info_bottom_def,
    fmp_info_join_def] >> rpt strip_tac >> gvs[fmp_opcode_needs_fmp_def] >>
  metis_tac[]
QED

Theorem fmp_restore_planned_needs:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  point IN FDOM (fmp_stage_plan infos ctx fn) ==>
  ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp
Proof
  strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ectx = strip_ctx_dalloca_restores ctx` >>
  Cases_on `analyze_fmp_reclaims infos ectx efn`
  >- fs[fmp_stage_plan_def, Abbr `efn`, Abbr `ectx`] >>
  rename1 `analyze_fmp_reclaims infos ectx efn = SOME plan` >>
  `?p target. FLOOKUP plan p = SOME target` by
    (spose_not_then assume_tac >>
     `!p. FLOOKUP plan p = NONE` by (gen_tac >> Cases_on `FLOOKUP plan p` >> fs[] >> metis_tac[]) >>
     fs[fmp_stage_plan_def, Abbr `ectx`, Abbr `efn`, FDOM_alist_to_fmap, MEM_MAP,
        MEM_FLAT, MEM_MAPi] >>
     gvs[AllCaseEqs(), MEM_FLAT, MEM_MAP]) >>
  drule_all analyze_fmp_reclaims_output >> strip_tac >>
  `(fmp_direct_info efn).fi_needs_fmp` by
    (simp[fmp_direct_info_def] >> metis_tac[fmp_scan_dalloca_needs]) >>
  `analyze_fmp_context ectx = SOME infos /\
   lookup_function fn.fn_name ctx.ctx_functions = SOME fn` by
    fs[fmp_stage_lowered_def, Abbr `ectx`] >>
  `MEM efn ectx.ctx_functions` by
    (simp[Abbr `ectx`, Abbr `efn`, MEM_MAP, strip_ctx_dalloca_restores_def] >>
     qexists_tac `fn` >> simp[] >> metis_tac[lookup_function_MEM]) >>
  `efn.fn_name = fn.fn_name /\ efn.fn_fmp_signature = NONE` by
    simp[Abbr `efn`, strip_dalloca_restores_def] >>
  `?info. FLOOKUP infos efn.fn_name = SOME info` by
    (irule analyze_fmp_context_coverage >> metis_tac[]) >>
  drule_all analyze_fmp_context_unsealed_direct_fields >> strip_tac >>
  qexists_tac `info` >> metis_tac[]
QED

Theorem fmp_restore_planned_position:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) ==>
  ?rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
          ~(lbl = rl /\ idx < rp)
Proof
  strip_tac >> drule_all fmp_restore_planned_needs >> strip_tac >>
  drule fmp_control_rewrite >> disch_then (qspec_then `info` mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  `wf_function (strip_dalloca_restores fn)` by
    fs[analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  drule_all fmp_checked_split_raw_entry >> strip_tac >>
  `~fn_is_context_entry ctx fn ==> oldpc <> NONE` by
    gvs[fmp_make_root_layout_def, AllCaseEqs()] >>
  qmatch_asmsub_rename_tac `fn.fn_blocks = entry::bbs` >>
  `fmp_stage_root infos ctx fn =
    SOME (entry.bb_label, LENGTH users + LENGTH (OPTION_TO_LIST oldpc))` by
    (simp[fmp_stage_root_def] >> Cases_on `oldpc` >> gs[OPTION_TO_LIST_def, arithmeticTheory.ADD1]) >>
  qexistsl_tac [`entry.bb_label`, `LENGTH users + LENGTH (OPTION_TO_LIST oldpc)`] >>
  simp[] >> strip_tac >> gvs[] >> CCONTR_TAC >> fs[] >>
  `?ebr. (strip_dalloca_restores fn).fn_blocks =
     (entry with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) entry.bb_instructions)::ebr` by
    simp[strip_dalloca_restores_def] >>
  `!j. j < LENGTH users + LENGTH (OPTION_TO_LIST oldpc) ==>
       FLOOKUP plan (entry.bb_label,j) = NONE` by
    (qpat_assum `analyze_fmp_reclaims _ _ _ = SOME plan` (fn analysis =>
       qpat_assum `split_fmp_entry (strip_dalloca_restores fn) = _` (fn layout =>
         qpat_assum `(strip_dalloca_restores fn).fn_blocks = _::_`
           (mp_tac o MATCH_MP fmp_control_prefix_plan_absent o CONJ analysis o CONJ layout))) >>
     simp[]) >>
  `fmp_erased_index bb.bb_instructions idx <= idx` by
    (simp[fmp_erased_index_def] >>
     irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `LENGTH (TAKE idx bb.bb_instructions)` >>
     simp[rich_listTheory.LENGTH_FILTER_LEQ, LENGTH_TAKE_EQ]) >>
  `fmp_erased_index bb.bb_instructions idx < LENGTH users + LENGTH (OPTION_TO_LIST oldpc)` by
    decide_tac >>
  `lookup_block entry.bb_label fn.fn_blocks = SOME bb` by fs[] >>
  drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `idx` mp_tac) >>
  simp[flookup_thm]
QED

Theorem fmp_restore_planned_target:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  df_at NONE states bb.bb_label (fmp_erased_index bb.bb_instructions k) = SOME st /\
  FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,k) = SOME target ==>
  fmp_pop_target (FST (fmp_pop_at infos (strip_dalloca_restores fn)
    (liveness_analyze (strip_dalloca_restores fn)) env
    (bb.bb_label,fmp_erased_index bb.bb_instructions k)
    (EL k bb.bb_instructions) st)) = SOME target
Proof
  strip_tac >> drule_all fmp_restore_idle_plan >>
  Cases_on `(EL k bb.bb_instructions).inst_opcode = SETFMP` >> simp[] >> strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions k` >>
  `MEM ebb efn.fn_blocks /\ ebb.bb_label = bb.bb_label` by
    (simp[Abbr `efn`, Abbr `ebb`, strip_dalloca_restores_def, MEM_MAP] >>
     qexists_tac `bb` >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) efn.fn_blocks)` by
    fs[Abbr `efn`, GSYM fn_labels_def] >>
  `eidx < LENGTH ebb.bb_instructions /\
   EL eidx ebb.bb_instructions = EL k bb.bb_instructions` by
    simp[Abbr `ebb`, Abbr `eidx`, fmp_erased_index_insts] >>
  drule_all fmpLowerReclaimPlanTheory.fmp_candidate_plan_lookup >>
  disch_then (qspecl_then [`states`, `infos`, `strip_ctx_dalloca_restores ctx`] mp_tac) >>
  Cases_on `fmp_pop_at infos efn (liveness_analyze efn) env
    (bb.bb_label,eidx) (EL k bb.bb_instructions) st` >>
  simp[fmp_reclaim_step_def]
QED
