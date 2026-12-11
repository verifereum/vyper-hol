Theory fmpStageFmpStepsDallocaFrame
Ancestors
  fmpStageControl fmpStageOpBase fmpStageReclaimSound fmpStageRel fmpStageRelWithMarks
  fmpLowerReclaimPlan fmpLowerSequenceExec fmpLedgerProps fmpAliasProps
  fmpReclaimDefs fmpAnalysisDefs venomState finite_map words list
  fmpStageFmpStepsDallocaData fmpStageFmpStepsDallocaLedger
  fmpStageFmpStepsRetpcErasedLive fmpSourceErasedPoint fmpStageFmpStepsLive
  livenessDefs venomWf fmpStageDallocaInput fmpRestoreEraseShape fmpRestoreErase
  fmpRestoreEraseProps

Triviality fmp_dalloca_frame_at_core:
 wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
 MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
 fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\ active_inst fn inst s /\
 (!v b z. MEM v (live_vars_at live s.vs_current_bb eidx) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp) /\
 inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
 step_inst k C inst s = OK s1 /\
 (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
 fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
 fmp_stage_lowered infos ctx runner fn fn' /\
 fmp_stage_root infos ctx fn = SOME (rl,rp) /\
 ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
 lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
 erased = strip_dalloca_restores fn /\
 eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
 live = liveness_analyze erased /\
 fmp_base_analyze (fn_insts erased) = SOME env /\
 fmp_reclaim_states infos erased = SOME states /\
 df_at NONE states s.vs_current_bb eidx = SOME st /\
 MAP (\r. r.fr_mark) regions =
   SND (fmp_pop_at infos erased live env (s.vs_current_bb,eidx) inst st) /\
 fmp_ledger_ok (fn_insts fn) env t lo regions /\
 EVERY (\r. elo <= r.fr_lo) regions /\
 fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
   (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
 ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
 EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
 EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
   [plus31;mask;aligned;runner;out] /\
 w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
 s1 = update_var out s.vs_fmp
   (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
 t1 = (update_var runner (n2w (lo+z))
   (update_var out (n2w lo)
    (update_var aligned a (update_var mask m (update_var plus31 p t)))))
   with vs_inst_idx := j /\
 j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
   (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
   (SUC s.vs_inst_idx) /\
 sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
 (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm1 fmp0 raw0 eb elo (lo+z) F fn fn' PG
   (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
   (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  Cases_on `marked` >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  (strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
     simp[venomInstTheory.fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   inst = EL s.vs_inst_idx bb.bb_instructions` by
    (fs[contextCodegenRelTheory.active_inst_def] >>
     imp_res_tac venomExecProofsTheory.wf_lookup_block >> gvs[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[venomWfTheory.wf_function_def, venomInstTheory.fn_labels_def] >>
  FIRST [qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM]),
         qpat_x_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o SRULE [fmp_frame_rel_with_marks_def, LET_THM])] >>
  `!k v. FLOOKUP sm k = SOME v ==> FLOOKUP sm1 k = SOME v` by
    (qx_gen_tac `key` >> qx_gen_tac `value` >>
     PairCases_on `key` >> PairCases_on `value` >> strip_tac >>
     Cases_on `z=0` >> gvs[] >> simp[FLOOKUP_UPDATE] >>
     IF_CASES_TAC >> gvs[fmp_sites_ok_def] >>
     qpat_x_assum `!b z c id. FLOOKUP sm _ = _ ==> 0 < z /\ _` drule >>
     simp[] >> decide_tac) >>
  `w2n s1.vs_fmp = w2n s.vs_fmp + z` by
    simp[update_var_def, wordsTheory.w2n_n2w] >>
  qpat_x_assum `erased = strip_dalloca_restores fn` SUBST_ALL_TAC >>
  qpat_x_assum `eidx = fmp_erased_index _ _` SUBST_ALL_TAC >>
  qpat_x_assum `live = liveness_analyze _` SUBST_ALL_TAC >>
  drule_all fmp_dalloca_ledger_step_at >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  `EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned] /\
   ~MEM runner (fn_ir_vars fn)` by fs[] >>
  `inst.inst_opcode <> SETFMP` by simp[] >>
  qabbrev_tac `live = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)` >>
  qabbrev_tac `live' = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx))` >>
  `!v. MEM v live' /\ ~MEM v inst.inst_outputs ==> MEM v live` by
    (rpt strip_tac >> fs[Abbr `live`, Abbr `live'`] >>
     mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `inst`,
       `s` |-> `s`, `bb` |-> `bb`, `v` |-> `v`] fmp_kept_erased_live_back) >>
     fs[]) >>
  `!v. MEM v live' /\ v <> out ==> MEM v live` by fs[] >>
  `!v. MEM v live' ==> MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> fs[Abbr `live'`] >>
     drule fmp_live_ir_vars >> metis_tac[fmp_strip_ir_vars_subset]) >>
  `fmp_env_rel sm fn live G tn.t_var s t` by gvs[Abbr `live`] >>
  drule_all fmp_dalloca_env_updates_at >> strip_tac >>
  qunabbrev_tac `live'` >> qunabbrev_tac `live` >>
  drule_all fmp_dalloca_params_updates >> strip_tac >>
  `MEM inst (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> qexists `bb` >>
     simp[] >> metis_tac[EL_MEM]) >>
  `!xs co vr. fmp_stage_lowered xs co vr fn fn' ==>
     ?l p. fmp_stage_root xs co fn = SOME (l,p)` by
    (rpt strip_tac >>
     drule_all fmp_dalloca_lowered_needs >> strip_tac >>
     drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_root_exists >> simp[]) >>
  `!xs co vr. fmp_stage_lowered xs co vr fn fn' ==>
     fmp_stage_roots xs co fn <> [] /\
     ~fmp_stage_before_root xs co fn s.vs_current_bb s.vs_inst_idx /\
     ~fmp_stage_before_root xs co fn s.vs_current_bb (SUC s.vs_inst_idx)` by
    (rpt gen_tac >> disch_tac >>
     `?l p. fmp_stage_root xs co fn = SOME (l,p)` by metis_tac[] >>
     `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = DALLOCA` by gvs[] >>
     Cases_on `fn_is_context_entry co fn`
     >- (`MEM bb (fmp_entry_touch_blocks xs fn)` by
           (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
            conj_tac >- gvs[] >> qexists `inst` >>
            gvs[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def, EL_MEM]) >>
         `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
            [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
         `fmp_stage_roots xs co fn <> [] /\
          fmp_stage_entry_phase xs co fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
           (drule_all (Q.INST [`infos` |-> `xs`, `ctx` |-> `co`, `runner` |-> `vr`]
              fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_touch_locked) >> simp[]) >>
         `!lbl idx. fmp_stage_entry_phase xs co fn lbl idx = FmpAfterUse ==>
            fmp_stage_entry_phase xs co fn lbl (SUC idx) = FmpAfterUse` by
           (rpt (pop_assum kall_tac) >> rpt gen_tac >>
            simp[fmp_stage_entry_phase_def, fmpEntryRootPhaseTheory.fmp_entry_phase_def] >>
            Cases_on `MEM lbl (fmp_entry_after_use xs (strip_dalloca_restores fn))` >> simp[] >>
            Cases_on `fmp_stage_root_at xs co fn lbl` >> simp[] >>
            rename1 `fmp_stage_root_at xs co fn lbl = SOME root` >>
            PairCases_on `root` >> simp[] >>
            Cases_on `root1 <= idx` >> simp[] >>
            `root1 <= SUC idx` by decide_tac >> simp[]) >>
         qpat_assum `!lbl idx. fmp_stage_entry_phase xs co fn _ _ = _ ==> _`
           (drule_then assume_tac) >>
         simp[fmp_stage_before_root_def]) >>
     simp[fmp_stage_roots_def, fmp_stage_before_root_def, fmp_stage_root_at_def,
          alistTheory.ALOOKUP_def] >>
     Cases_on `s.vs_current_bb = l` >> gvs[] >>
     `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
        [PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
     drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_past_root >> decide_tac) >>
  `!xs co vr. fmp_stage_lowered xs co vr fn fn' ==>
     ?l p labels. fmp_stage_root xs co fn = SOME (l,p) /\
       (fn_is_context_entry co fn ==>
          fmp_entry_root_blocks xs (strip_dalloca_restores fn) = SOME labels /\
          FILTER (\b. MEM b.bb_label labels) fn.fn_blocks <> [])` by
    (rpt gen_tac >> disch_tac >>
     `?l p. fmp_stage_root xs co fn = SOME (l,p)` by metis_tac[] >>
     rename1 `fmp_stage_root xs co fn = SOME (root_lbl,root_idx)` >>
     reverse (Cases_on `fn_is_context_entry co fn`)
     >- (qexistsl [`root_lbl`, `root_idx`, `[]`] >> simp[]) >>
     `IS_SOME (fmp_stage_root xs co fn)` by simp[] >>
     `?labels. fmp_entry_root_blocks xs (strip_dalloca_restores fn) = SOME labels` by
       metis_tac[fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_roots_defined] >>
     qexistsl [`root_lbl`, `root_idx`, `labels`] >> simp[] >>
     `!P. FILTER P (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre <> [] ==>
          ?lbl. MEM lbl (FILTER P (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre) /\
                MEM lbl (fn_labels fn)` by
       (qx_gen_tac `pred` >> strip_tac >>
        qexists `HD (FILTER pred (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre)` >>
        conj_asm1_tac >- simp[rich_listTheory.HEAD_MEM] >>
        mp_tac (Q.SPECL [`strip_dalloca_restores fn`,
                `HD (FILTER pred (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre)`]
          dfAnalyzePropsTheory.cfg_dfs_pre_subset_fn_labels) >>
        fs[MEM_FILTER, fmp_strip_wf_function]) >>
     `?lbl. MEM lbl labels /\ MEM lbl (fn_labels fn)` by
       (Cases_on `(strip_dalloca_restores fn).fn_blocks` >>
        qpat_x_assum `fmp_entry_root_blocks xs (strip_dalloca_restores fn) = SOME labels` mp_tac >>
        simp[fmpLowerDefsTheory.fmp_entry_root_blocks_def, AllCaseEqs()] >>
        strip_tac >> gvs[]
        >- (once_rewrite_tac[GSYM fmp_strip_fn_labels] >>
            pure_rewrite_tac[venomInstTheory.fn_labels_def] >>
            qpat_assum `(strip_dalloca_restores fn).fn_blocks = _` SUBST1_TAC >>
            simp[]) >>
        qpat_assum `!P. FILTER P _ <> [] ==> _` irule >> simp[]) >>
     fs[venomInstTheory.fn_labels_def, MEM_MAP, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  (* The common lowered function fixes its entry convention and runner. *)
  `fn_is_context_entry ctx fn = fn_is_context_entry ctx' fn /\ runner = runner'` by
    (`?l p labels. fmp_stage_root infos ctx fn = SOME (l,p) /\
        (fn_is_context_entry ctx fn ==> fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
          FILTER (\b. MEM b.bb_label labels) fn.fn_blocks <> [])` by metis_tac[] >>
     `?l' p' labels'. fmp_stage_root infos' ctx' fn = SOME (l',p') /\
        (fn_is_context_entry ctx' fn ==> fmp_entry_root_blocks infos' (strip_dalloca_restores fn) = SOME labels' /\
          FILTER (\b. MEM b.bb_label labels') fn.fn_blocks <> [])` by metis_tac[] >>
     qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
       (mp_then Any mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
     qpat_assum `fmp_stage_lowered infos' ctx' runner' fn fn'`
       (mp_then Any mp_tac fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >>
     simp[] >>
     Cases_on `fn_is_context_entry ctx fn` >> Cases_on `fn_is_context_entry ctx' fn` >>
     gvs[MAP_EQ_CONS] >>
     Cases_on `FILTER (\b. MEM b.bb_label labels) fn.fn_blocks` >>
     Cases_on `FILTER (\b. MEM b.bb_label labels') fn.fn_blocks` >> gvs[]) >>
  `fn_inst_ids_distinct fn'` by
    (qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
       (strip_assume_tac o SRULE [fmp_stage_lowered_def, LET_THM]) >>
     `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
        (strip_dalloca_restores fn) = SOME (fn',sp')` by
       simp[fmpLowerDefsTheory.fmp_lower_function_def] >>
     drule fmp_strip_supply_covers >> strip_tac >>
     `fn_inst_ids_distinct (strip_dalloca_restores fn)` by
       metis_tac[venomWfTheory.wf_function_def, fmp_strip_fn_ids_distinct] >>
     simp[venomWfTheory.fn_inst_ids_distinct_def] >>
     irule fmpStepLayoutTheory.fmp_lower_function_ids_distinct >>
     goal_assum (drule_at Any) >>
     fs[venomWfTheory.fn_inst_ids_distinct_def,
        venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        irSupplyTheory.fn_ir_inst_ids_def, irSupplyTheory.block_ir_inst_ids_def,
        EVERY_FLAT, EVERY_MAP]) >>
  (* Match lowered INVOKEs by identifier and recover the two ABI flags
     from the operand and output counts, not from equality of info maps. *)
  `!xs co vr i. fmp_stage_lowered xs co vr fn fn' /\ MEM i (fn_insts fn) /\
                 i.inst_opcode = INVOKE ==>
      ?i'. MEM i' (fn_insts fn') /\ i'.inst_id = i.inst_id /\
        LENGTH i'.inst_operands = LENGTH i.inst_operands +
          (if (case fmp_callee_info xs i of SOME c => c.fi_needs_fmp | NONE => F) then 1 else 0) /\
        LENGTH i'.inst_outputs = LENGTH i.inst_outputs +
          (if (case fmp_callee_info xs i of SOME c => c.fi_publishes_fmp | NONE => F) then 1 else 0)` by
    (rpt strip_tac >>
     `?l p. fmp_stage_root xs co fn = SOME (l,p)` by metis_tac[] >>
     `?b n. lookup_block b.bb_label fn.fn_blocks = SOME b /\
           n < LENGTH b.bb_instructions /\ EL n b.bb_instructions = i` by
       (qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
        simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> strip_tac >>
        rename1 `MEM i b.bb_instructions` >>
        qpat_x_assum `MEM i b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
        rename1 `ix < LENGTH b.bb_instructions` >>
        qexistsl [`b`, `ix`] >> simp[] >>
        irule venomExecProofsTheory.MEM_lookup_block >>
        fs[venomWfTheory.wf_function_def, venomInstTheory.fn_labels_def]) >>
     rename1 `EL ix b.bb_instructions = i` >>
     `(EL ix b.bb_instructions).inst_opcode = INVOKE` by gvs[] >>
     qpat_assum `fmp_stage_lowered xs co vr fn fn'`
       (mp_then Any mp_tac fmpStageFmpStepsInvokePositionTheory.fmp_stage_invoke_at) >>
     disch_then (drule_at Any) >> simp[] >>
     disch_then (qspec_then `b.bb_label` mp_tac) >> simp[] >> strip_tac >>
     qmatch_asmsub_abbrev_tac `fmp_lower_inst xs (strip_ctx_dalloca_restores co) vr _ _ = SOME ([EL at ys],_)` >>
     rename1 `lookup_block b.bb_label fn'.fn_blocks = SOME b'` >>
     qpat_assum `fmp_lower_inst xs (strip_ctx_dalloca_restores co) vr _ _ = SOME _`
       (mp_then Any mp_tac fmpStageFmpStepsInvokePositionTheory.fmp_lower_invoke_inst) >>
     simp[] >> strip_tac >>
     drule fmpLowerDefsTheory.fmp_resolve_invoke_some >> strip_tac >>
     `at < LENGTH ys` by gvs[Abbr `at`, Abbr `ys`] >>
     `MEM (EL at ys) b'.bb_instructions` by
       (qpat_x_assum `Abbrev (ys = _)` (SUBST_ALL_TAC o SRULE [markerTheory.Abbrev_def]) >>
        irule EL_MEM >> simp[]) >>
     qexists `EL at ys` >>
     conj_tac >- (pure_rewrite_tac[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> qexists `b'` >>
                  simp[] >> irule venomExecProofsTheory.lookup_block_MEM >>
                  goal_assum (drule_at Any)) >>
     gvs[fmpReclaimDefsTheory.fmp_callee_info_def, fmpAnalysisDefsTheory.fmp_invoke_target_def] >>
     rpt (IF_CASES_TAC >> gvs[])) >>
  `!xs i j. ALL_DISTINCT (MAP (\x:instruction. x.inst_id) xs) /\
              MEM i xs /\ MEM j xs /\ i.inst_id = j.inst_id ==> i = j` by
    (rpt (pop_assum kall_tac) >> Induct >> simp[] >>
     simp[MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn'))` by
    (`!bs. MAP (\i. i.inst_id) (fn_insts_blocks bs) =
         FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) bs)` by
       (Induct >> simp[venomInstTheory.fn_insts_blocks_def]) >>
     fs[venomWfTheory.fn_inst_ids_distinct_def, venomInstTheory.fn_insts_def]) >>
  `!i. MEM i (fn_insts fn) ==>
     (case fmp_callee_info infos i of SOME c => c.fi_needs_fmp | NONE => F) =
     (case fmp_callee_info infos' i of SOME c => c.fi_needs_fmp | NONE => F) /\
     (case fmp_callee_info infos i of SOME c => c.fi_publishes_fmp | NONE => F) =
     (case fmp_callee_info infos' i of SOME c => c.fi_publishes_fmp | NONE => F)` by
    (gen_tac >> disch_tac >>
     Cases_on `i.inst_opcode = INVOKE`
     >- (qpat_assum `!xs co vr i. _ ==> ?j. _`
           (qspecl_then [`infos`, `ctx`, `runner`, `i`] mp_tac) >> simp[] >>
         disch_then (qx_choose_then `i1` strip_assume_tac) >>
         qpat_assum `!xs co vr i. _ ==> ?j. _`
           (qspecl_then [`infos'`, `ctx'`, `runner'`, `i`] mp_tac) >> simp[] >>
         disch_then (qx_choose_then `i2` strip_assume_tac) >>
         `i1 = i2` by
           (qpat_assum `!xs i j. ALL_DISTINCT _ /\ _ ==> _`
              (qspecl_then [`fn_insts fn'`, `i1`, `i2`] mp_tac) >> simp[]) >>
         `!a b:num. !p q. a = b + (if p then 1 else 0) /\
                           a = b + (if q then 1 else 0) ==> (p <=> q)` by
           (rpt (pop_assum kall_tac) >> gen_tac >> gen_tac >> Cases >> Cases >> simp[]) >>
         conj_tac >-
           (first_x_assum irule >> qexistsl [`LENGTH i1.inst_operands`, `LENGTH i.inst_operands`] >> gvs[]) >>
         first_x_assum irule >> qexistsl [`LENGTH i1.inst_outputs`, `LENGTH i.inst_outputs`] >> gvs[]) >>
     simp[fmpReclaimDefsTheory.fmp_callee_info_def, fmpAnalysisDefsTheory.fmp_invoke_target_def]) >>
  (* Root placement and reclamation use only the two ABI flags observed above. *)
  qabbrev_tac `erased = strip_dalloca_restores fn` >>
  `fmp_entry_touch_blocks infos erased = fmp_entry_touch_blocks infos' erased` by
    (`!bs. (!b. MEM b bs ==> MEM b erased.fn_blocks) ==>
       FILTER (\b. MEM b.bb_label (cfg_analyze erased).cfg_dfs_pre /\
         EXISTS (\i. fmp_opcode_needs_fmp i.inst_opcode \/
           case fmp_callee_info infos i of SOME c => c.fi_needs_fmp | NONE => F) b.bb_instructions) bs =
       FILTER (\b. MEM b.bb_label (cfg_analyze erased).cfg_dfs_pre /\
         EXISTS (\i. fmp_opcode_needs_fmp i.inst_opcode \/
           case fmp_callee_info infos' i of SOME c => c.fi_needs_fmp | NONE => F) b.bb_instructions) bs` by
       (Induct >> simp[] >> gen_tac >> strip_tac >>
        `MEM h erased.fn_blocks` by simp[] >>
        `!i. MEM i h.bb_instructions ==> MEM i (fn_insts erased)` by
          (simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> rpt strip_tac >> qexists `h` >> simp[]) >>
        `EXISTS (\i. fmp_opcode_needs_fmp i.inst_opcode \/
             case fmp_callee_info infos i of SOME c => c.fi_needs_fmp | NONE => F) h.bb_instructions =
         EXISTS (\i. fmp_opcode_needs_fmp i.inst_opcode \/
             case fmp_callee_info infos' i of SOME c => c.fi_needs_fmp | NONE => F) h.bb_instructions` by
           (irule EXISTS_CONG >> simp[] >> fs[Abbr `erased`, strip_dalloca_restores_insts, MEM_FILTER] >> metis_tac[]) >>
        simp[]) >>
     qpat_assum `!bs. _ ==> FILTER _ _ = FILTER _ _`
       (qspec_then `erased.fn_blocks` mp_tac) >> simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def]) >>
  `fn_is_context_entry ctx fn ==> fmp_stage_roots infos ctx fn = fmp_stage_roots infos' ctx' fn` by
    (strip_tac >>
     `fn_is_context_entry ctx' fn` by metis_tac[] >>
     `?l p. fmp_stage_root infos' ctx' fn = SOME (l,p)` by metis_tac[] >>
     `fmp_stage_root infos ctx fn = fmp_stage_root infos' ctx' fn` by
       (qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
        qpat_x_assum `fmp_stage_root infos' ctx' fn = SOME _` mp_tac >>
        simp[fmp_stage_root_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
     `fmp_entry_root_blocks infos erased = fmp_entry_root_blocks infos' erased` by
       (irule fmpEntryRootPhaseTheory.fmp_entry_roots_same_touch >> first_assum ACCEPT_TAC) >>
     simp[fmp_stage_roots_def, Abbr `erased`]) >>
  `!i p live en st. MEM i (fn_insts erased) ==>
       fmp_pop_at infos erased live en p i st = fmp_pop_at infos' erased live en p i st /\
       fmp_transfer infos erased live en p i (SOME st) =
       fmp_transfer infos' erased live en p i (SOME st)` by
    (rpt gen_tac >> disch_tac >>
     `MEM i (fn_insts fn)` by
       fs[Abbr `erased`, strip_dalloca_restores_insts, MEM_FILTER] >>
     qpat_assum `!i. MEM i (fn_insts fn) ==> _ /\ _`
       (drule_then strip_assume_tac) >>
     simp[fmpReclaimDefsTheory.fmp_transfer_def, fmpReclaimDefsTheory.fmp_reclaim_step_def,
          fmpReclaimDefsTheory.fmp_apply_effect_def, fmpReclaimDefsTheory.fmp_clears_marks_def,
          fmpReclaimDefsTheory.fmp_pop_at_def, fmpReclaimDefsTheory.fmp_is_reclaim_point_def]) >>
  `!i p live en a. MEM i (fn_insts erased) ==>
       fmp_transfer infos erased live en p i a = fmp_transfer infos' erased live en p i a` by
    (map_every qx_gen_tac [`ix`, `point`, `live_at`, `en`, `incoming`] >>
     disch_tac >> Cases_on `incoming`
     >- simp[fmpReclaimDefsTheory.fmp_transfer_def, fmpReclaimDefsTheory.fmp_reclaim_step_def] >>
     metis_tac[]) >>
  `fmp_reclaim_states infos erased = fmp_reclaim_states infos' erased` by
    (`!xs lbl k st m live en. (!i. MEM i xs ==> MEM i (fn_insts erased)) ==>
        fmp_fold_forward (fmp_transfer infos erased live en) lbl xs k st m =
        fmp_fold_forward (fmp_transfer infos' erased live en) lbl xs k st m` by
       (Induct >> simp[fmpReclaimDefsTheory.fmp_fold_forward_def] >>
        rpt gen_tac >> strip_tac >>
        `MEM h (fn_insts erased)` by metis_tac[] >> simp[]) >>
     `!en live entry cfg st lbl.
        fmp_fold_at (fmp_transfer infos erased live en) entry cfg erased.fn_blocks st lbl =
        fmp_fold_at (fmp_transfer infos' erased live en) entry cfg erased.fn_blocks st lbl` by
       (rpt gen_tac >> simp[fmpReclaimDefsTheory.fmp_fold_at_def] >>
        first_x_assum irule >>
        Cases_on `lookup_block lbl erased.fn_blocks` >> simp[] >>
        rpt strip_tac >> simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
        qexists `x` >> simp[] >> metis_tac[simplifyCfgDefsTheory.lookup_block_member_label]) >>
     `!en live entry cfg.
        fmp_process_block (fmp_transfer infos erased live en) entry cfg erased.fn_blocks =
        fmp_process_block (fmp_transfer infos' erased live en) entry cfg erased.fn_blocks` by
       (simp[FUN_EQ_THM, fmpReclaimDefsTheory.fmp_process_block_def]) >>
     `!en live entry cfg st.
        fmp_populate (fmp_transfer infos erased live en) entry cfg erased.fn_blocks st =
        fmp_populate (fmp_transfer infos' erased live en) entry cfg erased.fn_blocks st` by
       simp[fmpReclaimDefsTheory.fmp_populate_def] >>
     `!fuel live en. fmp_reclaim_analyze_fuel fuel infos erased live en =
                       fmp_reclaim_analyze_fuel fuel infos' erased live en` by
       (rpt gen_tac >> Cases_on `entry_block erased` >>
        simp[fmpReclaimDefsTheory.fmp_reclaim_analyze_fuel_def]) >>
     pure_rewrite_tac[fmpReclaimDefsTheory.fmp_reclaim_states_def] >> simp[]) >>
  qunabbrev_tac `erased` >>
  `fmp_stage_roots infos ctx fn <> [] /\
   ~fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx)` by metis_tac[] >>
  `fmp_stage_roots infos' ctx' fn <> [] /\
   ~fmp_stage_before_root infos' ctx' fn s.vs_current_bb s.vs_inst_idx` by metis_tac[] >>
  (* The mark's value and the word bounds determine its natural address.
     Transfer the entry-floor bound without identifying the two ledgers. *)
  `!xs ys top (P : string -> num -> bool).
       fmp_ledger_ok (fn_insts fn) env t top xs /\
       fmp_ledger_ok (fn_insts fn) env t top ys /\
       MAP (\r. r.fr_mark) xs = MAP (\r. r.fr_mark) ys /\
       EVERY (\r. P r.fr_mark r.fr_lo) xs ==>
       EVERY (\r. P r.fr_mark r.fr_lo) ys` by
    (Induct >> Cases_on `ys` >> simp[fmpLedgerPropsTheory.fmp_ledger_ok_def] >>
     rpt gen_tac >> strip_tac >>
     rename1 `head_x.fr_mark = head_y.fr_mark` >>
     `head_x.fr_lo < dimword (:256) /\ head_y.fr_lo < dimword (:256)` by decide_tac >>
     `head_x.fr_lo = head_y.fr_lo` by
       (`(n2w head_x.fr_lo : 256 word) = n2w head_y.fr_lo` by
          (ntac 2 (qpat_x_assum `lookup_var _.fr_mark t = SOME (n2w _.fr_lo)` mp_tac) >>
           qpat_x_assum `_.fr_mark = _.fr_mark` mp_tac >>
           rpt (pop_assum kall_tac) >> disch_then SUBST1_TAC >>
           rpt strip_tac >> gvs[]) >>
        pop_assum mp_tac >> simp[arithmeticTheory.LESS_MOD]) >>
     conj_tac >-
       (qpat_assum `head_x.fr_mark = head_y.fr_mark` (fn hm =>
        qpat_assum `head_x.fr_lo = head_y.fr_lo` (fn hl =>
        qpat_assum `P head_x.fr_mark head_x.fr_lo`
          (ACCEPT_TAC o PURE_REWRITE_RULE [hm, hl])))) >>
     qpat_x_assum `!ys top P. _ ==> EVERY _ ys` irule >>
     simp[] >> qexists `head_x.fr_lo` >> gvs[]) >>
  `fmp_reclaim_states infos' (strip_dalloca_restores fn) = SOME states` by metis_tac[] >>
  `fmp_is_reclaim_point infos' inst` by simp[fmpReclaimDefsTheory.fmp_is_reclaim_point_def] >>
  `MEM inst (fn_insts fn)` by
    (simp[venomInstTheory.fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >> qexists `bb` >>
     simp[] >> metis_tac[EL_MEM]) >>
  `MEM inst (fn_insts (strip_dalloca_restores fn))` by
    (pure_rewrite_tac[strip_dalloca_restores_insts, MEM_FILTER] >>
     conj_tac >- simp[] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!i p live en st. MEM i (fn_insts (strip_dalloca_restores fn)) ==> _`
    (qspecl_then [`inst`, `(s.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)`,
      `liveness_analyze (strip_dalloca_restores fn)`, `env`, `st`] mp_tac) >>
  simp[] >> strip_tac >>
  `!floor base. fmp_frontier_rel floor base lo s.vs_fmp ==>
       floor <= lo /\ fmp_frontier_rel floor base (lo+z) s1.vs_fmp` by
    (simp[fmp_frontier_rel_def] >> decide_tac) >>
  `!b w c id. FLOOKUP sm1 (b,w) = SOME (c,id) ==>
        (eb <= b <=> elo <= c) /\ (b < eb ==> c+w <= elo /\ b+w <= eb)` by
    (rpt gen_tac >>
     qpat_assum `!b w c id. FLOOKUP sm _ = _ ==> (_ <=> _) /\ _`
       (qspecl_then [`b`, `w`, `c`, `id`] mp_tac) >>
     Cases_on `z = 0` >> simp[FLOOKUP_UPDATE] >>
     Cases_on `b = w2n s.vs_fmp /\ w = z` >> simp[] >>
     rpt strip_tac >> gvs[] >> decide_tac) >>
  `!source seed base.
    fmp_ledger_ok (fn_insts fn) env t lo source /\
    MAP (\r. r.fr_mark) source = MAP (\r. r.fr_mark) regions /\
    fmp_ledger_source_marks seed base s source ==>
    fmp_ledger_source_marks seed base s regions` by
    (rpt gen_tac >> simp[fmp_ledger_source_marks_def, GSYM EVERY_MEM] >> strip_tac >>
     rename1 `EVERY (\r. ?u. lookup_var r.fr_mark s = SOME u /\
                fmp_frontier_rel seed raw_base r.fr_lo u) source` >>
     qpat_assum `!xs ys (top:num) pred. fmp_ledger_ok _ _ _ top xs /\
         _ ==> EVERY (\r. pred r.fr_mark r.fr_lo) ys`
       (qspecl_then [`source`, `regions`, `lo`,
         `\v addr. ?u. lookup_var v s = SOME u /\ fmp_frontier_rel seed raw_base addr u`] mp_tac) >>
     simp[]) >>
  `!seed base. fmp_frontier_rel seed base lo s.vs_fmp /\
    fmp_ledger_source_marks seed base s regions ==>
    fmp_ledger_source_marks seed base (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (<|fr_mark := out; fr_site := inst.inst_id; fr_lo := lo; fr_hi := lo+z|> :: regions)` by
    (rpt strip_tac >> irule fmp_ledger_source_marks_push >>
     simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
     conj_tac >- (qexists `s` >> simp[]) >>
     irule fmp_ledger_source_marks_frame >> qexistsl [`regions`, `s`] >>
     simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
     fs[MEM_MAP] >> metis_tac[]) >>
  simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >>
  qexistsl [`infos`, `ctx`, `runner`] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  conj_tac
  >- (map_every qx_gen_tac [`b`, `w`, `c`, `id`] >>
      qpat_assum `!b w c id. FLOOKUP (if _ then _ else _) _ = _ ==> _`
        (qspecl_then [`b`, `w`, `c`, `id`] mp_tac) >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  qexists `<|fr_mark := out; fr_site := (EL s.vs_inst_idx bb.bb_instructions).inst_id;
            fr_lo := lo; fr_hi := lo+z|> :: regions` >> simp[] >>
  qpat_x_assum `case fmp_stage_roots infos' ctx' fn of [] => _ | _::_ => _` mp_tac >>
  Cases_on `fmp_stage_roots infos' ctx' fn` >> gvs[] >> strip_tac >>
  Cases_on `fn_is_context_entry ctx' fn` >> fs[]
  >- (drule_all fmpStageDallocaFrontierTheory.fmp_postpop_frontier >> strip_tac >>
      qpat_assum `!floor base. fmp_frontier_rel floor base lo _ ==> _`
        (drule_then strip_assume_tac) >>
      qexists `seed` >> simp[fmp_stage_frontier_def] >>
      conj_tac
      >- (qpat_x_assum `fmp_entry_floor_witness infos' ctx' _ _ _ _ _ _` mp_tac >>
          simp[fmp_entry_floor_witness_def, fmp_stage_root_at_def]) >>
      qpat_assum `!xs ys (top:num) pred. fmp_ledger_ok _ _ _ top xs /\ _ ==> EVERY (\r. pred r.fr_mark r.fr_lo) ys`
        (qspecl_then [`regions'`, `regions`, `lo`, `\v a. seed <= a`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  drule_all fmpStageDallocaFrontierTheory.fmp_postpop_frontier >> strip_tac >>
  qpat_assum `!floor base. fmp_frontier_rel floor base lo _ ==> _`
    (drule_then strip_assume_tac) >>
  simp[fmp_stage_frontier_def] >> metis_tac[])
QED

Theorem fmp_dalloca_frame_at:
 wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
 MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
 fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\ active_inst fn inst s /\
 (!v b z. MEM v (live_vars_at live s.vs_current_bb eidx) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp) /\
 inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
 step_inst k C inst s = OK s1 /\
 fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
 fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
 fmp_stage_lowered infos ctx runner fn fn' /\
 fmp_stage_root infos ctx fn = SOME (rl,rp) /\
 ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
 lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
 erased = strip_dalloca_restores fn /\
 eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
 live = liveness_analyze erased /\
 fmp_base_analyze (fn_insts erased) = SOME env /\
 fmp_reclaim_states infos erased = SOME states /\
 df_at NONE states s.vs_current_bb eidx = SOME st /\
 MAP (\r. r.fr_mark) regions =
   SND (fmp_pop_at infos erased live env (s.vs_current_bb,eidx) inst st) /\
 fmp_ledger_ok (fn_insts fn) env t lo regions /\
 EVERY (\r. elo <= r.fr_lo) regions /\
 fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
   (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
 ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
 EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
 EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
   [plus31;mask;aligned;runner;out] /\
 w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
 s1 = update_var out s.vs_fmp
   (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
 t1 = (update_var runner (n2w (lo+z))
   (update_var out (n2w lo)
    (update_var aligned a (update_var mask m (update_var plus31 p t)))))
   with vs_inst_idx := j /\
 j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
   (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
   (SUC s.vs_inst_idx) /\
 sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
 fmp_frame_rel sm1 fmp0 raw0 eb elo (lo+z) F fn fn' PG
   (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
   (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_dalloca_frame_at_core) >> simp[]
QED

Triviality fmp_dalloca_frame_core:
 fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
 frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
 ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
 step_inst k C inst s = OK s1 /\
 (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
 fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
 eb = fmp_frame_base raw0 stk /\
 fmp_stage_lowered infos ctx runner fn fn' /\
 fmp_stage_root infos ctx fn = SOME (rl,rp) /\
 ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
 lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
 erased = strip_dalloca_restores fn /\
 eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
 live = liveness_analyze erased /\
 fmp_base_analyze (fn_insts erased) = SOME env /\
 fmp_reclaim_states infos erased = SOME states /\
 df_at NONE states s.vs_current_bb eidx = SOME st /\
 MAP (\r. r.fr_mark) regions =
   SND (fmp_pop_at infos erased live env (s.vs_current_bb,eidx) inst st) /\
 fmp_ledger_ok (fn_insts fn) env t lo regions /\
 EVERY (\r. elo <= r.fr_lo) regions /\
 fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
   (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
 ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
 EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
 EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
   [plus31;mask;aligned;runner;out] /\
 w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
 s1 = update_var out s.vs_fmp
   (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
 t1 = (update_var runner (n2w (lo+z))
   (update_var out (n2w lo)
    (update_var aligned a (update_var mask m (update_var plus31 p t)))))
   with vs_inst_idx := j /\
 j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
   (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
   (SUC s.vs_inst_idx) /\
 sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
 (if marked then fmp_frame_rel_with_marks else fmp_frame_rel) sm1 fmp0 raw0 eb elo (lo+z) F fn fn' PG
   (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
   (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  strip_tac >>
  qpat_x_assum `erased = strip_dalloca_restores fn` SUBST_ALL_TAC >>
  qpat_x_assum `eidx = fmp_erased_index _ _` SUBST_ALL_TAC >>
  qpat_x_assum `live = liveness_analyze _` SUBST_ALL_TAC >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ all_reachable fn` by
    fs[o1PassContractTheory.o1_fn_shape_def, o1PassContractTheory.make_ssa_input_ok_def] >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1PassContractTheory.o1_ctx_shape_def,
        o1PassContractTheory.o1_fn_shape_def, EVERY_MEM] >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  drule_all fmp_stage_frame_sites >> simp[] >> strip_tac >>
  `!v b z. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
       FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp` by
    (rpt strip_tac >> rename1 `FLOOKUP G v = SOME (b,width)` >>
     qpat_assum `!v b z. FLOOKUP G v = SOME (b,z) /\ 0 < z /\ MEM v _ ==> _`
       (qspecl_then [`v`, `b`, `width`] mp_tac) >> fs[]) >>
  mp_tac (Q.INST [`erased` |-> `strip_dalloca_restores fn`,
    `eidx` |-> `fmp_erased_index bb.bb_instructions s.vs_inst_idx`,
    `live` |-> `liveness_analyze (strip_dalloca_restores fn)`]
    fmp_dalloca_frame_at_core) >>
  simp[] >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `~(s.vs_current_bb = rl /\ _)` mp_tac >> simp[NoAsms])) >>
  simp[]
QED

Theorem fmp_dalloca_frame:
 fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
 frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
 ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
 step_inst k C inst s = OK s1 /\
 fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
 fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
 eb = fmp_frame_base raw0 stk /\
 fmp_stage_lowered infos ctx runner fn fn' /\
 fmp_stage_root infos ctx fn = SOME (rl,rp) /\
 ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
 lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
 erased = strip_dalloca_restores fn /\
 eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
 live = liveness_analyze erased /\
 fmp_base_analyze (fn_insts erased) = SOME env /\
 fmp_reclaim_states infos erased = SOME states /\
 df_at NONE states s.vs_current_bb eidx = SOME st /\
 MAP (\r. r.fr_mark) regions =
   SND (fmp_pop_at infos erased live env (s.vs_current_bb,eidx) inst st) /\
 fmp_ledger_ok (fn_insts fn) env t lo regions /\
 EVERY (\r. elo <= r.fr_lo) regions /\
 fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
   (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
 ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
 EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
 EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
   [plus31;mask;aligned;runner;out] /\
 w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
 s1 = update_var out s.vs_fmp
   (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
 t1 = (update_var runner (n2w (lo+z))
   (update_var out (n2w lo)
    (update_var aligned a (update_var mask m (update_var plus31 p t)))))
   with vs_inst_idx := j /\
 j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
   (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
   (SUC s.vs_inst_idx) /\
 sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
 fmp_frame_rel sm1 fmp0 raw0 eb elo (lo+z) F fn fn' PG
   (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
   (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_dalloca_frame_core) >> simp[]
QED

Theorem fmp_dalloca_frame_with_marks:
 fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
 frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
 ~s.vs_halted /\ inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
 step_inst k C inst s = OK s1 /\
 fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
 fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
 eb = fmp_frame_base raw0 stk /\
 fmp_stage_lowered infos ctx runner fn fn' /\
 fmp_stage_root infos ctx fn = SOME (rl,rp) /\
 ~(s.vs_current_bb = rl /\ s.vs_inst_idx < rp) /\
 lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
 erased = strip_dalloca_restores fn /\
 eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx /\
 live = liveness_analyze erased /\
 fmp_base_analyze (fn_insts erased) = SOME env /\
 fmp_reclaim_states infos erased = SOME states /\
 df_at NONE states s.vs_current_bb eidx = SOME st /\
 MAP (\r. r.fr_mark) regions =
   SND (fmp_pop_at infos erased live env (s.vs_current_bb,eidx) inst st) /\
 fmp_ledger_ok (fn_insts fn) env t lo regions /\
 EVERY (\r. elo <= r.fr_lo) regions /\
 fmp_ledger_link sm eb lo regions /\ fmp_frame_covers sm env eb lo
   (DRESTRICT G (set (live_vars_at live s.vs_current_bb eidx))) /\
 ALL_DISTINCT [plus31;mask;aligned;runner;out] /\
 EVERY (\v. ~MEM v (fn_ir_vars fn)) [plus31;mask;aligned;runner] /\
 EVERY (\v. ~MEM v (MAP (\r. r.fr_mark) regions))
   [plus31;mask;aligned;runner;out] /\
 w2n s.vs_fmp + z < dimword (:256) /\ lo+z < dimword (:256) /\
 s1 = update_var out s.vs_fmp
   (s with vs_fmp := n2w (w2n s.vs_fmp+z)) /\
 t1 = (update_var runner (n2w (lo+z))
   (update_var out (n2w lo)
    (update_var aligned a (update_var mask m (update_var plus31 p t)))))
   with vs_inst_idx := j /\
 j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
   (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions
   (SUC s.vs_inst_idx) /\
 sm1 = (if z=0 then sm else sm |+ ((w2n s.vs_fmp,z),(lo,inst.inst_id))) ==>
 fmp_frame_rel_with_marks sm1 fmp0 raw0 eb elo (lo+z) F fn fn' PG
   (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
   (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  mp_tac (Q.INST [`marked` |-> `T`] fmp_dalloca_frame_core) >> simp[]
QED
