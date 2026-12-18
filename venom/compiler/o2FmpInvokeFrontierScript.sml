Theory o2FmpInvokeFrontier
Ancestors
  o2FmpInvokeMatch o2FmpLoweringHandoffDefs fmpStageDallocaFrontier
  fmpStageFmpStepsCallAbi fmpStageOpBaseRoot fmpStageFmpStepsCallMatch
  fmpStageFmpStepsInvokePosition fmpStageRel fmpLowerSequenceExec
  o1PassContract fmpWfDefs fmpRestoreErase fmpAnalysisDefs fmpLowerDefs
  fmpAnalysisProps contextActiveInstProps venomWf venomExecProofs
  fmpEntryRootPhase makeSsaCurrentLiveTransport
  fmpReclaimDefs venomExecSemantics venomInst venomInstProps
  list words finite_map option livenessDefs fmpLedgerProps fmpRestoreErasePlan
  dfAnalyzeDefs fmpStageRunnerFacts fmpStageFocus contextCodegenRel

Theorem fmp_frontier_rel_compose:
  fmp_frontier_rel floor raw0 elo entry_raw /\
  fmp_frontier_rel elo (w2n entry_raw) cut raw ==>
  fmp_frontier_rel floor raw0 cut raw
Proof
  simp[fmp_frontier_rel_def] >> decide_tac
QED

Theorem fmp_call_runner_reclaim:
  fmp_stage_lowered infos ctx runner fn fn' /\
  wf_function fn /\ fn.fn_fmp_signature = NONE /\
  fn_inst_ids_distinct fn' /\ active_inst fn inst s /\
  MEM inst' (fn_insts fn') /\ inst'.inst_id = inst.inst_id /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  decode_invoke inst' = SOME (nm,ops ++ [Var v]) ==>
  ?sig. FLOOKUP infos nm = SOME (fmp_info_of_signature sig) /\
        sig.fms_has_fmp_param /\ IS_SOME (fmp_stage_root infos ctx fn) /\
        fmp_is_reclaim_point infos inst
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  drule_all call_witness_target >> disch_then assume_tac >>
  qpat_assum `fmp_stage_lowered _ _ _ _ _`
    (mp_then (Pos hd) (qspecl_then [`ops`, `nm`, `inst'`, `inst`] mp_tac)
       call_witness_decode) >>
  impl_tac >- simp[] >>
  strip_tac >>
  Cases_on `sig.fms_has_fmp_param` >> gvs[] >>
  qexists_tac `sig` >>
  gvs[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def,
      decode_invoke_def, AllCaseEqs(), fmp_info_of_signature_def]
QED

Theorem fmp_invoke_ledger_local_cut:
  pre_fmp_syntax_ok fn /\ fn_inst_wf fn /\ inst.inst_opcode = INVOKE /\
  (has_runner ==> fmp_is_reclaim_point infos inst) /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states lbl k = SOME st /\
  MAP (\r. r.fr_mark) regions = SND (fmp_pop_at infos (strip_dalloca_restores fn)
    (liveness_analyze (strip_dalloca_restores fn)) env (lbl,k) inst st) /\
  fmp_ledger_ok (fn_insts fn) env t lo regions /\
  fmp_ledger_link sm eb lo regions /\
  fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl k)
    sm seed eb lo regions raw /\
  fmp_sites_ok sm floor raw0 lo raw /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==> c + z <= elo) /\
  EVERY (\r. elo <= r.fr_lo) regions /\ elo <= lo ==>
  ?cut. (has_runner ==> cut = lo) /\ elo <= cut /\ cut <= lo /\
        fmp_frontier_rel seed eb cut raw /\ fmp_sites_ok sm floor raw0 cut raw
Proof
  Cases_on `has_runner` >> simp[] >> strip_tac
  >- metis_tac[fmp_postpop_frontier] >>
  drule_all fmp_invoke_frontier_cut >> simp[]
QED

Theorem fmp_internal_lowering_has_no_entry_root[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\
  pre_fmp_syntax_ok fn /\ fn.fn_fmp_signature = NONE /\
  ~fn_is_context_entry ctx2 fn /\ IS_SOME (fmp_stage_root infos ctx fn) /\
  wf_function fn /\ all_reachable fn /\ fn_inst_ids_distinct fn' ==>
  ~fn_is_context_entry ctx fn
Proof
  strip_tac >>
  `IS_SOME (fmp_stage_root infos2 ctx2 fn)`
    by metis_tac[fmp_stage_has_root_agrees] >>
  qpat_assum `fmp_stage_lowered infos _ _ _ _`
    (mp_then (Pos last) mp_tac fmp_stage_lowered_root_fingerprint) >>
  simp[] >> disch_then assume_tac >>
  qpat_assum `fmp_stage_lowered infos2 _ _ _ _`
    (mp_then (Pos last) mp_tac fmp_stage_lowered_root_fingerprint) >>
  simp[] >> strip_tac >>
  Cases_on `fmp_stage_root infos ctx fn` >>
  Cases_on `fmp_stage_root infos2 ctx2 fn` >> gvs[] >>
  strip_tac >> gvs[] >>
  Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >> gvs[] >>
  rename1 `fmp_entry_root_blocks _ _ = SOME labels` >>
  Cases_on `FILTER (\bb. MEM bb.bb_label labels) fn.fn_blocks` >> gvs[]
QED

Theorem fmp_internal_invoke_cut:
  fmp_stage_lowered obs_infos obs_ctx obs_runner fn fn' /\
  ~fn_is_context_entry obs_ctx fn /\
  fmp_frame_rel sm fmp0 raw0 (w2n entry_raw) elo lo T fn fn' PG G tv s t /\
  pre_fmp_syntax_ok fn /\ fn.fn_fmp_signature = NONE /\
  wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\ fn_inst_ids_distinct fn' /\
  active_inst fn inst s /\ active_inst fn' inst' t /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  (has_runner ==> ?v. decode_invoke inst' = SOME (nm,ops ++ [Var v])) /\
  (fmp_sig_flag (\sig. sig.fms_has_fmp_param) fn' ==> fl <> NONE) /\
  floor = (case fl of NONE => fmp0 | SOME seed => seed) /\
  fmp_frontier_rel floor raw0 elo entry_raw /\
  fmp_sites_ok sm floor raw0 lo s.vs_fmp ==>
  ?cut. fmp_frontier_rel floor raw0 cut s.vs_fmp /\
        fmp_sites_ok sm floor raw0 cut s.vs_fmp /\
        (has_runner ==> cut = lo /\ fl <> NONE)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn')` by
    (drule_all fmp_stage_lowered_shape >> fs[wf_function_def]) >>
  drule_all call_frame_witness >>
  disch_then (qx_choosel_then [`fi`, `fc`, `fr`] (assume_tac o el 2 o CONJUNCTS)) >>
  `MEM inst' (fn_insts fn')` by metis_tac[active_inst_mem_fn_insts] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  rename1 `fmp_stage_lowered infos ctx runner fn fn'` >>
  `has_runner ==> fmp_stage_roots infos ctx fn <> [] /\
     ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx /\
     IS_SOME (fmp_stage_root infos ctx fn) /\ fmp_is_reclaim_point infos inst` by
    (strip_tac >>
     qpat_assum `has_runner ==> ?v. _` (drule_then strip_assume_tac) >>
     drule_all (Q.INST [`infos` |-> `infos`] fmp_call_runner_reclaim) >> strip_tac >>
     metis_tac[call_consumes_runner]) >>
  Cases_on `fmp_stage_roots infos ctx fn = []`
  >- (`~has_runner /\ lo = elo` by gvs[] >>
      qexists_tac `lo` >> simp[fmp_frontier_rel_def] >>
      fs[fmp_frontier_rel_def] >> decide_tac) >>
  `IS_SOME (fmp_stage_root infos ctx fn)` by
    (Cases_on `fmp_stage_root infos ctx fn` >> fs[fmp_stage_roots_def]) >>
  `~fn_is_context_entry ctx fn` by
    metis_tac[fmp_internal_lowering_has_no_entry_root] >>
  `has_runner ==> fl <> NONE` by
    (strip_tac >>
     `IS_SOME (fmp_stage_root infos ctx fn)` by fs[] >>
     qpat_assum `fmp_stage_lowered infos ctx _ _ _`
       (mp_then (Pos hd) mp_tac fmp_call_lowered_signature_root) >>
     simp[] >> strip_tac >> fs[fmp_sig_flag_def]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >> gvs[]
  >- (qexists_tac `elo` >> simp[] >> metis_tac[fmp_frontier_rel_compose]) >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < w2n entry_raw ==> c + z <= elo` by
    (rpt strip_tac >> qpat_assum `!b z c id. _ ==> _` drule >> simp[]) >>
  drule_all fmp_invoke_ledger_local_cut >> strip_tac >>
  qexists_tac `cut` >> simp[] >> irule fmp_frontier_rel_compose >>
  qexistsl_tac [`elo`, `entry_raw`] >> simp[]
QED

Theorem fmp_entry_invoke_uses_runner[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE /\
  fn_inst_ids_distinct fn' /\ active_inst fn inst s /\
  MEM inst' (fn_insts fn') /\ inst'.inst_id = inst.inst_id /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  decode_invoke inst' = SOME (nm,ops ++ [Var v]) ==>
  fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse /\
  fmp_is_reclaim_point infos inst
Proof
  strip_tac >> drule_all fmp_call_runner_reclaim >> strip_tac >> simp[] >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >>
     fs[wf_function_def, fn_labels_def]) >>
  `fmp_callee_info infos inst = SOME (fmp_info_of_signature sig)` by
    fs[fmp_callee_info_def, fmp_invoke_target_def, decode_invoke_def, AllCaseEqs()] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    (irule current_all_labels_dfs_pre >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `MEM bb (fmp_entry_touch_blocks infos fn)` by
    (simp[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
     qexists_tac `inst` >> simp[fmp_info_of_signature_def] >> metis_tac[EL_MEM]) >>
  `?entry rp. fmp_stage_root infos ctx fn = SOME (entry,rp)` by
    metis_tac[IS_SOME_EXISTS, pairTheory.pair_CASES] >>
  mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
                  `bb` |-> `bb`] fmp_stage_entry_touch_locked) >>
  simp[]
QED

Theorem fmp_entry_invoke_cut:
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 raw0 elo lo T
    fn fn' PG G tv s t /\
  fn_is_context_entry ctx fn /\
  pre_fmp_syntax_ok fn /\ fn.fn_fmp_signature = NONE /\
  wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\ fn_inst_ids_distinct fn' /\
  active_inst fn inst s /\ active_inst fn' inst' t /\
  inst'.inst_id = inst.inst_id /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\
  (has_runner ==> ?v. decode_invoke inst' = SOME (nm,ops ++ [Var v])) /\
  floor = (case fl of NONE => fmp0 | SOME n => n) /\
  fmp_sites_ok sm floor raw0 lo s.vs_fmp /\ fmp0 <= raw0 /\
  (case fl of
     NONE =>
       sm = FEMPTY /\
       fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx <>
         FmpAfterUse
   | SOME n =>
       n = seed /\
       fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx =
         FmpAfterUse /\
       fmp_entry_floor_witness infos ctx runner fn fn' fmp0 s.vs_current_bb seed) ==>
  ?cut. fmp_frontier_rel floor raw0 cut s.vs_fmp /\
        fmp_sites_ok sm floor raw0 cut s.vs_fmp /\
        (has_runner ==> cut = lo /\ fl <> NONE)
Proof
  strip_tac >>
  `MEM inst' (fn_insts fn')` by metis_tac[active_inst_mem_fn_insts] >>
  qpat_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
  `has_runner ==>
     fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse /\
     fmp_is_reclaim_point infos inst` by
    (strip_tac >>
     qpat_assum `has_runner ==> ?v. _` (drule_then strip_assume_tac) >>
     drule_all fmp_entry_invoke_uses_runner >> simp[]) >>
  Cases_on `fl`
  >- (qexists_tac `fmp0` >> fs[fmp_frontier_rel_def, fmp_sites_ok_def] >>
      metis_tac[]) >>
  fs[] >>
  `fmp_stage_roots infos ctx fn <> []` by
    (strip_tac >> fs[fmp_entry_floor_witness_def, fmp_stage_root_at_def]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  `~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    simp[fmp_stage_before_root_def] >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < w2n s.vs_initial_fmp ==>
      c + z <= elo` by
    (rpt strip_tac >>
     qpat_assum `fmp_sites_ok _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fmp_sites_ok_def]) >>
     qpat_assum `!b z c id. _ ==> 0 < z /\ _` drule >>
     simp[] >> decide_tac) >>
  drule_all fmp_invoke_ledger_local_cut >> strip_tac >>
  qexists_tac `cut` >> simp[]
QED
