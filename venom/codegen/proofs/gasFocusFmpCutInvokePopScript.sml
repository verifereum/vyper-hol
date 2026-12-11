(* The cut return resumes the saved callers and restricts the current site
   map at the source caller's saved frontier. *)
Theory gasFocusFmpCutInvokePop
Ancestors
  gasFocusFmpCutSites gasFocusChronologicalCut gasFocusFmpStagePin contextActiveInstProps
  gasFocusFmpRetPoint fmpStageFmpStepsLedgerRestrict
  fmpStageFmpStepsRetSource fmpStageFmpStepsRetCaller
  fmpStageFmpStepsRetInvokeCode gasFocusFmpCutInvokeOutputs
  fmpStageFmpStepsInvokePosition fmpStageFmpStepsRetBind
  fmpStageFmpStepsRetAnalysis fmpStageFmpStepsRetFresh
  concretizeStageLookup concretizePtrChronologicalHistory fmpStepBridge
  lowerDloadPtrRawReachable concretizeLayoutCutSafe ptrDisciplineCallCtx
  fmpStageOpFrame fmpStageRel fmpStageRelWithMarks fmpStageSourceRestore o1PassContract o1SafeUpto
  contextCodegenRel venomExecSemantics venomExecProofs unitTransformDefs
  venomWf venomWfProps venomInstIdsProps venomInst venomState
  words list finite_map pred_set arithmetic
  fmpStageReclaimSound frameAllocationOwnership livenessDefs fmpRestoreErase
  fmpSourceErasedPoint fmpRestoreEraseShape simplifyCfgDefs
  fmpStageFmpStepsRetpcErasedLive fmpRestoreErasePlan allocaRemapSSA

Theorem pop_saved_cut_bounds[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\ raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C (f::stk) PG G tn fn inst s /\ gas_cut n vs s ==>
  EVERY (\g. w2n g.cf_state.vs_fmp <= w2n f.cf_state.vs_fmp) (f::stk) /\
  !g. MEM g (f::stk) ==>
    (!v b z. FLOOKUP g.cf_prov v = SOME (b,z) /\ 0 < z /\
       MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores g.cf_fn))
         g.cf_state.vs_current_bb (fmp_erased_index
           (case lookup_block g.cf_state.vs_current_bb g.cf_fn.fn_blocks of
              SOME bb => bb.bb_instructions | NONE => []) g.cf_state.vs_inst_idx)) ==>
       b < w2n g.cf_state.vs_fmp) /\
    (!k b z. k < LENGTH g.cf_params /\ EL k g.cf_params = SOME (b,z) /\ 0 < z ==>
             b < w2n g.cf_state.vs_fmp)
Proof
  strip_tac >> drule fmp_frame_sites_invariant_upto >>
  disch_then (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  conj_tac
  >- (qpat_assum `!pre g rest. _` (qspecl_then [`[]`,`f`,`stk`] mp_tac) >>
      simp[]) >>
  qx_gen_tac `g` >> strip_tac >>
  `?pre rest. f::stk = pre ++ g::rest` by metis_tac[MEM_SPLIT] >>
  qpat_x_assum `!pre g rest. _` (qspecl_then [`pre`,`g`,`rest`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [prov_sites_def, param_sites_def]) >>
  conj_tac >> rpt strip_tac
  >- (qpat_assum `!v site. FLOOKUP (DRESTRICT g.cf_prov _) v = _ ==> _`
        (qspecl_then [`v`, `(b,z)`] mp_tac) >>
      simp[FLOOKUP_DRESTRICT] >> decide_tac) >>
  `MEM (SOME (b,z)) g.cf_params` by metis_tac[EL_MEM] >>
  qpat_assum `!site. MEM (SOME site) g.cf_params ==> _`
    (qspec_then `(b,z)` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >> decide_tac
QED

Theorem pop_saved_restrict[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\ raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable vs C (f::stk) PG G tn fn inst s /\ gas_cut n vs s /\
  fmp_saved_rel_with_marks C' sm fmp0 raw0 (f::stk) ts ==>
  fmp_saved_rel_with_marks C' (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
    fmp0 raw0 (f::stk) ts
Proof
  strip_tac >> drule_all pop_saved_cut_bounds >> strip_tac >>
  irule fmp_saved_rel_with_marks_drestrict >> simp[] >>
  fs[EVERY_MEM] >> conj_tac >> rpt strip_tac >>
  `b < w2n f.cf_state.vs_fmp` suffices_by simp[FLOOKUP_DRESTRICT] >>
  metis_tac[LESS_LESS_EQ_TRANS]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule frame_reachable_raw_certificate >> simp[] >> strip_tac >>
  `o1_fn_shape C fn /\ EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `fn_inst_ids_distinct fn` by
    (fs[o1_ctx_shape_def] >> drule_all allocaFrontierBoundTheory.ctx_inst_ids_distinct_fn >>
     simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `wf_function fn /\ ssa_form fn /\ ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  `ALL_DISTINCT inst.inst_outputs` by
    (irule all_distinct_flat_map_member >> qexists_tac `fn_insts fn` >>
     conj_tac >- (qpat_assum `ssa_form fn` (ACCEPT_TAC o
       SIMP_RULE (srw_ss() ++ ETA_ss) [venomWfTheory.ssa_form_def])) >>
     first_assum ACCEPT_TAC) >>
  drule_all frame_reachable_dfs >> strip_tac >>
  drule_all fmp_frame_invoke_position >> strip_tac >>
  `j.inst_outputs = inst.inst_outputs` by
    (drule_all focus_fmp_cut_invoke_outputs >> simp[]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (qpat_assum `active_inst fn inst s`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  drule_all fmp_return_bind_caller >>
  disch_then (qspec_then `te` strip_assume_tac) >>
  `fn.fn_fmp_signature = NONE` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  drule_all focus_fmp_selected_root_pin >> strip_tac >>
  rename1 `fmp_stage_lowered infos0 ctx0 runner0 fn actual` >>
  `actual = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `actual = fn'` SUBST_ALL_TAC >>
  `!rl r. fmp_stage_root infos ctx fn = SOME (rl,r) ==>
      (fn_is_context_entry ctx fn <=> C.ctx_entry = SOME fn.fn_name) /\
      ~MEM runner inst.inst_outputs` by
    (qpat_x_assum `!i c v rl r. fmp_stage_lowered i c v fn fn' /\ _ ==> _`
      (qspecl_then [`infos`,`ctx`,`runner`] mp_tac) >> simp[]) >>
  `!rl r. fmp_stage_root infos ctx fn = SOME (rl,r) /\
      s.vs_current_bb = rl ==> r <> SUC s.vs_inst_idx` by
    (rpt strip_tac >>
     `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
       (qpat_assum `!rl r. fmp_stage_root infos ctx fn = _ ==> _`
          (qspecl_then [`rl`,`r`] mp_tac) >>
        simp[] >> strip_tac >>
        qpat_assum `o1_fn_shape C fn`
          (strip_assume_tac o REWRITE_RULE [o1_fn_shape_def]) >> simp[]) >>
     `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
     drule_all fmp_return_root_excluded >> simp[]) >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn th =>
    qpat_x_assum `t.vs_inst_idx = _` (assume_tac o SIMP_RULE (srw_ss()) [th])) >>
  `!rl r. fmp_stage_root infos ctx fn = SOME (rl,r) ==>
      ~fmp_clears_marks infos inst` by
    (rpt gen_tac >> disch_tac >> irule fmp_return_saved_invoke_nonclearing >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`bb`,`ctx`,`fn`,`fn'`,`s.vs_inst_idx`,`j`,
               `s.vs_current_bb`,`rl`,`r`,`runner`,`t`] >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root infos ctx fn)
      s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx) = SUC t.vs_inst_idx` by
    (qpat_assum `t.vs_inst_idx = _` (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     gvs[fmp_return_tidx_suc]) >>
  qexistsl [`j`,`t1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[NoAsms, fmp_frame_rel_def, LET_THM] >>
  qexistsl [`infos`,`ctx`,`runner`] >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    gvs[merge_callee_state_def, venom_state_component_equality] >>
  gvs[venom_state_component_equality, merge_callee_state_def] >>
  conj_tac >- gvs[fmp_params_rel_def] >>
  conj_tac >- (qpat_assum `!b z c id. _` mp_tac >> metis_tac[]) >>
  Cases_on `fmp_stage_root infos ctx fn` >> gvs[] >>
  PairCases_on `x` >> gvs[] >>
  mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`, `rl` |-> `x0`, `rp` |-> `x1`,
    `outs` |-> `(EL s.vs_inst_idx bb.bb_instructions).inst_outputs`,
    `vals` |-> `ret.iret_values`, `ret` |-> `jr`, `callee` |-> `te`,
    `A` |-> `COMPL (set (EL s.vs_inst_idx bb.bb_instructions).inst_outputs)`,
    `tidx` |-> `SUC t.vs_inst_idx`, `fmp0` |-> `w2n t.vs_initial_fmp`]
    fmp_return_root_analysis) >>
  impl_tac
  >- (simp[merge_callee_state_def] >> rpt conj_tac >> gvs[]
      >~ [`MEM _ (SND _)`]
      >- (mp_tac (Q.INST [`lbl` |-> `t.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
            `inst` |-> `EL s.vs_inst_idx bb.bb_instructions`,
            `live` |-> `liveness_analyze fn`] fmp_return_popped_outputs_fresh) >> simp[]) >>
      IF_CASES_TAC >> gvs[] >> qexists `regions` >> simp[]) >>
  strip_tac >> qexists `st1` >> gvs[lookup_var_def]
QED
*)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  cheat
QED
*)
Theorem pop_resume_caller[local]:
  ctx_pass_stage rp (CFP_Simple VP_FmpLowering) (o1_walk_view rp 3) C C' /\
  o1_ctx_shape C /\ fmp_free_ctx C /\ ssa_form fn /\ pre_fmp_syntax_ok fn /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
  ret.iret_adopt_fmp = NONE /\ jr.iret_adopt_fmp = NONE /\
  jr.iret_values = ret.iret_values /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 /\
  active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?j t1. active_inst fn' j t /\ j.inst_opcode = INVOKE /\
    j.inst_id = inst.inst_id /\ j.inst_outputs = inst.inst_outputs /\
    bind_outputs j.inst_outputs jr.iret_values
      (adopt_return_fmp jr (merge_callee_state t te)) = SOME t1 /\
    s1 = (merge_callee_state s se with vs_vars := s1.vs_vars) /\
    t1 = (merge_callee_state t te with vs_vars := t1.vs_vars) /\
    fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set inst.inst_outputs)))
      (DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> drule frame_reachable_raw_certificate >> simp[] >> strip_tac >>
  `o1_fn_shape C fn /\ EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `fn_inst_ids_distinct fn` by
    (fs[o1_ctx_shape_def] >> drule_all allocaFrontierBoundTheory.ctx_inst_ids_distinct_fn >>
     simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `wf_function fn /\ ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  `ALL_DISTINCT inst.inst_outputs` by
    (irule all_distinct_flat_map_member >> qexists_tac `fn_insts fn` >>
     conj_tac >- (qpat_assum `ssa_form fn` (ACCEPT_TAC o
       SIMP_RULE (srw_ss() ++ ETA_ss) [venomWfTheory.ssa_form_def])) >>
     first_assum ACCEPT_TAC) >>
  drule_all frame_reachable_dfs >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (qpat_assum `active_inst fn inst s`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  qpat_x_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_with_marks_def, LET_THM]) >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn th =>
    qpat_x_assum `t.vs_inst_idx = _` (assume_tac o SIMP_RULE (srw_ss()) [th])) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  drule_all fmp_stage_invoke_at >>
  disch_then (qx_choose_then `bb'` (qx_choose_then `j`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac assume_tac))))) >>
  `j = t.vs_inst_idx` by
    (qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th => fs[GSYM th])) >>
  qpat_x_assum `j = fmp_stage_tidx _ _ _ _ _ + _` kall_tac >>
  qpat_x_assum `j = t.vs_inst_idx` SUBST_ALL_TAC >>
  qabbrev_tac `call = EL t.vs_inst_idx bb'.bb_instructions` >>
  `call.inst_opcode = INVOKE /\ call.inst_id = inst.inst_id /\
   (fmp_stage_root infos ctx fn <> NONE ==>
     ?sp sp'. fmp_lower_inst infos (strip_ctx_dalloca_restores ctx) runner sp inst =
       SOME ([call],sp'))` by
    (qpat_x_assum `fmp_stage_root _ _ _ = NONE /\ call = _ \/ _` mp_tac >>
     simp[] >> strip_tac >- simp[] >>
     `call.inst_opcode = INVOKE /\ call.inst_id = inst.inst_id` by
       (drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
     simp[] >> disch_tac >> qexistsl [`sp`,`sp'`] >> simp[]) >>
  qpat_x_assum `fmp_stage_root _ _ _ = NONE /\ call = _ \/ _` kall_tac >>
  `active_inst fn' call t` by
    (qpat_x_assum `t.vs_inst_idx = _` kall_tac >>
     qpat_assum `lookup_block _ fn'.fn_blocks = SOME bb'` (fn th =>
       assume_tac (MATCH_MP venomExecPropsTheory.lookup_block_MEM th) >>
       assume_tac (MATCH_MP venomExecPropsTheory.lookup_block_label th)) >>
     simp[active_inst_def] >> qexists_tac `bb'` >> simp[Abbr `call`]) >>
  `MEM call (fn_insts fn')` by metis_tac[active_inst_mem_fn_insts] >>
  `call.inst_outputs = inst.inst_outputs` by
    (drule_all focus_fmp_cut_invoke_outputs >> simp[]) >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
  `inst.inst_opcode <> SETFMP` by simp[] >>
  qabbrev_tac `live_before = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)` >>
  qabbrev_tac `live_after = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx))` >>
  `!v. MEM v live_after /\ ~MEM v inst.inst_outputs ==> MEM v live_before` by
    (rpt strip_tac >> fs[Abbr `live_before`, Abbr `live_after`] >>
     mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `inst`,
       `s` |-> `s`, `bb` |-> `bb`, `v` |-> `v`] fmp_kept_erased_live_back) >>
     fs[]) >>
  `fmp_env_rel sm fn live_before G tn.t_var s t` by
    (qpat_assum `fmp_env_rel sm fn _ G tn.t_var s t` mp_tac >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` SUBST1_TAC >>
     simp[NoAsms, Abbr `live_before`]) >>
  drule_all fmp_return_bind_caller_at >>
  disch_then (qspec_then `te` strip_assume_tac) >>
  (* A rooted witness has the selected function's entry status and a fresh runner. *)
  `fn.fn_fmp_signature = NONE` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  `!rl r. fmp_stage_root infos ctx fn = SOME (rl,r) ==>
      (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) /\
      ~MEM runner inst.inst_outputs` by
    (drule_all focus_fmp_selected_root_pin >> strip_tac >>
     rename1 `fmp_stage_lowered other_infos other_ctx other_runner fn actual` >>
     `actual = fn'` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `actual = fn'` SUBST_ALL_TAC >>
     qpat_x_assum `!i c v rl r. fmp_stage_lowered i c v fn fn' /\ _ ==> _`
       (qspecl_then [`infos`,`ctx`,`runner`] mp_tac) >>
     simp[] >> metis_tac[o1_fn_shape_def]) >>
  `!rl r. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,r) ==>
      r <> SUC s.vs_inst_idx` by
    (rpt gen_tac >> disch_tac >> irule fmp_ordinary_root_at_boundary >>
     qexistsl [`bb`,`ctx`,`fn`,`fn'`,`infos`,`s.vs_current_bb`,`rl`,`runner`] >> simp[]) >>
  drule fmp_before_root_ordinary_suc >> strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb
       bb.bb_instructions (SUC s.vs_inst_idx) = SUC t.vs_inst_idx` by
    (irule EQ_TRANS >>
     qexists `SUC (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb
       bb.bb_instructions s.vs_inst_idx +
       (if (s.vs_current_bb,s.vs_inst_idx) IN FDOM (fmp_stage_plan infos ctx fn)
        then 1 else 0))` >>
     reverse conj_tac >- simp[] >> irule fmp_return_tidx_suc >> simp[] >>
     metis_tac[fmp_stage_root_at_def, optionTheory.option_CLAUSES]) >>
  qpat_x_assum `t.vs_inst_idx = _` kall_tac >>
  qexistsl [`call`,`t1`] >> simp[] >>
  conj_tac >-
    (qpat_assum `jr.iret_values = ret.iret_values` (SUBST1_TAC o SYM) >>
     qpat_assum `call.inst_outputs = inst.inst_outputs` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  (* Only a rooted frame carries a reclaim stack and a runner lookup. *)
  `fmp_stage_root infos ctx fn <> NONE ==>
     ~fmp_clears_marks infos inst /\
     lookup_var runner (t1 with vs_inst_idx := SUC t.vs_inst_idx) = lookup_var runner t` by
    (strip_tac >> conj_tac
     >- (irule fmp_return_saved_invoke_nonclearing >> simp[] >>
         qexistsl [`strip_ctx_dalloca_restores ctx`,`call`,`runner`] >> simp[]) >>
     `~MEM runner call.inst_outputs` by
       (Cases_on `fmp_stage_root infos ctx fn` >> gvs[] >>
        PairCases_on `x` >> fs[]) >>
     drule_all dftGasInvCallPartnerTheory.inv_bind_outputs_lookup_outside >>
     simp[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  `!env regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
      (!r. MEM r regions ==> ~MEM r.fr_mark inst.inst_outputs) ==>
      fmp_ledger_ok (fn_insts fn) env (t1 with vs_inst_idx := SUC t.vs_inst_idx) lo regions` by
    (rpt strip_tac >> irule fmp_return_ledger_bind >>
     goal_assum (drule_at Any) >>
     qexistsl [`te`,`jr`,`t`,`ret.iret_values`] >> simp[] >>
     qpat_assum `jr.iret_values = ret.iret_values` (SUBST1_TAC o SYM) >>
     qpat_assum `call.inst_outputs = inst.inst_outputs` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  simp[NoAsms, fmp_frame_rel_with_marks_def, LET_THM] >>
  qexistsl [`infos`,`ctx`,`runner`] >>
  gvs[merge_callee_state_def, venom_state_component_equality, fmp_params_rel_def,
      Abbr `live_after`] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  conj_tac >-
    (rpt strip_tac >> qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _`
       drule >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  `fmp_stage_root infos ctx fn <> NONE` by
    (strip_tac >> fs[fmp_stage_roots_def]) >>
  `~fmp_clears_marks infos (EL s.vs_inst_idx bb.bb_instructions) /\
   lookup_var runner (t1 with vs_inst_idx := SUC t.vs_inst_idx) = lookup_var runner t` by
    (first_x_assum drule >> simp[]) >>
  qabbrev_tac `erased = strip_dalloca_restores fn` >>
  qabbrev_tac `eidx = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  qabbrev_tac `live = liveness_analyze erased` >>
  qabbrev_tac `eblk = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `lookup_block t.vs_current_bb erased.fn_blocks = SOME eblk` by
    simp[Abbr `erased`, Abbr `eblk`, fmpRestoreErasePlanTheory.fmp_strip_lookup_block] >>
  `eidx < LENGTH eblk.bb_instructions /\
    EL eidx eblk.bb_instructions = EL s.vs_inst_idx bb.bb_instructions` by
    (mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `n` |-> `s.vs_inst_idx`]
       fmp_erased_index_insts) >>
     simp[Abbr `eblk`, Abbr `eidx`]) >>
  qpat_assum `lookup_block t.vs_current_bb erased.fn_blocks = SOME eblk`
    (assume_tac o MATCH_MP lookup_block_member_label) >>
  fs[] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) erased.fn_blocks)` by
    fs[GSYM fn_labels_def, Abbr `erased`] >>
  `df_at NONE states eblk.bb_label eidx = SOME st` by
    fs[Abbr `erased`, Abbr `eidx`] >>
  `(EL eidx eblk.bb_instructions).inst_opcode = INVOKE /\
   ~fmp_clears_marks infos (EL eidx eblk.bb_instructions)` by simp[] >>
  drule_all fmp_return_analysis_suc >> simp[] >> strip_tac >>
  `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) = SUC eidx` by
    simp[Abbr `eidx`, fmp_erased_index_suc, arithmeticTheory.ADD1] >>
  qexists `st'` >> simp[Abbr `erased`, Abbr `live`] >>
  conj_tac
  >- (fs[Abbr `live_before`] >>
      simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT,
           pred_setTheory.IN_COMPL, pred_setTheory.IN_INTER] >>
      rpt strip_tac >>
      qpat_assum `fmp_frame_covers sm env eb lo _`
        (irule o SRULE [fmp_frame_covers_def, FLOOKUP_DRESTRICT]) >>
      conj_tac >- (qexistsl [`b`, `c`, `z`] >> simp[]) >>
      first_x_assum irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` >> fs[] >>
  qexists `regions` >> simp[] >>
  `!r. MEM r regions ==> ~MEM r.fr_mark (EL s.vs_inst_idx bb.bb_instructions).inst_outputs` by
    (rpt strip_tac >>
     `MEM r.fr_mark (MAP (\r. r.fr_mark) regions)` by
       (simp[MEM_MAP] >> qexists `r` >> simp[]) >>
     `MEM r.fr_mark (SND (fmp_pop_at infos (strip_dalloca_restores fn)
           (liveness_analyze (strip_dalloca_restores fn)) env
           (t.vs_current_bb,eidx) (EL s.vs_inst_idx bb.bb_instructions) st))` by
       (qpat_assum `MAP _ regions = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     `ssa_form (strip_dalloca_restores fn)` by
       (irule passSimulationProofsTheory.ssa_form_sublist >> qexists `fn` >>
        simp[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts,
             rich_listTheory.FILTER_sublist]) >>
     `MEM (EL s.vs_inst_idx bb.bb_instructions) (fn_insts (strip_dalloca_restores fn))` by
       simp[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
     drule_all fmp_return_popped_outputs_fresh >> simp[]) >>
  conj_tac >-
    (qpat_assum `!env regions. _ ==> fmp_ledger_ok _ _ _ _ _` irule >> simp[]) >>
  `!seed base. fmp_ledger_source_marks seed base s regions ==>
      fmp_ledger_source_marks seed base
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) regions` by
    (rpt strip_tac >> irule fmp_ledger_source_marks_frame >>
     qexistsl_tac [`regions`, `s`] >> simp[] >>
     rpt strip_tac >>
     qpat_assum `bind_outputs (EL s.vs_inst_idx bb.bb_instructions).inst_outputs _ _ = SOME s1`
       (mp_then Any mp_tac dftGasInvCallPartnerTheory.inv_bind_outputs_lookup_outside) >>
     disch_then (qspec_then `r.fr_mark` mp_tac) >>
     simp[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  `!u. MEM (Var u) (EL s.vs_inst_idx bb.bb_instructions).inst_operands ==>
       MEM u live_before` by
    (rpt strip_tac >>
     qspecl_then [`strip_dalloca_restores fn`, `t.vs_current_bb`, `eblk`, `eidx`, `u`]
       mp_tac livenessProofsTheory.live_vars_at_uses >>
     simp[Abbr `live_before`, Abbr `eidx`, fmp_strip_wf_function,
          operand_var_in_inst_uses]) >>
  `!seed base.
      fmp_stage_frontier infos fn (strip_dalloca_restores fn) env live_before
        sm seed base lo regions s.vs_fmp ==>
      fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
        (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) t.vs_current_bb (SUC eidx))
        sm seed base lo regions s.vs_fmp` by
    (rpt strip_tac >> irule fmp_ordinary_frontier_suc >>
     qexists `live_before` >> simp[] >> gen_tac >> disch_tac >>
     irule fmp_ordinary_allocation_dead >> simp[] >>
     qexistsl [`EL s.vs_inst_idx bb.bb_instructions`, `live_before`] >>
     simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `fn_is_context_entry ctx fn` >> fs[]
  >- (qexists `seed` >> simp[]) >>
  first_x_assum irule >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by (drule frame_reachable_raw_certificate >> simp[]) >>
  `wf_function fn /\ make_ssa_input_ok fn` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def, o1_fn_row_def, DECIDE ``3 <= 4``]) >>
  drule_all fmp_focus_ret_point >> strip_tac >>
  `s.vs_call_ctx = f.cf_state.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> simp[]) >>
  drule fmp_stage_saved_source >>
  disch_then (qspecl_then [`[]`,`f`,`stk`] (strip_assume_tac o SRULE [])) >>
  `MEM f.cf_fn C.ctx_functions` by
    (qpat_assum `frame_reachable _ _ stk _ _ _ _ _ _`
       (mp_tac o MATCH_MP frame_reachable_raw_certificate) >> simp[]) >>
  `ssa_form f.cf_fn /\ pre_fmp_syntax_ok f.cf_fn` by
    (fs[fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  drule_all pop_saved_restrict >> strip_tac >>
  qpat_x_assum `fmp_saved_rel _ (DRESTRICT _ _) _ _ (f::stk) _`
    (strip_assume_tac o REWRITE_RULE [fmp_saved_rel_def]) >>
  rename1 `lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc'` >>
  qpat_assum `tn0.t_var = f.cf_tvar` (fn th =>
    qpat_x_assum `fmp_frame_rel (DRESTRICT _ _) _ _ _ _ _ _ _ _ _ _ _ _ _`
      (assume_tac o REWRITE_RULE [GSYM th])) >>
  drule_all pop_resume_caller >>
  disch_then (qspec_then `t` strip_assume_tac) >>
  simp[] >> qexistsl [`j`,`t1`] >> simp[] >>
  simp[fmp_stage_rel_def] >>
  gvs[venom_state_component_equality, merge_callee_state_def] >>
  conj_tac
  >- (irule fmp_sites_ok_return_restrict >>
      qpat_x_assum `fmp_frame_rel sm _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[fmp_frame_rel_def, fmp_frame_base_def, fmp_frame_lo_def] >>
      metis_tac[]) >>
  conj_tac >- (irule fmp_memory_agree_drestrict >> first_assum ACCEPT_TAC) >>
  fs[o1LowerDloadSharedTheory.ld_shared_agree_def]
QED
*)
Theorem focus_fmp_cut_invoke_pop:
  ctx_pass_stage rp (CFP_Simple VP_FmpLowering) (o1_walk_view rp 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  raw0 = w2n vs.vs_fmp /\
  (!g i u. raw_reachable vs C g i u /\ gas_cut n vs u ==>
           dalloca_no_wrap i u) /\
  frame_reachable vs C (f::stk) PG G tn fn rinst s /\ gas_cut n vs s /\
  active_inst fn rinst s /\ rinst.inst_opcode = RET /\
  opaque_use_ok fn /\ ptr_use_static_ok P (fn_pv P fn) rinst /\
  FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn rinst s /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T (f::stk) PG G tn fn s lo t
    ((tc,lc)::ts) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C rinst s = IntRet ret se /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state se)) = SOME s1 /\
  active_inst f.cf_fn next (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  active_inst fn' rinst t /\ se = s /\ ret.iret_adopt_fmp = NONE /\
  ?jr fc' j t1.
    (!fuel. step_inst fuel C' rinst t = IntRet jr t) /\
    jr.iret_values = ret.iret_values /\ jr.iret_adopt_fmp = NONE /\
    lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc' /\
    active_inst fc' j tc /\ j.inst_opcode = INVOKE /\
    j.inst_id = f.cf_inst.inst_id /\ j.inst_outputs = f.cf_inst.inst_outputs /\
    bind_outputs j.inst_outputs jr.iret_values
      (adopt_return_fmp jr (merge_callee_state tc t)) = SOME t1 /\
    fmp_stage_rel_with_marks D C' (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      fmp0 raw0 eom F stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) lc
      (t1 with vs_inst_idx := SUC tc.vs_inst_idx) ts
Proof
  strip_tac >> drule_then assume_tac fmp_stage_rel_with_marks_imp >>
  `MEM fn C.ctx_functions` by (drule frame_reachable_raw_certificate >> simp[]) >>
  `wf_function fn /\ make_ssa_input_ok fn` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, o1_fn_row_def, DECIDE ``3 <= 4``]) >>
  `active_inst fn' rinst t` by
    (irule fmpStageOpCodeTheory.fmp_stage_target_inst_from_layout >>
     simp[MEM, fmpRestoreCheckTheory.pre_fmp_opcode_def] >> metis_tac[]) >>
  drule_all fmp_focus_ret_point >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `q` (qx_choose_then `jr`
      (CONJUNCTS_THEN2 (K ALL_TAC) strip_assume_tac))))) >>
  `!fuel. step_inst fuel C' rinst t = IntRet jr t` by
    (`!ops. eval_operands ops (t with vs_inst_idx := q) = eval_operands ops t` by
       (Induct >> simp[eval_operands_def] >>
        Cases_on `h` >> simp[eval_operands_def, eval_operand_def, lookup_var_def]) >>
     qpat_x_assum `!k'. step_inst k' _ _ _ = _` (qspec_then `0` mp_tac) >>
     simp[step_inst_non_invoke, step_inst_base_def] >>
     Cases_on `eval_operands rinst.inst_operands t` >> simp[] >>
     rename1 `eval_operands _ _ = SOME vals` >> Cases_on `vals` >> simp[]) >>
  `s.vs_call_ctx = f.cf_state.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> simp[]) >>
  drule fmp_stage_saved_source >>
  disch_then (qspecl_then [`[]`,`f`,`stk`] (strip_assume_tac o SRULE [])) >>
  `MEM f.cf_fn C.ctx_functions` by
    (qpat_assum `frame_reachable _ _ stk _ _ _ _ _ _`
       (mp_tac o MATCH_MP frame_reachable_raw_certificate) >> simp[]) >>
  `ssa_form f.cf_fn /\ pre_fmp_syntax_ok f.cf_fn` by
    (fs[fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o cj 3 o REWRITE_RULE [fmp_stage_rel_with_marks_def]) >>
  drule_all pop_saved_restrict >> strip_tac >>
  qpat_x_assum `fmp_saved_rel_with_marks _ (DRESTRICT _ _) _ _ (f::stk) _`
    (strip_assume_tac o REWRITE_RULE [fmp_saved_rel_with_marks_def]) >>
  rename1 `lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc'` >>
  qpat_assum `tn0.t_var = f.cf_tvar` (fn th =>
    qpat_x_assum `fmp_frame_rel_with_marks (DRESTRICT _ _) _ _ _ _ _ _ _ _ _ _ _ _ _`
      (assume_tac o REWRITE_RULE [GSYM th])) >>
  drule_all pop_resume_caller >>
  disch_then (qspec_then `t` strip_assume_tac) >>
  simp[] >> qexistsl [`j`,`t1`] >> simp[] >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < w2n f.cf_state.vs_fmp ==>
       c+z <= lc /\ b+z <= w2n f.cf_state.vs_fmp` by
    (qpat_x_assum `fmp_frame_rel sm _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss())
         [fmp_frame_rel_def, LET_THM, fmp_frame_base_def, fmp_frame_lo_def]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _` drule >> simp[]) >>
  (* Popping removes the active callee from the snapshot, not its floor. *)
  `fmp_locked_floor C' fmp0 raw0 f.cf_fn f.cf_state lc stk ts floor` by
    (qpat_assum `fmp_locked_floor _ _ _ fn _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[fmp_locked_floor_def, fmp_entry_snapshot_def] >> simp[]) >>
  `!fn' infos ctx runner.
     lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fn' /\
     fmp_stage_lowered infos ctx runner f.cf_fn fn' /\ fn_is_context_entry ctx f.cf_fn ==>
     fmp_stage_entry_phase infos ctx f.cf_fn f.cf_state.vs_current_bb
       (SUC f.cf_state.vs_inst_idx) =
     fmp_stage_entry_phase infos ctx f.cf_fn f.cf_state.vs_current_bb f.cf_state.vs_inst_idx` by
    (qx_gen_tac `floor_fn` >> rpt gen_tac >> strip_tac >>
     irule fmp_entry_phase_ordinary_suc >> rpt gen_tac >> disch_tac >>
     `o1_fn_shape C f.cf_fn` by fs[o1_ctx_shape_def, EVERY_MEM] >>
     `lookup_function f.cf_fn.fn_name C.ctx_functions = SOME f.cf_fn` by
       (irule venomInstPropsTheory.lookup_function_self >>
        gvs[o1_ctx_shape_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
     `f.cf_fn.fn_fmp_signature = NONE` by fs[fmp_free_ctx_def, EVERY_MEM] >>
     drule_all focus_fmp_selected_root_pin >> strip_tac >>
     `!rl r. fmp_stage_root infos ctx f.cf_fn = SOME (rl,r) ==>
          (fn_is_context_entry ctx f.cf_fn ==> entry_fn_no_params f.cf_fn)` by
       (fs[o1_fn_shape_def] >> metis_tac[optionTheory.SOME_11]) >>
     qpat_assum `active_inst f.cf_fn f.cf_inst f.cf_state`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     `lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb` by
       metis_tac[o1_fn_shape_def, venomExecProofsTheory.wf_lookup_block] >>
     irule fmp_ordinary_root_at_boundary >>
     qexistsl [`bb`,`ctx`,`f.cf_fn`,`floor_fn`,`infos`,`f.cf_state.vs_current_bb`,`rl`,`runner`] >>
     simp[MEM]) >>
  `fmp_locked_floor C' fmp0 raw0 f.cf_fn
     (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) lc stk ts floor` by
    (irule fmp_locked_floor_ordinary_suc >> simp[] >>
     reverse conj_tac >- gvs[venom_state_component_equality, merge_callee_state_def] >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!fn' infos ctx runner. _` (qspec_then `fc'` drule_all) >> simp[]) >>
  simp[NoAsms, fmp_stage_rel_with_marks_def] >>
  gvs[venom_state_component_equality, merge_callee_state_def] >>
  conj_tac >- (irule fmp_sites_ok_return_restrict >> metis_tac[]) >>
  reverse conj_tac >- fs[o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  qexists `floor` >> simp[] >>
  reverse conj_tac >- (irule fmp_memory_agree_drestrict >> first_assum ACCEPT_TAC) >>
  Cases_on `floor` >> gvs[] >>
  irule fmp_sites_ok_return_restrict >> metis_tac[]
QED
