Theory fmpStageFmpStepsRetCaller
Ancestors
  fmpStageRelWithMarks fmpStageOpFrame fmpStageControl fmpStageOpBase fmpStageReclaimSound fmpStageRel
  fmpLowerReclaimPlan fmpLedgerProps livenessProofs ptrDiscipline
  o1PassContract venomExecSemantics venomState venomInst rich_list
  fmpStageFmpStepsRetInvokeCode fmpStageFmpStepsRetBind
  fmpStageFmpStepsRetAnalysis fmpStageFmpStepsRetFresh
  fmpStageFmpStepsRetExec fmpStageFmpStepsRetSource
  fmpStageFmpStepsLedgerRestrict ptrDisciplineCallCtx
  dftGasInvCallPartner frameHistoryCfg simplifyCfgPhiSemantics
  venomWfProps contextCodegenRel fmpReclaimDefs fmpAnalysisDefs list finite_map
  fmpStageFmpStepsRetpcErasedLive fmpSourceErasedPoint fmpRestoreErase
  fmpRestoreErasePlan fmpRestoreEraseShape venomWf

(* The saved target frame is already past the current point's restore. *)
Theorem fmp_return_tidx_suc:
  ~MEM (EL idx insts).inst_opcode [DALLOCA; SETFMP] /\
  (!rl rp. root = SOME (rl,rp) /\ lbl = rl ==> rp <> SUC idx) ==>
  fmp_stage_tidx plan root lbl insts (SUC idx) =
    SUC (fmp_stage_tidx plan root lbl insts idx +
         (if (lbl,idx) IN FDOM plan then 1 else 0))
Proof
  strip_tac >> fs[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root`
  >- (simp[] >> decide_tac) >>
  rename1 `SOME x` >> PairCases_on `x` >>
  simp[] >> rw[] >> fs[arithmeticTheory.ADD_CLAUSES]
QED

Theorem fmp_return_caller_source_facts[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  wf_function fn /\ ALL_DISTINCT inst.inst_outputs /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[frame_reachable_dfs] >>
  `wf_function fn /\ ALL_DISTINCT inst.inst_outputs` by
    (conj_tac >- gvs[o1_fn_shape_def] >>
     irule all_distinct_flat_map_member >>
     qexists_tac `fn_insts fn` >> gvs[venomWfTheory.ssa_form_def, SF ETA_ss]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[venomWfTheory.wf_function_def, fn_labels_def] >>
  simp[] >> gvs[active_inst_def] >>
  metis_tac[venomExecProofsTheory.wf_lookup_block]
QED

Triviality fmp_return_caller_frame:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  (if marked then
     fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t
   else fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t) /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  ret'.iret_values = ret.iret_values /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 /\
  active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?j t1. active_inst fn' j t /\ j.inst_outputs = inst.inst_outputs /\
    bind_outputs j.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state t te)) = SOME t1 /\
    (if marked then fmp_frame_rel_with_marks else fmp_frame_rel)
      sm fmp0 raw0 eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set inst.inst_outputs)))
      (DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  Cases_on `marked` >> simp[] >>
  (strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  drule_all fmp_return_caller_source_facts >> strip_tac >>
  FIRST
    [qpat_assum `fmp_frame_rel_with_marks _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (fn th =>
         (assume_tac (MATCH_MP fmp_frame_rel_with_marks_imp th) >>
          strip_assume_tac (SRULE [fmp_frame_rel_with_marks_def, LET_THM] th))),
     qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SRULE [fmp_frame_rel_def, LET_THM])] >>
  drule_all fmp_return_saved_invoke_boundary >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    gvs[fmp_stage_ctx_def, o1PassContractTheory.o1_ctx_shape_def,
        o1PassContractTheory.o1_fn_shape_def, EVERY_MEM] >>
  drule_all fmp_source_erased_reachable >> strip_tac >>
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
  `fmp_env_rel sm fn live G tn.t_var s t` by gvs[Abbr `live`] >>
  drule_all fmp_return_bind_caller_at >>
  disch_then (qspec_then `te` strip_assume_tac) >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  `!rl rp. fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME (rl,rp) /\
       s.vs_current_bb = rl ==> rp <> SUC s.vs_inst_idx` by
    (Cases_on `fmp_stage_root infos ctx fn` >-
       simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_stage_root infos ctx fn = SOME p` >> PairCases_on `p` >>
     reverse (Cases_on `fn_is_context_entry ctx fn`) >-
       (simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
        metis_tac[]) >>
     Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >-
       simp[fmp_stage_roots_def, fmp_stage_root_at_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME roots` >>
     reverse (Cases_on `MEM s.vs_current_bb roots`) >-
       (`fmp_stage_root_at infos ctx fn s.vs_current_bb = NONE` by
          (simp[fmp_stage_roots_def, fmp_stage_root_at_def] >>
           simp[alistTheory.ALOOKUP_NONE, MAP_MAP_o, combinTheory.o_DEF]) >> simp[]) >>
     `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
        [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
     drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_root_at_active >> strip_tac >> simp[] >> decide_tac) >>
  `fmp_stage_before_root infos ctx fn s.vs_current_bb (SUC s.vs_inst_idx) =
   fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` by
    (simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def] >>
     Cases_on `fmp_stage_root_at infos ctx fn s.vs_current_bb` >> simp[] >>
     rename1 `fmp_stage_root_at infos ctx fn s.vs_current_bb = SOME p` >> PairCases_on `p` >>
     `p1 <> SUC s.vs_inst_idx` by
       (`p0 = s.vs_current_bb` by
          (qpat_x_assum `fmp_stage_root_at _ _ _ _ = SOME _` mp_tac >>
           simp[fmp_stage_root_at_def, optionTheory.OPTION_MAP_EQ_SOME] >> metis_tac[]) >>
        qpat_x_assum `!rl rp. SOME (p0,p1) = SOME (rl,rp) /\ _ ==> _`
          (qspecl_then [`p0`,`p1`] mp_tac) >> simp[]) >>
     `((p1 <= SUC s.vs_inst_idx) = (p1 <= s.vs_inst_idx)) /\
      ((SUC s.vs_inst_idx < p1) = (s.vs_inst_idx < p1))` by decide_tac >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn s.vs_current_bb)
       s.vs_current_bb bb.bb_instructions (SUC s.vs_inst_idx) = SUC t.vs_inst_idx` by
    (irule EQ_TRANS >> irule_at (Pos hd) fmp_return_tidx_suc >> simp[] >>
     qpat_x_assum `!rl rp. fmp_stage_root_at _ _ _ _ = SOME _ /\ _ ==> _`
       (qspecl_then [`s.vs_current_bb`,`SUC s.vs_inst_idx`] mp_tac) >> simp[]) >>
  `fmp_stage_roots infos ctx fn <> [] ==> ~fmp_clears_marks infos inst` by
    (strip_tac >>
     `fmp_stage_root infos ctx fn <> NONE` by
       (strip_tac >> gvs[fmp_stage_roots_def]) >>
     drule_all fmpStageFmpStepsInvokePositionTheory.fmp_stage_invoke_at >>
     disch_then (qx_choose_then `target_bb` (qx_choose_then `pos`
       (map_every assume_tac o CONJUNCTS))) >>
     qpat_x_assum `(_ /\ _) \/ (?sp sp'. _)` mp_tac >>
     simp[] >> disch_then strip_assume_tac >>
     `t.vs_inst_idx = pos` by
       (qpat_assum `t.vs_inst_idx = _` mp_tac >>
        qpat_assum `pos = _` mp_tac >>
        simp[] >> decide_tac) >>
     `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
       (drule_all fmpStageRunnerFactsTheory.fmp_stage_lowered_shape >> simp[fn_labels_def]) >>
     `j = EL pos target_bb.bb_instructions` by
       (qpat_assum `active_inst fn' j t` (strip_assume_tac o REWRITE_RULE[active_inst_def]) >>
        rename1 `MEM active_bb fn'.fn_blocks` >>
        `lookup_block s.vs_current_bb fn'.fn_blocks = SOME active_bb` by
          (irule venomExecPropsTheory.MEM_lookup_block >> simp[]) >> gvs[]) >>
     irule fmp_return_saved_invoke_nonclearing >> simp[] >>
     qexistsl_tac [`strip_ctx_dalloca_restores ctx`,`j`,`runner`] >> simp[] >>
     metis_tac[]) >>
  qpat_x_assum `t.vs_inst_idx = _` kall_tac >>
  qexistsl_tac [`j`,`t1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[] >>
  simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >>
  qexistsl_tac [`infos`,`ctx`,`runner`] >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb /\
   s1.vs_prev_bb = t1.vs_prev_bb /\ s1.vs_call_ctx = t1.vs_call_ctx /\
   s1.vs_tx_ctx = t1.vs_tx_ctx /\ s1.vs_block_ctx = t1.vs_block_ctx /\
   s1.vs_data_section = t1.vs_data_section /\ s1.vs_labels = t1.vs_labels /\
   s1.vs_code = t1.vs_code /\ s1.vs_prev_hashes = t1.vs_prev_hashes /\
   w2n s1.vs_initial_fmp = raw0 /\ w2n t1.vs_initial_fmp = fmp0 /\
   s1.vs_fmp = s.vs_fmp /\ s1.vs_params = s.vs_params /\ t1.vs_params = t.vs_params` by
    gvs[merge_callee_state_def, venom_state_component_equality] >>
  simp[Abbr `live'`] >>
  conj_tac >- fs[fmp_params_rel_def] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  conj_tac >-
    (rpt strip_tac >> qpat_assum `!b z c id. FLOOKUP sm (b,z) = _ ==> _`
       drule >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> fs[] >>
  qabbrev_tac `erased = strip_dalloca_restores fn` >>
  qabbrev_tac `idx = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  qabbrev_tac `ebb = bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `lookup_block s.vs_current_bb erased.fn_blocks = SOME ebb` by
    simp[Abbr `erased`, Abbr `ebb`, fmp_strip_lookup_block] >>
  `idx < LENGTH ebb.bb_instructions /\ EL idx ebb.bb_instructions = inst` by
    (mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `n` |-> `s.vs_inst_idx`]
       fmp_erased_index_insts) >>
     simp[Abbr `ebb`, Abbr `idx`]) >>
  `MEM ebb erased.fn_blocks /\ ebb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) erased.fn_blocks)` by
    fs[Abbr `erased`, GSYM fn_labels_def] >>
  `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) = SUC idx` by
    simp[fmp_erased_index_suc, Abbr `idx`] >>
  `~fmp_clears_marks infos (EL idx ebb.bb_instructions)` by simp[] >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
    (fn th => RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [th])) >>
  `df_at NONE states ebb.bb_label idx = SOME st` by fs[Abbr `idx`] >>
  mp_tac (Q.INST [`fn` |-> `erased`, `bb` |-> `ebb`,
    `k` |-> `idx`, `infos` |-> `infos`, `env` |-> `env`,
    `states` |-> `states`, `st` |-> `st`] fmp_return_analysis_suc) >>
  simp[] >> strip_tac >>
  qexists_tac `st'` >>
  simp[] >>
  conj_tac
  >- (fs[Abbr `live`] >>
      simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT,
           pred_setTheory.IN_COMPL, pred_setTheory.IN_INTER] >>
      rpt strip_tac >>
      qpat_x_assum `fmp_frame_covers sm env eb lo _`
        (irule o SRULE [fmp_frame_covers_def, FLOOKUP_DRESTRICT]) >>
      conj_tac >- (qexistsl_tac [`b`, `c`, `z`] >> simp[]) >>
      first_x_assum irule >> simp[]) >>
  Cases_on `fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx` >> fs[]
  >- gvs[] >>
  conj_tac >-
    (qpat_assum `lookup_var runner t = _` (assume_tac o REWRITE_RULE[lookup_var_def]) >>
     drule_all inv_bind_outputs_lookup_outside >>
     simp[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  qexists_tac `regions` >> fs[] >>
  `!r. MEM r regions ==> ~MEM r.fr_mark j.inst_outputs` by
    (rpt strip_tac >>
      `MEM r.fr_mark (MAP (\r. r.fr_mark) regions)` by
        (simp[MEM_MAP] >> qexists_tac `r` >> simp[]) >>
      `MEM r.fr_mark st'.frs_stack` by
        (qpat_x_assum `MEM r.fr_mark (MAP _ regions)` mp_tac >> simp[]) >>
      `fmp_dalloca_output erased r.fr_mark` by
        (mp_tac (Q.INST [`fn` |-> `erased`, `infos` |-> `infos`,
           `states` |-> `states`, `lbl` |-> `s.vs_current_bb`,
           `idx` |-> `SUC idx`, `st` |-> `st'`] fmpStepAnalysisTheory.fmp_reclaim_states_stack) >>
         simp[EVERY_MEM] >>
         disch_then (qspec_then `r.fr_mark` match_mp_tac) >>
         qpat_assum `st'.frs_stack = _` (fn eq =>
           qpat_assum `MEM r.fr_mark st'.frs_stack`
             (ACCEPT_TAC o ONCE_REWRITE_RULE [eq]))) >>
      qpat_x_assum `fmp_dalloca_output erased _`
        (qx_choose_then `alloc` strip_assume_tac o SIMP_RULE (srw_ss())
          [fmpStepStackTheory.fmp_dalloca_output_def]) >>
      spose_not_then assume_tac >>
      `MEM r.fr_mark inst.inst_outputs` by metis_tac[] >>
      `alloc = inst` by
        (mp_tac (Q.SPECL [`fn`, `alloc`, `inst`, `r.fr_mark`] ssa_outputs_same_inst) >>
         fs[GSYM fn_insts_def, Abbr `erased`,
            fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER]) >>
      gvs[]) >>
  conj_tac
  >- (mp_tac (Q.INST [`t` |-> `t`, `outs` |-> `j.inst_outputs`,
          `vals` |-> `ret'.iret_values`, `ret` |-> `ret'`,
          `callee` |-> `te`, `t'` |-> `t1`, `idx` |-> `SUC t.vs_inst_idx`,
          `insts` |-> `fn_insts fn`, `lo` |-> `lo`, `env` |-> `env`,
          `regions` |-> `regions`] fmp_return_ledger_bind) >>
      simp[]) >>
  `!u. MEM (Var u) inst.inst_operands ==> MEM u live` by
    (rpt strip_tac >>
     qspecl_then [`erased`, `s.vs_current_bb`, `ebb`, `idx`, `u`]
       mp_tac live_vars_at_uses >>
     simp[Abbr `live`, Abbr `idx`, Abbr `erased`,
          fmp_strip_wf_function, operand_var_in_inst_uses]) >>
  `!id. ~fmp_allocation_live env (fn_insts erased) live id ==>
       ~fmp_allocation_live env (fn_insts erased)
         (live_vars_at (liveness_analyze erased) s.vs_current_bb (SUC idx)) id` by
    (simp[fmpAliasDefsTheory.fmp_allocation_live_def, EXISTS_MEM] >> rpt strip_tac >>
     Cases_on `MEM id (fmp_bases env v)` >> simp[] >>
     spose_not_then assume_tac >>
     Cases_on `MEM v inst.inst_outputs`
     >- (drule_all fmpAliasPropsTheory.fmp_base_analyze_origin >> strip_tac >>
         drule fmpAliasPropsTheory.fmp_base_output_member >> strip_tac >>
         `i = inst` by
           (mp_tac (Q.SPECL [`fn`, `i`, `inst`, `v`] ssa_outputs_same_inst) >>
            fs[GSYM fn_insts_def, Abbr `erased`, fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER]) >>
         gvs[] >> metis_tac[]) >>
     metis_tac[]) >>
  `!offset base.
      fmp_stage_frontier infos fn erased env live sm offset base lo regions s.vs_fmp ==>
      fmp_stage_frontier infos fn erased env
        (live_vars_at (liveness_analyze erased) s.vs_current_bb (SUC idx))
        sm offset base lo regions s.vs_fmp` by
    (simp[fmp_stage_frontier_def] >> rpt gen_tac >> strip_tac >> simp[] >>
     rename1 `get_instruction restore_bb restore_idx = SOME restore` >>
     rename1 `oEL restore_block fn.fn_blocks = SOME restore_bb` >>
     disj2_tac >>
     qexistsl_tac [`restore_block`, `restore_idx`, `restore_bb`, `restore`] >> simp[]) >>
  `!seed base. fmp_ledger_source_marks seed base s regions ==>
      fmp_ledger_source_marks seed base
        (s1 with vs_inst_idx := SUC s.vs_inst_idx) regions` by
    (rpt strip_tac >> irule fmp_ledger_source_marks_frame >>
     qexistsl_tac [`regions`, `s`] >> simp[] >>
     rpt strip_tac >>
     `~MEM r.fr_mark inst.inst_outputs` by metis_tac[] >>
     `lookup_var r.fr_mark s1 =
        lookup_var r.fr_mark (adopt_return_fmp ret (merge_callee_state s se))` by
       (irule inv_bind_outputs_lookup_outside >>
        qexistsl_tac [`inst.inst_outputs`, `ret.iret_values`] >> simp[]) >>
     pop_assum mp_tac >>
     simp[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  Cases_on `fn_is_context_entry ctx fn` >> fs[]
  >- (qexists_tac `seed` >> simp[]) >>
  rpt conj_tac >> first_x_assum irule >> simp[])
QED

Theorem fmp_return_caller:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  ret'.iret_values = ret.iret_values /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 /\
  active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?j t1. active_inst fn' j t /\ j.inst_outputs = inst.inst_outputs /\
    bind_outputs j.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state t te)) = SOME t1 /\
    fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set inst.inst_outputs)))
      (DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  mp_tac (Q.INST [`marked` |-> `F`] fmp_return_caller_frame) >> simp[]
QED

Triviality fmp_return_caller_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  ret'.iret_values = ret.iret_values /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 /\
  active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?j t1. active_inst fn' j t /\ j.inst_outputs = inst.inst_outputs /\
    bind_outputs j.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state t te)) = SOME t1 /\
    fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set inst.inst_outputs)))
      (DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  mp_tac (Q.INST [`marked` |-> `T`] fmp_return_caller_frame) >> simp[]
QED

Triviality fmp_frame_rel_with_marks_drestrict:
  fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo restored fn fn' PG G tv s t /\
  (!v x b z. FLOOKUP s.vs_vars v = SOME x /\
     MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       s.vs_current_bb
       (fmp_erased_index
         (case lookup_block s.vs_current_bb fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)) /\
     ~retpc_var fn v /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
     FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) /\
  (!k b z. k < LENGTH s.vs_params /\ k < LENGTH PG /\
     EL k PG = SOME (b,z) /\ 0 < z ==>
     FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) ==>
  fmp_frame_rel_with_marks (DRESTRICT sm keep) fmp0 raw0 eb elo lo restored
    fn fn' PG G tv s t
Proof
  rw[fmp_frame_rel_with_marks_def] >>
  qexistsl [`infos`, `ctx`, `runner`] >> simp[] >>
  `!b z c id. FLOOKUP (DRESTRICT sm keep) (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)` by
    (simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  `!b z c id. FLOOKUP (DRESTRICT sm keep) (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo)` by
    (simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  conj_tac >- (irule fmp_env_rel_transport >> metis_tac[]) >>
  conj_tac >- (irule fmp_params_rel_transport >> metis_tac[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[]
  >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[fmp_frame_covers_drestrict] >>
  IF_CASES_TAC >> gvs[] >>
  qexists `regions` >> simp[] >>
  conj_tac >- simp[fmp_ledger_link_drestrict] >>
  Cases_on `fn_is_context_entry ctx fn` >> fs[] >>
  rpt (qexists_tac `seed`) >> simp[] >>
  qpat_assum `fmp_stage_frontier _ _ _ _ _ sm _ _ _ _ _`
    (fn th => POP_ASSUM_LIST (K ALL_TAC) >> mp_tac th) >>
  simp[fmp_stage_frontier_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED

Triviality fmp_saved_rel_with_marks_drestrict:
  fmp_saved_rel_with_marks C' sm fmp0 raw0 stk ts /\
  (!f v x b z. MEM f stk /\ FLOOKUP f.cf_state.vs_vars v = SOME x /\
     MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
       f.cf_state.vs_current_bb
       (fmp_erased_index
         (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)) /\
     ~retpc_var f.cf_fn v /\ FLOOKUP f.cf_prov v = SOME (b,z) /\
     0 < z ==> FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) /\
  (!f k b z. MEM f stk /\ k < LENGTH f.cf_state.vs_params /\
     k < LENGTH f.cf_params /\ EL k f.cf_params = SOME (b,z) /\
     0 < z ==> FLOOKUP (DRESTRICT sm keep) (b,z) = FLOOKUP sm (b,z)) ==>
  fmp_saved_rel_with_marks C' (DRESTRICT sm keep) fmp0 raw0 stk ts
Proof
  qid_spec_tac `ts` >> Induct_on `stk` >>
  Cases_on `ts` >> simp[fmp_saved_rel_with_marks_def] >>
  rpt strip_tac >> PairCases_on `h` >> gvs[fmp_saved_rel_with_marks_def] >>
  conj_tac
  >- (irule fmp_frame_rel_with_marks_drestrict >> metis_tac[]) >>
  first_x_assum irule >> metis_tac[MEM]
QED

Triviality fmp_return_saved_with_marks_restrict:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  fmp_saved_rel_with_marks C' sm fmp0 raw0 stk ts /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= cut) stk ==>
  fmp_saved_rel_with_marks C' (DRESTRICT sm {key | FST key < cut}) fmp0 raw0 stk ts
Proof
  strip_tac >> irule fmp_saved_rel_with_marks_drestrict >> simp[] >> conj_tac
  >- (rpt strip_tac >> `b < cut` suffices_by simp[FLOOKUP_DRESTRICT] >>
      `?pre rest. stk = pre ++ f::rest` by metis_tac[MEM_SPLIT] >>
      gvs[] >> drule_all fmp_stage_saved_facts >> strip_tac >>
      gvs[EVERY_MEM] >> res_tac >> decide_tac) >>
  rpt strip_tac >> `b < cut` suffices_by simp[FLOOKUP_DRESTRICT] >>
  `?pre rest. stk = pre ++ f::rest` by metis_tac[MEM_SPLIT] >>
  gvs[] >> drule_all fmp_stage_saved_facts >> strip_tac >>
  fs[EVERY_EL] >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[] >> strip_tac >> fs[EVERY_MEM] >> res_tac >> decide_tac
QED

Theorem fmp_stage_invoke_return_with_marks:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C (f::stk) PG G tn fn rinst s /\
  active_inst fn rinst s /\ ~s.vs_halted /\
  fmp_stage_rel_with_marks D C' sm fmp0 raw0 eom T (f::stk) PG G tn fn s lo t
    ((tc,lc)::ts) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' rinst' t /\
  step_inst k C rinst s = IntRet ret s_end /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
    SOME s' /\
  active_inst f.cf_fn inst'
    (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  ?ret' t_end fc' ivk' t'.
    (!k'. step_inst k' C' rinst' t = IntRet ret' t_end) /\
    ret'.iret_values = ret.iret_values /\
    lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc' /\
    active_inst fc' ivk' tc /\
    bind_outputs ivk'.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state tc t_end)) = SOME t' /\
    fmp_stage_rel_with_marks D C'
      (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      fmp0 raw0 eom F stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var :=
         DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) lc
      (t' with vs_inst_idx := SUC tc.vs_inst_idx) ts
Proof
  strip_tac >>
  `s.vs_call_ctx = f.cf_state.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> simp[]) >>
  drule fmp_stage_rel_with_marks_imp >> strip_tac >>
  drule_all fmp_stage_ret_exec >> strip_tac >> gvs[] >>
  `?tn0. tn0.t_var = f.cf_tvar /\
    frame_reachable vs C stk f.cf_params f.cf_prov tn0
      f.cf_fn f.cf_inst f.cf_state /\
    active_inst f.cf_fn f.cf_inst f.cf_state /\
    f.cf_inst.inst_opcode = INVOKE /\
    EVERY (\g. w2n g.cf_state.vs_fmp <= w2n f.cf_state.vs_fmp) stk` by
    (mp_tac (Q.INST [`pre` |-> `[]`, `rest` |-> `stk`,
                      `inst` |-> `rinst`] fmp_stage_saved_facts) >>
     simp[] >> metis_tac[]) >>
  `fmp_saved_rel_with_marks C' (DRESTRICT sm {key | FST key < w2n f.cf_state.vs_fmp})
      (w2n vs'.vs_initial_fmp) (w2n fmp) (f::stk) ((tc,lc)::ts)` by
    (irule fmp_return_saved_with_marks_restrict >> simp[] >>
     conj_tac >- fs[fmp_stage_rel_with_marks_def] >> metis_tac[]) >>
  fs[fmp_saved_rel_with_marks_def] >>
  drule_at (Pos (el 2)) fmp_return_caller_with_marks >> simp[] >>
  disch_then drule_all >>
  disch_then (qspec_then `t` strip_assume_tac) >>
  qexistsl_tac [`j`,`t1`] >> simp[] >>
  simp[fmp_stage_rel_with_marks_def] >>
  qspec_then `\u. u with vs_vars := FEMPTY` mp_tac
    venomInstProofs1Theory.bind_outputs_preserves >>
  simp[update_var_def] >> disch_then imp_res_tac >>
  gvs[venom_state_component_equality, adopt_return_fmp_def,
     merge_callee_state_def] >>
  fs[fmp_stage_rel_def] >>
  `!b z c id.
    FLOOKUP sm (b,z) = SOME (c,id) /\ b < w2n f.cf_state.vs_fmp ==>
    c + z <= lc /\ b + z <= w2n f.cf_state.vs_fmp` by
    (rpt strip_tac >>
     qpat_assum `fmp_frame_rel sm _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o
        SIMP_RULE (srw_ss())
          [fmp_frame_rel_def, fmp_frame_base_def, fmp_frame_lo_def, LET_THM]) >>
     qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _`
       drule >>
     simp[]) >>
  conj_tac >- metis_tac[fmp_sites_ok_return_restrict] >>
  conj_tac
  >- (qexists_tac `floor` >>
      conj_tac
      >- (irule fmp_locked_floor_ordinary_suc >> simp[] >>
          conj_tac
          >- (rpt strip_tac >>
              irule fmp_entry_phase_ordinary_suc >>
              `MEM f.cf_fn C.ctx_functions /\ o1_fn_shape C f.cf_fn` by
                (drule_all_then strip_assume_tac
                   (Q.INST [`fn` |-> `f.cf_fn`, `s` |-> `f.cf_state`,
                            `inst` |-> `f.cf_inst`] fmp_stage_frame_facts) >>
                 simp[]) >>
              `~MEM f.cf_inst.inst_opcode [PHI; RETPC_PARAM]` by simp[] >>
              metis_tac[fmp_ordinary_root_boundary]) >>
          PURE_REWRITE_TAC [fmp_locked_floor_def] >>
          qpat_assum `fmp_locked_floor _ _ _ fn s lo (f::stk) _ floor`
            (MATCH_ACCEPT_TAC o
             PURE_REWRITE_RULE [fmp_locked_floor_def, fmp_entry_snapshot_def])) >>
      conj_tac
      >- (Cases_on `floor` >> fs[] >>
          metis_tac[fmp_sites_ok_return_restrict]) >>
      metis_tac[fmp_memory_agree_drestrict]) >>
  fs[o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  qpat_assum `s.vs_call_ctx = f.cf_state.vs_call_ctx`
    (fn th => once_rewrite_tac[GSYM th]) >> simp[]
QED
