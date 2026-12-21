Theory fmpStageFmpStepsRetCaller
Ancestors
  fmpStageOpFrame fmpStageControl fmpStageOpBase fmpStageReclaimSound fmpStageRel
  fmpLowerReclaimPlan fmpLedgerProps livenessProofs ptrDiscipline
  o1PassContract venomExecSemantics venomState venomInst rich_list
  fmpStageFmpStepsRetInvokeCode fmpStageFmpStepsRetBind
  fmpStageFmpStepsRetAnalysis fmpStageFmpStepsRetFresh
  fmpStageFmpStepsRetExec fmpStageFmpStepsRetSource
  fmpStageFmpStepsLedgerRestrict fmpStageSourceRestore ptrDisciplineCallCtx
  dftGasInvCallPartner frameHistoryCfg simplifyCfgPhiSemantics
  venomWfProps contextCodegenRel fmpReclaimDefs fmpAnalysisDefs list finite_map
  fmpStageFmpStepsRetpcErasedLive fmpSourceErasedPoint fmpRestoreErase
  fmpRestoreErasePlan fmpRestoreEraseShape venomWf
  fmpStageFocus irSupply contextActiveInstProps fmpStageFmpStepsLive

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

Theorem fmp_return_caller_frame_at:
  EVERY wf_function C.ctx_functions /\ wf_function fn /\ ssa_form fn /\
  pre_fmp_syntax_ok fn /\ frame_reachable F vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  active_inst fn' j t /\ j.inst_outputs = inst.inst_outputs /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo T fn fn' PG G tn.t_var s t /\
  ret.iret_adopt_fmp = NONE /\ ret'.iret_adopt_fmp = NONE /\
  ret'.iret_values = ret.iret_values /\
  bind_outputs inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME s1 /\
  active_inst fn next (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?t1.
    bind_outputs j.inst_outputs ret'.iret_values
      (adopt_return_fmp ret' (merge_callee_state t te)) = SOME t1 /\
    fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F fn fn' PG
      (DRESTRICT G (COMPL (set inst.inst_outputs)))
      (DRESTRICT tn.t_var (COMPL (set inst.inst_outputs)))
      (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  simp[] >> strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `ALL_DISTINCT inst.inst_outputs` by
    (irule all_distinct_flat_map_member >>
     qexists_tac `fn_insts fn` >> gvs[ssa_form_def, SF ETA_ss]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[wf_function_def, fn_labels_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (qpat_assum `active_inst fn inst s`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  qpat_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
  `~MEM runner j.inst_outputs` by
    (drule fmp_stage_runner_fresh >> strip_tac >>
     spose_not_then assume_tac >>
     qpat_x_assum `~MEM runner (fn_ir_vars fn)` mp_tac >>
     simp[fn_ir_vars_member] >>
     qexistsl_tac [`bb`, `inst`] >> gvs[EL_MEM]) >>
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
        mp_tac (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`,
          `fn` |-> `fn`, `fn'` |-> `fn'`, `runner` |-> `runner`,
          `lbl` |-> `s.vs_current_bb`, `idx` |-> `s.vs_inst_idx`,
          `bb` |-> `bb`] fmp_return_root_excluded) >>
        simp[]) >>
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
  qexists_tac `t1` >>
  conj_tac >- metis_tac[] >>
  simp[fmp_frame_rel_at_def] >>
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
  Cases_on `fn_is_context_entry ctx fn` >> fs[] >>
  rpt conj_tac >> first_x_assum irule >> simp[]
QED

Theorem fmp_return_caller:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\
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
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ wf_function fn /\ ssa_form fn` by
    gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_frame_rel_at_iff]) >>
  `fmp_stage_lowered infos ctx runner fn fn'` by fs[fmp_frame_rel_at_def] >>
  drule_all fmp_return_saved_invoke_boundary >> strip_tac >>
  drule_all fmp_return_caller_frame_at >>
  disch_then (qspec_then `te` strip_assume_tac) >>
  qexistsl_tac [`j`, `t1`] >> simp[fmp_frame_rel_at_iff] >>
  qexistsl_tac [`infos`, `ctx`, `runner`, `seed`] >> simp[]
QED
