Theory fmpStageFmpStepsRetpcFrame
Ancestors
  venomPassDispatcher
  fmpStageFocus lowerDloadSafetyRetpcEffects
  fmpStageFmpStepsLive fmpStageFmpStepsRetpcFrameCore fmpStageFmpStepsRetpcAnalysis
  fmpStageFmpStepsRetpcState fmpStageReclaimSound
  fnBlockPlanStaticOffsetLive cfgWf venomWfProps venomExecProofs
  fmpLedgerProps contextCodegenRel venomWf o1PassContract
  cfgDefs venomInst fmpStageRel venomState ptrDiscipline
  fmpStageFmpStepsRetpcPreservation fmpStageFmpStepsRetpcNoRoot
  fmpStageFmpStepsRetpcErasedLive fmpSourceErasedPoint fmpRestoreEraseShape
  fmpRestoreErasePlan fmpStageOpBaseRoot finite_map list pred_set

Theorem fmp_retpc_covers[local]:
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_outputs = [pc] /\
  fmp_frame_covers sm env eb lo G ==>
  fmp_frame_covers sm env eb lo (step_prov PG G inst s1)
Proof
  strip_tac >> drule_all fmp_retpc_prov >>
  disch_then (qspecl_then [`s1`, `PG`, `G`] assume_tac) >>
  gvs[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

(* Freeze 1 statement
Theorem fmp_retpc_frame_preserves:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
  plan = fmp_stage_plan infos ctx fn /\
  root = fmp_stage_root infos ctx fn /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan root s.vs_current_bb insts s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn)
    s.vs_current_bb s.vs_inst_idx) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  fmp_frontier_rel fmp0 raw0 lo s.vs_fmp /\ elo <= lo /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case root of NONE => lo = elo | SOME (rl,rp) =>
    ?env states st stack.
      fmp_base_analyze (fn_insts fn) = SOME env /\
      fmp_reclaim_states infos fn = SOME states /\
      df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st /\
      stack = st.frs_stack /\ fmp_frame_covers sm env eb lo G /\
      (if s.vs_current_bb = rl /\ s.vs_inst_idx < rp then
         lo = elo /\ stack = [] /\
         (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
         (~fn_is_context_entry ctx fn ==>
           LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
           LENGTH s.vs_params < LENGTH t.vs_params /\
           EL (LENGTH s.vs_params) t.vs_params = n2w elo)
       else lookup_var runner t = SOME (n2w lo) /\
         ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
           MAP (\r. r.fr_mark) regions = stack /\
           EVERY (\r. elo <= r.fr_lo) regions /\
           fmp_ledger_link sm eb lo regions)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  ((root = NONE /\
     t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti) \/
   (root = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\ pc <> runner /\
     t1 = update_var pc t.vs_return_pc_token
       (update_var runner (n2w lo) t) with vs_inst_idx := ti)) /\
  ti = fmp_stage_tidx plan
         (fmp_stage_root_at infos ctx fn s.vs_current_bb)
         s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
*)
Theorem fmp_retpc_erased_stack_next[local]:
  wf_function fn /\
  lookup_block lbl (strip_dalloca_restores fn).fn_blocks = SOME bb /\
  e < LENGTH bb.bb_instructions /\ (EL e bb.bb_instructions).inst_opcode = RETPC_PARAM /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states lbl e = SOME st /\ st.frs_stack = [] ==>
  ?st1. df_at NONE states lbl (SUC e) = SOME st1 /\ st1.frs_stack = []
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) (strip_dalloca_restores fn).fn_blocks)` by
    metis_tac[fmp_strip_wf_function, wf_function_def, fn_labels_def] >>
  `MEM bb (strip_dalloca_restores fn).fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?st1. df_at NONE states bb.bb_label (SUC e) = SOME st1 /\
         st1.frs_stack = st.frs_stack` suffices_by simp[] >>
  irule (Q.INST [`k` |-> `e`, `inst` |-> `EL e bb.bb_instructions`]
    fmp_retpc_analysis_suc) >>
  simp[] >> rpt (goal_assum (drule_at Any)) >> fs[]
QED

Theorem fmp_retpc_frame_preserves_at:
  (root <> NONE ==> ~fn_is_context_entry ctx fn) /\
  (root = NONE /\ fn_is_context_entry ctx fn ==>
    fmp_frontier_rel fmp0 raw0 lo s.vs_fmp) /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
  plan = fmp_stage_plan infos ctx fn /\
  root = fmp_stage_root infos ctx fn /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan root s.vs_current_bb insts s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  (root <> NONE ==> fmp_frontier_rel elo eb lo s.vs_fmp) /\ elo <= lo /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case root of NONE => lo = elo | SOME (rl,rp) =>
    ?env states st stack.
      fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
      fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
      df_at NONE states s.vs_current_bb
        (fmp_erased_index insts s.vs_inst_idx) = SOME st /\
      stack = st.frs_stack /\
      fmp_frame_covers sm env eb lo
        (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)))) /\
      (if s.vs_current_bb = rl /\ s.vs_inst_idx < rp then
         lo = elo /\ stack = [] /\
         (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
         (~fn_is_context_entry ctx fn ==>
           LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
           LENGTH s.vs_params < LENGTH t.vs_params /\
           EL (LENGTH s.vs_params) t.vs_params = n2w elo)
       else lookup_var runner t = SOME (n2w lo) /\
         ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
           MAP (\r. r.fr_mark) regions = stack /\
           EVERY (\r. elo <= r.fr_lo) regions /\
           fmp_ledger_link sm eb lo regions)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  ((root = NONE /\
     t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti) \/
   (root = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\ pc <> runner /\
     t1 = update_var pc t.vs_return_pc_token
       (update_var runner (n2w lo) t) with vs_inst_idx := ti)) /\
  ti = fmp_stage_tidx plan
         (fmp_stage_root_at infos ctx fn s.vs_current_bb)
         s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  strip_tac
  >- (fs[] >> irule fmp_retpc_frame_preserves_no_root_at >>
      rpt (goal_assum (drule_at Any)) >> simp[] >>
      qexists_tac `t` >> fs[] >> metis_tac[]) >>
  `fmp_stage_root infos ctx fn = SOME (s.vs_current_bb,SUC s.vs_inst_idx)` by
    metis_tac[] >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  drule_all fmp_source_erased_active >> strip_tac >>
  fs[] >> gvs[] >>
  rename1 `lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME ebb` >>
  qabbrev_tac `e = fmp_erased_index bb.bb_instructions s.vs_inst_idx` >>
  `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) = SUC e` by
    simp[Abbr `e`, fmp_erased_index_suc, arithmeticTheory.ADD1] >>
  `?st1. df_at NONE states s.vs_current_bb (SUC e) = SOME st1 /\
         st1.frs_stack = []` by
    (irule fmp_retpc_erased_stack_next >>
     conj_tac >- (qexistsl_tac [`ebb`,`env`,`fn`,`infos`] >> simp[]) >>
     qexists_tac `st` >> simp[]) >>
  `!v. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (SUC e)) /\ v <> pc ==>
       MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb e)` by
    (simp[Abbr `e`] >> rpt strip_tac >>
     irule fmp_retpc_erased_live_back >> simp[] >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  drule_all fmp_retpc_prov >> disch_then assume_tac >>
  `fmp_ledger_link sm eb elo []` by metis_tac[fmp_retpc_empty_link] >>
  simp[fmp_frame_rel_at_def] >>
  simp[fmp_stage_roots_def, fmp_stage_before_root_def, fmp_stage_root_at_def,
       alistTheory.ALOOKUP_def, ld_retpc_taint] >>
  conj_tac
  >- (irule fmp_retpc_env_runner_next >>
      first_assum (irule_at Any) >> simp[] >>
      rpt strip_tac
      >- metis_tac[] >>
      metis_tac[fmp_stage_runner_not_erased_live]) >>
  fs[update_var_def, fmp_params_rel_def, lookup_var_def, FLOOKUP_UPDATE,
     fmp_stage_frontier_def] >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  fs[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!v b z c id. _ ==> MEM id (fmp_bases env v)` irule >>
  metis_tac[]
QED

Theorem fmp_retpc_frame_preserves:
  ~fn_is_context_entry ctx fn /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
  plan = fmp_stage_plan infos ctx fn /\
  root = fmp_stage_root infos ctx fn /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan root s.vs_current_bb insts s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  fmp_frontier_rel elo eb lo s.vs_fmp /\ elo <= lo /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case root of NONE => lo = elo | SOME (rl,rp) =>
    ?env states st stack.
      fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
      fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
      df_at NONE states s.vs_current_bb
        (fmp_erased_index insts s.vs_inst_idx) = SOME st /\
      stack = st.frs_stack /\
      fmp_frame_covers sm env eb lo
        (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)))) /\
      (if s.vs_current_bb = rl /\ s.vs_inst_idx < rp then
         lo = elo /\ stack = [] /\
         (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
         (~fn_is_context_entry ctx fn ==>
           LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
           LENGTH s.vs_params < LENGTH t.vs_params /\
           EL (LENGTH s.vs_params) t.vs_params = n2w elo)
       else lookup_var runner t = SOME (n2w lo) /\
         ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
           MAP (\r. r.fr_mark) regions = stack /\
           EVERY (\r. elo <= r.fr_lo) regions /\
           fmp_ledger_link sm eb lo regions)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  ((root = NONE /\
     t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti) \/
   (root = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\ pc <> runner /\
     t1 = update_var pc t.vs_return_pc_token
       (update_var runner (n2w lo) t) with vs_inst_idx := ti)) /\
  ti = fmp_stage_tidx plan
         (fmp_stage_root_at infos ctx fn s.vs_current_bb)
         s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  simp[fmp_frame_rel_at_iff] >>
  qexistsl [`infos`,`ctx`,`runner`,`0`] >>
  mp_tac (Q.INST [`seed` |-> `0`] fmp_retpc_frame_preserves_at) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  simp[]
QED

(* Freeze 1 statement
Theorem fmp_retpc_preserves:
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  eb = fmp_frame_base raw0 stk /\ elo = fmp_frame_lo fmp0 ts /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  plan = fmp_stage_plan infos ctx fn /\
  root = fmp_stage_root infos ctx fn /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan root s.vs_current_bb insts s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn)
    s.vs_current_bb s.vs_inst_idx) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  fmp_frontier_rel fmp0 raw0 lo s.vs_fmp /\ elo <= lo /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case root of NONE => lo = elo | SOME (rl,rp) =>
    ?env states st stack.
      fmp_base_analyze (fn_insts fn) = SOME env /\
      fmp_reclaim_states infos fn = SOME states /\
      df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st /\
      stack = st.frs_stack /\ fmp_frame_covers sm env eb lo G /\
      (if s.vs_current_bb = rl /\ s.vs_inst_idx < rp then
         lo = elo /\ stack = [] /\
         (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
         (~fn_is_context_entry ctx fn ==>
           LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
           LENGTH s.vs_params < LENGTH t.vs_params /\
           EL (LENGTH s.vs_params) t.vs_params = n2w elo)
       else lookup_var runner t = SOME (n2w lo) /\
         ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
           MAP (\r. r.fr_mark) regions = stack /\
           EVERY (\r. elo <= r.fr_lo) regions /\
           fmp_ledger_link sm eb lo regions)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  ((root = NONE /\
     t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti) \/
   (root = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\ pc <> runner /\
     t1 = update_var pc t.vs_return_pc_token
       (update_var runner (n2w lo) t) with vs_inst_idx := ti)) /\
  ti = fmp_stage_tidx plan
    (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t1 ts
*)
(* Compare witnesses via the root opcodes in their common lowered function. *)
Theorem fmp_retpc_nonentry_root_agrees[local]:
  ~fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn = SOME p /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered ii cc rr fn fn' ==>
  ~fn_is_context_entry cc fn /\ fmp_stage_root ii cc fn = SOME p
Proof
  strip_tac >>
  `fn.fn_fmp_signature = NONE` by fs[fmp_stage_root_def, AllCaseEqs()] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_stage_lowered_def] >>
  mp_tac (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`]
    fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >> simp[] >>
  strip_tac >>
  mp_tac (Q.INST [`infos` |-> `ii`, `ctx` |-> `cc`, `runner` |-> `rr`]
    fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >> simp[] >>
  Cases_on `fmp_stage_root ii cc fn` >> simp[] >>
  Cases_on `fn_is_context_entry cc fn` >> simp[]
  >- (Cases_on `fmp_entry_root_blocks ii (strip_dalloca_restores fn)` >> simp[] >>
      rename1 `fmp_entry_root_blocks ii (strip_dalloca_restores fn) = SOME labels` >>
      Cases_on `FILTER (\bb. MEM bb.bb_label labels) fn.fn_blocks` >> simp[]) >>
  gvs[fmp_stage_root_def, AllCaseEqs()]
QED

Theorem fmp_retpc_pre_root_frontier[local]:
  ~fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tv s t ==>
  fmp_frontier_rel elo eb lo s.vs_fmp
Proof
  strip_tac >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_frame_rel_def] >>
  disch_then (qx_choose_then `ii` (qx_choose_then `cc`
    (qx_choose_then `rr` strip_assume_tac))) >>
  `~fn_is_context_entry cc fn /\
   fmp_stage_root ii cc fn = SOME (s.vs_current_bb,SUC s.vs_inst_idx)` by
    metis_tac[fmp_retpc_nonentry_root_agrees] >>
  fs[fmp_stage_roots_def, fmp_stage_before_root_def, fmp_stage_root_at_def,
     alistTheory.ALOOKUP_def]
QED

Theorem fmp_retpc_entry_root_absent[local]:
  ~fn_is_context_entry ctx fn /\ fmp_stage_lowered infos ctx runner fn fn' /\
  fn_is_context_entry cc fn /\ fmp_stage_lowered ii cc rr fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  fmp_stage_root_at ii cc fn lbl = NONE
Proof
  strip_tac >> CCONTR_TAC >>
  `?p labels. fmp_stage_root ii cc fn = SOME p /\
    fmp_entry_root_blocks ii (strip_dalloca_restores fn) = SOME labels /\
    MEM lbl labels` by
    (Cases_on `fmp_stage_root ii cc fn` >>
     fs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     rename1 `fmp_stage_root ii cc fn = SOME p` >> PairCases_on `p` >>
     Cases_on `fmp_entry_root_blocks ii (strip_dalloca_restores fn)` >>
     gvs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def,
         optionTheory.OPTION_MAP_EQ_NONE, alistTheory.ALOOKUP_NONE, MAP_MAP_o,
         combinTheory.o_DEF]) >>
  `fn.fn_fmp_signature = NONE` by fs[fmp_stage_root_def, AllCaseEqs()] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_stage_lowered_def] >>
  `FILTER (\b. MEM b.bb_label labels) fn.fn_blocks <> []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> qexists_tac `bb` >>
     metis_tac[lookup_block_label, lookup_block_MEM]) >>
  mp_tac (Q.INST [`infos` |-> `ii`, `ctx` |-> `cc`, `runner` |-> `rr`]
    fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >> simp[] >>
  strip_tac >>
  mp_tac (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`]
    fmpStageOpBaseRootTheory.fmp_stage_lowered_root_fingerprint) >> simp[] >>
  Cases_on `FILTER (\b. MEM b.bb_label labels) fn.fn_blocks` >> fs[] >>
  Cases_on `fmp_stage_root infos ctx fn` >> simp[]
QED

Theorem fmp_retpc_locked_floor_step:
  ~fn_is_context_entry ctx fn /\ fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor ==>
  fmp_locked_floor C' fmp0 raw0 fn
    (update_var pc x s with vs_inst_idx := SUC s.vs_inst_idx) lo stk ts floor
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _` mp_tac >>
  Cases_on `stk` >> Cases_on `ts` >> simp[fmp_locked_floor_def, fmp_entry_snapshot_def]
  >- (disch_then (qx_choose_then `ii` (qx_choose_then `cc`
        (qx_choose_then `rr` strip_assume_tac))) >>
      `fmp_stage_root_at ii cc fn s.vs_current_bb = NONE` by
        metis_tac[fmp_retpc_entry_root_absent] >>
      qexistsl_tac [`ii`,`cc`,`rr`] >>
      fs[fmp_stage_entry_phase_def, update_var_def]) >>
  rename1 `fmp_entry_snapshot _ _ _ _ (p::_) = _` >>
  PairCases_on `p` >> simp[fmp_entry_snapshot_def]
QED

Theorem fmp_retpc_preserves:
  ~fn_is_context_entry ctx fn /\
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  eb = fmp_frame_base raw0 stk /\ elo = fmp_frame_lo fmp0 ts /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  plan = fmp_stage_plan infos ctx fn /\
  root = fmp_stage_root infos ctx fn /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan root s.vs_current_bb insts s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  elo <= lo /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case root of NONE => lo = elo | SOME (rl,rp) =>
    ?env states st stack.
      fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
      fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
      df_at NONE states s.vs_current_bb
        (fmp_erased_index insts s.vs_inst_idx) = SOME st /\
      stack = st.frs_stack /\
      fmp_frame_covers sm env eb lo
        (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)))) /\
      (if s.vs_current_bb = rl /\ s.vs_inst_idx < rp then
         lo = elo /\ stack = [] /\
         (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
         (~fn_is_context_entry ctx fn ==>
           LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
           LENGTH s.vs_params < LENGTH t.vs_params /\
           EL (LENGTH s.vs_params) t.vs_params = n2w elo)
       else lookup_var runner t = SOME (n2w lo) /\
         ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
           MAP (\r. r.fr_mark) regions = stack /\
           EVERY (\r. elo <= r.fr_lo) regions /\
           fmp_ledger_link sm eb lo regions)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  ((root = NONE /\
     t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti) \/
   (root = SOME (s.vs_current_bb,SUC s.vs_inst_idx) /\ pc <> runner /\
     t1 = update_var pc t.vs_return_pc_token
       (update_var runner (n2w lo) t) with vs_inst_idx := ti)) /\
  ti = fmp_stage_tidx plan
    (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t1 ts
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\
   fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tn.t_var s t` by
    fs[fmp_stage_rel_def] >>
  `fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG (step_prov PG G inst s1)
    (step_taint inst s s1 tn).t_var (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (qpat_assum `(root = NONE /\ _) \/ _` strip_assume_tac
     >- (fs[] >> irule fmp_retpc_frame_preserves_no_root >>
         rpt (goal_assum (drule_at Any)) >> simp[] >>
         (conj_tac >- metis_tac[]) >>
         qexistsl_tac [`ctx`,`infos`,`runner`,`t`] >> fs[] >> metis_tac[]) >>
     `fmp_stage_root infos ctx fn = SOME (s.vs_current_bb,SUC s.vs_inst_idx)` by
       metis_tac[] >>
     `fmp_frontier_rel elo eb lo s.vs_fmp` by
       (irule fmp_retpc_pre_root_frontier >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
     irule fmp_retpc_frame_preserves >>
     rpt (goal_assum (drule_at Any)) >> simp[] >>
     qexistsl_tac [`ctx`,`infos`,`runner`,`t`] >> gvs[]) >>
  drule_all fmp_source_erased_active >> strip_tac >>
  `!floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor ==>
    fmp_locked_floor C' fmp0 raw0 fn (s1 with vs_inst_idx := SUC s.vs_inst_idx)
      lo stk ts floor` by
    (rpt strip_tac >> simp[] >> irule fmp_retpc_locked_floor_step >>
     rpt (goal_assum (drule_at Any)) >> simp[] >>
     qexistsl_tac [`ctx`,`infos`,`runner`] >> simp[]) >>
  qpat_x_assum `(root = NONE /\ _) \/ _` strip_assume_tac >>
  gvs[ld_retpc_taint] >>
  fs[fmp_stage_rel_def] >>
  simp[update_var_def, fmp_retpc_shared_write] >>
  qexists_tac `floor` >> fs[update_var_def]
QED
