Theory fmpStageFmpStepsRetpcFrame
Ancestors
  venomPassDispatcher
  lowerDloadSafetyRetpcEffects
  fmpStageFmpStepsLive fmpStageFmpStepsRetpcFrameCore fmpStageFmpStepsRetpcAnalysis
  fmpStageFmpStepsRetpcState fmpStageReclaimSound
  fnBlockPlanStaticOffsetLive cfgWf venomWfProps venomExecProofs
  fmpLedgerProps contextCodegenRel venomWf o1PassContract
  cfgDefs venomInst fmpStageRel venomState ptrDiscipline
  fmpStageFmpStepsRetpcPreservation finite_map list pred_set

Theorem fmp_retpc_covers[local]:
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_outputs = [pc] /\
  fmp_frame_covers sm env eb lo G ==>
  fmp_frame_covers sm env eb lo (step_prov PG G inst s1)
Proof
  strip_tac >> drule_all fmp_retpc_prov >>
  disch_then (qspecl_then [`s1`, `PG`, `G`] assume_tac) >>
  gvs[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  match_mp_tac (Q.INST [`tv` |-> `tn.t_var`] fmp_retpc_frame_reconstruct) >>
  simp[] >>
  gvs[] >>
  rpt conj_tac
  >- metis_tac[]
  >- (qpat_x_assum `s.vs_current_bb = t.vs_current_bb`
        (fn th => fs[GSYM th]) >>
      irule fmp_retpc_env_step >> metis_tac[])
  >- gvs[update_var_def, fmp_params_rel_def]
  >- metis_tac[]
  >- (qpat_x_assum `s.vs_current_bb = t.vs_current_bb`
        (fn th => fs[GSYM th]) >>
      irule fmp_retpc_env_runner_step >> simp[] >>
      metis_tac[fmp_stage_runner_not_live])
  >- gvs[update_var_def, fmp_params_rel_def]
  >> rpt strip_tac >>
  qpat_x_assum `SOME _ = fmp_stage_root _ _ _` (fn th => fs[GSYM th]) >>
  gvs[fmp_ledger_ok_def]
  >- (gvs[active_inst_def] >>
      qpat_x_assum `bb.bb_label = t.vs_current_bb` (fn th => fs[GSYM th]) >>
      `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
        gvs[venomWfTheory.wf_function_def, fn_labels_def] >>
      drule (Q.INST [`inst` |-> `EL s.vs_inst_idx bb.bb_instructions`]
        fmp_retpc_analysis_suc) >> simp[] >>
      disch_then (qspecl_then [`st`, `s`, `s.vs_inst_idx`, `bb`] mp_tac) >>
      simp[])
  >- (irule fmp_retpc_covers >> metis_tac[])
  >> metis_tac[fmp_retpc_empty_link]
QED
*)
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
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  rpt strip_tac >>
  `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo)` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `fmp_stage_root_at infos ctx fn s.vs_current_bb = root` by
    (qpat_assum `root = fmp_stage_root _ _ _` (fn th =>
       fs[GSYM th, fmp_stage_root_at_def, fmp_stage_roots_def,
          alistTheory.ALOOKUP_def])) >>
  match_mp_tac (Q.INST [`tv` |-> `tn.t_var`] fmp_retpc_frame_reconstruct) >>
  simp[] >> gvs[fmp_params_rel_def] >>
  rpt conj_tac >> asm_rewrite_tac[]
  >~ [`fmp_env_rel _ _ _ _ _ _ _`]
  >- (qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th => fs[GSYM th]) >>
      irule fmp_retpc_env_step >> metis_tac[])
  >~ [`fmp_env_rel _ _ _ _ _ _ _`]
  >- (qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th => fs[GSYM th]) >>
      irule fmp_retpc_env_runner_step >> simp[] >>
      metis_tac[fmp_stage_runner_not_live])
  >> rpt strip_tac >>
  qpat_x_assum `SOME _ = fmp_stage_root _ _ _` (fn th => fs[GSYM th]) >>
  gvs[fmp_ledger_ok_def]
  >- (gvs[active_inst_def] >>
      qpat_x_assum `bb.bb_label = t.vs_current_bb` (fn th => fs[GSYM th]) >>
      `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
        gvs[venomWfTheory.wf_function_def, fn_labels_def] >>
      drule (Q.INST [`inst` |-> `EL s.vs_inst_idx bb.bb_instructions`]
        fmp_retpc_analysis_suc) >> simp[] >>
      disch_then (qspecl_then [`st`, `s`, `s.vs_inst_idx`, `bb`] mp_tac) >>
      simp[])
  >- (irule fmp_retpc_covers >> metis_tac[])
  >> metis_tac[fmp_retpc_empty_link]
QED
*)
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
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Theorem fmp_retpc_stage_write[local]:
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG G tn fn s lo t ts /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  s1 = update_var pc s.vs_return_pc_token s /\
  (t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti \/
   t1 = update_var pc t.vs_return_pc_token (update_var runner (n2w lo) t)
          with vs_inst_idx := ti) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) lo F fn fn' PG (step_prov PG G inst s1)
    (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1 ==>
  fmp_stage_rel D C' sm fmp0 raw0 eom F stk PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn) fn
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo t1 ts
Proof
  rpt strip_tac >>
  gvs[] >>
  gvs[lowerDloadSafetyRetpcEffectsTheory.ld_retpc_taint] >>
  gvs[fmp_stage_rel_def, update_var_def,
      fmp_retpc_shared_write] >> metis_tac[]
QED


Proof
  rpt strip_tac >>
  match_mp_tac fmp_retpc_stage_write >>
  simp[] >>
  match_mp_tac fmp_retpc_frame_preserves >>
  simp[] >> gvs[fmp_stage_rel_def] >>
  TRY (qpat_x_assum `SOME _ = fmp_stage_root _ _ _`
    (fn th => gvs[GSYM th])) >>
  rpt strip_tac >>
  qpat_x_assum `!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> _`
    (qspecl_then [`b`, `z`, `c`, `id`] mp_tac) >> simp[]
QED
*)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  cheat
QED
*)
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
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `lo = elo` by
    (qpat_assum `case root of NONE => _ | SOME p => _` mp_tac >>
     FIRST [qpat_assum `root = NONE` (fn th => pure_rewrite_tac[th]),
            qpat_assum `root = SOME _` (fn th => pure_rewrite_tac[th])] >>
     simp[] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `fmp_saved_rel C' sm fmp0 raw0 stk ts /\
   fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG G tn.t_var s t` by
    metis_tac[fmp_stage_rel_def, optionTheory.SOME_11] >>
  `elo <= eb` by
    (Cases_on `stk` >> Cases_on `ts` >> fs[fmp_saved_rel_def]
     >- (gvs[fmp_frame_base_def, fmp_frame_lo_def] >>
         qpat_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fmp_frame_rel_def]) >>
         Cases_on `fn_is_context_entry ctx' fn`
         >- (Cases_on `fmp_stage_roots infos' ctx' fn` >>
             Cases_on `fmp_stage_before_root infos' ctx' fn t.vs_current_bb s.vs_inst_idx` >>
             gvs[fmpLowerSequenceExecTheory.fmp_frontier_rel_def,
                 fmp_entry_floor_witness_def, venomLayoutTheory.initial_fmp_value_def] >>
             qmatch_asmsub_rename_tac `ceil32 (MAX (w2n bound) _) <= _` >>
             qabbrev_tac `m = MAX (w2n (bound:bytes32)) (w2n t.vs_initial_fmp)` >>
             `w2n t.vs_initial_fmp <= m` by simp[Abbr `m`, arithmeticTheory.MAX_DEF] >>
             `m <= ceil32 m` by irule venomLayoutTheory.ceil32_ge >>
             decide_tac) >>
         gvs[fmpLowerSequenceExecTheory.fmp_frontier_rel_def]) >>
     rename1 `fmp_saved_rel _ _ _ _ (f::rest) (pair::saved)` >>
     PairCases_on `pair` >>
     fs[fmp_saved_rel_def, fmp_frame_base_def, fmp_frame_lo_def] >>
     metis_tac[fmp_frame_frontier_le]) >>
  `fmp_frontier_rel elo eb lo s.vs_fmp` by
    simp[fmpLowerSequenceExecTheory.fmp_frontier_rel_def] >>
  `fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp` by fs[fmp_stage_rel_def] >>
  `fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG (step_prov PG G inst s1)
    (step_taint inst s s1 tn).t_var (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1` by
    (irule fmp_retpc_frame_preserves >> rpt conj_tac >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  `!xs. (fmp_scan_insts xs).fi_publishes_fmp ==>
      (fmp_scan_insts xs).fi_needs_fmp` by
    (Induct >> simp[fmpAnalysisDefsTheory.fmp_scan_insts_def, fmpAnalysisDefsTheory.fmp_info_bottom_def, fmpAnalysisDefsTheory.fmp_info_join_def,
                   fmpAnalysisDefsTheory.fmp_opcode_publishes_fmp_def, fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def] >>
     metis_tac[]) >>
  `!ii cc rr src dst sg.
      ~fn_is_context_entry cc src /\ src.fn_fmp_signature = NONE /\
      fmp_stage_lowered ii cc rr src dst /\ dst.fn_fmp_signature = SOME sg /\
      ~sg.fms_has_fmp_param ==> dst.fn_blocks = src.fn_blocks` by
    (rpt strip_tac >>
     qpat_x_assum `fmp_stage_lowered _ _ _ src dst`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_lowered_def]) >>
     `lookup_function src.fn_name cc.ctx_functions = SOME src` by
       gvs[fmpLowerDefsTheory.fmp_lower_function_with_info_def,
           fmpLowerDefsTheory.fmp_lower_input_def, AllCaseEqs()] >>
     `?its ix. FLOOKUP ii src.fn_name = SOME ix /\
          fmp_join_target_info ii its (fmp_direct_info src) = SOME ix` by
       (drule fmpAnalysisPropsTheory.analyze_fmp_context_valid >>
        simp[fmpAnalysisDefsTheory.fmp_info_valid_def] >>
        metis_tac[venomInstTheory.lookup_function_MEM]) >>
     `ix.fi_publishes_fmp ==> ix.fi_needs_fmp` by
       (drule fmpAnalysisPropsTheory.fmp_join_target_info_needs_iff >>
        drule fmpAnalysisPropsTheory.fmp_join_target_info_publishes_iff >>
        fs[fmpAnalysisDefsTheory.fmp_direct_info_def] >> metis_tac[]) >>
     qpat_x_assum `fmp_lower_function_with_info _ _ _ src = _` mp_tac >>
     simp[fmpLowerDefsTheory.fmp_lower_function_with_info_def, AllCaseEqs()] >>
     strip_tac >> gvs[LET_THM] >>
     TRY (qpat_x_assum `(case fmp_checked_seal _ _ _ _ of NONE => _ | SOME _ => _) = _`
       (strip_assume_tac o SRULE [AllCaseEqs()])) >> gvs[] >>
     drule fmpLowerDefsTheory.fmp_checked_seal_some >> strip_tac >>
     gvs[fmpLowerDefsTheory.fmp_seal_def] >>
     fs[]) >>
  `!ii cc rr src dst lbl pos bb0.
      fn_is_context_entry cc src /\ fmp_stage_lowered ii cc rr src dst /\
      fmp_stage_root_at ii cc src lbl = SOME (lbl,pos) /\
      lookup_block lbl src.fn_blocks = SOME bb0 ==>
      src.fn_fmp_signature = NONE /\
      (?sg. dst.fn_fmp_signature = SOME sg /\ ~sg.fms_has_fmp_param) /\
      dst.fn_blocks <> src.fn_blocks` by
    (rpt gen_tac >> strip_tac >>
     `?p labels. fmp_stage_root ii cc src = SOME p /\
          fmp_entry_root_blocks ii src = SOME labels /\ MEM lbl labels` by
       (Cases_on `fmp_stage_root ii cc src`
        >- gvs[fmp_stage_root_at_def, fmp_stage_roots_def, AllCaseEqs()] >>
        rename1 `fmp_stage_root ii cc src = SOME root_header` >>
        PairCases_on `root_header` >>
        Cases_on `fmp_entry_root_blocks ii src`
        >- gvs[fmp_stage_root_at_def, fmp_stage_roots_def, AllCaseEqs()] >>
        qpat_x_assum `fmp_stage_root_at _ _ _ _ = _` mp_tac >>
        simp[fmp_stage_root_at_def, fmp_stage_roots_def, AllCaseEqs()] >>
        strip_tac >> drule alistTheory.ALOOKUP_MEM >> simp[MEM_MAP] >> metis_tac[]) >>
     PairCases_on `p` >>
     qpat_assum `fmp_stage_root _ _ _ = _`
       (strip_assume_tac o SRULE [fmp_stage_root_def, AllCaseEqs()]) >>
     qpat_x_assum `fmp_stage_lowered _ _ _ src dst`
       (strip_assume_tac o REWRITE_RULE [fmp_stage_lowered_def]) >>
     qpat_x_assum `fmp_lower_function_with_info _ _ _ src = _`
       (strip_assume_tac o SRULE [fmpLowerDefsTheory.fmp_lower_function_with_info_def, AllCaseEqs()]) >>
     gvs[] >>
     qpat_x_assum `(case fmp_checked_seal _ _ _ _ of _ => _ | _ => _) = _` mp_tac >>
     simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
     drule fmpLowerDefsTheory.fmp_checked_seal_some >> strip_tac >>
     gvs[fmpLowerDefsTheory.fmp_seal_def] >>
     `?ri. FLOOKUP roots lbl = SOME ri /\ ri.inst_outputs = [rr]` by
       (`IS_SOME (FLOOKUP roots lbl)` by
          metis_tac[fmpEntryRootPhaseTheory.fmp_entry_roots_domain] >>
        Cases_on `FLOOKUP roots lbl` >> gvs[] >>
        drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
        disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
     drule fmpStepLayoutTheory.fmp_install_root_preserves_labels >> strip_tac >>
     drule fmpStepLayoutTheory.fmp_lower_blocks_preserves_labels >> strip_tac >>
     `MEM lbl (MAP (\bb. bb.bb_label) src.fn_blocks)` by
       (drule venomExecProofsTheory.lookup_block_MEM >>
        simp[MEM_MAP] >> metis_tac[venomExecProofsTheory.lookup_block_label]) >>
     `MEM lbl (MAP (\bb. bb.bb_label) blocks')` by metis_tac[] >>
     `?root_bb. MEM root_bb blocks' /\ root_bb.bb_label = lbl` by (fs[MEM_MAP] >> metis_tac[]) >>
     `MEM rr (FLAT (MAP block_ir_vars
         (fmp_install_entry_roots (THE (fn_entry_label src)) roots blocks')))` by
       (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, fmpLowerDefsTheory.fmp_install_entry_roots_def] >>
        qexists_tac `root_bb` >> simp[irSupplyTheory.block_ir_vars_def,
          irSupplyTheory.inst_ir_vars_def, MEM_FLAT, MEM_MAP, EXISTS_OR_THM]) >>
     `~MEM rr (fn_ir_vars src)` by
       (Cases_on `fresh_ir_var sp` >> gvs[] >>
        drule irSupplyTheory.fresh_ir_var_contract >>
        fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def, venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >>
        metis_tac[]) >>
     qpat_assum `src.fn_blocks = _` (pure_rewrite_tac o single o SYM) >>
     disch_then (fn equal_blocks =>
       qpat_assum `~MEM rr (fn_ir_vars src)` (fn fresh =>
         qpat_assum `MEM rr (FLAT (MAP block_ir_vars
           (fmp_install_entry_roots _ _ _)))` (fn used =>
           ACCEPT_TAC (MP (NOT_ELIM (REWRITE_RULE [irSupplyTheory.fn_ir_vars_def] fresh))
             (REWRITE_RULE [equal_blocks] used)))))) >>
  `!floor. fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor ==>
    fmp_locked_floor C' fmp0 raw0 fn
      (s1 with vs_inst_idx := SUC s.vs_inst_idx) lo stk ts floor` by
    (rpt strip_tac >>
     Cases_on `stk` >> Cases_on `ts` >> fs[fmp_saved_rel_def]
     >- (qpat_x_assum `fmp_locked_floor _ _ _ _ _ _ _ _ _` mp_tac >>
         simp[fmp_locked_floor_def, fmp_entry_snapshot_def, update_var_def] >>
         strip_tac >>
         `fmp_stage_root_at infos' ctx' fn t.vs_current_bb = NONE` by
           (Cases_on `fmp_stage_root_at infos' ctx' fn t.vs_current_bb` >> simp[] >>
            rename1 `fmp_stage_root_at infos' ctx' fn t.vs_current_bb = SOME root_point` >>
            PairCases_on `root_point` >>
            `root_point0 = t.vs_current_bb` by
              gvs[fmp_stage_root_at_def, AllCaseEqs()] >>
            `?source_bb. lookup_block t.vs_current_bb fn.fn_blocks = SOME source_bb` by
              (qpat_assum `active_inst fn inst s`
                 (qx_choose_then `active_bb` strip_assume_tac o
                   REWRITE_RULE [active_inst_def]) >>
               qexists_tac `active_bb` >>
               irule venomExecProofsTheory.MEM_lookup_block >>
               fs[wf_function_def, fn_labels_def]) >>
            `fn.fn_fmp_signature = NONE /\
             (?sg. fn'.fn_fmp_signature = SOME sg /\ ~sg.fms_has_fmp_param) /\
             fn'.fn_blocks <> fn.fn_blocks` by
              (first_assum irule >>
               rpt (goal_assum (drule_at Any)) >> simp[]) >>
            `fn'.fn_blocks = fn.fn_blocks` by
              (first_assum irule >> rpt (goal_assum (drule_at Any)) >>
               simp[] >> qexistsl [`ctx`, `infos`, `runner`] >> simp[]) >>
            fs[]) >>
         fs[fmp_stage_entry_phase_def] >>
         qexistsl_tac [`infos'`, `ctx'`, `runner'`] >> simp[] >>
         Cases_on `fmp_entry_phase infos' fn t.vs_current_bb F` >> gvs[]) >>
     rename1 `fmp_saved_rel _ _ _ _ (_::_) (p::_)` >> PairCases_on `p` >>
     fs[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
     qexistsl_tac [`infos'`, `ctx'`, `runner'`] >> simp[]) >>
  `step_taint inst s s1 tn =
   tn with t_var := set_var_taint tn.t_var inst.inst_outputs {}` by
    (qpat_assum `s1 = _` (fn th => pure_once_rewrite_tac[th]) >>
     simp[GSYM update_var_def,
          lowerDloadSafetyRetpcEffectsTheory.ld_retpc_taint]) >>
  fs[fmp_stage_rel_def, update_var_def] >>
  gvs[fmpStageFmpStepsRetpcStateTheory.fmp_retpc_shared_write] >>
  qexists_tac `floor` >> simp[]
QED
*)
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
  cheat
QED
