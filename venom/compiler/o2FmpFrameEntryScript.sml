Theory o2FmpFrameEntry
Ancestors
  o2FmpLoweringHandoffDefs fmpStageFmpStepsEntryInitialization fmpStageFocus
  fmpStageRel fmpRestoreErase fmpAnalysisDefs
  fmpEntryRootPhase fmpLowerSequenceExec o1PassContract venomPassSchedule
  fmpStageFmpStepsCallEntry fmpStageFmpStepsCallAnalysis fmpStageFmpStepsCallAbi
  fmpStageRunnerFacts fmpStageReclaimSound fmpStepBridge fmpLowerDefs fmpWfDefs
  o2FmpSplice o2PassContract o1PassLift ptrDiscipline ptrDisciplineEmptyTaint
  frameCfgBoundary venomExecProofs venomFnScheduleRunner venomFnScheduleRunnerProps
  irSupply venomExecSemantics venomState venomInst venomInstProps words finite_map list
  arithmetic o1LowerDloadSourceEntry fmpStepRestrictions fmpRestoreEraseEntry
  fmpRestoreEraseProps fmpLedgerProps fmpStageBlockSimEntryShape
  fmpStageFmpStepsEntryState fmpStageFmpStepsRestoreControl o1LowerDloadShared
  ctxLookupAgreeHelpers livenessTransferProofs o1LowerDloadRelocationKernel
  unitTransformDefs lowerDloadDefs venomWf

Theorem fmp_frame_reachable_entry_base:
  frame_reachable F v X stk PG G tn g ei s /\ fn_entry_state g s ==>
  fmp_frame_base (w2n v.vs_fmp) stk = w2n s.vs_fmp
Proof
  strip_tac >>
  qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [frame_reachable_cases]) >>
  strip_tac >> gvs[fn_entry_state_def, fmp_frame_base_def]
  >- (drule fmp_enters_block_frontier >> simp[])
  >- (drule enters_block_control_labels >> strip_tac >>
      rename1 `is_terminator i.inst_opcode` >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      fs[step_inst_non_invoke] >>
      drule_all step_inst_base_term_prev_bb >> simp[])
  >> drule fmp_enters_block_frontier >>
  drule setup_callee_frame >> simp[]
QED

Theorem fmp_observed_lowering_at:
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  pre_fmp_syntax_ok g ==>
  ?infos.
    analyze_fmp_context (strip_ctx_dalloca_restores observed.cu_context) =
      SOME infos /\
    fmp_stage_lowered infos observed.cu_context (FST (fresh_ir_var sp))
      g out.fpo_function
Proof
  strip_tac >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  drule fmp_fn_pass_step_lookup >> strip_tac >>
  `ir_supply_covers_fn sp g` by
    (irule ir_supply_covers_unit_member >> qexists_tac `observed` >>
     fs[fn_pass_step_def] >>
     metis_tac[lookup_function_MEM]) >>
  gvs[fmp_lower_function_def, AllCaseEqs()] >>
  simp[fmp_stage_lowered_def] >>
  metis_tac[]
QED

Triviality fmp_internal_entry_control_at:
  fmp_stage_lowered infos ctx runner g g' /\
  g.fn_fmp_signature = NONE /\ wf_function g /\
  ~fn_is_context_entry ctx g /\
  fn_entry_label g = SOME lbl ==>
  (!insts. fmp_stage_tidx (fmp_stage_plan infos ctx g)
    (fmp_stage_root_at infos ctx g lbl) lbl insts 0 = 0) /\
  (fmp_stage_roots infos ctx g <> [] ==>
    fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' /\
    fmp_stage_before_root infos ctx g lbl 0 /\
    ?env states st.
      fmp_base_analyze (fn_insts (strip_dalloca_restores g)) = SOME env /\
      fmp_reclaim_states infos (strip_dalloca_restores g) = SOME states /\
      df_at NONE states lbl 0 = SOME st /\ st.frs_stack = [])
Proof
  strip_tac >>
  Cases_on `fmp_stage_root infos ctx g`
  >- simp[fmp_stage_roots_def, fmp_stage_tidx_def, fmp_stage_root_at_def] >>
  PairCases_on `x` >>
  drule_all fmp_call_initial_analysis >> strip_tac >>
  drule_all fmp_call_lowered_signature_root >> strip_tac >>
  gvs[fmp_stage_roots_def, fmp_stage_root_at_def, fmp_stage_tidx_def,
      fmp_stage_before_root_def, fmp_sig_flag_def]
QED

Triviality fmp_stretch_floor_sites_ok:
  fmp_stretch_floor sm raw0 lo eom stk fmp fl /\
  (!seed. fl = SOME seed ==> fmp0 <= seed) ==>
  fmp_sites_ok sm fmp0 raw0 lo fmp
Proof
  Cases_on `fl`
  >- simp[fmp_stretch_floor_def, fmp_sites_ok_def, FLOOKUP_EMPTY] >>
  simp[fmp_stretch_floor_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `fmp_sites_ok _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [fmp_sites_ok_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >-
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!b z c id. FLOOKUP _ _ = SOME _ ==> _` drule >>
     strip_tac >> asm_rewrite_tac[] >>
     irule LESS_EQ_TRANS >> goal_assum (drule_at Any) >> asm_rewrite_tac[]) >>
  first_assum ACCEPT_TAC
QED

Theorem fmp_stretch_internal_entry:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees X X' vs' fmp eom g /\
  ~fn_is_context_entry X g ==>
  ?infos.
    analyze_fmp_context (strip_ctx_dalloca_restores observed.cu_context) =
      SOME infos /\
    fmp_focus_rel_at infos observed.cu_context (FST (fresh_ir_var sp))
      (case fl of NONE => fmp0 | SOME seed => seed)
      D sm fmp0 raw0 eom (fmp_frame_base raw0 stk) lo lo F g g' PG G tn
      (s with vs_gas_readings := t.vs_gas_readings) t fl
Proof
  strip_tac >>
  qpat_x_assum `fmp0 = _` SUBST_ALL_TAC >>
  qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
  qpat_assum `fmp_stretch_root _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  `fmp_free_ctx X` by
    (qpat_assum `!gs. fmp_stage_input _ _ _`
       (qspec_then `gs` (strip_assume_tac o REWRITE_RULE
         [fmp_stage_input_def, o1_static_inv_def])) >>
     first_assum ACCEPT_TAC) >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function g /\ pre_fmp_syntax_ok g /\ g.fn_fmp_signature = NONE` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, fmp_free_ctx_def, EVERY_MEM] >>
  qpat_x_assum `out.fpo_function = g'` (SUBST_ALL_TAC o SYM) >>
  drule_all fmp_observed_lowering_at >>
  disch_then (qx_choose_then `infos` strip_assume_tac) >>
  qexists_tac `infos` >>
  `~fn_is_context_entry observed.cu_context g` by
    fs[fmp_lowering_view_def, fn_is_context_entry_def] >>
  qpat_x_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  qpat_x_assum `!zs. ?stk_zs. stack_gas_variant _ _ /\ _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  `fmp_frame_base (w2n fmp) stk = w2n s.vs_fmp /\ s.vs_initial_fmp = fmp` by
    (drule frame_reachable_initial_fmp >> strip_tac >>
     drule_all fmp_frame_reachable_entry_base >>
     drule fmp_stack_gas_variant_base >>
     fs[fmp_src_root_def]) >>
  `fmp_sites_ok sm (w2n vs'.vs_initial_fmp) (w2n fmp) lo s.vs_fmp` by
    (irule fmp_stretch_floor_sites_ok >>
     qexistsl_tac [`eom`, `fl`, `stk`] >> fs[]) >>
  drule fmp_frontier_rel_le >> strip_tac >>
  `fmp_params_rel sm PG s t` by fs[fmp_params_rel_def] >>
  drule_all fmp_stage_lowered_shape >> strip_tac >>
  fs[fn_entry_state_def] >>
  qpat_assum `t.vs_current_bb = s.vs_current_bb`
    (fn eq => SUBST_ALL_TAC eq >> assume_tac eq) >>
  drule_all fmp_internal_entry_control_at >> strip_tac >>
  drule fmp_call_entry_sites >> strip_tac >>
  `(case fl of NONE => sm = FEMPTY
     | SOME n => fmp_sites_ok sm n (w2n fmp) lo s.vs_fmp)` by
    (Cases_on `fl` >> fs[fmp_stretch_floor_def]) >>
  fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def, LET_THM, fmp_env_rel_def,
     fmp_params_rel_def, fmpRestoreEraseTheory.fmp_erased_index_def] >>
  (conj_tac >-
     (rpt gen_tac >> disch_tac >>
      qpat_assum `!b z c id. FLOOKUP _ _ = SOME _ ==> (w2n _ <= _ <=> _) /\ _` drule >>
      simp[]) >>
   Cases_on `fmp_stage_roots infos observed.cu_context g` >> fs[] >>
   simp[fmp_frame_covers_def, fmp_frontier_rel_def] >>
   rpt strip_tac >>
   qpat_assum `!b z c id. FLOOKUP _ _ = SOME _ ==> (w2n _ <= _ <=> _) /\ _` drule >>
   simp[])
QED

Triviality fmp_context_reachable_entry:
  frame_reachable F v X [] PG G tn g ei s /\ fn_entry_state g s /\
  first_block_no_phi g ==>
  PG = [] /\ G = FEMPTY /\ tn = entry_taint /\
  s = v with <|vs_prev_bb := NONE; vs_current_bb := s.vs_current_bb; vs_inst_idx := 0|>
Proof
  strip_tac >>
  qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [frame_reachable_cases]) >>
  gvs[fn_entry_state_def]
  >- (drule_all o1LowerDloadSourceEntryTheory.dload_no_phi_entry >> metis_tac[]) >>
  drule enters_block_control_labels >> strip_tac >>
  rename1 `is_terminator i.inst_opcode` >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
  fs[step_inst_non_invoke] >>
  drule_all step_inst_base_term_prev_bb >> simp[]
QED

Triviality fmp_context_lowered_no_params:
  fmp_stage_lowered infos ctx runner g g' /\
  fn_is_context_entry ctx g /\ entry_fn_no_params g ==>
  entry_fn_no_params g'
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  irule fmpStepRestrictionsTheory.fmp_lower_function_entry_no_params >>
  qexistsl_tac [`strip_ctx_dalloca_restores ctx`, `strip_dalloca_restores g`, `sp`, `sp'`] >>
  simp[fmp_lower_function_def, fmpRestoreEraseEntryTheory.fmp_strip_context_entry] >>
  fs[entry_fn_no_params_def, fmpRestoreErasePropsTheory.strip_dalloca_restores_insts,
     EVERY_MEM, MEM_FILTER]
QED

Triviality fmp_frame_target_cong:
  t.vs_current_bb = u.vs_current_bb /\ t.vs_prev_bb = u.vs_prev_bb /\
  t.vs_inst_idx = u.vs_inst_idx /\ t.vs_vars = u.vs_vars /\
  t.vs_params = u.vs_params /\ t.vs_call_ctx = u.vs_call_ctx /\
  t.vs_tx_ctx = u.vs_tx_ctx /\ t.vs_block_ctx = u.vs_block_ctx /\
  t.vs_data_section = u.vs_data_section /\ t.vs_labels = u.vs_labels /\
  t.vs_code = u.vs_code /\ t.vs_prev_hashes = u.vs_prev_hashes /\
  w2n t.vs_initial_fmp = w2n u.vs_initial_fmp ==>
  (fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
     g g' PG G tv s t <=>
   fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
     g g' PG G tv s u)
Proof
  strip_tac >>
  `!is env lo rs. fmp_ledger_ok is env t lo rs <=> fmp_ledger_ok is env u lo rs` by
    (rpt gen_tac >> eq_tac >> strip_tac >>
     irule fmpLedgerPropsTheory.fmp_ledger_frame >> goal_assum (drule_at Any) >>
     simp[lookup_var_def]) >>
  simp[fmp_frame_rel_at_def, LET_THM, fmp_env_rel_def, fmp_params_rel_def, lookup_var_def]
QED

Triviality fmp_context_entry_floor_at:
  wf_function g /\ first_block_no_preds g /\ fn_entry_label g = SOME s.vs_current_bb /\
  s.vs_inst_idx = 0 /\ fn_is_context_entry ctx g /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F g g' PG G tv s t /\
  fmp_stage_entry_phase infos ctx g s.vs_current_bb s.vs_inst_idx = FmpAfterUse ==>
  fmp_entry_floor_witness infos ctx runner g g' fmp0 s.vs_current_bb seed
Proof
  strip_tac >>
  `fmp_stage_entry_phase infos ctx g s.vs_current_bb 0 = FmpAfterUse` by
    metis_tac[] >>
  `fmp_stage_root_at infos ctx g s.vs_current_bb <> NONE` by
    (strip_tac >> drule_all fmpStageBlockSimEntryShapeTheory.fmp_entry_first_block_before_use >>
     simp[]) >>
  `fmp_stage_roots infos ctx g <> []` by
    (strip_tac >> fs[fmp_stage_root_at_def]) >>
  qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  Cases_on `fmp_stage_roots infos ctx g` >>
  gvs[fmp_frame_rel_at_def, LET_THM, fmp_stage_before_root_def] >>
  rpt strip_tac >> gvs[]
QED

Triviality fmp_entry_memory_ceiling:
  ld_memory_agree (fmp_ld_sites FEMPTY) eom mem sm tm ==>
  ld_memory_agree (fmp_ld_sites FEMPTY) (fmp_memory_ceiling eom floor) mem sm tm
Proof
  Cases_on `floor` >>
  simp[fmp_memory_ceiling_def, ld_memory_agree_def, fmp_ld_sites_def,
       FMAP_MAP2_THM, FLOOKUP_EMPTY, MIN_DEF] >>
  metis_tac[LESS_TRANS]
QED

Theorem fmp_stretch_context_entry:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  runner = FST (fresh_ir_var sp) /\
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    FEMPTY fmp0 [] PG G tn p NONE g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees X X' vs' fmp eom g /\
  fn_is_context_entry X g /\
  fmp_stage_lowered infos observed.cu_context runner g g' ==>
  ?n t0 lo0 fl0 lbl bb'.
    fn_entry_label g' = SOME lbl /\
    lookup_block lbl g'.fn_blocks = SOME bb' /\
    n <= 1 /\ t.vs_inst_idx + n < LENGTH bb'.bb_instructions /\
    (!k. fmp_target_run k X' g'.fn_name t n t0) /\
    (n = 0 /\ t0 = t \/
     n = 1 /\ ?id bound tail.
       bb'.bb_instructions =
         mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
       t0 = (update_var runner (n2w (initial_fmp_value fmp0 (w2n bound))) t)
              with vs_inst_idx := 1) /\
    fmp_focus_rel_at infos observed.cu_context runner lo0
      D FEMPTY fmp0 raw0 eom raw0 fmp0 lo0 F g g' PG G tn
      (s with vs_gas_readings := t.vs_gas_readings) t0 fl0 /\
    fn_is_context_entry observed.cu_context g /\
    (case fmp_stage_entry_phase infos observed.cu_context g
            s.vs_current_bb s.vs_inst_idx of
       FmpBeforeUse => fl0 = NONE
     | FmpPendingRoot => fl0 = NONE
     | FmpAfterUse =>
         fl0 = SOME lo0 /\
         fmp_entry_floor_witness infos observed.cu_context runner
           g g' fmp0 s.vs_current_bb lo0)
Proof
  strip_tac >>
  qpat_x_assum `fmp0 = _` SUBST_ALL_TAC >>
  qpat_x_assum `raw0 = _` SUBST_ALL_TAC >>
  qpat_assum `fmp_stretch_root _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function g /\ first_block_no_preds g /\ first_block_no_phi g /\
    entry_fn_no_params g` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, fn_is_context_entry_def] >>
  `!l ending. FLOOKUP g.fn_bb_eom l = SOME ending ==> ending <= eom` by
    (qpat_assum `!gs. fmp_stage_input _ _ _`
       (qspec_then `gs` (strip_assume_tac o REWRITE_RULE
          [fmp_stage_input_def, o1_static_inv_def])) >>
     fs[fn_is_context_entry_def] >> metis_tac[]) >>
  `fn_is_context_entry observed.cu_context g` by
    fs[fmp_lowering_view_def, fn_is_context_entry_def] >>
  drule_all fmp_context_lowered_no_params >> strip_tac >>
  drule_all fmp_stage_lowered_shape >> strip_tac >> fs[] >>
  qpat_x_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  qpat_x_assum `_ = p ++ s.vs_gas_readings \/ _` kall_tac >>
  qpat_x_assum `!zs. ?stk_zs. stack_gas_variant _ _ /\ _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[stack_gas_variant_def] >>
  qpat_x_assum `stk_gs = []` SUBST_ALL_TAC >>
  drule_all fmp_context_reachable_entry >>
  disch_then (strip_assume_tac o SRULE [fmp_src_root_def]) >>
  qpat_x_assum `PG = []` SUBST_ALL_TAC >>
  qpat_x_assum `G = FEMPTY` SUBST_ALL_TAC >>
  qpat_x_assum `tn = entry_taint` SUBST_ALL_TAC >>
  qabbrev_tac `lbl = s.vs_current_bb` >>
  `fn_entry_label g = SOME lbl /\ fn_entry_label g' = SOME lbl /\
    t.vs_current_bb = lbl /\ s.vs_inst_idx = 0 /\ t.vs_inst_idx = 0` by
    fs[fn_entry_state_def, Abbr `lbl`] >>
  qabbrev_tac `v = vs' with vs_gas_readings := t.vs_gas_readings` >>
  `o1_initial_state_ok v /\ v.vs_fmp = v.vs_initial_fmp /\
    code_layout_valid v /\ fmp_variant_room (SOME fmp) X' v` by
    (rpt conj_tac >> TRY (fs[Abbr `v`, o1_initial_state_ok_def, fmp_variant_room_def] >> NO_TAC) >>
     qpat_assum `code_layout_valid vs'` mp_tac >>
     simp[NoAsms, Abbr `v`, code_layout_valid_def]) >>
  `(s with vs_gas_readings := t.vs_gas_readings) =
      v with <|vs_fmp := fmp; vs_initial_fmp := fmp;
               vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    (qpat_assum `s = _`
       (mp_tac o AP_TERM (Term `\s:venom_state. s with vs_gas_readings := t.vs_gas_readings`)) >>
     simp[NoAsms, Abbr `v`, venom_state_component_equality]) >>
  drule_all (Q.INST [`v` |-> `v`, `C4` |-> `X'`, `ctx` |-> `observed.cu_context`]
      (INST_TYPE [Type.alpha |-> ``:venom_state``] fmp_run_context_entry_at)) >>
  disch_then (qspec_then `D`
    (qx_choosel_then [`bb`, `n`, `u`, `seed`, `floor`] (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `(s with vs_gas_readings := _) = _` kall_tac >>
  `bb_well_formed bb` by
    (drule livenessTransferProofsTheory.lookup_block_mem >> fs[EVERY_MEM]) >>
  `g'.fn_name = g.fn_name` by
    metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `w2n v.vs_initial_fmp = w2n vs'.vs_initial_fmp /\ v.vs_vars = FEMPTY` by
    fs[Abbr `v`, o1_initial_state_ok_def] >>
  `v.vs_params = t.vs_params /\ v.vs_call_ctx = t.vs_call_ctx /\
    v.vs_tx_ctx = t.vs_tx_ctx /\ v.vs_block_ctx = t.vs_block_ctx /\
    v.vs_data_section = t.vs_data_section /\ v.vs_labels = t.vs_labels /\
    v.vs_code = t.vs_code /\ v.vs_prev_hashes = t.vs_prev_hashes` by
    (qpat_assum `s = _` (fn th => fs[Once th, Abbr `v`])) >>
  `case fmp_stage_entry_phase infos observed.cu_context g s.vs_current_bb s.vs_inst_idx of
     FmpBeforeUse => floor = NONE
   | FmpPendingRoot => floor = NONE
   | FmpAfterUse => floor = SOME seed /\
       fmp_entry_floor_witness infos observed.cu_context runner g g'
         (w2n vs'.vs_initial_fmp) s.vs_current_bb seed` by
    (Cases_on `fmp_stage_entry_phase infos observed.cu_context g lbl 0` >>
     fs[Abbr `lbl`, fmp_focus_rel_at_def] >>
     mp_tac (SRULE [] (Q.INST [`s` |-> `s with vs_gas_readings := t.vs_gas_readings`,
       `t` |-> `u`, `g` |-> `g`, `g'` |-> `g'`, `seed` |-> `seed`,
       `infos` |-> `infos`, `ctx` |-> `observed.cu_context`, `runner` |-> `runner`,
       `PG` |-> `[]`, `G` |-> `FEMPTY`, `tv` |-> `entry_taint.t_var`, `sm` |-> `FEMPTY`,
       `eb` |-> `w2n (fmp:bytes32)`, `raw0` |-> `w2n (fmp:bytes32)`, `lo` |-> `seed`,
       `elo` |-> `w2n vs'.vs_initial_fmp`, `fmp0` |-> `w2n vs'.vs_initial_fmp`]
       fmp_context_entry_floor_at)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[]) >>
     simp[]) >>
  qpat_x_assum `n = 0 /\ _ \/ _` DISJ_CASES_TAC
  >- (qpat_x_assum `n = 0 /\ _` strip_assume_tac >>
      qexistsl_tac [`0`, `t`, `seed`, `floor`, `lbl`, `bb`] >>
      fs[fn_entry_state_def] >>
      rpt conj_tac
      >- (Cases_on `bb.bb_instructions` >> fs[bb_well_formed_def])
      >- (irule fmp_restore_target_run_zero >> simp[]) >>
      fs[fmp_focus_rel_at_def, fmp_sites_ok_def, FLOOKUP_EMPTY, fmp_memory_ceiling_def] >>
      qpat_x_assum `runner = _` SUBST_ALL_TAC >>
      rpt conj_tac
      >~ [`fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`]
      >- (irule (DISCH_ALL (iffLR (UNDISCH fmp_frame_target_cong))) >>
          qexists_tac `v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
          simp[])
      >~ [`ld_memory_agree _ _ _ _ _`]
      >- (irule fmp_entry_memory_ceiling >> simp[]) >>
      Cases_on `fmp_stage_entry_phase infos observed.cu_context g lbl 0` >>
      fs[Abbr `lbl`] >>
      qpat_x_assum `case _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _` mp_tac >>
      simp[])
  >>
  qpat_x_assum `n = 1 /\ _`
    (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`id`, `bound`, `tail`] strip_assume_tac)) >>
  qabbrev_tac `t0 = (update_var runner
    (n2w (initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound))) t)
      with vs_inst_idx := 1` >>
  qexistsl_tac [`1`, `t0`, `seed`, `floor`, `lbl`, `bb`] >>
  fs[fn_entry_state_def] >>
  rpt conj_tac
  >- (Cases_on `tail` >> simp[] >>
      qpat_x_assum `bb_well_formed bb` mp_tac >>
      simp[bb_well_formed_def, mk_inst_def, is_terminator_def])
  >- (gen_tac >> simp[Abbr `t0`] >>
      mp_tac (Q.INST [`t` |-> `t`, `fuel` |-> `k`, `C` |-> `X'`,
        `name` |-> `g.fn_name`, `bb` |-> `bb`, `fn` |-> `g'`, `id` |-> `id`,
        `bound` |-> `bound`, `runner` |-> `runner`] fmp_target_run_initial_fmp) >>
      simp[get_instruction_def])
  >- (qexistsl_tac [`id`, `bound`] >> simp[Abbr `t0`]) >>
  fs[fmp_focus_rel_at_def, fmp_sites_ok_def, FLOOKUP_EMPTY, fmp_memory_ceiling_def] >>
  qpat_x_assum `runner = _` SUBST_ALL_TAC >>
  rpt conj_tac
  >~ [`fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`]
  >- (irule (DISCH_ALL (iffLR (UNDISCH fmp_frame_target_cong))) >>
      qexists_tac `(update_var (FST (fresh_ir_var sp))
        (n2w (initial_fmp_value (w2n vs'.vs_initial_fmp) (w2n bound))) v)
          with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>` >>
      simp[Abbr `t0`, update_var_def])
  >~ [`ld_memory_agree _ _ _ _ _`]
  >- (simp[Abbr `t0`, update_var_def] >> irule fmp_entry_memory_ceiling >> simp[])
  >~ [`ld_shared_agree _ _ _ _ _`]
  >- (qpat_x_assum `ld_shared_agree _ _ _ _ t` mp_tac >>
      simp[Abbr `t0`, update_var_def, ld_shared_agree_def]) >>
  TRY (simp[Abbr `t0`, update_var_def] >> NO_TAC) >>
  Cases_on `fmp_stage_entry_phase infos observed.cu_context g lbl 0` >>
  fs[Abbr `lbl`] >>
  qpat_x_assum `case _ of FmpBeforeUse => _ | FmpPendingRoot => _ | FmpAfterUse => _` mp_tac >>
  simp[]
QED

Theorem fmp_stretch_context_entry_sites:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  runner = FST (fresh_ir_var sp) /\
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    FEMPTY fmp0 [] PG G tn p NONE g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees X X' vs' fmp eom g /\
  fn_is_context_entry X g /\
  fmp_stage_lowered infos observed.cu_context runner g g' ==>
  source_frame_sites raw0 [] PG G g
    (s with vs_gas_readings := t.vs_gas_readings)
Proof
  strip_tac >>
  qpat_assum `fmp_stretch_root _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stretch_root_def]) >>
  `MEM g X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function g /\ first_block_no_phi g` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  qpat_x_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  qpat_x_assum `!zs. ?stk_zs. stack_gas_variant _ _ /\ _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[stack_gas_variant_def] >>
  qpat_x_assum `stk_gs = []` SUBST_ALL_TAC >>
  drule_all fmp_context_reachable_entry >>
  disch_then (strip_assume_tac o SRULE [fmp_src_root_def]) >>
  `s.vs_fmp = fmp` by
    (qpat_assum `s = _` (mp_tac o AP_TERM (Term `\s:venom_state. s.vs_fmp`)) >>
     simp[]) >>
  simp[] >>
  irule source_frame_sites_entry >>
  simp[fmp_frame_base_def, frameAllocationOwnershipTheory.param_sites_def]
QED
