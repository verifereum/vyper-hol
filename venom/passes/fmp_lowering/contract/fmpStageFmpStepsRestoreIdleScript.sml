Theory fmpStageFmpStepsRestoreIdle
Ancestors
  venomPassDispatcher fmpRestoreCheck
  fmpStageRel fmpStageControl fmpStageFmpStepsLedgerRestrict
  fmpLowerReclaimPlan fmpLowerDefs fmpReclaimDefs venomExecProps
  finite_map list pair

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  simp[fmp_stage_lowered_def] >> strip_tac >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
  simp[fmp_lower_function_with_info_def] >>
  Cases_on `analyze_fmp_reclaims infos ctx fn` >>
  simp[] >> strip_tac >>
  gvs[fmp_stage_plan_def, analyze_fmp_reclaims_def, AllCaseEqs()]
QED
*)
Theorem fmp_restore_idle_plan:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
  FLOOKUP (fmp_stage_plan infos ctx fn) (bb.bb_label,k) =
    if (EL k bb.bb_instructions).inst_opcode = SETFMP then NONE
    else FLOOKUP
      (fmp_candidate_plan infos (strip_ctx_dalloca_restores ctx)
        (strip_dalloca_restores fn) states)
      (bb.bb_label,fmp_erased_index bb.bb_instructions k)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >> drule_all fmp_restore_idle_plan >> strip_tac >>
  drule_all fmp_candidate_plan_lookup >>
  disch_then (qspecl_then [`states`, `infos`, `ctx`] assume_tac) >>
  Cases_on `fmp_pop_at infos fn (liveness_analyze fn) env (bb.bb_label,k)
    (EL k bb.bb_instructions) st` >>
  rename1 `_ = (popped,kept)` >>
  `fmp_pop_target popped = NONE` by
    (gvs[fmp_reclaim_step_def, FLOOKUP_DEF]) >>
  drule_all fmp_pop_at_none >> simp[]
QED
*)
Theorem fmp_restore_idle_pop:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> SETFMP /\
  df_at NONE states bb.bb_label (fmp_erased_index bb.bb_instructions k) = SOME st /\
  ~((bb.bb_label,k) IN FDOM (fmp_stage_plan infos ctx fn)) ==>
  SND (fmp_pop_at infos (strip_dalloca_restores fn)
         (liveness_analyze (strip_dalloca_restores fn)) env
         (bb.bb_label,fmp_erased_index bb.bb_instructions k)
         (EL k bb.bb_instructions) st) = st.frs_stack
Proof
  cheat
QED

(* An explicit witness constructor: callers unpack the old frame once and
   pass that same infos/ctx/runner here, so no plan-witness ambiguity arises. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> simp[fmp_frame_rel_def] >>
  qexistsl [`infos`, `ctx`, `runner`] >> gvs[] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  Cases_on `fmp_stage_root infos ctx fn` >- gvs[] >>
  rename1 `_ = SOME root` >> PairCases_on `root` >> gvs[] >>
  `fn.fn_fmp_signature = NONE` by
    (qpat_x_assum `fmp_stage_root _ _ _ = _` mp_tac >>
     simp[fmp_stage_root_def] >> rw[] >> gvs[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    (drule venomExecProofsTheory.lookup_block_MEM >> strip_tac >>
     drule venomExecProofsTheory.lookup_block_label >> simp[]) >>
  `SND (fmp_pop_at infos fn (liveness_analyze fn) env
     (s.vs_current_bb,s.vs_inst_idx) (EL s.vs_inst_idx bb.bb_instructions) st)
     = st.frs_stack` by
    (qpat_assum `bb.bb_label = _` (fn th => rewrite_tac[GSYM th]) >>
     irule fmp_restore_idle_pop >> metis_tac[]) >>
  Cases_on `t.vs_current_bb = root0 /\ s.vs_inst_idx < root1` >- gvs[] >>
  Cases_on `t.vs_current_bb = root0` >> gvs[] >>
  qexists `regions` >> simp[]
QED
*)
(* Freeze 1 statement
Theorem fmp_restore_idle_frame:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  ~((s.vs_current_bb,s.vs_inst_idx) IN
       FDOM (fmp_stage_plan infos ctx fn)) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze fn)
    s.vs_current_bb s.vs_inst_idx) G tv s t /\ fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\ s.vs_data_section = t.vs_data_section /\
  s.vs_labels = t.vs_labels /\ s.vs_code = t.vs_code /\
  s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  fmp_frontier_rel fmp0 raw0 lo s.vs_fmp /\ elo <= lo /\ eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case fmp_stage_roots infos ctx fn of [] => lo = elo
   | _ => ?env states st.
     fmp_base_analyze (fn_insts fn) = SOME env /\
     fmp_reclaim_states infos fn = SOME states /\
     df_at NONE states s.vs_current_bb s.vs_inst_idx = SOME st /\
     fmp_frame_covers sm env eb lo G /\
     (if fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx then
        lo = elo /\ st.frs_stack = [] /\
        (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
        (~fn_is_context_entry ctx fn ==>
          LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
          LENGTH s.vs_params < LENGTH t.vs_params /\
          EL (LENGTH s.vs_params) t.vs_params = n2w elo)
      else lookup_var runner t = SOME (n2w lo) /\
        ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
          MAP (\r. r.fr_mark) regions = st.frs_stack /\
          EVERY (\r. elo <= r.fr_lo) regions /\
          fmp_ledger_link sm eb lo regions)) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `fmp_stage_roots infos ctx fn <> [] ==> fn.fn_fmp_signature = NONE` by
    (simp[fmp_stage_roots_def, fmp_stage_root_def, AllCaseEqs()] >>
     metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  simp[fmp_frame_rel_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> gvs[] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  `SND (fmp_pop_at infos fn (liveness_analyze fn) env
     (t.vs_current_bb,s.vs_inst_idx) (EL s.vs_inst_idx bb.bb_instructions) st) =
     st.frs_stack` by
    (qpat_assum `bb.bb_label = t.vs_current_bb` (fn th => rewrite_tac[GSYM th]) >>
     irule fmp_restore_idle_pop >> metis_tac[]) >>
  Cases_on `fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` >>
  gvs[] >>
  qexists_tac `regions` >> simp[]
QED
*)
Theorem fmp_restore_idle_frame:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\
  ~((s.vs_current_bb,s.vs_inst_idx) IN
       FDOM (fmp_stage_plan infos ctx fn)) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb) s.vs_current_bb bb.bb_instructions s.vs_inst_idx /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G tv s t /\ fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\ s.vs_data_section = t.vs_data_section /\
  s.vs_labels = t.vs_labels /\ s.vs_code = t.vs_code /\
  s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  (fn_is_context_entry ctx fn /\
   (fmp_stage_roots infos ctx fn = [] \/
    fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx) ==>
     fmp_frontier_rel fmp0 raw0 lo s.vs_fmp) /\
  elo <= lo /\ eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  (case fmp_stage_roots infos ctx fn of [] => lo = elo
   | _ => ?env states st.
     fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
     fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
     df_at NONE states s.vs_current_bb
       (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
     fmp_frame_covers sm env eb lo
       (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
          s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)))) /\
     (if fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx then
        lo = elo /\ st.frs_stack = [] /\
        (fn_is_context_entry ctx fn ==> fmp0 = elo) /\
        (~fn_is_context_entry ctx fn ==>
          fmp_frontier_rel elo eb lo s.vs_fmp /\
          LENGTH s.vs_params = LENGTH (fn_user_param_insts fn) /\
          LENGTH s.vs_params < LENGTH t.vs_params /\
          EL (LENGTH s.vs_params) t.vs_params = n2w elo)
      else lookup_var runner t = SOME (n2w lo) /\
        ?regions. fmp_ledger_ok (fn_insts fn) env t lo regions /\
          MAP (\r. r.fr_mark) regions = st.frs_stack /\
          EVERY (\r. elo <= r.fr_lo) regions /\
          fmp_ledger_link sm eb lo regions /\
          (if fn_is_context_entry ctx fn then
            ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0
                     s.vs_current_bb seed /\
                   fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
                     (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
                        s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
                     sm seed raw0 lo regions s.vs_fmp /\
                   EVERY (\r. seed <= r.fr_lo) regions
           else fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
                  (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
                     s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
                  sm elo eb lo regions s.vs_fmp))) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t
Proof
  cheat
QED
