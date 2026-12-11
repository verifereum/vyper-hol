Theory fmpStageFmpStepsRestoreIdle
Ancestors
  fmpStageRelWithMarks
  venomPassDispatcher fmpRestoreCheck
  fmpStageRel fmpRestoreErasePlan fmpRestoreEraseShape fmpRestoreErase
  fmpLowerReclaimPlan fmpLowerDefs fmpReclaimDefs venomExecProps
  fmpStageOpCode fmpRestoreEraseProps venomWf venomInst finite_map list rich_list pair arithmetic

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
  strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    metis_tac[venomExecPropsTheory.MEM_lookup_block] >>
  `?plan. analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
     (strip_dalloca_restores fn) = SOME plan` by
    (fs[fmp_stage_lowered_def] >>
     qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
     simp[fmp_lower_function_with_info_def, strip_dalloca_restores_def] >>
     Cases_on `FLOOKUP infos fn.fn_name` >> simp[] >>
     Cases_on `analyze_fmp_reclaims infos (strip_ctx_dalloca_restores ctx)
        (strip_dalloca_restores fn)` >> fs[strip_dalloca_restores_def]) >>
  drule_all fmp_stage_plan_lookup >> disch_then (qspec_then `k` mp_tac) >>
  simp[] >>
  qpat_x_assum `analyze_fmp_reclaims _ _ _ = _` mp_tac >>
  simp[analyze_fmp_reclaims_def, AllCaseEqs()] >> metis_tac[]
QED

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
  strip_tac >> drule_all fmp_restore_idle_plan >>
  simp[FLOOKUP_DEF] >> strip_tac >>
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
  drule_all fmp_candidate_plan_lookup >>
  disch_then (qspecl_then [`states`, `infos`, `strip_ctx_dalloca_restores ctx`] mp_tac) >>
  simp[fmp_reclaim_step_def, FLOOKUP_DEF] >>
  Cases_on `fmp_pop_at infos efn (liveness_analyze efn) env
    (bb.bb_label,eidx) (EL k bb.bb_instructions) st` >>
  simp[] >> strip_tac >> drule_all fmp_pop_at_none >> simp[]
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
     mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`] fmp_restore_idle_pop) >>
     simp[] >> metis_tac[]) >>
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
Theorem fmp_restore_idle_frame_for:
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
                   EVERY (\r. seed <= r.fr_lo) regions /\
                   (with_marks ==> fmp_ledger_source_marks seed raw0 s regions)
           else fmp_stage_frontier infos fn (strip_dalloca_restores fn) env
                  (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
                     s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
                  sm elo eb lo regions s.vs_fmp /\
                (with_marks ==> fmp_ledger_source_marks elo eb s regions)))) ==>
  if with_marks then fmp_frame_rel_with_marks sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t
  else fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t
Proof
  strip_tac >>
  `fmp_stage_roots infos ctx fn <> [] ==> fn.fn_fmp_signature = NONE` by
    (simp[fmp_stage_roots_def, fmp_stage_root_def, AllCaseEqs()] >>
     metis_tac[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  Cases_on `with_marks` >> simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> gvs[] >>
  (conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[])) >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  `fmp_stage_roots infos ctx fn <> [] /\
   (EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> SETFMP ==>
    SND (fmp_pop_at infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env
      (t.vs_current_bb,fmp_erased_index bb.bb_instructions s.vs_inst_idx)
      (EL s.vs_inst_idx bb.bb_instructions) st) = st.frs_stack` by
    (strip_tac >>
     qpat_assum `bb.bb_label = t.vs_current_bb` (fn th => rewrite_tac[GSYM th]) >>
     mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`] fmp_restore_idle_pop) >>
     simp[] >> metis_tac[]) >>
  Cases_on `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SETFMP` >> gvs[] >>
  Cases_on `fmp_stage_before_root infos ctx fn t.vs_current_bb s.vs_inst_idx` >>
  gvs[] >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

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
  mp_tac (Q.INST [`with_marks` |-> `F`] fmp_restore_idle_frame_for) >> simp[]
QED

Triviality restore_idle_tidx_mono:
  !j i. i <= j ==>
    fmp_stage_tidx plan root lbl insts i <= fmp_stage_tidx plan root lbl insts j
Proof
  Induct >> simp[] >> gen_tac >> strip_tac >>
  Cases_on `i = SUC j` >> simp[] >>
  `i <= j` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  irule LESS_EQ_TRANS >> goal_assum (drule_at Any) >>
  simp[fmp_stage_tidx_def, GENLIST, SUM_SNOC] >>
  Cases_on `root` >> simp[] >>
  rename1 `SOME r` >> PairCases_on `r` >> simp[] >>
  rw[] >> fs[] >> decide_tac
QED

Theorem fmp_restore_idle_bound_strict:
  wf_function fn /\ pre_fmp_syntax_ok fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ idx < LENGTH bb.bb_instructions ==>
  ?target. lookup_block lbl fn'.fn_blocks = SOME target /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
      lbl bb.bb_instructions idx < LENGTH target.bb_instructions
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  qabbrev_tac `last = PRE (LENGTH bb.bb_instructions)` >>
  `last < LENGTH bb.bb_instructions /\ idx <= last` by
    (simp[Abbr `last`] >> decide_tac) >>
  `EL last bb.bb_instructions = LAST bb.bb_instructions` by
    fs[bb_well_formed_def, LAST_EL, Abbr `last`, PRE_SUB1] >>
  `MEM (EL last bb.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def] >> irule venomFnInstsProofsTheory.mem_fn_insts_blocks >>
     qexists_tac `bb` >> fs[bb_well_formed_def, LAST_MEM]) >>
  drule_all pre_fmp_syntax_ok_opcode >> strip_tac
  >- (`(EL last bb.bb_instructions).inst_opcode <> DALLOCA /\
        (EL last bb.bb_instructions).inst_opcode <> INVOKE /\
        (EL last bb.bb_instructions).inst_opcode <> RETPC_PARAM` by
       (fs[bb_well_formed_def] >>
        Cases_on `(LAST bb.bb_instructions).inst_opcode` >> gvs[is_terminator_def]) >>
      drule_all (Q.INST [`idx` |-> `last`] fmp_stage_kept_inst_at) >> strip_tac >>
      qexists_tac `bb'` >> simp[] >>
      mp_tac (Q.SPECL [`last`, `idx`]
        (Q.INST [`plan` |-> `fmp_stage_plan infos ctx fn`,
          `root` |-> `fmp_stage_root_at infos ctx fn lbl`, `lbl` |-> `lbl`,
          `insts` |-> `bb.bb_instructions`] restore_idle_tidx_mono)) >>
      simp[] >> Cases_on `(lbl,last) IN FDOM (fmp_stage_plan infos ctx fn)` >>
      gvs[] >> decide_tac) >>
  gvs[bb_well_formed_def, is_terminator_def]
QED

Theorem fmp_restore_idle_bound:
  wf_function fn /\ pre_fmp_syntax_ok fn /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ idx < LENGTH bb.bb_instructions ==>
  ?target. lookup_block lbl fn'.fn_blocks = SOME target /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn) (fmp_stage_root_at infos ctx fn lbl)
      lbl bb.bb_instructions idx <= LENGTH target.bb_instructions
Proof
  strip_tac >> drule_all fmp_restore_idle_bound_strict >> strip_tac >>
  qexists_tac `target` >> simp[] >> decide_tac
QED
