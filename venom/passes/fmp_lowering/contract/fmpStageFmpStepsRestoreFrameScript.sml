Theory fmpStageFmpStepsRestoreFrame
Ancestors
  fmpStageRelWithMarks
  venomPassDispatcher
  fmpStageRel fmpLowerSequenceExec fmpStageFmpStepsLedgerRestrict
  fmpReclaimDefs fmpAnalysisDefs fmpRestoreErase livenessDefs
  venomState venomInst finite_map list

(* Reconstruct the same lowering witness after its point's restore.  The
   cut and freshness boundaries supply only the fields that change. *)
Theorem fmp_restore_postroot_frame_at_for:
  fmp_stage_lowered infos ctx runner fn fn' /\
  plan = fmp_stage_plan infos ctx fn /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  (s.vs_current_bb,s.vs_inst_idx) IN FDOM plan /\
  ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts s.vs_inst_idx /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  cut <= lo /\ elo <= cut /\ fmp0 <= cut /\ eb <= w2n s.vs_fmp /\
  t1 = ((update_var runner (n2w cut) t) with
          vs_inst_idx := SUC t.vs_inst_idx) /\
  fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
      (fmp_erased_index insts s.vs_inst_idx))
    G tv s t1 /\ fmp_params_rel sm' PG s t1 /\
  (!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx) = SOME st /\
  fmp_frame_covers sm' env eb cut
      (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
        s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)))) /\
  fmp_ledger_ok (fn_insts fn) env t1 cut ks /\
  MAP (\r. r.fr_mark) ks =
    SND (fmp_pop_at infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env
      (s.vs_current_bb,fmp_erased_index insts s.vs_inst_idx)
      (EL s.vs_inst_idx insts) st) /\
  EVERY (\r. elo <= r.fr_lo) ks /\ fmp_ledger_link sm' eb cut ks /\
  (~fn_is_context_entry ctx fn ==>
     fmp_frontier_rel elo eb cut s.vs_fmp /\
     (with_marks ==> fmp_ledger_source_marks elo eb s ks)) /\
  (fn_is_context_entry ctx fn ==>
     ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0
              s.vs_current_bb seed /\
            fmp_frontier_rel seed raw0 cut s.vs_fmp /\
            EVERY (\r. seed <= r.fr_lo) ks /\
            (with_marks ==> fmp_ledger_source_marks seed raw0 s ks)) ==>
  if with_marks then fmp_frame_rel_with_marks sm' fmp0 raw0 eb elo cut T fn fn' PG G tv s t1
  else fmp_frame_rel sm' fmp0 raw0 eb elo cut T fn fn' PG G tv s t1
Proof
  rpt strip_tac >>
  `(EL s.vs_inst_idx insts).inst_opcode = SETFMP ==>
    SND (fmp_pop_at infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env
      (s.vs_current_bb,fmp_erased_index insts s.vs_inst_idx)
      (EL s.vs_inst_idx insts) st) = st.frs_stack` by
    simp[fmp_pop_at_def, fmp_is_reclaim_point_def, fmp_callee_info_def,
         fmp_invoke_target_def] >>
  Cases_on `with_marks` >> simp[fmp_frame_rel_def, fmp_frame_rel_with_marks_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  gvs[update_var_def, fmp_stage_frontier_def] >>
  (Cases_on `fn_is_context_entry ctx fn`
  >- (first_x_assum drule >> strip_tac >>
      `fmp_stage_roots infos ctx fn <> []` by
        (fs[fmp_entry_floor_witness_def, fmp_stage_root_at_def] >>
         Cases_on `fmp_stage_roots infos ctx fn` >> fs[]) >>
      Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
      simp[lookup_var_def, FLOOKUP_UPDATE] >>
      conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
      qexists_tac `ks` >> gvs[] >> metis_tac[]) >>
  gvs[fmp_stage_roots_def] >>
  simp[lookup_var_def, FLOOKUP_UPDATE] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  qexists_tac `ks` >> gvs[] >> IF_CASES_TAC >> fs[])
QED

Theorem fmp_restore_postroot_frame_at:
  fmp_stage_lowered infos ctx runner fn fn' /\
  plan = fmp_stage_plan infos ctx fn /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  (s.vs_current_bb,s.vs_inst_idx) IN FDOM plan /\
  ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts s.vs_inst_idx /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  cut <= lo /\ elo <= cut /\ fmp0 <= cut /\ eb <= w2n s.vs_fmp /\
  t1 = ((update_var runner (n2w cut) t) with
          vs_inst_idx := SUC t.vs_inst_idx) /\
  fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
      (fmp_erased_index insts s.vs_inst_idx))
    G tv s t1 /\ fmp_params_rel sm' PG s t1 /\
  (!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx) = SOME st /\
  fmp_frame_covers sm' env eb cut
      (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
        s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)))) /\
  fmp_ledger_ok (fn_insts fn) env t1 cut ks /\
  MAP (\r. r.fr_mark) ks =
    SND (fmp_pop_at infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env
      (s.vs_current_bb,fmp_erased_index insts s.vs_inst_idx)
      (EL s.vs_inst_idx insts) st) /\
  EVERY (\r. elo <= r.fr_lo) ks /\ fmp_ledger_link sm' eb cut ks /\
  (~fn_is_context_entry ctx fn ==> fmp_frontier_rel elo eb cut s.vs_fmp) /\
  (fn_is_context_entry ctx fn ==>
     ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0
              s.vs_current_bb seed /\
            fmp_frontier_rel seed raw0 cut s.vs_fmp /\
            EVERY (\r. seed <= r.fr_lo) ks) ==>
  fmp_frame_rel sm' fmp0 raw0 eb elo cut T fn fn' PG G tv s t1
Proof
  mp_tac (Q.INST [`with_marks` |-> `F`] fmp_restore_postroot_frame_at_for) >> simp[]
QED

Theorem fmp_restore_postroot_frame:
  fmp_stage_lowered infos ctx runner fn fn' /\
  plan = fmp_stage_plan infos ctx fn /\
  fmp_stage_root infos ctx fn = SOME (rl,rp) /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  (s.vs_current_bb,s.vs_inst_idx) IN FDOM plan /\
  ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  t.vs_inst_idx = fmp_stage_tidx plan (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts s.vs_inst_idx /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  cut <= lo /\ elo <= cut /\ fmp0 <= cut /\ eb <= w2n s.vs_fmp /\
  t1 = ((update_var runner (n2w cut) t) with
          vs_inst_idx := SUC t.vs_inst_idx) /\
  fmp_env_rel sm' fn
    (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
      (fmp_erased_index insts s.vs_inst_idx))
    G tv s t1 /\ fmp_params_rel sm' PG s t1 /\
  (!b z c id. FLOOKUP sm' (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  df_at NONE states s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx) = SOME st /\
  fmp_frame_covers sm' env eb cut G /\
  fmp_ledger_ok (fn_insts fn) env t1 cut ks /\
  MAP (\r. r.fr_mark) ks =
    SND (fmp_pop_at infos (strip_dalloca_restores fn)
      (liveness_analyze (strip_dalloca_restores fn)) env
      (s.vs_current_bb,fmp_erased_index insts s.vs_inst_idx)
      (EL s.vs_inst_idx insts) st) /\
  EVERY (\r. elo <= r.fr_lo) ks /\ fmp_ledger_link sm' eb cut ks /\
  (~fn_is_context_entry ctx fn ==> fmp_frontier_rel elo eb cut s.vs_fmp) /\
  (fn_is_context_entry ctx fn ==>
     ?seed. fmp_entry_floor_witness infos ctx runner fn fn' fmp0
              s.vs_current_bb seed /\
            fmp_frontier_rel seed raw0 cut s.vs_fmp /\
            EVERY (\r. seed <= r.fr_lo) ks) ==>
  fmp_frame_rel sm' fmp0 raw0 eb elo cut T fn fn' PG G tv s t1
Proof
  strip_tac >>
  `fmp_frame_covers sm' env eb cut
      (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
        s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx))))` by
    (fs[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
     rpt strip_tac >> fs[AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_restore_postroot_frame_at >> simp[]
QED
