Theory fmpStageFmpStepsRetpcNoRoot
Ancestors
  fmpStageFmpStepsRetpcErasedLive fmpStageFmpStepsRetpcState
  fmpStageFocus lowerDloadSafetyRetpcEffects fmpStageRel venomState

Theorem fmp_retpc_frame_preserves_no_root_at:
  (fn_is_context_entry ctx fn ==> fmp_frontier_rel fmp0 raw0 lo s.vs_fmp) /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  fmp_stage_root infos ctx fn = NONE /\ lo = elo /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti /\
  ti = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  strip_tac >> drule_all fmpSourceErasedPointTheory.fmp_source_erased_active >>
  strip_tac >> gvs[] >>
  qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (assume_tac o SYM) >>
  fs[] >>
  drule_all fmp_retpc_prov >> disch_then assume_tac >>
  simp[fmp_frame_rel_at_def] >>
  simp[fmp_stage_roots_def, fmp_stage_root_at_def] >>
  conj_tac
  >- (simp[ld_retpc_taint] >>
      irule fmp_retpc_env_next >>
      first_assum (irule_at Any) >> simp[] >>
      rpt strip_tac >> irule fmp_retpc_erased_live_back >>
      simp[] >> rpt (goal_assum (drule_at Any)) >> simp[] >>
      metis_tac[]) >>
  fs[update_var_def, fmp_params_rel_def] >>
  rpt gen_tac >> disch_tac >> first_x_assum drule >> simp[]
QED

Theorem fmp_retpc_frame_preserves_no_root:
  ~fn_is_context_entry ctx fn /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_operands = [Lit idx] /\
  inst.inst_outputs = [pc] /\ retpc_var fn pc /\
  fmp_stage_root infos ctx fn = NONE /\ lo = elo /\
  insts = (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  fmp_env_rel sm fn (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index insts s.vs_inst_idx)) G tn.t_var s t /\
  fmp_params_rel sm PG s t /\
  s.vs_call_ctx = t.vs_call_ctx /\ s.vs_tx_ctx = t.vs_tx_ctx /\
  s.vs_block_ctx = t.vs_block_ctx /\
  s.vs_data_section = t.vs_data_section /\ s.vs_labels = t.vs_labels /\
  s.vs_code = t.vs_code /\ s.vs_prev_hashes = t.vs_prev_hashes /\
  w2n s.vs_initial_fmp = raw0 /\ w2n t.vs_initial_fmp = fmp0 /\
  eb <= w2n s.vs_fmp /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> c + z <= elo /\ b + z <= eb)) /\
  s1 = update_var pc s.vs_return_pc_token s /\
  t1 = update_var pc t.vs_return_pc_token t with vs_inst_idx := ti /\
  ti = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn s.vs_current_bb)
    s.vs_current_bb insts (SUC s.vs_inst_idx) ==>
  fmp_frame_rel sm fmp0 raw0 eb elo lo F fn fn' PG
    (step_prov PG G inst s1) (step_taint inst s s1 tn).t_var
    (s1 with vs_inst_idx := SUC s.vs_inst_idx) t1
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  simp[fmp_frame_rel_at_iff] >>
  qexistsl [`infos`,`ctx`,`runner`,`0`] >>
  mp_tac (Q.INST [`seed` |-> `0`] fmp_retpc_frame_preserves_no_root_at) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  simp[]
QED
