Theory fmpStageFmpStepsRetpcErasedLive
Ancestors
  fmpSourceErasedPoint fmpStageFmpStepsLive fmpRestoreEraseShape
  fmpRestoreErasePlan fmpStepSupply livenessProofs cfgWf venomWfProps
  contextCodegenRel venomWf venomInst list

Theorem fmp_kept_erased_live_back:
  wf_function fn /\ active_inst fn inst s /\ inst.inst_opcode <> SETFMP /\
  MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx))) /\
  ~MEM v inst.inst_outputs ==>
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
Proof
  strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  drule_all fmp_source_erased_active >> strip_tac >> gvs[] >>
  `fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx) =
   SUC (fmp_erased_index bb.bb_instructions s.vs_inst_idx)` by
    simp[fmp_erased_index_suc, arithmeticTheory.ADD1] >>
  qspecl_then [`strip_dalloca_restores fn`, `s.vs_current_bb`, `eb`,
    `fmp_erased_index bb.bb_instructions s.vs_inst_idx`, `v`] mp_tac
    live_vars_at_propagate >>
  fs[inst_defs_def]
QED

Theorem fmp_retpc_erased_live_back:
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = RETPC_PARAM /\ inst.inst_outputs = [pc] /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions (SUC s.vs_inst_idx))) /\
  v <> pc ==>
  MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx))
Proof
  strip_tac >>
  `fn_reachable fn s.vs_current_bb` by
    (gvs[all_reachable_def, active_inst_def] >> metis_tac[]) >>
  `fn_reachable (strip_dalloca_restores fn) s.vs_current_bb` by
    fs[fn_reachable_def, fmp_strip_cfg] >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  `MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    metis_tac[fn_reachable_in_cfg_dfs_pre] >>
  `inst.inst_opcode <> SETFMP /\ ~MEM v inst.inst_outputs` by simp[] >>
  drule_all fmp_kept_erased_live_back >> simp[]
QED

Theorem fmp_strip_ir_vars_subset:
  MEM v (fn_ir_vars (strip_dalloca_restores fn)) ==> MEM v (fn_ir_vars fn)
Proof
  simp[irSupplyTheory.fn_ir_vars_member, fmpRestoreEraseTheory.strip_dalloca_restores_def,
       MEM_MAP, MEM_FILTER, PULL_EXISTS] >> metis_tac[]
QED

Theorem fmp_stage_runner_not_erased_live:
  fmp_stage_lowered infos ctx runner fn fn' ==>
  ~MEM runner (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) lbl pos)
Proof
  metis_tac[fmp_stage_runner_fresh, fmp_live_ir_vars, fmp_strip_ir_vars_subset]
QED
