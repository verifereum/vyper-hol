Theory readonlyInvokeCopyFwdExecutionRunner
Ancestors
  readonlyInvokeCopyFwdExecutionReturnBridge readonlyInvokeCopyFwdExecutionBoundary
  readonlyInvokeCopyFwdExecutionReturn
  readonlyInvokeCopyFwdExecutionEntry readonlyInvokeCopyFwdHeterogeneousLifecycle
  readonlyInvokeCopyFwdExecution readonlyInvokeCopyFwdHeterogeneousLedger
  readonlyInvokeCopyFwdHistoryPhase readonlyInvokeCopyFwdRel
  readonlyInvokeCopyFwdMapCoverage readonlyInvokeCopyFwdAnalyzedOrigins
  readonlyInvokeCopyFwdExecutionHistory
  readonlyInvokeCopyFwdLiveCertificates
  readonlyInvokeCopyFwdExecutionCoverage
  readonlyInvokeCopyFwdExecutionInvokeTerminal
  o1LowerDloadOccurrence o1LowerDloadPtrDiscipline o1LowerDloadGhost
  reachableFnSim passSimulationDefs passSharedProps opcodeClass ptrDiscipline o1PassContract unitShapeDefs
  ctxLookupAgreeHelpers allocaFrontierBound
  stateEquiv stateEquivProps stateFrame
  venomExecSemantics venomInstProofs1 venomWf venomState venomInst
  finite_map list pred_set

Theorem ricf_execution_recursive_return:
  fn_sim_below D vs C Ct R
    (ricf_execution_return vs C Ct mid_of log_of D a (u::U) B0 E0 outer_history outer_certificates current
      (sites::maps) (caller::targets)) (SUC k) /\
  MEM fn C.ctx_functions /\ lookup_function fn.fn_name Ct.ctx_functions = SOME fn' /\
  R (f::stk) PG FEMPTY tn0 fn cs ct /\
  block_reach vs C (f::stk) PG FEMPTY tn0 fn cs /\
  run_blocks k C fn cs = IntRet ret se /\
  vs.vs_allocas = FEMPTY /\ ~ctx_has_dalloca C /\
  ptr_discipline F lo C vs /\ opaque_use_ok fn /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state se)) = SOME s' /\
  active_inst f.cf_fn next (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
  ?m te tn t' n history certificates.
    run_blocks m Ct fn' ct = IntRet ret te /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state caller te)) = SOME t' /\
    FILTER (\entry. SND entry <> []) history = outer_history /\
    FILTER (\entry. SND entry <> []) certificates = outer_certificates /\
    ricf_analyzed_origins vs C stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn next (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      u.of_owner U B0 (ricf_phase_pop history) sites maps /\
    ricf_history_certificates vs C log_of stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn next (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      u.of_owner U B0 (ricf_phase_pop history)
      (ricf_live_ledger (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
        (ricf_phase_pop certificates)) /\
    ricf_execution_invariant vs C D stk f.cf_params
      (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
      f.cf_fn next (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      (t' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
      n u.of_owner U B0 u.of_params
      (DRESTRICT u.of_prov (COMPL (set f.cf_inst.inst_outputs)))
      (ricf_live_ledger (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)
        (ricf_phase_pop certificates)) E0 sites maps targets
      (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
Proof
  strip_tac >>
  `?m te Gr tn. run_blocks m Ct fn' ct = IntRet ret te /\
    ricf_execution_return vs C Ct mid_of log_of D a (u::U) B0 E0 outer_history outer_certificates current
      (sites::maps) (caller::targets) (f::stk) PG Gr tn fn ret se te` by
    (qpat_x_assum `fn_sim_below _ _ _ _ _ _ _`
       (mp_tac o SIMP_RULE std_ss [fn_sim_below_def]) >>
     disch_then (qspecl_then [`k`,`f::stk`,`PG`,`FEMPTY`,`tn0`,`fn`,`fn'`,`cs`,`ct`]
       mp_tac) >>
     impl_tac >- simp[terminates_def] >> strip_tac >>
     Cases_on `run_blocks m Ct fn' ct` >> gvs[fn_run_rel_def] >> metis_tac[]) >>
  drule_all ricf_execution_return_resume >> strip_tac >>
  qexistsl_tac [`m`,`te`,`tn`,`t'`,`n`,`history`,`certificates`] >> simp[]
QED
