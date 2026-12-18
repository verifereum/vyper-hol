Theory fmpCoverObservedPublish
Ancestors
  fmpStageFmpStepsCallAbi fmpStageFmpStepsRetInvokeObserved
  fmpStageOpBaseActual fmpStageRel fmpStepBridge fmpAnalysisProps fmpAnalysisDefs fmpLowerDefs
  fmpRestoreCheck fmpRestoreErase fmpRestoreEraseShape fmpRestoreEraseProps
  o1PassContract venomPassDispatcher venomPassSchedule venomInst list finite_map
  concretizeStageLookup fmpLowerProps venomWf venomFnScheduleRunner venomFnScheduleRunnerProps fcgBridge

Theorem fmp_cover_actual_nonpublish:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  ?infos ctx runner.
    fmp_stage_lowered infos ctx runner fn fn' /\
    (!i callee info args. MEM i (fn_insts fn) /\
       fmp_resolve_invoke infos (strip_ctx_dalloca_restores ctx) i = SOME (callee,info,args) ==>
       ~info.fi_publishes_fmp)
Proof
  strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, ctx_wf_def,
         ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  drule_all fmp_call_actual_witness >> strip_tac >>
  `fn' = out.fpo_function` by metis_tac[optionTheory.SOME_11] >>
  qexistsl [`infos`, `observed.cu_context`, `FST (fresh_ir_var sp)`] >> simp[] >>
  rpt strip_tac >> drule fmp_resolve_invoke_some >> strip_tac >>
  `!g. (strip_dalloca_restores g).fn_name = g.fn_name` by
    simp[strip_dalloca_restores_def] >>
  `?raw_callee. lookup_function name observed.cu_context.ctx_functions = SOME raw_callee /\
     callee = strip_dalloca_restores raw_callee` by
    gvs[strip_ctx_dalloca_restores_def, lookup_function_map] >>
  `i.inst_opcode = INVOKE` by
    (gvs[fmp_resolve_invoke_def, AllCaseEqs()] >> metis_tac[]) >>
  `MEM name (fn_invoke_targets fn)` by
    (simp[fn_invoke_targets_def, fcgDefsTheory.fcg_scan_function_def,
          mem_get_invoke_targets] >> metis_tac[]) >>
  drule_all fmp_return_observed_callee_nonpublishing >> strip_tac >>
  gvs[fmp_info_of_signature_def, strip_dalloca_restores_def]
QED
