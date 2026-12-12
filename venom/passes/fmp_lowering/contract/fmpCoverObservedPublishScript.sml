Theory fmpCoverObservedPublish
Ancestors
  fmpStageFmpStepsCallAbi fmpStageFmpStepsRetInvokeObserved
  fmpStageOpBaseActual fmpStageRel fmpStepBridge fmpAnalysisProps fmpAnalysisDefs fmpLowerDefs
  fmpRestoreCheck fmpRestoreErase fmpRestoreEraseShape fmpRestoreEraseProps
  o1PassContract venomPassDispatcher venomPassSchedule venomInst list finite_map
  concretizeStageLookup fmpLowerProps venomWf venomFnScheduleRunner venomFnScheduleRunnerProps fcgBridge

Theorem fmp_cover_output_nonpublish[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  lookup_function nm C'.ctx_functions = SOME fn' ==>
  ?sig. fn'.fn_fmp_signature = SOME sig /\ ~sig.fms_publishes
Proof
  strip_tac >>
  `MEM fn' C'.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `LIST_REL (\fn fn'. ?observed sp out.
      fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
      out.fpo_function = fn') C.ctx_functions C'.ctx_functions` by
    (gvs[fmp_stage_ctx_def, ctx_pass_stage_def] >>
     irule listTheory.LIST_REL_mono >> first_assum (irule_at Any) >> metis_tac[]) >>
  drule_all listTheory.LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM src C.ctx_functions` >>
  `src.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok src` by
    (gvs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def,
         fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  gvs[] >> drule fmp_fn_pass_step_result >> strip_tac >>
  `(strip_dalloca_restores src).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  drule fmp_strip_pre_fmp_syntax >> strip_tac >>
  metis_tac[fmp_return_lower_nonpublishing]
QED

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
  `ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
      (o1_walk_view rpolicy 3) C C'` by gvs[fmp_stage_ctx_def] >>
  drule_all ctx_pass_stage_lookup >> strip_tac >> gvs[] >>
  drule fmp_fn_pass_step_result >> strip_tac >>
  drule fmp_fn_pass_step_lookup >> strip_tac >>
  `ir_supply_covers_fn s fn` by
    (irule ir_supply_covers_unit_member >> qexists `observed` >>
     gvs[fn_pass_step_def] >>
     metis_tac[lookup_unique_function_member]) >>
  `pre_fmp_syntax_ok fn` by
    (fs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >>
     metis_tac[]) >>
  gvs[fmp_lower_function_def, AllCaseEqs()] >>
  qexistsl [`infos`, `observed.cu_context`, `FST (fresh_ir_var s)`] >>
  conj_tac >- (simp[fmp_stage_lowered_def] >>
                qexistsl_tac [`s`, `out.fpo_supply`] >> simp[]) >>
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
  `MEM name (ctx_fn_names C)` by
    metis_tac[lookup_function_mem, ctx_fn_names_def] >>
  `?src. lookup_function name C.ctx_functions = SOME src` by
    (Cases_on `lookup_function name C.ctx_functions` >>
     gvs[ctx_fn_names_def] >> metis_tac[lookup_function_not_mem]) >>
  drule_all ctx_pass_stage_lookup >> strip_tac >>
  `fn_steps rpolicy (DROP 4 o1_fn_passes) fn' raw_callee` by
    (qpat_x_assum `o1_walk_view rpolicy 3 C' fn observed`
       (assume_tac o REWRITE_RULE [o1_walk_view_def]) >>
     drule_all walk_view_fn_steps >> strip_tac >> gvs[]) >>
  drule fmp_call_later_signature >> strip_tac >>
  drule_all fmp_cover_output_nonpublish >> strip_tac >>
  gvs[fmp_info_of_signature_def, strip_dalloca_restores_def]
QED
