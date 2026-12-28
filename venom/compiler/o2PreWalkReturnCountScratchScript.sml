Theory o2PreWalkReturnCountScratch
Ancestors
  o2LoweredReturnCountScratch o2PreWalkAbiScratch linkedRawUnitShape
  vyperCompiler o2PassContract o1OpcodeRunnerPreservation o1ScheduleDecompHelpers
  fcgPruning venomPipelineRunnerProps venomPipelineRunner venomWf venomInst list

Triviality o2_pre_walk_lookup_call_abi:
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar];
     PS_InlineFunctions threshold; PS_DiscardAnalyses]
    unit supply = SOME (pre,pre_supply) /\
  lookup_function name pre.cu_context.ctx_functions = SOME out ==>
  ?src. lookup_function name unit.cu_context.ctx_functions = SOME src /\
        out.fn_call_abi = src.fn_call_abi
Proof
  strip_tac >>
  rpt (qpat_x_assum `run_pipeline_stages _ (_::_) _ _ = _`
    (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success)) >>
  gvs[run_pipeline_stages_def] >>
  drule_all o2_pre_walk_inliner_lookup_metadata >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`stage` |-> `PS_MapFunctions [CFP_Simple VP_DretDesugar]`]
      o2_pre_walk_nonforwarding_lookup_metadata)) >> strip_tac >>
  drule_all o2_pre_walk_forwarding_lookup_metadata >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`stage` |-> `PS_MapFunctions [CFP_Simple VP_SimplifyCFG]`]
      o2_pre_walk_nonforwarding_lookup_metadata)) >> strip_tac >>
  metis_tac[]
QED

Theorem o2_walk_input_nonentry_return_count:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar];
     PS_InlineFunctions threshold; PS_DiscardAnalyses]
    unit (init_ir_supply unit) = SOME (pre,pre_supply) /\
  C = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  o1_ctx_shape_at ShapeO2 C ==>
  EVERY (\fn. C.ctx_entry <> SOME fn.fn_name ==>
              IS_SOME fn.fn_call_abi.ica_user_return_count) C.ctx_functions
Proof
  strip_tac >>
  drule lower_vyper_unit_nonentry_return_count >> strip_tac >>
  `C.ctx_entry = unit.cu_context.ctx_entry` by
    metis_tac[run_pipeline_stages_entry, prune_unit_fcg_unreachable_fields] >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) unit.cu_context.ctx_functions)` by
    (Cases_on `deploy` >> fs[] >>
     metis_tac[lower_vyper_runtime_unit_raw_shape_mods,
       lower_vyper_deploy_unit_raw_shape_mods, lowering_context_ok_integrity,
       ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `ALL_DISTINCT (MAP (\f. f.fn_name) C.ctx_functions)` by
    fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >>
  simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM fn C.ctx_functions` >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    simp[lookup_function_member_iff] >>
  `fcg_is_reachable (fcg_analyze pre.cu_context) fn.fn_name` by
    (qpat_assum `C = _` SUBST_ALL_TAC >>
     fs[MEM_prune_unit_fcg_unreachable_functions]) >>
  `lookup_function fn.fn_name pre.cu_context.ctx_functions = SOME fn` by
    (qpat_assum `C = _` SUBST_ALL_TAC >>
     fs[lookup_function_prune_fcg_reachable]) >>
  drule_all o2_pre_walk_lookup_call_abi >> strip_tac >>
  `MEM src unit.cu_context.ctx_functions /\ src.fn_name = fn.fn_name` by
    metis_tac[lookup_function_member_iff] >>
  qpat_x_assum `EVERY _ unit.cu_context.ctx_functions`
    (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `src` mp_tac) >>
  fs[] >> metis_tac[]
QED
