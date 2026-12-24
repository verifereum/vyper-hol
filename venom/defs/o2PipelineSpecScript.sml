Theory o2PipelineSpec
Ancestors
  venomPassSchedule venomPipelineDriver venomCompilerTypes venomPolicyTypes

Definition o2_pipeline_spec_def:
  o2_pipeline_spec = <|
    ps_pre_walk_stages :=
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_DiscardAnalyses;
       PS_InlineFunctions 15];
    ps_fn_passes := o2_fn_passes;
    ps_prune_unreachable := T;
    ps_require_acyclic_calls := T;
    ps_post_walk_stages := [];
    ps_final_assembly := FAP_Optimize
  |>
End

Theorem o2_pipeline_spec_wf_resolved:
  resolve_o1_policy policy = SOME rpolicy ==>
  pipeline_spec_wf rpolicy o2_pipeline_spec
Proof
  simp[resolve_o1_policy_def, pipeline_spec_wf_def,
       pipeline_stage_wf_def, pipeline_spec_tags_def,
       pipeline_stage_tags_def, o2_pipeline_spec_def,
       o2_fn_passes_def, fn_pass_tag_def, configured_fn_pass_wf_def,
       dret_before_fmp_def, dret_before_fmp_aux_def,
       pass_target_supported_def, target_capabilities_wf_def] >>
  strip_tac >> gvs[] >> EVAL_TAC
QED
