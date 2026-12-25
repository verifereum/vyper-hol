(* The O2 pass pipeline as data, the counterpart of o1_pipeline_spec
   (venomPassSchedule). *)
Theory o2PolicySpec
Ancestors
  venomCompilerTypes venomPassSchedule venomPolicyTypes

Definition o2_pipeline_spec_def:
  o2_pipeline_spec = <|
    ps_pre_walk_stages :=
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions 15;
       PS_DiscardAnalyses];
    ps_fn_passes := o2_fn_passes;
    ps_prune_unreachable := T;
    ps_require_acyclic_calls := T;
    ps_post_walk_stages := [];
    ps_final_assembly := FAP_Optimize
  |>
End
