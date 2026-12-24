(* Scratch copy of the O2 policy resolver and pipeline spec.  Their own
   places are venomCompilerTypesScript.sml and venomPassScheduleScript.sml;
   kept in this leaf so main's cone is not rebuilt for a statement check. *)
Theory o2PolicySpec
Ancestors
  venomCompilerTypes venomPassSchedule venomPolicyTypes

Definition resolve_o2_policy_def:
  resolve_o2_policy policy =
    if target_capabilities_wf policy.cpol_target /\
       policy.cpol_target CapMcopy
    then SOME <|
      rpol_target := policy.cpol_target;
      rpol_frontend_dispatch := Linear;
      rpol_final_assembly := FAP_Optimize
    |>
    else NONE
End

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
