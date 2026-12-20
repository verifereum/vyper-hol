Theory forwardingPairParamLayout
Ancestors
  forwardingParamLayout paramLayout venomPipelineRunner venomPipelineRunnerProps
  venomFnScheduleRunner venomFnScheduleRunnerProps o1FnScheduleDecompHelpers
  venomPassDispatcher venomPassSchedule unitLabelMap unitLabelMapIdentity
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdDefs venomInst list pair

val passes = ``[CFP_Simple VP_InternalReturnCopyForwarding;
                CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``;

Theorem forwarding_fold_layout[local]:
  run_configured_fn_pass_fold execute_configured_fn_pass rp ^passes
    unit s fn [] [] = SOME (fn',labels,relabels,s') /\ param_layout_ok fn ==>
  param_layout_ok fn' /\ labels = []
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
    fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
    AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  metis_tac[ircf_transform_param_layout, ricf_transform_param_layout]
QED

Theorem forwarding_one_layout[local]:
  EVERY param_layout_ok unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp ^passes
    name unit s = SOME (out,s') ==>
  EVERY param_layout_ok out.cu_context.ctx_functions
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `param_layout_ok fn` by fs[EVERY_MEM] >>
  drule_all forwarding_fold_layout >> strip_tac >> gvs[] >>
  drule apply_unit_label_map_context >> simp[] >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  gvs[apply_unit_data_relabels_context, EVERY_MAP, EVERY_MEM] >>
  fs[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  Cases_on `f.fn_name = fn.fn_name` >> gvs[]
QED

Theorem forwarding_named_layout[local]:
  !names unit s out s'.
    EVERY param_layout_ok unit.cu_context.ctx_functions /\
    run_named_fn_schedules execute_configured_fn_pass rp ^passes
      names unit s = SOME (out,s') ==>
    EVERY param_layout_ok out.cu_context.ctx_functions
Proof
  Induct >- simp[run_named_fn_schedules_def] >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  drule_all forwarding_one_layout >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem forwarding_pair_param_layout_ok:
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit supply = SOME (unit',supply') /\
  EVERY param_layout_ok unit.cu_context.ctx_functions ==>
  EVERY param_layout_ok unit'.cu_context.ctx_functions
Proof
  simp[run_pipeline_stage_def, run_mapped_functions_def] >>
  metis_tac[forwarding_named_layout]
QED
