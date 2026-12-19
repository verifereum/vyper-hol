Theory o2ForwardingStageFields
Ancestors
  internalReturnCopyFwdSim readonlyInvokeCopyFwdLabels readonlyInvokeCopyFwdPlan
  mappedFnProperty o1FnScheduleDecompHelpers unitLabelMap unitLabelMapEmpty
  venomCompilerTypes venomInst venomFnScheduleRunner venomFnScheduleRunnerProps
  venomPassDispatcher venomPipelineRunner passSharedDefs list

val forwarding_pair = ``
  [CFP_Simple VP_InternalReturnCopyForwarding;
   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Triviality ircf_function_labels:
  fn_labels (ircf_transform_function meta fns rma fn) = fn_labels fn
Proof
  mp_tac (Q.SPECL [`meta`, `fns`, `rma`, `fn`] ircf_transform_function_blocks) >>
  simp[fn_labels_def] >> strip_tac >>
  Cases_on `ch` >> simp[MAP_MAP_o, combinTheory.o_DEF, clear_nops_block_def]
QED

Triviality forwarding_pair_fields:
  run_configured_fn_pass_fold execute_configured_fn_pass rp ^forwarding_pair
    unit supply fn [] [] = SOME (out,labels,data_relabels,supply') ==>
  labels = [] /\ data_relabels = [] /\ supply' = supply /\
  fn_labels out = fn_labels fn
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[ircf_function_labels, ricf_transform_fn_labels]
QED

Triviality forwarding_pair_visit_fields:
  run_configured_fn_passes execute_configured_fn_pass rp ^forwarding_pair
    name unit supply = SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule (BETA_RULE forwarding_pair_fields) >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  drule lookup_unique_function_unique >> strip_tac >>
  gvs[no_ctor_empty_label_map, apply_unit_data_relabels_def, MAP_MAP_o,
      combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[]
QED

Theorem o2_forwarding_stage_fields:
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply
Proof
  strip_tac >>
  mp_tac (Q.INST [`holds` |-> `\u s.
     u.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
     MAP (\fn. (fn.fn_name,fn_labels fn)) u.cu_context.ctx_functions =
       MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
     u.cu_data_segment = unit.cu_data_segment /\ s = supply`,
     `passes` |-> `^forwarding_pair`, `s` |-> `supply`, `s'` |-> `supply'`]
    run_pipeline_stage_mapped_invariant) >>
  BETA_TAC >> simp[] >> disch_then irule >>
  rpt strip_tac >> drule (BETA_RULE forwarding_pair_visit_fields) >> simp[]
QED
