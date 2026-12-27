Theory o2ForwardingStageMap
Ancestors
  o2RowCopyForwarding mappedFnProperty o1FnScheduleDecompHelpers
  unitLabelMap unitLabelMapEmpty venomFnScheduleRunner venomFnScheduleRunnerProps
  venomPipelineRunner venomPassDispatcher copyFwdLabels venomWf venomInst list

val forwarding_pair = ``
  [CFP_Simple VP_InternalReturnCopyForwarding;
   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Triviality forwarding_pair_passes:
  (!meta fns rma fn. wf_function fn /\ P fn ==>
     P (ircf_transform_function meta fns rma fn)) /\
  (!rule meta fns rma fn fn'. wf_function fn /\ P fn /\
     ricf_transform_function rule meta fns rma fn = SOME fn' ==> P fn') /\
  wf_function fn /\ P fn /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp ^forwarding_pair
    unit supply fn [] [] = SOME (out,labels,data_relabels,supply') ==>
  labels = [] /\ data_relabels = [] /\ supply' = supply /\
  fn_labels out = fn_labels fn /\ wf_function out /\ P out
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `unit_with_current_fn unit fn = SOME before_first` >>
  qmatch_asmsub_abbrev_tac `ricf_transform_function _ _ _ _ mid` >>
  rename1 `unit_with_current_fn unit mid = SOME before_second` >>
  `wf_function mid /\ fn_labels mid = fn_labels fn /\ P mid` by
    (qpat_x_assum `Abbrev (mid = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     mp_tac (Q.INST [`f` |-> `fn`, `meta` |-> `icf_fn_meta_of before_first.cu_context`,
       `fns` |-> `before_first.cu_context.ctx_functions`,
       `rma` |-> `readonly_mem_analyze before_first.cu_context`]
       ircf_transform_wf_cfg_opcodes) >> simp[] >>
     strip_tac >> drule (BETA_RULE copy_row_cfg_labels_edges) >> metis_tac[]) >>
  rename1 `ricf_transform_function _ _ _ _ mid = SOME final` >>
  `wf_function final /\ fn_labels final = fn_labels mid /\ P final` by
    (mp_tac (Q.INST [`f` |-> `mid`, `out` |-> `final`,
       `meta` |-> `icf_fn_meta_of before_second.cu_context`,
       `fns` |-> `before_second.cu_context.ctx_functions`,
       `rma` |-> `readonly_mem_analyze before_second.cu_context`,
       `rule` |-> `copyForwardingBlockDefs$icf_pin_block before_second.cu_context.ctx_functions`]
       ricf_transform_wf_cfg_opcodes) >> simp[] >>
     strip_tac >> drule (BETA_RULE copy_row_cfg_labels_edges) >> metis_tac[]) >>
  fs[resolve_label_entries_def]
QED

Triviality forwarding_pair_visit:
  (!meta fns rma fn. wf_function fn /\ P fn ==>
     P (ircf_transform_function meta fns rma fn)) /\
  (!rule meta fns rma fn fn'. wf_function fn /\ P fn /\
     ricf_transform_function rule meta fns rma fn = SOME fn' ==> P fn') /\
  EVERY (\fn. wf_function fn /\ P fn) unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp ^forwarding_pair
    name unit supply = SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply /\
  EVERY (\fn. wf_function fn /\ P fn) out.cu_context.ctx_functions
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `wf_function fn /\ P fn` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all (BETA_RULE forwarding_pair_passes) >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  drule lookup_unique_function_unique >> strip_tac >>
  gvs[no_ctor_empty_label_map, apply_unit_data_relabels_def, MAP_MAP_o,
      combinTheory.o_DEF] >>
  conj_tac
  >- (irule MAP_CONG >> simp[] >> rpt strip_tac >> IF_CASES_TAC >> gvs[]) >>
  simp[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[EVERY_MEM]
QED

Theorem o2_forwarding_stage_map:
  (!meta fns rma fn. wf_function fn /\ P fn ==>
     P (ircf_transform_function meta fns rma fn)) /\
  (!rule meta fns rma fn fn'. wf_function fn /\ P fn /\
     ricf_transform_function rule meta fns rma fn = SOME fn' ==> P fn') /\
  EVERY (\fn. wf_function fn /\ P fn) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply /\
  EVERY (\fn. wf_function fn /\ P fn) out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`holds` |-> `\u s.
     u.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
     MAP (\fn. (fn.fn_name,fn_labels fn)) u.cu_context.ctx_functions =
       MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
     u.cu_data_segment = unit.cu_data_segment /\ s = supply /\
     EVERY (\fn. wf_function fn /\ P fn) u.cu_context.ctx_functions`,
     `passes` |-> `^forwarding_pair`, `s` |-> `supply`, `s'` |-> `supply'`]
    run_pipeline_stage_mapped_invariant) >>
  BETA_TAC >> simp[] >> disch_then irule >> rpt strip_tac >>
  drule_all (BETA_RULE forwarding_pair_visit) >> simp[]
QED
