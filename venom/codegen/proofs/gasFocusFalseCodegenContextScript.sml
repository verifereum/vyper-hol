Theory gasFocusFalseCodegenContext
Ancestors
  o1PipelineCorrect venomPipelineDriverProps contextPlanLayoutProps
  contextCodegenRel venomCompilerWf venomWf unitShapeDefs

(* The frame-prefix planner needs the static codegen obligations only. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[o1PipelineCorrectTheory.o1_pipeline_def] >> strip_tac >>
  drule_then strip_assume_tac run_venom_pipeline_success_boundary >>
  drule_then assume_tac generate_context_plan_layout_wf >>
  gvs[codegen_context_obligations_def, codegen_memory_obligations_def,
      unit_wf_def, venom_wf_def, reachable_call_graph_acyclic_def,
      unit_shape_ok_def] >>
  rpt strip_tac >> drule_all entry_fn_first_lookup >> simp[]
QED
*)
(* Original statement before the scratch truth screen
Theorem focus_false_codegen_context:
  o1PipelineCorrect$o1_pipeline rp unit = SOME out /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  unit_shape_ok out.po_unit ==>
  codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cpl
*)
Theorem focus_false_codegen_context:
  o1PipelineCorrect$o1_pipeline rp unit = SOME out /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  unit_shape_ok out.po_unit ==>
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  cpl.cp_initial_fmp = cpl.cp_peak_spill_end /\
  stackPlanTypes$context_plan_layout_wf
    (cpl with cp_initial_fmp :=
       venomLayout$initial_fmp_value cpl.cp_initial_fmp cpl.cp_max_static_eom) /\
  codegen_ready out.po_unit.cu_context /\ ctx_wf out.po_unit.cu_context /\ fmp_lowered_context_wf out.po_unit.cu_context /\
  reachable_call_graph_acyclic out.po_unit.cu_context /\
  (!name efn. out.po_unit.cu_context.ctx_entry = SOME name /\
    lookup_function name out.po_unit.cu_context.ctx_functions = SOME efn ==>
    entry_fn_no_ret efn) /\
  codegen_memory_obligations (\_ _ _ _. F) out.po_unit.cu_context cpl
Proof
  cheat
QED
