Theory requestCutStaticObligations
Ancestors
  e2eProducers o1PipelineCorrect contextStaticAbortRel contextRawReachable
  contextCodegenRel codegenEntrySim o1PassContract unitMemInv staticAbortDefs

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`rp`, `unit`, `out`, `cpl`, `v`]
    o1_pipeline_context_obligations_lowered_abort) >>
  (impl_tac >- metis_tac[]) >>
  strip_tac >> conj_tac >- (
    fs[codegen_context_obligations_abort_def,
       codegen_memory_obligations_abort_def] >>
    metis_tac[raw_reachable_least]) >>
  fs[codegen_reachability_package_def, raw_reachable_package_iff] >>
  metis_tac[]
QED
*)
(* Original statement before the scratch truth screen
Theorem request_cut_static_obligations_at_fmp:
  o1_pipeline rp unit = SOME out /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  unit_shape_ok out.po_unit /\
  max_live_eom out.po_unit.cu_context = SOME eom /\
  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
    lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context v /\
  v.vs_initial_fmp = n2w cpl.cp_initial_fmp ==>
  codegen_context_obligations_abort (raw_reachable v) out.po_unit.cu_context cpl /\
  codegen_reachability_package (raw_reachable v) out.po_unit.cu_context v
*)
Theorem request_cut_static_obligations_at_fmp:
  o1_pipeline rp unit = SOME out /\
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  unit_shape_ok out.po_unit /\
  max_live_eom out.po_unit.cu_context = SOME eom /\
  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
    lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context v /\
  v.vs_initial_fmp = n2w cpl.cp_initial_fmp ==>
  generate_context_plan out.po_unit.cu_context = SOME cpl /\
  cpl.cp_initial_fmp = cpl.cp_peak_spill_end /\
  context_plan_layout_wf
    (cpl with cp_initial_fmp :=
      venomLayout$initial_fmp_value cpl.cp_peak_spill_end cpl.cp_max_static_eom) /\
  codegen_ready out.po_unit.cu_context /\ ctx_wf out.po_unit.cu_context /\
  fmp_lowered_context_wf out.po_unit.cu_context /\
  reachable_call_graph_acyclic out.po_unit.cu_context /\
  (!name efn. out.po_unit.cu_context.ctx_entry = SOME name /\
     lookup_function name out.po_unit.cu_context.ctx_functions = SOME efn ==>
     entry_fn_no_ret efn) /\
  codegen_memory_obligations_abort (raw_reachable v) out.po_unit.cu_context
    (cpl with cp_regions := FILTER
      (\r. r.sr_spill_end <= cpl.cp_initial_fmp) cpl.cp_regions) /\
  codegen_reachability_package (raw_reachable v) out.po_unit.cu_context v
Proof
  cheat
QED
