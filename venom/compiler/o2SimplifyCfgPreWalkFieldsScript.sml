Theory o2SimplifyCfgPreWalkFields
Ancestors
  o2SimplifyCfgPreWalkVisit o2PassContract o2DataLayoutProofs
  o1ComposeSupport o1FnScheduleDecompHelpers venomPipelineRunnerProps
  venomCompilerWf venomFnScheduleRunnerProps venomFnScheduleRunner venomWf venomInst list pred_set

Theorem shape_o2_replaced_visit:
  run_configured_fn_passes runner rp passes name unit supply = SOME (out,supply') /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_fn_shape_at ShapeO2 unit.cu_context g /\
  out.cu_context = unit.cu_context with ctx_functions :=
    MAP (\h. if h.fn_name = name then g else h) unit.cu_context.ctx_functions ==>
  o1_ctx_shape_at ShapeO2 out.cu_context
Proof
  strip_tac >> drule run_configured_fn_passes_structural >> strip_tac >>
  `ctx_inst_ids_distinct out.cu_context` by
    (qpat_x_assum `run_configured_fn_passes _ _ _ _ _ _ = _` mp_tac >>
     simp[run_configured_fn_passes_def, AllCaseEqs(), unit_global_inst_ids_distinct_def] >>
     rpt strip_tac >> gvs[]) >>
  `out.cu_context.ctx_entry = unit.cu_context.ctx_entry` by simp[] >>
  `out.cu_context.ctx_functions =
    MAP (\h. if h.fn_name = name then g else h) unit.cu_context.ctx_functions` by simp[] >>
  qpat_x_assum `out.cu_context = _` kall_tac >>
  fs[o1_ctx_shape_at_def] >> conj_tac
  >- fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
  simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  Cases_on `old.fn_name = name` >>
  fs[EVERY_MEM, o1_fn_shape_at_def] >> metis_tac[]
QED

Theorem replaced_visit_data_ref_owner:
  unit_labels_wf unit /\ unit_labels_wf out /\
  lookup_unique_function f.fn_name unit.cu_context.ctx_functions = SOME f /\
  f.fn_name = g.fn_name /\
  out.cu_context = unit.cu_context with ctx_functions :=
    MAP (\h. if h.fn_name = f.fn_name then g else h) unit.cu_context.ctx_functions /\
  unit_data_label_refs out = MAP (relabel_label resolved) (unit_data_label_refs unit) /\
  EVERY (\e. MEM (FST e) (fn_labels f) /\ MEM (SND e) (fn_labels f)) resolved /\
  (!l. MEM l (unit_data_label_refs unit) ==>
    ?h. MEM h unit.cu_context.ctx_functions /\
        unit.cu_context.ctx_entry = SOME h.fn_name /\ MEM l (fn_labels h)) ==>
  !l. MEM l (unit_data_label_refs out) ==>
    ?h. MEM h out.cu_context.ctx_functions /\
        out.cu_context.ctx_entry = SOME h.fn_name /\ MEM l (fn_labels h)
Proof
  strip_tac >>
  `MEM f unit.cu_context.ctx_functions` by metis_tac[lookup_unique_function_member] >>
  `ALL_DISTINCT (unit_label_namespace unit)` by metis_tac[unit_labels_wf_namespace] >>
  `!l. (MEM (relabel_label resolved l) (fn_labels f) <=> MEM l (fn_labels f)) /\
       (~MEM l (fn_labels f) ==> relabel_label resolved l = l)` by
    (`EVERY (\e. FST e IN set (fn_labels f) /\ SND e IN set (fn_labels f)) resolved` by simp[] >>
     drule relabel_label_in_set >> simp[]) >>
  simp[Excl "MEM_unit_data_label_refs", MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM l (unit_data_label_refs unit)` >>
  qpat_assum `!l. MEM l (unit_data_label_refs unit) ==> _` drule >> strip_tac >>
  rename1 `unit.cu_context.ctx_entry = SOME owner.fn_name` >>
  Cases_on `owner = f`
  >- (gvs[Excl "MEM_unit_data_label_refs"] >>
      `MEM (relabel_label resolved l) (unit_data_label_refs out)` by
        (simp[Excl "MEM_unit_data_label_refs", MEM_MAP] >> qexists_tac `l` >> simp[]) >>
      `MEM (relabel_label resolved l) (unit_label_namespace out)` by
        (fs[unit_labels_wf_def, unit_data_labels_consistent_def, EVERY_MEM,
            Excl "MEM_unit_label_namespace", Excl "MEM_unit_data_label_refs"] >> metis_tac[]) >>
      qpat_x_assum `MEM _ (unit_label_namespace out)` mp_tac >>
      simp[Once MEM_unit_label_namespace] >>
      simp[MEM_MAP, PULL_EXISTS] >>
      qx_gen_tac `src` >> strip_tac >>
      Cases_on `src.fn_name = g.fn_name` >> fs[Excl "MEM_unit_data_label_refs"]
      >- (qexists_tac `src` >> simp[]) >>
      `src <> f` by metis_tac[lookup_unique_function_member] >>
      metis_tac[unit_distinct_function_labels]) >>
  `owner.fn_name <> f.fn_name` by metis_tac[lookup_unique_function_unique] >>
  `~MEM l (fn_labels f)` by metis_tac[unit_distinct_function_labels] >>
  qexists_tac `owner` >> simp[] >> metis_tac[]
QED
