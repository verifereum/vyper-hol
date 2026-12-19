Theory mappedFnProperty
Ancestors
  cfgTransform list o1FnScheduleDecompHelpers unitLabelMap venomFnScheduleRunner
  venomFnScheduleRunnerProps venomPipelineRunner venomPipelineRunnerProps

Triviality run_configured_fn_passes_every:
  (!u s f g labels relabels s'.
     P f /\
     run_configured_fn_pass_fold execute_configured_fn_pass rp passes u s f [] [] =
       SOME (g,labels,relabels,s') ==> P g) /\
  (!labels f. P f ==> P (subst_label_map_fn labels f)) /\
  EVERY P unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp passes name unit s =
    SOME (out,s') ==>
  EVERY P out.cu_context.ctx_functions
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `P fn'` by (fs[EVERY_MEM] >> metis_tac[]) >>
  drule replace_unique_function_MAP >> strip_tac >>
  qpat_x_assum `apply_unit_label_map _ _ = _` mp_tac >>
  simp[apply_unit_label_map_def, AllCaseEqs()] >> strip_tac >>
  gvs[apply_unit_data_relabels_context, apply_resolved_unit_label_map_def,
      EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  qx_gen_tac `original` >> strip_tac >>
  qpat_assum `!labels f. P f ==> _` irule >>
  Cases_on `original.fn_name = fn.fn_name` >> simp[]
QED

Triviality run_named_fn_schedules_every:
  !names unit s out s'.
    (!u s f g labels relabels s'.
       P f /\
       run_configured_fn_pass_fold execute_configured_fn_pass rp passes u s f [] [] =
         SOME (g,labels,relabels,s') ==> P g) /\
    (!labels f. P f ==> P (subst_label_map_fn labels f)) /\
    EVERY P unit.cu_context.ctx_functions /\
    run_named_fn_schedules execute_configured_fn_pass rp passes names unit s =
      SOME (out,s') ==>
    EVERY P out.cu_context.ctx_functions
Proof
  Induct >- simp[run_named_fn_schedules_def] >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  `EVERY P unit1.cu_context.ctx_functions` by
    (mp_tac (Q.INST [`unit` |-> `unit`, `out` |-> `unit1`, `name` |-> `h`,
      `s` |-> `s`, `s'` |-> `supply1`] run_configured_fn_passes_every) >>
     impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  first_x_assum (qspecl_then [`unit1`, `supply1`, `out`, `s'`] mp_tac) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem run_pipeline_stage_preserves_fn_every:
  (!u s f g labels relabels s'.
     P f /\
     run_configured_fn_pass_fold execute_configured_fn_pass rp passes u s f [] [] =
       SOME (g,labels,relabels,s') ==> P g) /\
  (!labels f. P f ==> P (subst_label_map_fn labels f)) /\
  EVERY P unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions passes) unit s = SOME (out,s') ==>
  EVERY P out.cu_context.ctx_functions
Proof
  simp[run_pipeline_stage_def, run_mapped_functions_def] >>
  ACCEPT_TAC (Q.SPECL [`ctx_fn_names unit.cu_context`, `unit`, `s`, `out`, `s'`]
    run_named_fn_schedules_every)
QED
