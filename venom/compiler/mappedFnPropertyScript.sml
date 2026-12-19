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

Triviality run_named_fn_schedules_invariant:
  !names unit s out s'.
    (!name u a v b. holds u a /\
       run_configured_fn_passes execute_configured_fn_pass rp passes name u a =
         SOME (v,b) ==> holds v b) /\
    holds unit s /\
    run_named_fn_schedules execute_configured_fn_pass rp passes names unit s =
      SOME (out,s') ==> holds out s'
Proof
  Induct >- simp[run_named_fn_schedules_def] >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  `holds unit1 supply1` by
    (qpat_assum `!name u a v b. _ ==> _` irule >> metis_tac[]) >>
  qpat_x_assum `!unit s out s'. _ ==> _` irule >> metis_tac[]
QED

Theorem run_pipeline_stage_mapped_invariant:
  (!name u a v b. holds u a /\
     run_configured_fn_passes execute_configured_fn_pass rp passes name u a =
       SOME (v,b) ==> holds v b) /\
  holds unit s /\
  run_pipeline_stage rp (PS_MapFunctions passes) unit s = SOME (out,s') ==>
  holds out s'
Proof
  simp[run_pipeline_stage_def, run_mapped_functions_def] >>
  ACCEPT_TAC (Q.SPECL [`ctx_fn_names unit.cu_context`, `unit`, `s`, `out`, `s'`]
    run_named_fn_schedules_invariant)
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
  strip_tac >>
  mp_tac (Q.INST [`holds` |-> `\(u : compilation_unit) (a : ir_supply). EVERY P u.cu_context.ctx_functions`]
    run_pipeline_stage_mapped_invariant) >>
  simp[] >> impl_tac >-
    (rpt gen_tac >> strip_tac >>
     irule run_configured_fn_passes_every >> metis_tac[]) >>
  simp[]
QED
