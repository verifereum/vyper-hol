Theory o2ForwardingWalkInput
Ancestors
  o2ForwardingStageMap o2ForwardingStageFields o2ForwardingFnShape
  o2WalkInputInvariant o2PassContract o1PassContract o1ComposeSupport
  o1FnScheduleDecompHelpers o1PartialSchedule fcgPruning functionInlinerContract
  cfgTransform fcgDefs irSupply venomInst venomWf venomPipelineRunner list pred_set

val forwarding_pair = ``
  [CFP_Simple VP_InternalReturnCopyForwarding;
   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Triviality ctx_inst_ids_distinct_by_owner:
  ctx_inst_ids_distinct c /\ ctx_distinct_fn_names d /\
  EVERY wf_function d.ctx_functions /\
  (!g. MEM g d.ctx_functions ==> ?f. MEM f c.ctx_functions /\
    g.fn_name = f.fn_name /\ set (fn_ir_inst_ids g) SUBSET set (fn_ir_inst_ids f)) ==>
  ctx_inst_ids_distinct d
Proof
  simp[ctx_inst_ids_distinct_ir_ids, ctx_distinct_fn_names_def, ctx_fn_names_def,
       SUBSET_DEF] >> strip_tac >>
  `EVERY ALL_DISTINCT (MAP fn_ir_inst_ids d.ctx_functions)` by
    (simp[EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >> rpt strip_tac >>
     fs[EVERY_MEM, wf_function_def, fn_inst_ids_distinct_ir_ids] >> metis_tac[]) >>
  irule ALL_DISTINCT_FLAT_EL_apart >> asm_simp_tac bool_ss [] >>
  simp[EL_MAP] >> rpt strip_tac >>
  `MEM (EL i d.ctx_functions) d.ctx_functions /\
   MEM (EL j d.ctx_functions) d.ctx_functions` by simp[EL_MEM] >>
  `EL i (MAP (\fn. fn.fn_name) d.ctx_functions) <>
   EL j (MAP (\fn. fn.fn_name) d.ctx_functions)` by
    metis_tac[ALL_DISTINCT_EL_IMP, LENGTH_MAP] >>
  `(EL i d.ctx_functions).fn_name <> (EL j d.ctx_functions).fn_name` by
    (qpat_x_assum `EL i (MAP _ _) <> EL j (MAP _ _)` mp_tac >> simp[EL_MAP]) >>
  `MEM x (fn_ir_inst_ids (EL i d.ctx_functions))` by
    (qpat_x_assum `MEM x (EL i (MAP _ _))` mp_tac >> simp[EL_MAP]) >>
  qpat_assum `!g. MEM g d.ctx_functions ==> _`
    (fn rule =>
       map_every (fn pos => Q.SPEC pos rule |> UNDISCH |> strip_assume_tac)
         [`EL i d.ctx_functions`, `EL j d.ctx_functions`]) >>
  `?a. a < LENGTH c.ctx_functions /\ EL a c.ctx_functions = f` by metis_tac[MEM_EL] >>
  `?b. b < LENGTH c.ctx_functions /\ EL b c.ctx_functions = f'` by metis_tac[MEM_EL] >>
  mp_tac (Q.SPECL [`a`, `b`, `x`]
    (Q.ISPEC `MAP fn_ir_inst_ids c.ctx_functions` ALL_DISTINCT_FLAT_EL_disjoint)) >>
  `a <> b` by metis_tac[] >> simp[EL_MAP] >> metis_tac[]
QED

val ctx_row = ``\ctx fn.
  o1_fn_shape_at ShapeO2 ctx fn /\ o1_fn_row 0 fn /\
  (?old. MEM old ctx.ctx_functions /\ fn.fn_name = old.fn_name /\
    set (fn_ir_inst_ids fn) SUBSET set (fn_ir_inst_ids old))``

Theorem o2_forwarding_stage_shape:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  o1_ctx_shape_at ShapeO2 out.cu_context /\
  EVERY (o1_fn_row 0) out.cu_context.ctx_functions
Proof
  strip_tac >>
  `ctx_wf unit.cu_context /\ ctx_inst_ids_distinct unit.cu_context` by
    fs[o1_ctx_shape_at_def] >>
  `EVERY (\fn. wf_function fn /\ ^ctx_row unit.cu_context fn)
      unit.cu_context.ctx_functions` by
    (BETA_TAC >> fs[o1_ctx_shape_at_def, EVERY_MEM] >> rpt strip_tac >>
     res_tac >> fs[o1_fn_shape_at_def] >> goal_assum (drule_at Any) >> simp[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^ctx_row unit.cu_context`] o2_forwarding_stage_map)) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          mp_tac (BETA_RULE (Q.INST [`ctx` |-> `unit.cu_context`, `f` |-> `fn`]
            ircf_pre_walk_fn_shape)) >> simp[] >>
          disch_then strip_assume_tac >> simp[] >>
          qexists_tac `old` >> simp[] >> metis_tac[SUBSET_TRANS]) >>
      rpt gen_tac >> strip_tac >>
      mp_tac (BETA_RULE (Q.INST [`ctx` |-> `unit.cu_context`, `f` |-> `fn`]
        ricf_pre_walk_fn_shape)) >> simp[] >>
      disch_then strip_assume_tac >> simp[] >>
      qexists_tac `old` >> simp[] >> metis_tac[SUBSET_TRANS]) >>
  strip_tac >>
  `ctx_fn_names out.cu_context = ctx_fn_names unit.cu_context` by
    (qpat_assum `MAP _ _ = MAP _ _`
      (mp_tac o AP_TERM ``MAP FST : (string # string list) list -> string list``) >>
     simp[ctx_fn_names_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `ctx_wf out.cu_context /\ ctx_distinct_fn_names out.cu_context` by
    fs[ctx_wf_def, ctx_has_entry_def, ctx_distinct_fn_names_def] >>
  `ctx_inst_ids_distinct out.cu_context` by
    (irule (Q.INST [`c` |-> `unit.cu_context`] ctx_inst_ids_distinct_by_owner) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  simp[o1_ctx_shape_at_def, EVERY_MEM] >>
  `!fn. o1_fn_shape_at ShapeO2 out.cu_context fn =
        o1_fn_shape_at ShapeO2 unit.cu_context fn` by simp[o1_fn_shape_at_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem o2_ctx_shape_reachable:
  o1_ctx_shape_at ShapeO2 unit.cu_context ==>
  o1_ctx_shape_at ShapeO2 (reachable_ctx unit.cu_context)
Proof
  strip_tac >>
  `ctx_wf unit.cu_context /\ wf_invoke_targets unit.cu_context` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_invoke_targets_def,
        fn_invoke_ok_def, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `pruned = prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)` >>
  `pruned.cu_context = reachable_ctx unit.cu_context` by
    simp[Abbr `pruned`, prune_unit_fcg_unreachable_def, reachable_ctx_def] >>
  `ctx_wf pruned.cu_context /\ wf_invoke_targets pruned.cu_context` by
    (simp[Abbr `pruned`, ctx_wf_prune_unit_fcg_unreachable,
          wf_invoke_targets_prune_unit_fcg_unreachable]) >>
  qpat_x_assum `pruned.cu_context = reachable_ctx unit.cu_context` (SUBST1_TAC o SYM) >>
  simp[o1_ctx_shape_at_def] >>
  conj_tac
  >- (qpat_x_assum `o1_ctx_shape_at ShapeO2 unit.cu_context` mp_tac >>
      simp[Abbr `pruned`, prune_unit_fcg_unreachable_def, o1_ctx_shape_at_def,
           ctx_inst_ids_distinct_ir_ids, namespace_filter_distinct]) >>
  `pruned.cu_context.ctx_entry = unit.cu_context.ctx_entry` by
    simp[Abbr `pruned`, prune_unit_fcg_unreachable_fields] >>
  `!f. MEM f pruned.cu_context.ctx_functions ==> MEM f unit.cu_context.ctx_functions` by
    simp[Abbr `pruned`, MEM_prune_unit_fcg_unreachable_functions] >>
  fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_invoke_targets_def,
     fn_invoke_ok_def] >> metis_tac[]
QED
