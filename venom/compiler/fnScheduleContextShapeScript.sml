Theory fnScheduleContextShape
Ancestors
  fnScheduleReplaceProps o2PassContract o2UnitShapeProps o1PassContract
  unitShapeDefs venomInst venomWf list

Theorem o1_ctx_shape_at_components:
  o1_ctx_shape_at shape ctx <=>
  ctx_wf ctx /\ ctx_inst_ids_distinct ctx /\
  EVERY (o1_fn_shape_at shape ctx) ctx.ctx_functions
Proof
  Cases_on `shape` >> simp[o1_ctx_shape_at_def, o1_ctx_shape_def]
QED

Theorem o1_fn_shape_at_inst_ids:
  o1_fn_shape_at shape ctx f ==> ALL_DISTINCT (fn_ir_inst_ids f)
Proof
  Cases_on `shape` >>
  simp[o1_fn_shape_at_def, o1_fn_shape_def, wf_function_def,
       fn_inst_ids_distinct_ir_ids]
QED

Theorem o1_fn_shape_at_labels_not_reserved:
  o1_fn_shape_at shape ctx f /\ MEM l (fn_labels f) ==> ~reserved_label l
Proof
  strip_tac >>
  `fn_shape_ok_at shape f` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  fs[fn_shape_ok_at_components, fn_labels_def, EVERY_MEM, MEM_MAP] >>
  metis_tac[]
QED

Theorem o1_fn_shape_at_ctx_eq:
  ctx_fn_names ctx' = ctx_fn_names ctx /\ ctx'.ctx_entry = ctx.ctx_entry ==>
  (o1_fn_shape_at shape ctx' fn <=> o1_fn_shape_at shape ctx fn)
Proof
  Cases_on `shape` >> simp[o1_fn_shape_at_def, o1_fn_shape_def]
QED

Theorem o1_ctx_shape_at_MAP_replace:
  o1_ctx_shape_at shape ctx /\ o1_fn_shape_at shape ctx g /\ g.fn_name = name /\
  (!h id. MEM h ctx.ctx_functions /\ h.fn_name <> name /\
     MEM id (fn_ir_inst_ids g) ==> ~MEM id (fn_ir_inst_ids h)) ==>
  o1_ctx_shape_at shape (ctx with ctx_functions :=
    MAP (\f. if f.fn_name = name then g else f) ctx.ctx_functions)
Proof
  strip_tac >>
  qabbrev_tac `ctx' = ctx with ctx_functions :=
    MAP (\f. if f.fn_name = name then g else f) ctx.ctx_functions` >>
  `ctx_fn_names ctx' = ctx_fn_names ctx /\ ctx'.ctx_entry = ctx.ctx_entry` by
    simp[Abbr`ctx'`, ctx_fn_names_MAP_replace] >>
  simp[o1_ctx_shape_at_components] >> conj_tac
  >- (simp[Abbr`ctx'`] >> irule ctx_wf_MAP_replace >>
      fs[o1_ctx_shape_at_components]) >>
  conj_tac
  >- (simp[Abbr`ctx'`] >> irule ctx_inst_ids_distinct_MAP_replace >>
      fs[o1_ctx_shape_at_components] >> metis_tac[o1_fn_shape_at_inst_ids]) >>
  simp[EVERY_MEM] >> qx_gen_tac `x` >> strip_tac >>
  `o1_fn_shape_at shape ctx x` suffices_by metis_tac[o1_fn_shape_at_ctx_eq] >>
  fs[Abbr`ctx'`] >> drule MEM_MAP_replace_fn >> strip_tac >>
  fs[o1_ctx_shape_at_components, EVERY_MEM] >> metis_tac[]
QED

Theorem o1_fn_shape_at_function_shape[local]:
  o1_fn_shape_at shape ctx f ==> fn_shape_ok_at shape f
Proof
  Cases_on `shape` >> simp[o1_fn_shape_at_def, o1_fn_shape_def]
QED

Theorem o1_fn_shape_at_name_label:
  o1_fn_shape_at shape ctx f ==> MEM f.fn_name (fn_labels f)
Proof
  strip_tac >> drule o1_fn_shape_at_function_shape >>
  simp[fn_shape_ok_at_components, fn_entry_label_def, entry_block_def] >>
  Cases_on `f.fn_blocks` >> simp[fn_labels_def]
QED

Theorem o1_fn_shape_at_label_operand:
  o1_fn_shape_at shape ctx f /\ MEM inst (fn_insts f) /\
  MEM (Label l) inst.inst_operands ==>
  MEM l (fn_labels f) \/ reserved_label l \/ MEM l (ctx_fn_names ctx) \/
  shape = ShapeO2 /\ fn_data_label_operand inst l
Proof
  strip_tac >> Cases_on `inst.inst_opcode = INVOKE`
  >- (
    `fn_invoke_ok (ctx_fn_names ctx) f` by
      (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
    `inst_shape_ok_at shape inst` by
      (drule o1_fn_shape_at_function_shape >>
       simp[fn_shape_ok_at_components, EVERY_MEM]) >>
    fs[fn_invoke_ok_def] >>
    first_x_assum (drule_all_then strip_assume_tac) >>
    drule_all inst_shape_ok_at_invoke_args >>
    simp[EVERY_MEM] >> gvs[] >>
    metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
  `fn_label_refs_ok_at shape f` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  fs[fn_label_refs_ok_at_cases] >> metis_tac[]
QED
