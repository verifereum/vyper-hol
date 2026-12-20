Theory o2ScheduleDjmps
Ancestors
  o2DataLabelRefs fnScheduleContextShape o2PassContract venomCompilerWf venomInst list

Theorem original_djmp_block_label:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_labels_wf unit /\
  unit_data_refs_ok unit /\ MEM f unit.cu_context.ctx_functions /\
  MEM inst (fn_insts f) /\ inst.inst_opcode = DJMP /\
  inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
  MEM l (fn_labels f)
Proof
  strip_tac >>
  `ctx_djmp_listed unit.cu_context l` by (simp[ctx_djmp_listed_def] >> metis_tac[]) >>
  `MEM l (unit_label_namespace unit)` by
    (fs[unit_data_refs_ok_def, unit_labels_wf_def, unit_data_labels_consistent_def,
        EVERY_MEM] >> metis_tac[MEM_unit_data_label_refs]) >>
  `!g. MEM g unit.cu_context.ctx_functions ==> o1_fn_shape_at ShapeO2 unit.cu_context g`
    by fs[o1_ctx_shape_at_components, EVERY_MEM] >>
  `~reserved_label l` by
    (fs[MEM_unit_label_namespace] >> metis_tac[o1_fn_shape_at_labels_not_reserved]) >>
  `fn_label_refs_ok_at ShapeO2 f` by fs[o1_fn_shape_at_def] >>
  fs[fn_label_refs_ok_at_cases] >>
  qpat_x_assum `!inst l. MEM inst (fn_insts f) /\ _ ==> _`
    (qspecl_then [`inst`,`l`] mp_tac) >>
  simp[fn_data_label_operand_def]
QED
