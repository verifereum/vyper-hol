Theory o2CountBoundaryEquations
Ancestors
  o2UnitShapeDefs o2PassContract unitShapeDefs o1PassContract

Theorem count_inst_shape_ok_o2:
  inst_shape_ok = inst_shape_ok_at ShapeO2
Proof
  simp[FUN_EQ_THM, inst_shape_ok_def, inst_shape_ok_at_def,
       count_o2_label_positions_ok_def, o2_label_positions_ok_def]
QED

Theorem count_fn_shape_ok_o2:
  fn_shape_ok = fn_shape_ok_at ShapeO2
Proof
  simp[FUN_EQ_THM, fn_shape_ok_def, fn_shape_ok_at_def,
       count_inst_shape_ok_o2]
QED

Theorem count_unit_shape_ok_o2:
  unit_shape_ok = unit_shape_ok_at ShapeO2
Proof
  simp[FUN_EQ_THM, unit_shape_ok_def, unit_shape_ok_at_def,
       count_fn_shape_ok_o2]
QED

Theorem count_o1_source_unit_ok_o2:
  o1_source_unit_ok = o1_source_unit_ok_at ShapeO2
Proof
  simp[FUN_EQ_THM, o1_source_unit_ok_def, o1_source_unit_ok_at_def,
       count_unit_shape_ok_o2]
QED

Theorem count_fn_label_refs_ok_o2:
  fn_label_refs_ok = fn_label_refs_ok_at ShapeO2
Proof
  simp[FUN_EQ_THM, fn_label_refs_ok_def, fn_label_refs_ok_at_def,
       count_o2_fn_data_label_operand_def, fn_data_label_operand_def]
QED

Theorem count_o1_fn_shape_o2:
  o1_fn_shape = o1_fn_shape_at ShapeO2
Proof
  simp[FUN_EQ_THM, o1_fn_shape_def, o1_fn_shape_at_def,
       count_fn_shape_ok_o2, count_fn_label_refs_ok_o2]
QED

Theorem count_o1_ctx_shape_o2:
  o1_ctx_shape = o1_ctx_shape_at ShapeO2
Proof
  simp[FUN_EQ_THM, o1_ctx_shape_def, o1_ctx_shape_at_def,
       count_o1_fn_shape_o2]
QED
