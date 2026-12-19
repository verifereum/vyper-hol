Theory unitLabelMapEmpty
Ancestors
  unitLabelMap cfgTransform venomCompilerTypes

Theorem no_ctor_empty_label_map:
  apply_unit_label_map [] unit = SOME unit
Proof
  `cfgTransform$subst_label_map_op [] = I` by
    (simp[FUN_EQ_THM] >> Cases >>
     simp[cfgTransformTheory.subst_label_map_op_def]) >>
  `cfgTransform$subst_label_map_inst [] = I` by
    simp[FUN_EQ_THM, cfgTransformTheory.subst_label_map_inst_def] >>
  `cfgTransform$subst_label_map_block [] = I` by
    simp[FUN_EQ_THM, cfgTransformTheory.subst_label_map_block_def] >>
  `cfgTransform$subst_label_map_fn [] = I` by
    simp[FUN_EQ_THM, cfgTransformTheory.subst_label_map_fn_def] >>
  `map_unit_data_item [] = I` by
    (simp[FUN_EQ_THM] >> Cases >> simp[map_unit_data_item_def]) >>
  `map_unit_data_section [] = I` by
    simp[FUN_EQ_THM, map_unit_data_section_def] >>
  simp[apply_unit_label_map_def, resolve_label_map_def,
       resolve_label_entries_def, resolved_label_endpoints_valid_def,
       apply_resolved_unit_label_map_def,
       venomCompilerTypesTheory.compilation_unit_component_equality]
QED
