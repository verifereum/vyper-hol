Theory exprShapedFirstRepeat
Ancestors
  shapedLoweringRegions exprValueFirstRepeat loweringCopyLoopRegions
  exprLowering compileEnv emitHelper venomInst list pair

val compose = rpt (FIRST [
  irule shaped_lowering_region_action_bind >> simp[],
  irule shaped_lowering_region_action_ignore_bind >> simp[],
  irule lowering_copy_region_action_shaped >> simp[],
  conj_tac, gen_tac]) >> simp[];

Theorem lower_value_shaped_region_action:
  shaped_lowering_region_action (cfn ce ty e) ==>
  shaped_lowering_region_action (lower_value cfn ce ty e)
Proof
  simp[lower_value_def] >> strip_tac >> compose
QED

Theorem compile_multi_exprs_shaped_region_action:
  (!e. MEM e es ==> shaped_lowering_region_action (cfn ce (expr_type e) e)) ==>
  shaped_lowering_region_action (compile_multi_exprs cfn ce es)
Proof
  Induct_on `es` >> simp[compile_multi_exprs_def, LET_THM]
  >- compose >>
  rpt strip_tac >>
  `shaped_lowering_region_action (lower_value cfn ce (expr_type h) h)` by
    metis_tac[lower_value_shaped_region_action] >>
  compose
QED

Theorem compile_multi_vvs_shaped_region_action:
  (!e. MEM e es ==> shaped_lowering_region_action (cfn ce (expr_type e) e)) ==>
  shaped_lowering_region_action (compile_multi_vvs cfn ce es)
Proof
  Induct_on `es` >> simp[compile_multi_vvs_def] >> rpt strip_tac >> compose
QED
