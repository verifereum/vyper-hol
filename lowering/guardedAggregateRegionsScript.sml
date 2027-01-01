Theory guardedAggregateRegions
Ancestors
  guardedScalarRegions guardedExprRegions guardedLoweringRegions typedStoreLoopRegions
  exprValueFirstRepeat loweringCopyLoopRegions externalEntryShape
  exprLowering compileEnv context emitHelper venomInst list pair

val compose = rpt (FIRST [
  CHANGED_TAC (simp[LET_THM, guarded_basic_actions, guarded_emit_op_void,
                    guarded_emit_inst, lower_value_guarded_region_action]),
  gen_tac, conj_tac,
  irule guarded_lowering_region_action_bind >> conj_tac,
  irule guarded_lowering_region_action_ignore_bind >> conj_tac,
  first_assum ACCEPT_TAC, COND_CASES_TAC]);

Triviality guarded_copy_memory[simp]:
  guarded_lowering_region_action (compile_copy_memory dst src n)
Proof
  Cases_on `n` >> simp[compile_copy_memory_def, guarded_emit_op_void]
QED

Triviality guarded_copy_bytes[simp]:
  guarded_lowering_region_action (compile_store_bytestring src dst)
Proof
  simp[compile_store_bytestring_def,
       SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def] >> compose
QED

Theorem guarded_store_memory[simp]:
  guarded_lowering_region_action (compile_store_memory ce src dst dt st)
Proof
  simp[compile_store_memory_def] >>
  rpt (COND_CASES_TAC >> simp[guarded_emit_op_void]) >>
  irule lowering_copy_region_action_guarded >>
  simp[typed_store_loop_region_actions, typed_memory_family_labels]
QED

Theorem guarded_concat:
  !args infos. (!ct e. MEM e args ==> guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_concat cfn ce args dst infos off)
Proof
  Induct >> Cases_on `infos` >> simp[compile_concat_def] >>
  PairCases_on `h` >> simp[compile_concat_def] >> rpt strip_tac >>
  compose >> metis_tac[]
QED

Theorem guarded_make_tuple:
  !args tys buf off. (!ct e. MEM e args ==> guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_make_tuple cfn ce args tys buf off)
Proof
  Induct >> Cases_on `tys` >> simp[compile_make_tuple_def] >>
  rpt strip_tac >> compose >> metis_tac[]
QED

Triviality guarded_make_array_elems:
  !args idx. (!ct e. MEM e args ==> guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_make_array_elems cfn ce args ty sz lw buf idx)
Proof
  Induct >> simp[compile_make_array_elems_def] >>
  rpt strip_tac >> compose >> metis_tac[]
QED

Theorem guarded_make_array:
  (!ct e. MEM e args ==> guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_make_array cfn ce args ty sz lw buf)
Proof
  strip_tac >> simp[compile_make_array_def] >>
  compose >> metis_tac[guarded_make_array_elems]
QED

Theorem guarded_make_struct:
  !fields buf off.
  (!ct e. MEM e (MAP SND fields) ==> guarded_lowering_region_action (cfn ce ct e)) ==>
  guarded_lowering_region_action (compile_struct_lit cfn ce ty fields buf off)
Proof
  Induct >> simp[compile_struct_lit_def] >>
  Cases >> simp[compile_struct_lit_def] >> rpt strip_tac >>
  compose >> metis_tac[]
QED
