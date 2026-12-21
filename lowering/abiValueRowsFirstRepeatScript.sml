Theory abiValueRowsFirstRepeat
Ancestors
  exprValueFirstRepeat abiEncoderLoopFirstRepeat iterElemFirstRepeat
  loweringCopyLoopRegions exprLowering compileEnv context emitHelper list

val compose = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[],
  irule lowering_copy_region_action_ignore_bind >> simp[],
  conj_tac, gen_tac]) >> simp[];

Triviality abi_value_rows_region_action:
  !rows dst cursor ofs. lowering_copy_region_action
    (compile_abi_encode_value_rows ce dst cursor ofs rows)
Proof
  Induct >> simp[compile_abi_encode_value_rows_def] >> Cases_on `h` >>
  simp[compile_abi_encode_value_rows_def] >> rpt gen_tac >>
  Cases_on `is_abi_dynamic ce.ce_struct_fields r` >>
  simp[abi_encode_loop_region_actions] >>
  rpt (FIRST [irule lowering_copy_region_action_bind >> simp[abi_encode_loop_region_actions],
              irule lowering_copy_region_action_ignore_bind >> simp[],
              conj_tac, gen_tac]) >> gvs[]
QED

Theorem abi_encode_values_to_buf_region_action[simp]:
  lowering_copy_region_action (compile_abi_encode_values_to_buf ce dst rows)
Proof
  simp[compile_abi_encode_values_to_buf_def, LET_THM, abi_value_rows_region_action] >>
  compose >> simp[abi_value_rows_region_action]
QED
