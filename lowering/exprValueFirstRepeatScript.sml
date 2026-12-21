Theory exprValueFirstRepeat
Ancestors
  loweringCopyLoopRegions iterElemFirstRepeat wordCopyFirstRepeat
  exprLowering context compileEnv emitHelper vyperAST venomInst list arithmetic

val compose = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[],
  irule lowering_copy_region_action_ignore_bind >> simp[],
  conj_tac, gen_tac]) >> simp[];

Triviality value_emit_region[simp]:
  MEM opc [ALLOCA; SLOAD; TLOAD; CALLDATALOAD; CALLDATACOPY] ==>
  lowering_copy_region_action (emit_op opc ops) /\
  lowering_copy_region_action (emit_void opc ops)
Proof
  strip_tac >> irule lowering_copy_region_action_emit >>
  gvs[get_successors_def, mk_inst_def, is_terminator_def]
QED

Triviality value_assign_invalid_region[simp]:
  lowering_copy_region_action (emit_inst ASSIGN ops outs) /\
  lowering_copy_region_action (emit_inst INVALID [] [])
Proof
  conj_tac >> irule lowering_copy_region_action_emit_inst >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED

Theorem ensure_in_memory_region_action[simp]:
  lowering_copy_region_action (compile_ensure_in_memory src_op loc mem_bytes nwords ctor imm)
Proof
  Cases_on `loc` >> simp[compile_ensure_in_memory_def, LET_THM,
    compile_storage_to_memory_def, compile_transient_to_memory_def,
    compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  rpt (FIRST [irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
              irule lowering_copy_region_action_ignore_bind >> simp[],
              COND_CASES_TAC >> simp[]]) >> simp[]
QED

Theorem unwrap_value_region_action[simp]:
  lowering_copy_region_action (unwrap_value ce vv)
Proof
  Cases_on `vv` >> simp[unwrap_value_def, LET_THM] >>
  COND_CASES_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem lower_value_region_action:
  lowering_copy_region_action (cfn ce ty e) ==>
  lowering_copy_region_action (lower_value cfn ce ty e)
Proof
  simp[lower_value_def] >> strip_tac >> compose
QED

Theorem ifexp_arm_region_action[simp]:
  lowering_copy_region_action (compile_ifexp_arm ce ty arm_ty vv)
Proof
  simp[compile_ifexp_arm_def] >> COND_CASES_TAC >> simp[] >> compose
QED

Theorem merge_else_edge_region_action[simp]:
  !xs ys. lowering_copy_region_action (merge_else_edge xs ys)
Proof
  Induct >> gen_tac >> Cases_on `ys` >> simp[merge_else_edge_def] >>
  COND_CASES_TAC >> simp[] >> compose
QED

Theorem merge_then_edge_region_action[simp]:
  !vs xs. lowering_copy_region_action (merge_then_edge vs xs)
Proof
  Induct >> gen_tac >> Cases_on `xs` >> simp[merge_then_edge_def] >>
  Cases_on `h` >> simp[merge_then_edge_def] >> compose
QED

Triviality store_byte_chunks_region_action[simp]:
  !dst bs off. lowering_copy_region_action (compile_store_byte_chunks dst bs off)
Proof
  ho_match_mp_tac compile_store_byte_chunks_ind >> simp[compile_store_byte_chunks_def, LET_THM] >>
  rpt strip_tac >> compose
QED

Theorem bytelike_literal_region_action[simp]:
  lowering_copy_region_action (compile_bytelike_literal bs n)
Proof
  simp[compile_bytelike_literal_def, LET_THM] >> compose
QED

Theorem literal_vv_region_action[simp]:
  lowering_copy_region_action (compile_literal_vv ty l)
Proof
  Cases_on `l` >> simp[compile_literal_vv_def] >>
  all_tac >~ [`compile_literal_vv _ (BoolL b)`] >-
    (Cases_on `b` >> simp[compile_literal_vv_def]) >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> compose
QED

Theorem name_vv_region_action[simp]:
  lowering_copy_region_action (compile_name_vv ce ty name)
Proof
  simp[compile_name_vv_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[] >> compose)
QED
