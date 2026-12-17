Theory extendRestoreStmtOutputs
Ancestors
  extendRestoreEmitOutputs extendRestoreDecodeCopy runtimePeakMemoryCode
  stmtLowering exprLowering exprLoweringProps context compileEnv emitHelper
  loweringShapeDefs pointerConfinedDefs venomInst vyperAST list option
  compilerFirstEmission[qualified] builtinAbi[qualified] fragFuel[qualified]

fun pointer_emit_tac rules =
  rpt (FIRST [CHANGED_TAC (simp rules), irule extend_pointer_outputs_from_copy >> simp rules >> NO_TAC,
              irule extend_pointer_outputs_fresh >> gen_tac,
              irule extend_pointer_outputs_bind >> reverse conj_tac,
              irule extend_pointer_outputs_ignore >> reverse conj_tac,
              gen_tac, conj_tac, disch_tac, CHANGED_TAC pairarg_tac,
              IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >> BETA_TAC);

Theorem extend_stmt_exprs[local,simp]:
  extend_pointer_outputs reserved (compile_expr ce ty e) /\
  extend_pointer_outputs reserved (lower_value compile_expr ce ty e) /\
  extend_pointer_outputs reserved (compile_get_target_ptr compile_expr ce bt) /\
  extend_pointer_outputs reserved (compile_target_reference compile_expr ce bt) /\
  extend_pointer_outputs reserved (lower_mapping_key compile_expr ce ty e) /\
  extend_pointer_outputs reserved (compile_extend_array ce dst loc elem cap sty vv)
Proof
  rpt conj_tac >> irule extend_pointer_outputs_from_copy >>
  simp[extend_emit_compile_expr, extend_emit_lower_value, extend_emit_get_target,
       extend_emit_target_reference, lower_mapping_key_def, extend_copy_outputs_bind,
       extend_emit_basic_exprs, peak_extend_array_outputs] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[extend_copy_outputs_bind,
    extend_emit_compile_expr, extend_emit_lower_value, extend_emit_basic_exprs]
QED

Theorem extend_stmt_core[local,simp]:
  extend_pointer_outputs reserved (emit_jmp_if_not_terminated lbl) /\
  extend_pointer_outputs reserved (declare_local ce id ty) /\
  extend_pointer_outputs reserved (declare_stmt_local ce stmt) /\
  extend_pointer_outputs reserved (emit_local_alloca ce id)
Proof
  `!env name t. extend_pointer_outputs reserved (declare_local env name t)` by
    (simp[declare_local_def] >> pointer_emit_tac []) >>
  simp[emit_jmp_if_not_terminated_def, emit_local_alloca_def] >> rpt conj_tac
  >- pointer_emit_tac []
  >- (Cases_on `stmt` >> simp[declare_stmt_local_def] >> pointer_emit_tac []) >>
  pointer_emit_tac [is_pointer_preserving_op_def]
QED

Theorem extend_stmt_copy_ops[local,simp]:
  extend_pointer_outputs reserved (compile_store_slots ce src dst ty tr) /\
  extend_pointer_outputs reserved (compile_ptr_store ctor imm loc dst v) /\
  extend_pointer_outputs reserved (compile_assign_value ce dst loc v prim sloc dty sty sz) /\
  extend_pointer_outputs reserved (compile_iter_elem_copy ce src dst sz loc tr sty dty)
Proof
  `!imm dst v. extend_pointer_outputs reserved (compile_imm_store_word imm dst v)` by
    (simp[compile_imm_store_word_def] >> pointer_emit_tac []) >>
  `!n imm src dst off. extend_pointer_outputs reserved (compile_imm_store_words imm src dst n off)` by
    (Induct >> simp[compile_imm_store_words_def] >> pointer_emit_tac []) >>
  simp[compile_assign_value_def, compile_iter_elem_copy_def, compile_storage_to_memory_def,
       compile_transient_to_memory_def, compile_slot_to_memory_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def, compile_store_immutable_bytestring_def,
       compile_bytestring_word_count_def] >>
  pointer_emit_tac [cj 1 extend_slot_copy_outputs, cj 1 extend_typed_copy_outputs]
QED
