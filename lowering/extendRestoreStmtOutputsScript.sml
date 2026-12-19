Theory extendRestoreStmtOutputs
Ancestors
  extendRestoreEmitOutputs extendRestoreDecodeCopy runtimePeakMemoryCode
  stmtLowering exprLowering exprLoweringProps context compileEnv emitHelper
  loweringShapeDefs pointerConfinedDefs venomInst vyperAST list option
  compilerFirstEmission[qualified] builtinAbi[qualified] fragFuel[qualified]

Theorem extend_stmt_return[local,simp]:
  extend_pointer_outputs reserved (comp_return x)
Proof
  irule extend_pointer_outputs_from_copy >> simp[]
QED

fun pointer_emit_tac rules =
  rpt (FIRST [CHANGED_TAC (simp rules), irule extend_pointer_outputs_from_copy >> simp rules >> NO_TAC,
              irule extend_pointer_outputs_fresh >> gen_tac,
              irule extend_pointer_outputs_bind >> reverse conj_tac,
              irule extend_pointer_outputs_ignore >> reverse conj_tac,
              gen_tac, conj_tac, disch_tac, CHANGED_TAC pairarg_tac,
              IF_CASES_TAC, BasicProvers.TOP_CASE_TAC] >> BETA_TAC);

Theorem extend_stmt_exprs[simp]:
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

Theorem extend_stmt_core[simp]:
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

Theorem extend_stmt_imm_word[simp]:
  extend_pointer_outputs reserved (compile_imm_store_word imm dst v)
Proof
  simp[compile_imm_store_word_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_imm_words[simp]:
  !n off. extend_pointer_outputs reserved (compile_imm_store_words imm src dst n off)
Proof
  Induct >> simp[compile_imm_store_words_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_copy_ops[simp]:
  extend_pointer_outputs reserved (compile_store_slots ce src dst ty tr) /\
  extend_pointer_outputs reserved (compile_ptr_store ctor imm loc dst v) /\
  extend_pointer_outputs reserved (compile_assign_value ce dst loc v prim sloc dty sty sz) /\
  extend_pointer_outputs reserved (compile_iter_elem_copy ce src dst sz loc tr sty dty)
Proof
  simp[compile_assign_value_def, compile_iter_elem_copy_def, compile_storage_to_memory_def,
       compile_transient_to_memory_def, compile_slot_to_memory_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def, compile_store_immutable_bytestring_def,
       compile_bytestring_word_count_def] >>
  pointer_emit_tac [cj 1 extend_slot_copy_outputs, cj 1 extend_typed_copy_outputs]
QED

Theorem extend_stmt_recheck[simp]:
  !ancestors. extend_pointer_outputs reserved (compile_recheck_target ce ancestors)
Proof
  Induct >> simp[compile_recheck_target_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_recheck_target_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_store_ops[simp]:
  extend_pointer_outputs reserved (compile_store_at_loc imm dst v opt) /\
  extend_pointer_outputs reserved (compile_dynarray_append ce dst v stride n dty sty cap prim loc)
Proof
  conj_tac
  >- (Cases_on `opt` >> TRY (rename1 `SOME l` >> Cases_on `l`) >>
      simp[compile_store_at_loc_def, compile_imm_store_word_def] >> pointer_emit_tac []) >>
  simp[compile_dynarray_append_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_return_elems[simp]:
  !tys off. extend_pointer_outputs reserved (compile_load_tuple_elements ce src tys off)
Proof
  Induct >> simp[compile_load_tuple_elements_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_return_ops[simp]:
  extend_pointer_outputs reserved (compile_nonreentrant_unlock key tr view) /\
  extend_pointer_outputs reserved (compile_return_unlock ce) /\
  extend_pointer_outputs reserved (compile_internal_return_from_env ce ty sty v pc) /\
  extend_pointer_outputs reserved (compile_external_return rv prim raw einfo sz nr key tr view)
Proof
  `!k t vw. extend_pointer_outputs reserved (compile_nonreentrant_unlock k t vw)` by
    (simp[compile_nonreentrant_unlock_def] >> pointer_emit_tac []) >>
  simp[compile_return_unlock_def, compile_internal_return_from_env_def,
       compile_internal_return_def, compile_external_return_def] >>
  pointer_emit_tac [cj 2 extend_emit_abi_encode, cj 1 extend_typed_copy_outputs]
QED

Theorem extend_stmt_ext_args[simp]:
  extend_pointer_outputs reserved (compile_ext_call_args compile_expr ce kws tys es)
Proof
  irule extend_pointer_outputs_from_copy >>
  simp[extend_emit_ext_positional, extend_emit_compile_expr]
QED

Theorem extend_stmt_reason[simp]:
  extend_pointer_outputs reserved (compile_reason_message ce e) /\
  extend_pointer_outputs reserved (compile_revert_with_reason ce msg ty n) /\
  extend_pointer_outputs reserved (compile_revert_with_custom_error ce err)
Proof
  conj_tac
  >- (Cases_on `e` >>
      TRY (rename1 `Literal ty lit` >> Cases_on `ty` >>
           TRY (rename1 `BaseT b` >> Cases_on `b` >> Cases_on `lit`)) >>
      simp[compile_reason_message_def] >> pointer_emit_tac []) >>
  conj_tac >- (simp[compile_revert_with_reason_def] >> pointer_emit_tac []) >>
  Cases_on `err` >> simp[compile_revert_with_custom_error_def] >>
  pointer_emit_tac []
QED

Theorem extend_stmt_tuple_load[simp]:
  !tys off. extend_pointer_outputs reserved (compile_tuple_load_all ce src tys off)
Proof
  Induct >> simp[compile_tuple_load_all_def, compile_load_memory_def] >>
  pointer_emit_tac []
QED

Theorem extend_stmt_tuple_store[simp]:
  !tys targets vals. extend_pointer_outputs reserved (compile_tuple_store_all ce tys targets vals)
Proof
  Induct >> Cases_on `targets` >> Cases_on `vals` >> simp[compile_tuple_store_all_def] >>
  rename1 `target::targets` >> Cases_on `target` >>
  simp[compile_tuple_store_all_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_tuple_unpack[simp]:
  extend_pointer_outputs reserved (compile_tuple_unpack ce ty stage targets src)
Proof
  simp[compile_tuple_unpack_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_log_topics[simp]:
  !topics. extend_pointer_outputs reserved (compile_log_saved_topics ce topics)
Proof
  Induct >> simp[compile_log_saved_topics_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_log_saved_topics_def, compile_encode_log_topic_def,
       compile_bytestring_hash_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_clear_words[local,simp]:
  !n off. extend_pointer_outputs reserved (clear_slot_words opc dst off n)
Proof
  Induct >> simp[clear_slot_words_def] >> pointer_emit_tac []
QED

Theorem extend_stmt_clear_slot_ops[simp]:
  (!ce dst ty opc reserved. extend_pointer_outputs reserved
     (compile_store_empty_slots ce dst ty opc)) /\
  (!ce dst tys off opc reserved. extend_pointer_outputs reserved
     (compile_clear_slot_members ce dst tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >>
  rpt gen_tac >> rpt strip_tac >>
  simp[Once compile_store_empty_slots_def, LET_THM, begin_slot_loop_def,
       end_slot_loop_def, comp_ignore_bind_def, comp_bind_assoc,
       fragFuelTheory.comp_bind_return] >>
  pointer_emit_tac [] >> fs[]
QED

Theorem extend_stmt_log_eval[simp]:
  !es. extend_pointer_outputs reserved (compile_log_eval_all ce es)
Proof
  Induct >> simp[compile_log_eval_all_def, compile_log_save_arg_def] >>
  pointer_emit_tac []
QED

Theorem extend_stmt_range_check[simp]:
  extend_pointer_outputs reserved
    (compile_range_bound_checks first last rounds bound signed)
Proof
  simp[compile_range_bound_checks_def] >> pointer_emit_tac []
QED

Triviality extend_stmt_empty_revert[simp]:
  extend_pointer_outputs reserved compile_empty_revert
Proof
  irule extend_pointer_outputs_from_copy >>
  simp[compile_empty_revert_def, extend_copy_outputs_bind]
QED

Theorem extend_stmt_pointer_outputs:
  (!ce lc ty s reserved. extend_pointer_outputs reserved (compile_stmt ce lc ty s)) /\
  (!ce lc ty ss reserved. extend_pointer_outputs reserved (compile_stmts ce lc ty ss))
Proof
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >- suspend "if"
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >- suspend "range"
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >- suspend "array"
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >- suspend "extend"
  >~ [`compile_stmt _ _ _ (Return (SOME _))`] >- suspend "return"
  >> simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss]
  >>> SPLIT_LT 9 (ALLGOALS (pointer_emit_tac [cj 1 extend_typed_copy_outputs]),
                 ALLGOALS (pointer_emit_tac [cj 1 extend_typed_copy_outputs]))
  >> fs[]
QED

Resume extend_stmt_pointer_outputs[if]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  pointer_emit_tac [] >> fs[]
QED

Resume extend_stmt_pointer_outputs[range]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  pointer_emit_tac [] >> fs[]
QED

Resume extend_stmt_pointer_outputs[array]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  pointer_emit_tac [] >> fs[]
QED

Resume extend_stmt_pointer_outputs[cons]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  pointer_emit_tac [] >> metis_tac[]
QED

Resume extend_stmt_pointer_outputs[extend]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  pointer_emit_tac [] >> fs[]
QED

Resume extend_stmt_pointer_outputs[return]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  pointer_emit_tac [cj 1 extend_typed_copy_outputs] >> fs[]
QED

Finalise extend_stmt_pointer_outputs
