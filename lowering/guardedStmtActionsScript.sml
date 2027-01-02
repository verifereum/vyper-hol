Theory guardedStmtActions
Ancestors
  guardedExpressionRegions guardedBuiltinRegions guardedScalarRegions guardedAggregateRegions
  guardedExprRegions guardedLoweringRegions slotLoopFirstRepeat typedStoreLoopRegions
  loweringCopyLoopRegions externalEntryShape exprValueFirstRepeat wordCopyFirstRepeat stageExtendFirstRepeat
  abiValueRowsFirstRepeat abiEncoderLoopFirstRepeat
  exprLowering stmtLowering context compileEnv emitHelper abiEncoder
  vyperAST venomInst list pair finite_map
Libs
  entryLabelTacticsLib

fun stmt_regions thms =
  rpt (FIRST [
     CHANGED_TAC (simp (thms @ [LET_THM, FORALL_PROD, pairTheory.UNCURRY,
       fragFuelTheory.comp_bind_return, guarded_compile_expression,
       guarded_basic_actions, guarded_emit_inst, guarded_emit_op_void])),
     gen_tac, conj_tac,
     irule guarded_lowering_region_action_bind >> conj_tac,
     irule guarded_lowering_region_action_ignore_bind >> conj_tac,
     first_assum ACCEPT_TAC, COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Triviality guarded_stmt_value[simp]:
  guarded_lowering_region_action (lower_value compile_expr ce ty e) /\
  guarded_lowering_region_action (compile_get_target_ptr compile_expr ce target) /\
  guarded_lowering_region_action (compile_target_reference compile_expr ce target) /\
  guarded_lowering_region_action (compile_ext_call_args compile_expr ce kw tys es)
Proof
  simp[lower_value_guarded_region_action, guarded_target_ptr, guarded_target_reference,
       guarded_compile_expression, guarded_ext_call_args]
QED

Triviality guarded_typed_store:
  guarded_lowering_region_action (compile_store_memory_typed ce dst dt src st) /\
  guarded_lowering_region_action (compile_store_slots ce src dst dt tr) /\
  guarded_lowering_region_action (compile_copy_elements_to_slots ce src dst dt n tr)
Proof
  rpt conj_tac >> irule lowering_copy_region_action_guarded >>
  simp[typed_store_loop_region_actions, slot_store_loop_region_actions,
       typed_memory_family_labels, compile_store_slots_labels]
QED

Triviality guarded_word_copy:
  guarded_lowering_region_action (compile_word_copy_loop_base src dst wc ll sl ctor imm)
Proof
  irule lowering_copy_region_action_guarded >> simp[compile_word_copy_labels]
QED

Triviality guarded_immutable_words:
  guarded_lowering_region_action (compile_imm_store_word imm dst v) /\
  guarded_lowering_region_action (compile_lit_byte_offset dst off) /\
  guarded_lowering_region_action (compile_store_immutable_bytestring imm src dst)
Proof
  Cases_on `imm` >> Cases_on `dst` >>
  stmt_regions [compile_imm_store_word_def, compile_lit_byte_offset_def,
                compile_store_immutable_bytestring_def, compile_bytestring_word_count_def,
                guarded_word_copy]
QED

Triviality guarded_imm_store_words:
  !n off. guarded_lowering_region_action (compile_imm_store_words imm src dst n off)
Proof
  Induct >> stmt_regions [compile_imm_store_words_def, guarded_immutable_words]
QED

Triviality guarded_memory_actions:
  guarded_lowering_region_action (compile_copy_memory dst src n) /\
  guarded_lowering_region_action (compile_load_memory src prim) /\
  guarded_lowering_region_action (compile_store_at_loc imm dst v loc)
Proof
  Cases_on `loc` >-
    (Cases_on `n` >> stmt_regions [compile_copy_memory_def, compile_load_memory_def, compile_store_at_loc_def]) >>
  rename1 `compile_store_at_loc _ _ _ (SOME l)` >>
  Cases_on `l` >> Cases_on `imm` >> Cases_on `n` >>
  stmt_regions [compile_copy_memory_def, compile_load_memory_def,
                compile_store_at_loc_def, compile_imm_store_word_def]
QED

Triviality guarded_assign_value:
  guarded_lowering_region_action (compile_assign_value ce dst loc src prim sloc dt st bytes)
Proof
  Cases_on `loc` >> simp[compile_assign_value_def] >>
  stmt_regions [guarded_memory_actions, guarded_typed_store, guarded_immutable_words,
                guarded_imm_store_words]
QED

Triviality guarded_dynamic_array_append:
  guarded_lowering_region_action (compile_dynarray_append ce dst v ws sz dt st n prim loc)
Proof
  Cases_on `loc` >> simp[compile_dynarray_append_def] >>
  stmt_regions [guarded_typed_store, guarded_memory_actions, guarded_immutable_words,
                guarded_imm_store_words]
QED

Triviality guarded_recheck_target:
  !rs. guarded_lowering_region_action (compile_recheck_target ce rs)
Proof
  Induct >> simp[compile_recheck_target_def] >> gen_tac >> PairCases_on `h` >>
  simp[compile_recheck_target_def] >> stmt_regions []
QED

fun action_extends thms =
  let
    val (_, chain) = entryLabelTacticsLib.label_tactics
      comp_return_labels comp_bind_labels comp_ignore_bind_labels
      [ho_match_mp_tac fresh_label_pair_labels, irule fresh_label_bind_labels,
       irule new_block_action_labels >> rename1 `isPREFIX "@" lab` >> Cases_on `lab` >> gvs[]]
  in
    chain (thms @ [emit_op_labels, emit_inst_labels, emit_void_labels, fresh_var_action_labels, begin_slot_loop_def,
        end_slot_loop_def, comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return])
  end;

Triviality sstore_clear_extends:
  (!ce dst ty op s. (op = SSTORE \/ op = TSTORE) ==>
       cs_extends s (SND (compile_store_empty_slots ce dst ty op s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (compile_store_empty_slots ce dst ty op s)))) /\
  (!ce dst tys off op s. (op = SSTORE \/ op = TSTORE) ==>
       cs_extends s (SND (compile_clear_slot_members ce dst tys off op s)) /\
       EVERY (isPREFIX "@") (added_labels s (SND (compile_clear_slot_members ce dst tys off op s))))
Proof
  `!n op slot off s P. cs_extends s (SND (clear_slot_words op slot off n s)) /\
       EVERY P (added_labels s (SND (clear_slot_words op slot off n s)))` by
    (Induct >> simp[clear_slot_words_def, comp_return_labels] >> action_extends []) >>
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >>
  rpt gen_tac >> rpt (disch_then strip_assume_tac >> rpt gen_tac) >>
  once_rewrite_tac[compile_store_empty_slots_def] >> simp[comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  action_extends [] >> gvs[]
QED

Triviality guarded_clear_slots:
  (opc = SSTORE \/ opc = TSTORE) ==>
  guarded_lowering_region_action (compile_store_empty_slots ce dst dt opc)
Proof
  strip_tac >> irule lowering_copy_region_action_guarded >>
  simp[slot_clear_loop_region_actions, sstore_clear_extends]
QED

Triviality guarded_stage_extend:
  guarded_lowering_region_action (stage_extend_source ce src src_ty elem_ty)
Proof
  irule lowering_copy_region_action_guarded >>
  simp[stage_extend_source_loop_region_action] >>
  `!s. cs_extends s (SND (stage_extend_source ce src src_ty elem_ty s)) /\
     EVERY (isPREFIX "@") (added_labels s (SND (stage_extend_source ce src src_ty elem_ty s)))`
    suffices_by simp[] >>
  gen_tac >> simp[stage_extend_source_def] >>
  action_extends [compile_copy_memory_dynamic_labels, compile_alloc_dynamic_labels,
                  typed_memory_family_labels]
QED

Triviality guarded_extend_array:
  guarded_lowering_region_action (compile_extend_array ce dst loc dt n st vv)
Proof
  Cases_on `loc` >> simp[compile_extend_array_def] >>
  stmt_regions [guarded_typed_store, guarded_word_copy, compile_copy_memory_dynamic_def,
                guarded_stage_extend, guarded_ptr_store]
QED

Triviality guarded_tuple_load:
  !tys off. guarded_lowering_region_action (compile_tuple_load_all ce src tys off)
Proof
  Induct >> simp[compile_tuple_load_all_def] >> stmt_regions [guarded_memory_actions]
QED

Triviality guarded_tuple_store:
  !tys targets vals. guarded_lowering_region_action (compile_tuple_store_all ce tys targets vals)
Proof
  Induct >> Cases_on `targets` >> Cases_on `vals` >>
  simp[compile_tuple_store_all_def] >>
  Cases_on `h` >> simp[compile_tuple_store_all_def] >>
  stmt_regions [guarded_memory_actions, guarded_assign_value]
QED

Triviality guarded_tuple_unpack:
  guarded_lowering_region_action (compile_tuple_unpack ce ty stage targets src)
Proof
  simp[compile_tuple_unpack_def] >> stmt_regions [guarded_tuple_load, guarded_tuple_store]
QED

Triviality guarded_local_alloca:
  guarded_lowering_region_action (emit_local_alloca ce id)
Proof
  simp[emit_local_alloca_def] >>
  stmt_regions [compile_fixed_region_with_id_def]
QED

Triviality guarded_return_unlock:
  guarded_lowering_region_action (compile_nonreentrant_unlock key transient view) /\
  guarded_lowering_region_action (compile_return_unlock ce)
Proof
  stmt_regions [compile_nonreentrant_unlock_def, compile_return_unlock_def]
QED

Triviality guarded_tuple_return_values:
  !tys off. guarded_lowering_region_action (compile_load_tuple_elements ce val_op tys off)
Proof
  Induct >> stmt_regions [compile_load_tuple_elements_def]
QED

Triviality guarded_internal_return:
  guarded_lowering_region_action (compile_internal_return ce ret rpc n ty st tys buf)
Proof
  simp[compile_internal_return_def] >> stmt_regions [guarded_tuple_return_values]
QED

Triviality guarded_internal_return_env:
  guarded_lowering_region_action (compile_internal_return_from_env ce ty st val_op rpc)
Proof
  simp[compile_internal_return_from_env_def] >>
  stmt_regions [guarded_return_unlock, guarded_internal_return]
QED

Triviality guarded_encode_return:
  guarded_lowering_region_action (compile_abi_encode_to_buf dst src info)
Proof
  irule lowering_copy_region_action_guarded >>
  simp[abi_encode_loop_region_actions, compile_abi_encode_labels]
QED

Triviality guarded_external_return:
  guarded_lowering_region_action (compile_external_return ret prim raw info n nr key tr view)
Proof
  simp[compile_external_return_def] >> stmt_regions [guarded_encode_return, guarded_return_unlock]
QED

Triviality guarded_log_topics:
  !xs. guarded_lowering_region_action (compile_log_saved_topics ce xs)
Proof
  Induct >> simp[compile_log_saved_topics_def] >> gen_tac >> PairCases_on `h` >>
  stmt_regions [compile_log_saved_topics_def, compile_encode_log_topic_def]
QED

Triviality guarded_reason_message:
  guarded_lowering_region_action (compile_reason_message ce e)
Proof
  Cases_on `e` >> simp[compile_reason_message_def, guarded_compile_expression] >>
  Cases_on `t` >> simp[compile_reason_message_def, guarded_compile_expression] >>
  Cases_on `b` >> simp[compile_reason_message_def, guarded_compile_expression] >>
  Cases_on `l` >> simp[compile_reason_message_def, guarded_compile_expression] >>
  irule guarded_lowering_region_action_bind >>
  simp[] >> irule lowering_copy_region_action_guarded >>
  simp[compile_bytelike_literal_labels]
QED

Theorem guarded_revert_forms:
  guarded_lowering_region_action compile_empty_revert /\
  guarded_lowering_region_action (emit_inst INVALID [] []) /\
  guarded_lowering_region_action (do msg <- compile_reason_message ce e;
     compile_revert_with_reason ce msg (expr_type e) (type_memory_bytes ce (expr_type e)) od) /\
  guarded_lowering_region_action (compile_revert_with_custom_error ce err)
Proof
  Cases_on `err` >>
  stmt_regions [compile_empty_revert_def, compile_revert_with_reason_def,
                compile_revert_with_custom_error_def, guarded_reason_message, guarded_create_copy_actions]
QED

Theorem guarded_statement_actions:
  guarded_lowering_region_action (compile_stmt ce lc ty Pass) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Expr e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (AnnAssign id vt e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Assign (BaseTarget bt) e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Assign (TupleTarget targets) e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (AugAssign vt bt op e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Append bt e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Extend bt e)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Log logid args)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Raise reason)) /\
  guarded_lowering_region_action (compile_stmt ce lc ty (Return (SOME e)))
Proof
  rpt conj_tac
  >- simp[Once compile_stmt_def]
  >- stmt_regions [Once compile_stmt_def]
  >- stmt_regions [Once compile_stmt_def, guarded_local_alloca, guarded_assign_value]
  >- stmt_regions [Once compile_stmt_def, guarded_clear_slots,
                   guarded_memory_actions, guarded_assign_value]
  >- stmt_regions [Once compile_stmt_def, guarded_tuple_unpack]
  >- stmt_regions [Once compile_stmt_def, guarded_ptr_store]
  >- stmt_regions [Once compile_stmt_def, guarded_recheck_target, guarded_dynamic_array_append]
  >- stmt_regions [Once compile_stmt_def, guarded_recheck_target, guarded_extend_array]
  >- stmt_regions [Once compile_stmt_def, guarded_log_topics, guarded_create_copy_actions]
  >- (Cases_on `reason` >> simp[compile_stmt_def, guarded_revert_forms, LET_THM])
  >> stmt_regions
       [Once compile_stmt_def, guarded_internal_return_env, guarded_external_return,
        guarded_return_unlock, guarded_typed_store, guarded_encode_return,
        SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
          fragFuelTheory.comp_bind_return] compile_external_inf_return_def,
        compile_safe_add_def, type_bits_def, is_signed_type_def, compile_alloc_dynamic_def]
QED
