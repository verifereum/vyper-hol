(* Statement boundaries consume the expression certificate, not its proof. *)
Theory runtimeLabelStmt
Ancestors
  listZipProps
  runtimeLabelExprCallbacks runtimeLabelExprPrimitives runtimeLabelBuiltinArithmetic
  runtimeLabelStmtIO runtimeLabelPrimitives runtimeLabelInvariant runtimeLabelValues runtimeLabelBuiltins runtimeLabelABI
  stmtLowering exprLowering compileEnv context emitHelper venomInst list

Theorem rb_compile_revert_with_reason_for[local]:
  (rb_env_ok_for source_checks) ce /\ (rb_value_ok_for source_checks) msg ==>
  (rb_step_for source_checks) (K T) (compile_revert_with_reason ce msg ty n)
Proof
  strip_tac >> pure_rewrite_tac[compile_revert_with_reason_def, LET_THM] >>
  BETA_TAC >>
  irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
  gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
  gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_unwrap_value_for] >> gen_tac >> strip_tac >>
  rpt (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
  gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  rpt (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  rpt (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  rpt (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac) >>
  simp[rb_emit_inst_for]
QED

Theorem rb_compile_revert_with_custom_error_for[local]:
  (rb_expr_contract_for source_checks) /\ (rb_env_ok_for source_checks) ce ==>
  (rb_step_for source_checks) (K T) (compile_revert_with_custom_error ce err)
Proof
  strip_tac >> Cases_on `err` >>
  rename1 `CustomError id positional kwargs` >>
  pure_rewrite_tac[compile_revert_with_custom_error_def, LET_THM] >> BETA_TAC >>
  Cases_on `ce.ce_error_info (nsid_to_string id)` >> simp[rb_emit_inst_for] >>
  irule rb_step_bind_for >>
  qexists_tac `EVERY (rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_compile_ext_call_args_for >>
    gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
  gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
  irule rb_bind_return_for >> BETA_TAC >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  IF_CASES_TAC
  >- (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
      simp[rb_emit_inst_for]) >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_compile_abi_encode_values_to_buf_for >>
    simp[rb_abi_encode_for, EVERY_FST_ZIP]) >>
  gen_tac >> strip_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  simp[rb_emit_inst_for]
QED

Theorem rb_compile_reason_message_for[local]:
  !ce e. (rb_expr_contract_for source_checks) /\ (rb_env_ok_for source_checks) ce ==>
  (rb_step_for source_checks) (rb_value_ok_for source_checks) (compile_reason_message ce e)
Proof
  recInduct compile_reason_message_ind >> rpt strip_tac >>
  simp[compile_reason_message_def]
  >- (irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_compile_bytelike_literal_for] >>
      simp[rb_step_return_for, rb_value_ok_for_def, rb_base_ptr_for]) >>
  gvs[rb_expr_contract_for_def]
QED

Theorem rb_compile_range_bound_checks_for[local]:
  (rb_operand_ok_for source_checks) start /\ (rb_operand_ok_for source_checks) stop /\ (rb_operand_ok_for source_checks) rounds ==>
  (rb_step_for source_checks) (K T) (compile_range_bound_checks start stop rounds bound signed)
Proof
  strip_tac >> pure_rewrite_tac[compile_range_bound_checks_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (Cases_on `signed` >> simp[rb_emit_op_for]) >>
  gen_tac >> strip_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_void_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  simp[rb_emit_void_for]
QED

Theorem rb_compile_iter_elem_copy_for[local]:
  (rb_env_ok_for source_checks) ce /\ (rb_operand_ok_for source_checks) elem /\ (rb_operand_ok_for source_checks) item ==>
  (rb_step_for source_checks) (K T) (compile_iter_elem_copy ce elem item n loc slots tty ety)
Proof
  strip_tac >> pure_rewrite_tac[compile_iter_elem_copy_def] >>
  Cases_on `slots` >> simp[]
  >- (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_compile_slot_to_memory_for, rb_step_return_for]) >>
  Cases_on `loc <> LocMemory` >> simp[]
  >- (Cases_on `n <= 32` >> simp[]
      >- (irule rb_bind_ptr_load_for >> BETA_TAC >>
          gvs[rb_env_ok_for_def, rb_emit_void_for]) >>
      Cases_on `loc` >> simp[rb_emit_void_for, rb_compile_copy_memory_for,
        rb_compile_imm_copy_to_memory_for] >>
      gvs[rb_env_ok_for_def, rb_compile_imm_copy_to_memory_for]) >>
  Cases_on `is_word_type tty` >> simp[]
  >- (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
      simp[rb_emit_void_for]) >>
  simp[rb_compile_store_memory_for]
QED

Theorem rb_compile_assign_value_for[local]:
  (rb_env_ok_for source_checks) ce /\ (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) src ==>
  (rb_step_for source_checks) (K T) (compile_assign_value ce dst loc src prim sloc dty sty n)
Proof
  strip_tac >> pure_rewrite_tac[compile_assign_value_def] >>
  Cases_on `loc` >> simp[]
  >- (Cases_on `prim` >> simp[rb_emit_void_for] >>
      Cases_on `sloc = SOME LocMemory` >> simp[rb_compile_store_memory_for] >>
      irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
      gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
      irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_step_return_for] >> gen_tac >> strip_tac >>
      irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_compile_copy_memory_for, rb_compile_store_memory_for])
  >~ [`emit_inst INVALID [] []`]
  >- (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_emit_inst_for, rb_step_return_for]) >>
  (irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
      gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
      irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[cj 1 rb_typed_memory_for, rb_step_return_for]) >>
  gen_tac >> strip_tac >>
  Cases_on `prim` >> simp[rb_emit_void_for, cj 1 rb_slots_for] >>
  gvs[rb_env_ok_for_def, rb_compile_imm_store_word_for] >>
  Cases_on `is_bytestring_type dty` >> simp[rb_compile_store_immutable_bytestring_for] >>
  Cases_on `n <= 32` >> simp[rb_compile_imm_store_words_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[rb_compile_imm_store_word_for])
QED

Theorem rb_compile_tuple_load_all_for[local]:
  !tys offset. (rb_operand_ok_for source_checks) src ==>
  (rb_step_for source_checks) (EVERY (rb_operand_ok_for source_checks)) (compile_tuple_load_all ce src tys offset)
Proof
  Induct >> simp[compile_tuple_load_all_def, rb_step_return_for] >> rpt strip_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_load_memory_for] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `EVERY (rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[] >> simp[rb_step_return_for]
QED

Theorem rb_compile_store_at_loc_for[local]:
  (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) v /\
  (case imm of NONE => T | SOME op => (rb_operand_ok_for source_checks) op) ==>
  (rb_step_for source_checks) (K T) (compile_store_at_loc imm dst v loc)
Proof
  Cases_on `loc` >> simp[compile_store_at_loc_def, rb_emit_void_for] >>
  rename1 `SOME l` >> Cases_on `l` >>
  simp[compile_store_at_loc_def, rb_emit_void_for, rb_compile_imm_store_word_for]
QED

Theorem rb_compile_tuple_store_all_for[local]:
  !ce tys targets vals. (rb_expr_contract_for source_checks) /\ (rb_env_ok_for source_checks) ce /\ EVERY (rb_operand_ok_for source_checks) vals ==>
  (rb_step_for source_checks) (K T) (compile_tuple_store_all ce tys targets vals)
Proof
  recInduct compile_tuple_store_all_ind >> rpt strip_tac >>
  simp[compile_tuple_store_all_def, rb_step_return_for]
  >- (irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks) o FST` >> BETA_TAC >>
      reverse conj_tac
      >- (irule rb_compile_get_target_ptr_for >> gvs[rb_expr_contract_for_def]) >>
      gen_tac >> strip_tac >>
      rpt (irule rb_bind_return_for >> BETA_TAC) >>
      irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> reverse conj_tac >- gvs[] >>
      Cases_on `is_word_type src_ty` >> simp[]
      >- (Cases_on `is_word_type (case SND (SND x) of SOME (ValPT t) => t | _ => src_ty)` >>
          simp[rb_emit_void_for] >> irule rb_compile_store_at_loc_for >>
          gvs[rb_env_ok_for_def]) >>
      irule rb_compile_assign_value_for >> gvs[]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> gvs[rb_emit_void_for]
QED

Theorem rb_compile_tuple_unpack_for[local]:
  (rb_expr_contract_for source_checks) /\ (rb_env_ok_for source_checks) ce /\ (rb_operand_ok_for source_checks) src ==>
  (rb_step_for source_checks) (K T) (compile_tuple_unpack ce ty stage targets src)
Proof
  strip_tac >> pure_rewrite_tac[compile_tuple_unpack_def, LET_THM] >>
  BETA_TAC >> IF_CASES_TAC >- simp[rb_emit_inst_for] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
      gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
      irule rb_bind_return_for >> BETA_TAC >>
      irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_emit_void_for, rb_step_return_for]) >>
  gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `EVERY (rb_operand_ok_for source_checks)` >> BETA_TAC >>
  simp[rb_compile_tuple_load_all_for, rb_compile_tuple_store_all_for]
QED

Theorem rb_emit_jmp_if_not_terminated_for[local]:
  (rb_operand_ok_for source_checks) (Label l) ==> (rb_step_for source_checks) (K T) (emit_jmp_if_not_terminated l)
Proof
  strip_tac >> rewrite_tac[emit_jmp_if_not_terminated_def] >>
  irule rb_step_bind_for >> qexists_tac `K T` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_step_for_def, comp_get_def] >>
  gen_tac >> strip_tac >> IF_CASES_TAC >> simp[rb_step_return_for, rb_emit_inst_for]
QED

fun rb_steps rules =
  rpt (FIRST [irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac,
    irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac,
    irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac,
    irule rb_bind_ptr_load_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac,
    irule rb_bind_return_for >> BETA_TAC,
    irule rb_step_return_for >> gvs[pairTheory.UNCURRY],
    irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac,
    CHANGED_TAC (simp ([rb_emit_void_for, rb_emit_inst_for, rb_new_block_for,
      rb_step_return_for, rb_emit_op_for, pairTheory.UNCURRY] @ rules))]);

Theorem rb_begin_slot_loop_for[local]:
  rb_operand_ok_for source_checks count_op ==>
  rb_step_for source_checks
    (\(_,cond_lbl,exit_lbl). rb_operand_ok_for source_checks (Label cond_lbl) /\
                           rb_operand_ok_for source_checks (Label exit_lbl))
    (begin_slot_loop prefix count_op)
Proof
  strip_tac >> rewrite_tac[begin_slot_loop_def] >> rb_steps []
QED

Theorem rb_end_slot_loop_for[local]:
  rb_operand_ok_for source_checks (Label cond_lbl) ==>
  rb_step_for source_checks (K T) (end_slot_loop (counter,cond_lbl,exit_lbl))
Proof
  strip_tac >> rewrite_tac[end_slot_loop_def] >> rb_steps []
QED

val rb_bind_slot_loop =
  irule rb_step_bind_for >>
  qexists_tac `\(_,cond_lbl,exit_lbl). rb_operand_ok_for source_checks (Label cond_lbl) /\
                                      rb_operand_ok_for source_checks (Label exit_lbl)` >>
  BETA_TAC >> reverse conj_tac >- simp[rb_begin_slot_loop_for] >>
  PairCases >> simp[pairTheory.UNCURRY] >> strip_tac;

Theorem rb_clear_slot_words_for[local]:
  !n off slot. rb_operand_ok_for source_checks slot /\ store_op <> CODECOPY ==>
    rb_step_for source_checks (K T) (clear_slot_words store_op slot off n)
Proof
  Induct >> simp[clear_slot_words_def, rb_step_return_for] >> rpt strip_tac >> rb_steps []
QED

Theorem rb_store_empty_slots_for[local]:
  (!env dst ty op. rb_operand_ok_for source_checks dst /\ op <> CODECOPY ==>
    rb_step_for source_checks (K T) (compile_store_empty_slots env dst ty op)) /\
  (!env dst tys off op. rb_operand_ok_for source_checks dst /\ op <> CODECOPY ==>
    rb_step_for source_checks (K T) (compile_clear_slot_members env dst tys off op))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> simp_tac bool_ss [Once compile_store_empty_slots_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >>
  rb_steps [rb_clear_slot_words_for] >>
  all_tac >>~- ([`comp_bind (begin_slot_loop _ _) _`],
    rb_bind_slot_loop >> rb_steps [rb_end_slot_loop_for] >>
    gvs[] >> first_x_assum irule >> simp[]) >>
  gvs[] >> first_x_assum irule >> simp[]
QED

Theorem rb_compile_recheck_target_for[local]:
  !ancestors. rb_env_ok_for source_checks ce /\
    EVERY (\(base,idx,_). rb_operand_ok_for source_checks base /\
                           rb_operand_ok_for source_checks idx) ancestors ==>
    rb_step_for source_checks (K T) (compile_recheck_target ce ancestors)
Proof
  Induct >> simp[compile_recheck_target_def, rb_step_return_for] >>
  PairCases >> simp[compile_recheck_target_def] >> rpt strip_tac >>
  `case ce.ce_imm_alloca of NONE => T | SOME region => rb_operand_ok_for source_checks region`
    by fs[rb_env_ok_for_def] >> rb_steps []
QED

Theorem rb_stage_extend_source_for[local]:
  rb_operand_ok_for source_checks src ==>
  rb_step_for source_checks (rb_operand_ok_for source_checks)
    (stage_extend_source ce src src_ty elem)
Proof
  strip_tac >> Cases_on `src_ty = elem` >>
  simp_tac bool_ss [stage_extend_source_def, LET_THM, compile_alloc_dynamic_def] >>
  gvs[] >>
  rb_steps [rb_compile_copy_memory_dynamic_for] >>
  all_tac >>~- ([`comp_bind (begin_slot_loop _ _) _`],
    rb_bind_slot_loop >> rb_steps [cj 1 rb_typed_memory_for, rb_end_slot_loop_for])
QED

Theorem rb_compile_extend_array_for[local]:
  rb_env_ok_for source_checks ce /\ rb_operand_ok_for source_checks dst /\
  rb_value_ok_for source_checks vv ==>
  rb_step_for source_checks (K T) (compile_extend_array ce dst loc elem cap src_ty vv)
Proof
  strip_tac >>
  `case ce.ce_imm_alloca of NONE => T | SOME region => rb_operand_ok_for source_checks region`
    by fs[rb_env_ok_for_def] >>
  Cases_on `loc` >> simp_tac bool_ss [compile_extend_array_def, LET_THM, data_location_case_def] >>
  (irule rb_step_bind_for >> qexists_tac `rb_operand_ok_for source_checks` >> BETA_TAC >>
   reverse conj_tac >- simp[rb_unwrap_value_for] >> gen_tac >> strip_tac >>
   irule rb_step_bind_for >> qexists_tac `rb_operand_ok_for source_checks` >> BETA_TAC >>
   reverse conj_tac >- simp[rb_stage_extend_source_for] >> gen_tac >> strip_tac >>
   rb_steps [rb_compile_ptr_store_for, rb_compile_copy_memory_dynamic_for,
     cj 3 rb_slots_for, rb_compile_word_copy_loop_base_for])
QED

Theorem compile_stmts_label_checks:
  (rb_expr_contract_for source_checks) ==> (rb_stmt_contract_for source_checks)
Proof
  strip_tac >> rewrite_tac[rb_stmt_contract_for_def] >>
  ho_match_mp_tac compile_stmt_ind >> rpt strip_tac >>
  simp[Once compile_stmt_def, rb_step_return_for, rb_emit_inst_for,
       rb_loop_ok_for_def, rb_compile_empty_revert_for]
  >- suspend "expr"
  >- suspend "annassign"
  >- suspend "assign"
  >- suspend "augassign"
  >- suspend "assert_bare"
  >- suspend "assert_unreachable"
  >- suspend "assert_reason"
  >- suspend "assert_custom"
  >- suspend "log"
  >- suspend "raise_reason"
  >- suspend "raise_custom"
  >- suspend "return_none"
  >- suspend "return_some"
  >- suspend "append"
  >- suspend "extend_stmt"
  >- suspend "tuple"
  >- suspend "if"
  >- suspend "range"
  >- suspend "iter"
  >- suspend "break"
  >- suspend "continue"
  >- suspend "catchall1"
  >- suspend "catchall2"
  >> suspend "stmts"
QED
Resume compile_stmts_label_checks[expr]:
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (irule rb_step_weaken_for >> qexists_tac `(rb_value_ok_for source_checks)` >>
      gvs[rb_expr_contract_for_def]) >> simp[rb_step_return_for]
QED
Resume compile_stmts_label_checks[annassign]:
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_local_alloca_for] >>
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- gvs[rb_expr_contract_for_def] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for, rb_unwrap_value_for]) >>
  gen_tac >> strip_tac >> irule rb_bind_return_for >> BETA_TAC >>
  Cases_on `FLOOKUP env.ce_vars id` >> simp[rb_emit_void_for] >>
  rename1 `FLOOKUP _ _ = SOME loc` >>
  `(rb_location_ok_for source_checks) loc` by metis_tac[rb_env_ok_for_def] >>
  Cases_on `loc` >> gvs[rb_location_ok_for_def, rb_emit_void_for] >>
  IF_CASES_TAC >> simp[rb_emit_void_for, rb_compile_assign_value_for]
QED


Resume compile_stmts_label_checks[assign]:
  IF_CASES_TAC
  >- (irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks) o FST` >> BETA_TAC >>
      reverse conj_tac
      >- (irule rb_compile_get_target_ptr_for >> gvs[rb_expr_contract_for_def]) >>
      PairCases >> simp[pairTheory.UNCURRY, LET_THM] >> strip_tac >>
      IF_CASES_TAC >> simp[cj 1 rb_store_empty_slots_for] >>
      irule rb_compile_store_at_loc_for >> gvs[rb_env_ok_for_def]) >>
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- gvs[rb_expr_contract_for_def] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_compile_snapshot_vv_for, rb_vv_with_type_for, rb_step_return_for]) >>
  gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks) o FST` >> BETA_TAC >>
  reverse conj_tac
  >- (irule rb_compile_get_target_ptr_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >> rpt (irule rb_bind_return_for >> BETA_TAC) >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_unwrap_value_for] >> gen_tac >> strip_tac >>
  rpt (irule rb_bind_return_for >> BETA_TAC) >>
  rename1 `((rb_operand_ok_for source_checks) o FST) result` >>
  Cases_on `FST (SND result)` >> gvs[rb_emit_void_for, rb_compile_assign_value_for]
QED
Resume compile_stmts_label_checks[augassign]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks) o FST` >> BETA_TAC >>
  reverse conj_tac
  >- (irule rb_compile_get_target_ptr_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >> rpt (irule rb_bind_return_for >> BETA_TAC) >>
  gvs[] >> Cases_on `FST (SND x)` >> simp[rb_emit_void_for] >>
  rename1 `FST (SND x) = SOME loc` >>
  rpt (irule rb_bind_return_for >> BETA_TAC) >>
  `case env.ce_imm_alloca of NONE => T
     | SOME region => (rb_operand_ok_for source_checks) region` by
    fs[rb_env_ok_for_def] >>
  Cases_on `loc` >> gvs[] >>
  (FIRST [irule rb_bind_ptr_load_for, irule rb_bind_emit_op_for] >>
   BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
   irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
   reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
   gen_tac >> strip_tac >>
   irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
   reverse conj_tac >- simp[rb_compile_binop_for] >>
   simp[rb_emit_void_for, rb_compile_ptr_store_for])
QED

Resume compile_stmts_label_checks[assert_bare]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  ntac 2 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_compile_empty_revert_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[assert_unreachable]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  ntac 2 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[assert_reason]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  ntac 2 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  rpt (irule rb_bind_return_for >> BETA_TAC) >>
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_reason_message_for] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_compile_revert_with_reason_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[assert_custom]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  ntac 2 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_compile_revert_with_custom_error_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[raise_reason]:
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_reason_message_for] >>
  simp[rb_compile_revert_with_reason_for]
QED
Resume compile_stmts_label_checks[raise_custom]:
  simp[rb_compile_revert_with_custom_error_for]
QED

Resume compile_stmts_label_checks[tuple]:
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- gvs[rb_expr_contract_for_def] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_unwrap_value_for] >> simp[rb_compile_tuple_unpack_for]
QED
Resume compile_stmts_label_checks[append]:
  irule rb_step_bind_for >>
  qexists_tac `\r. rb_operand_ok_for source_checks (FST (FST r)) /\
    EVERY (\(base,idx,_). rb_operand_ok_for source_checks base /\
                           rb_operand_ok_for source_checks idx) (SND r)` >>
  BETA_TAC >> reverse conj_tac
  >- (irule rb_compile_target_reference_for >> gvs[rb_expr_contract_for_def]) >>
  PairCases >> simp[pairTheory.UNCURRY, LET_THM] >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- gvs[rb_expr_contract_for_def] >>
  gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_unwrap_value_for] >>
  gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for, rb_compile_recheck_target_for]) >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
      gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
      irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
      reverse conj_tac >- simp[rb_unwrap_value_for] >>
      gen_tac >> strip_tac >>
      irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
      simp[rb_compile_store_memory_for, rb_step_return_for]) >>
  gen_tac >> strip_tac >> irule rb_bind_return_for >> BETA_TAC >>
  irule rb_compile_dynarray_append_for >> gvs[rb_env_ok_for_def]
QED
Resume compile_stmts_label_checks[extend_stmt]:
  irule rb_step_bind_for >>
  qexists_tac `\r. rb_operand_ok_for source_checks (FST (FST r)) /\
    EVERY (\(base,idx,_). rb_operand_ok_for source_checks base /\
                           rb_operand_ok_for source_checks idx) (SND r)` >>
  BETA_TAC >> reverse conj_tac
  >- (irule rb_compile_target_reference_for >> gvs[rb_expr_contract_for_def]) >>
  PairCases >> simp[pairTheory.UNCURRY, LET_THM] >> strip_tac >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) [rb_emit_void_for]) >>
  (irule rb_step_bind_for >> qexists_tac `rb_value_ok_for source_checks` >> BETA_TAC >>
   reverse conj_tac >- gvs[rb_expr_contract_for_def] >> gen_tac >> strip_tac >>
   rb_steps [rb_compile_recheck_target_for, rb_compile_extend_array_for])
QED
Resume compile_stmts_label_checks[break]:
  gvs[rb_loop_ok_for_def, rb_emit_inst_for, rb_operand_ok_for_def]
QED
Resume compile_stmts_label_checks[continue]:
  gvs[rb_loop_ok_for_def, rb_emit_inst_for, rb_operand_ok_for_def]
QED
Resume compile_stmts_label_checks[catchall1]:
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_emit_inst_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[catchall2]:
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_emit_inst_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[stmts]:
  irule rb_step_bind_for >> qexists_tac `K T` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_step_for_def, comp_get_def] >>
  gen_tac >> strip_tac >> IF_CASES_TAC >- simp[rb_step_return_for] >>
  irule rb_step_bind_for >> qexists_tac `(rb_env_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_declare_stmt_local_for] >>
  gen_tac >> strip_tac >> irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Resume compile_stmts_label_checks[if]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  ntac 3 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[] >>
  irule rb_step_bind_for >> qexists_tac `K T` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_step_for_def, comp_get_def] >> gen_tac >> strip_tac >>
  irule rb_bind_return_for >> BETA_TAC >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_jmp_if_not_terminated_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[] >>
  irule rb_step_bind_for >> qexists_tac `K T` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_step_for_def, comp_get_def] >> gen_tac >> strip_tac >>
  irule rb_bind_return_for >> BETA_TAC >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_jmp_if_not_terminated_for] >>
  IF_CASES_TAC >> simp[rb_step_return_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED
Resume compile_stmts_label_checks[return_none]:
  `(rb_step_for source_checks) (K T)
    (case env.ce_ctor_exit_label of
       SOME l => emit_inst JMP [Label l] []
     | NONE => (\(nr,k,tr,vw). comp_ignore_bind
         (if nr then compile_nonreentrant_unlock k tr vw else comp_return ())
         (emit_inst STOP [] [])) env.ce_nonreentrant)` by
    (Cases_on `env.ce_ctor_exit_label` >> simp[]
     >- (pairarg_tac >> simp[] >>
         irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_emit_inst_for] >>
         IF_CASES_TAC >> simp[rb_compile_nonreentrant_unlock_for, rb_step_return_for]) >>
     gvs[rb_env_ok_for_def, rb_operand_ok_for_def, rb_emit_inst_for]) >>
  Cases_on `env.ce_return_pc` >> simp[] >> rename1 `_ = SOME loc` >>
  `(rb_location_ok_for source_checks) loc` by gvs[rb_env_ok_for_def] >>
  Cases_on `loc` >> gvs[rb_location_ok_for_def] >>
  (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_compile_return_unlock_for])
  >- (irule rb_bind_emit_op_for >> simp[rb_emit_inst_for]) >> simp[rb_emit_inst_for]
QED

Resume compile_stmts_label_checks[log]:
  Cases_on `env.ce_event_info (nsid_to_string event_id)` >> simp[rb_emit_inst_for] >>
  rename1 `_ = SOME info` >> PairCases_on `info` >> simp[] >>
  irule rb_step_bind_for >> qexists_tac `EVERY (rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_compile_ext_call_args_for >>
    gvs[rb_expr_contract_for_def]) >> qx_gen_tac `saved` >> strip_tac >>
  rpt (irule rb_bind_return_for >> BETA_TAC) >>
  `!tys flags. EVERY (rb_value_ok_for source_checks o FST)
       (FST (split_log_ops (ZIP (saved,tys)) flags)) /\
     EVERY (rb_value_ok_for source_checks o FST)
       (SND (split_log_ops (ZIP (saved,tys)) flags))` by
    (rpt gen_tac >> irule every_split_log_ops >> simp[EVERY_FST_ZIP]) >>
  irule rb_step_bind_for >> qexists_tac `EVERY (rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_log_saved_topics_for] >> gen_tac >> strip_tac >>
  rpt (irule rb_bind_return_for >> BETA_TAC) >>
  IF_CASES_TAC
  >- (irule rb_bind_alloc_buffer_for >> BETA_TAC >>
      simp[rb_buffer_ok_for_def, rb_emit_inst_for, rich_listTheory.EVERY_REVERSE]) >>
  simp[] >> irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
  gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
  irule rb_bind_return_for >> BETA_TAC >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_compile_abi_encode_values_to_buf_for >>
    simp[rb_abi_encode_for]) >>
  simp[rb_emit_inst_for, rich_listTheory.EVERY_REVERSE]
QED

Resume compile_stmts_label_checks[return_some]:
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def]) >>
  gen_tac >> strip_tac >>
  Cases_on `env.ce_return_pc` >> simp[]
  >- suspend "return_external" >>
  rename1 `_ = SOME loc` >>
  `(rb_location_ok_for source_checks) loc` by gvs[rb_env_ok_for_def] >>
  Cases_on `loc` >> gvs[rb_location_ok_for_def]
  >- (irule rb_bind_emit_op_for >> simp[rb_compile_internal_return_from_env_for])
  >- suspend "return_external"
  >- suspend "return_external"
  >- suspend "return_external" >>
  simp[rb_compile_internal_return_from_env_for]
QED
Resume compile_stmts_label_checks[return_external]:
  markerLib.RESUME_TAC >> (Cases_on `is_inf_bytestring_type ty` >> simp[]
   >>~- ([`rb_step_for _ _ (if env.ce_raw_return then _ else _)`],
          IF_CASES_TAC >> simp[pairTheory.ELIM_UNCURRY, rb_compile_external_return_for] >>
              irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
              >- simp[rb_compile_return_unlock_for] >>
              simp[compile_external_inf_return_def, compile_bytestring_rounded_len_def,
                   compile_alloc_dynamic_def, compile_safe_add_def, type_bits_def,
                   is_signed_type_def, comp_ignore_bind_def, comp_bind_assoc] >>
              PURE_REWRITE_TAC [GSYM comp_ignore_bind_def] >>
              rb_steps [] >>
              irule rb_step_bind_for >> qexists_tac `rb_operand_ok_for source_checks` >>
              simp[cj 2 rb_abi_encode_for, rb_emit_inst_for]) >>
   irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
   reverse conj_tac
   >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
       irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
       reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
       gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
       irule rb_bind_return_for >> BETA_TAC >>
       irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[cj 1 rb_typed_memory_for, rb_step_return_for]) >>
   gen_tac >> strip_tac >> IF_CASES_TAC
   >- (simp[] >> irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
       >- (IF_CASES_TAC >> simp[rb_compile_nonreentrant_unlock_for, rb_step_return_for]) >>
       irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >> BETA_TAC >>
       reverse conj_tac >- simp[rb_compile_alloc_buffer_for] >>
       gen_tac >> simp[rb_buffer_ok_for_def] >> strip_tac >>
       irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[cj 1 rb_typed_memory_for, rb_compile_external_return_for]) >>
   simp[rb_compile_external_return_for])
QED

Resume compile_stmts_label_checks[range]:
  ntac 2 (irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
    (reverse conj_tac >- (irule rb_lower_value_for >> gvs[rb_expr_contract_for_def])) >>
    gen_tac >> strip_tac) >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (Cases_on `start_e` >> simp[rb_emit_op_for, rb_step_return_for] >>
      Cases_on `end_e` >> simp[rb_emit_op_for, rb_step_return_for] >>
      CASE_TAC >> simp[rb_emit_op_for, rb_step_return_for] >>
      CASE_TAC >> simp[rb_emit_op_for, rb_step_return_for]) >>
  gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_env_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_declare_local_for] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_local_alloca_for] >>
  ntac 5 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (Cases_on `start_e` >> simp[rb_compile_range_bound_checks_for, rb_step_return_for] >>
      Cases_on `end_e` >> simp[rb_compile_range_bound_checks_for, rb_step_return_for] >>
      CASE_TAC >> simp[rb_compile_range_bound_checks_for, rb_step_return_for] >>
      CASE_TAC >> simp[rb_compile_range_bound_checks_for, rb_step_return_for]) >>
  suspend "range_tail"
QED

Resume compile_stmts_label_checks[range_tail]:
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (rename1 `(rb_env_ok_for source_checks) bce` >>
      Cases_on `FLOOKUP bce.ce_vars id` >> simp[rb_emit_void_for] >>
      rename1 `_ = SOME loc` >>
      `(rb_location_ok_for source_checks) loc` by metis_tac[rb_env_ok_for_def] >>
      Cases_on `loc` >> gvs[rb_location_ok_for_def, rb_emit_void_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (first_x_assum irule >> simp[rb_loop_ok_for_def, rb_operand_ok_for_def]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_jmp_if_not_terminated_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED

Resume compile_stmts_label_checks[iter]:
  irule rb_step_bind_for >> qexists_tac `(rb_value_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- gvs[rb_expr_contract_for_def] >> gen_tac >> strip_tac >>
  rpt (irule rb_bind_return_for >> BETA_TAC) >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_compile_ptr_load_for >>
      gvs[rb_env_ok_for_def, AllCaseEqs()] >>
      irule rb_value_operand_for >> first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_env_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- simp[rb_declare_local_for] >> gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_local_alloca_for] >>
  irule rb_step_bind_for >>
  qexists_tac `\p. case p of NONE => T | SOME dst => rb_operand_ok_for source_checks dst` >>
  BETA_TAC >> reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_bind_alloc_buffer_for >> simp[rb_buffer_ok_for_def, rb_step_return_for]) >>
  qx_gen_tac `staged` >> strip_tac >>
  ntac 5 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> strip_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
      irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> simp[rb_emit_void_for]) >>
  suspend "iter_tail"
QED
Resume compile_stmts_label_checks[iter_tail]:
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `rb_operand_ok_for source_checks` >> BETA_TAC >>
  reverse conj_tac
  >- (IF_CASES_TAC >> simp[rb_step_return_for] >>
      irule rb_bind_ptr_load_for >> rpt conj_tac
      >- (gen_tac >> strip_tac >> BETA_TAC >>
          ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac) >>
          simp[rb_emit_op_for])
      >~ [`rb_operand_ok_for _ (vv_operand _)`]
      >- (irule rb_value_operand_for >> first_assum ACCEPT_TAC) >>
      gvs[rb_env_ok_for_def, AllCaseEqs()]) >>
  gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_inst_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_return_for >> BETA_TAC >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >> BETA_TAC >>
  reverse conj_tac >- (IF_CASES_TAC >> simp[rb_emit_op_for, rb_step_return_for]) >>
  gen_tac >> strip_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  reverse conj_tac >- (simp[] >> irule rb_value_operand_for >> first_assum MATCH_ACCEPT_TAC) >>
  gen_tac >> strip_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (rename1 `(rb_env_ok_for source_checks) bce` >>
      Cases_on `FLOOKUP bce.ce_vars id` >> simp[rb_emit_void_for] >>
      rename1 `_ = SOME loc` >>
      `(rb_location_ok_for source_checks) loc` by metis_tac[rb_env_ok_for_def] >>
      Cases_on `loc` >> gvs[rb_location_ok_for_def, rb_emit_void_for,
        rb_compile_iter_elem_copy_for] >>
      Cases_on `staged` >> gvs[rb_compile_iter_elem_copy_for] >>
      irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
      simp[rb_compile_iter_elem_copy_for, rb_compile_store_memory_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac
  >- (first_x_assum irule >> simp[rb_loop_ok_for_def, rb_operand_ok_for_def]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_emit_jmp_if_not_terminated_for] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >- simp[rb_new_block_for] >>
  irule rb_bind_emit_op_for >> BETA_TAC >> simp[] >> gen_tac >> strip_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_new_block_for, rb_step_return_for]
QED

Finalise compile_stmts_label_checks
