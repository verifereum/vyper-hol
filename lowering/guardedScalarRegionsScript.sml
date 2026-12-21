Theory guardedScalarRegions
Ancestors
  guardedLoweringRegions exprValueFirstRepeat loweringCallBudgetHistory
  loweringCopyLoopRegions builtinSimple builtinMath builtinBytes builtinSystem
  builtinMisc builtinHashing exprLowering compileEnv context emitHelper
  venomInst list pair

Theorem guarded_emit_inst:
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP ==>
  guarded_lowering_region_action (emit_inst opc ops outs)
Proof
  strip_tac >> irule guarded_lowering_region_action_emit_inst >>
  Cases_on `opc` >> gvs[extend_window_targets_def, mk_inst_def]
QED

Theorem guarded_basic_actions[simp]:
  guarded_lowering_region_action (comp_return x) /\
  guarded_lowering_region_action fresh_var /\
  guarded_lowering_region_action (compile_alloc_buffer bytes)
Proof
  rpt conj_tac >> irule lowering_copy_region_action_guarded >>
  simp[cs_extends_refl, comp_return_def] >> gen_tac >> irule cs_extends_same_block >>
  simp[compile_alloc_buffer_def, emit_op_def, comp_bind_def, comp_return_def,
       comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def]
QED

Theorem guarded_emit_op_void:
  opc <> JMP /\ opc <> JNZ /\ opc <> DJMP ==>
  guarded_lowering_region_action (emit_op opc ops) /\
  guarded_lowering_region_action (emit_void opc ops)
Proof
  strip_tac >>
  `emit_void opc ops = emit_inst opc ops []` by simp[emit_void_def, emit_inst_def] >>
  `emit_op opc ops =
     comp_bind fresh_var
       (\out. comp_ignore_bind (emit_inst opc ops [out]) (comp_return (Var out)))` by
    simp[FUN_EQ_THM, emit_op_def, emit_inst_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_id_def, fresh_var_def, emit_def, compile_state_fupdfupds] >>
  simp[guarded_emit_inst, guarded_lowering_region_action_bind,
       guarded_lowering_region_action_ignore_bind]
QED

Theorem guarded_lowering_region_action_state:
  (!st. SND (a st) = SND (b st)) ==>
  (guarded_lowering_region_action a <=> guarded_lowering_region_action b)
Proof
  simp[guarded_lowering_region_action_def]
QED

val scalar_steps = [
  guarded_lowering_region_action_bind, guarded_lowering_region_action_ignore_bind
];

fun scalar_tac thms =
  rpt (FIRST [
    CHANGED_TAC (simp (thms @ [LET_THM, FORALL_PROD, pairTheory.UNCURRY_DEF,
      guarded_emit_op_void, guarded_emit_inst])),
    gen_tac, conj_tac,
    FIRST (map irule scalar_steps) >> conj_tac,
    COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Triviality guarded_select[simp]:
  guarded_lowering_region_action (compile_select c x y)
Proof
  simp[compile_select_def] >> scalar_tac []
QED

Triviality guarded_clamp:
  guarded_lowering_region_action (compile_clamp v ty) /\
  guarded_lowering_region_action (compile_int_clamp signed bits v) /\
  guarded_lowering_region_action (clamp_and_return v ty)
Proof
  Cases_on `type_bounds ty` >> simp[compile_clamp_def, compile_int_clamp_def,
    clamp_and_return_def] >> scalar_tac []
QED

Theorem guarded_clamp_basetype[simp]:
  guarded_lowering_region_action (compile_clamp_basetype v ty)
Proof
  Cases_on `ty` >> simp[compile_clamp_basetype_def] >>
  Cases_on `b` >> simp[compile_clamp_basetype_def] >>
  all_tac >~ [`compile_clamp_basetype _ (BaseT (BytesT bound))`] >-
    (Cases_on `bound` >> scalar_tac [compile_clamp_basetype_def, guarded_clamp]) >>
  scalar_tac [guarded_clamp]
QED

Triviality guarded_arithmetic:
  guarded_lowering_region_action (compile_safe_add x y ty) /\
  guarded_lowering_region_action (compile_safe_sub x y ty) /\
  guarded_lowering_region_action (compile_safe_mul x y ty) /\
  guarded_lowering_region_action (compile_safe_div x y ty) /\
  guarded_lowering_region_action (compile_safe_decimal_div x y divisor ty) /\
  guarded_lowering_region_action (compile_safe_mod x y ty) /\
  guarded_lowering_region_action (compile_safe_pow x y ty base_lit exp_lit) /\
  guarded_lowering_region_action (wrap_truncate x ty)
Proof
  Cases_on `base_lit` >> Cases_on `exp_lit` >>
  simp[compile_safe_add_def, compile_safe_sub_def, compile_safe_mul_def,
       compile_safe_div_def, compile_safe_decimal_div_def, compile_safe_mod_def,
       compile_safe_pow_def, wrap_truncate_def] >>
  scalar_tac [guarded_clamp, compile_mul_overflow_check_def]
QED

Triviality guarded_compare:
  guarded_lowering_region_action (compile_compare bop x y ty)
Proof
  Cases_on `bop` >> simp[compile_compare_def] >> scalar_tac []
QED

Theorem guarded_binop[simp]:
  guarded_lowering_region_action (compile_binop bop x y ty base_lit exp_lit)
Proof
  Cases_on `bop` >> simp[compile_binop_def] >>
  scalar_tac [guarded_arithmetic, guarded_compare]
QED

Theorem guarded_scalar_builtins:
  guarded_lowering_region_action (compile_env_var item) /\
  guarded_lowering_region_action (compile_neg v ty) /\
  guarded_lowering_region_action (compile_invert v ty cenv) /\
  guarded_lowering_region_action (compile_builtin_abs v) /\
  guarded_lowering_region_action compile_builtin_calldatasize /\
  guarded_lowering_region_action (compile_blockhash v) /\
  guarded_lowering_region_action (compile_blobhash v) /\
  guarded_lowering_region_action (compile_addmod v x y) /\
  guarded_lowering_region_action (compile_mulmod v x y) /\
  guarded_lowering_region_action (compile_pow_mod256 x y) /\
  guarded_lowering_region_action (compile_ceil v divisor) /\
  guarded_lowering_region_action (compile_floor v divisor) /\
  guarded_lowering_region_action (compile_ecrecover v x y z) /\
  guarded_lowering_region_action (compile_ecadd_points x y) /\
  guarded_lowering_region_action (compile_ecmul_point x y) /\
  guarded_lowering_region_action (compile_as_wei_value_decimal v factor divisor) /\
  guarded_lowering_region_action (compile_as_wei_value_int v factor signed) /\
  guarded_lowering_region_action (compile_bytestring_hash v) /\
  guarded_lowering_region_action (compile_bytestring_src v) /\
  guarded_lowering_region_action (compile_extract32_load v x y) /\
  guarded_lowering_region_action (compile_shift v x signed signed_amount)
Proof
  rpt conj_tac
  >- (Cases_on `item` >> simp[compile_env_var_def] >> scalar_tac []) >>
  all_tac >~ [`compile_invert _ _ _`] >-
    (Cases_on `ty` >> simp[compile_invert_def] >> scalar_tac []) >>
  simp[compile_neg_def, compile_builtin_abs_def, compile_builtin_calldatasize_def,
       compile_blockhash_def, compile_blobhash_def, compile_addmod_def, compile_mulmod_def,
       compile_pow_mod256_def, compile_ceil_def, compile_floor_def, compile_ecrecover_def,
       compile_ecadd_points_def, compile_ecmul_point_def, compile_as_wei_value_decimal_def,
       compile_as_wei_value_int_def, compile_bytestring_hash_def, compile_bytestring_src_def,
       compile_extract32_load_def, compile_shift_def] >>
  scalar_tac [compile_assert_slice_bounds_def] >>
  Cases_on `type_bounds ty` >> scalar_tac []
QED

Theorem guarded_hash_builtins:
  guarded_lowering_region_action (compile_keccak256_word opnd) /\
  guarded_lowering_region_action (compile_keccak256_bytes opnd) /\
  guarded_lowering_region_action (compile_keccak256_bytesm opnd n) /\
  guarded_lowering_region_action (compile_sha256_word opnd) /\
  guarded_lowering_region_action (compile_sha256_bytes opnd) /\
  guarded_lowering_region_action (compile_sha256_bytesm opnd n)
Proof
  simp[compile_keccak256_word_def, compile_keccak256_bytes_def, compile_keccak256_bytesm_def,
       compile_sha256_word_def, compile_sha256_bytes_def, compile_sha256_bytesm_def] >>
  scalar_tac []
QED

Theorem guarded_type_convert[simp]:
  guarded_lowering_region_action (compile_type_convert v conv)
Proof
  Cases_on `conv` >> simp[compile_type_convert_def, load_bytestring_as_word_def] >>
  scalar_tac [guarded_clamp]
QED

Theorem guarded_list_membership:
  guarded_lowering_region_action (compile_list_membership_in needle elems) /\
  guarded_lowering_region_action (compile_list_membership_notin needle elems)
Proof
  `!vals. (!acc. guarded_lowering_region_action (fold_membership_or acc vals)) /\
          (!acc. guarded_lowering_region_action (fold_membership_and acc vals)) /\
          (!q. guarded_lowering_region_action (emit_membership_eqs q vals))` by
    (Induct >> simp[fold_membership_or_def, fold_membership_and_def, emit_membership_eqs_def] >>
     scalar_tac []) >>
  simp[compile_list_membership_in_def, compile_list_membership_notin_def] >>
  scalar_tac []
QED
