(* Linked typing and layout facts for dynamic Convert operands. *)
Theory bodyFullConvertDynamicSource
Ancestors
  bodyCopyReadPhysicalTypeMods bodyFullIntCallReturnLayout
  exprSimAbiDecodeCompose bodySimStmtFacts exprBodyPreProps
  exprSimHyps exprSimHypsDefs allocLimits supportedExprTraverse
  vyperTypeCallStackSoundness vyperTypeEvalCaseProofs vyperTypeExprSoundness
  vyperInterpreter vyperContext vyperTypeSystem vyperTypeCallGraph compileEnv

Theorem convert_body_pre_mods_operand:
  expr_body_pre_mods mods cenv cx env (TypeBuiltin ann Convert dst [e]) es ==>
  ann = dst /\ valid_conversion (expr_type e) dst /\
  well_formed_type env.type_defs dst /\ expr_body_pre_mods mods cenv cx env e es
Proof
  simp[expr_body_pre_mods_def, well_typed_expr_def,
       well_typed_type_builtin_args_def, type_builtin_result_ok_def,
       int_calls_expr_def, byte_widths_expr_def, alloc_limits_expr_def,
       supportedExprTraverseTheory.supported_expr_exists_def,
       supportedExprTraverseTheory.supported_exprs_exists_every,
       supportedExprTraverseTheory.expr_has_evm_run_thm] >>
  metis_tac[call_evaluation_safe_append_left]
QED

Theorem convert_operand_mods_read_typed:
  expr_body_pre_mods mods cenv cx env e es /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME rty /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) ==>
  value_has_type rty v
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    simp[abi_decode_pre_mods_gas_obs] >>
  drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) >>
  simp[value_runtime_typed_def] >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_body_pre_mods_inv, expr_sim_inv_mods_env,
              env_consistent_type_defs_get_tenv] >>
  gvs[]
QED

Theorem convert_operand_mods_copy_ok:
  expr_body_pre_mods mods cenv cx env e es /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME rt /\
  ~is_word_type (expr_type e) ==>
  type_memory_bytes cenv (expr_type e) = type_memory_size rt /\
  type_memory_size rt < 2 ** 64
Proof
  strip_tac >>
  drule_all expr_body_pre_mods_memory_bytes >> strip_tac >> simp[] >>
  `alloc_limits_expr cenv e` by fs[expr_body_pre_mods_def] >>
  drule alloc_limits_expr_type_alloc_ok >> simp[type_alloc_ok_def]
QED

Theorem convert_operand_mods_lowered_bytestring:
  expr_body_pre_mods mods cenv cx env e es /\ is_bytestring_type (expr_type e) ==>
  is_bytestring_type (lowered_value_type cenv e)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_all copy_lowered_fits_mods >>
  metis_tac[compileEnvTheory.arg_type_fits_bytestring_source]
QED
