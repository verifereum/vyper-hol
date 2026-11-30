(* Linked source projections for word membership. *)
Theory bodyFullBopRestWordSource
Ancestors
  exprSimSource exprSimHypsDefs exprBodyPreProps exprWordOperand allocLimits
  vyperTypeSystem vyperTypeInvariants vyperTypeCallGraph supportedExprTraverse

Theorem rest_word_first_pre_mods:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es ==>
  expr_body_pre_mods mods cenv cx env e1 es
Proof
  simp[expr_body_pre_mods_def] >> strip_tac >>
  `alloc_limits_expr cenv e1` by
    (irule alloc_limits_builtin_arg >> goal_assum (drule_at Any) >> simp[]) >>
  fs[well_typed_expr_def, int_calls_expr_def, byte_widths_expr_def,
     supported_expr_exists_def, supported_exprs_exists_every, listTheory.EXISTS_MEM,
     supportedExprTraverseTheory.expr_has_evm_run_thm] >>
  drule vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_left >> simp[]
QED

Theorem rest_word_needle_operand_shape:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >>
  drule lower_value_word_shape >> disch_then (qspec_then `env` mp_tac) >>
  impl_tac >- (
    simp[] >> conj_tac >- metis_tac[expr_body_pre_mods_well_typed] >>
    `env_consistent env cx es` by metis_tac[expr_body_pre_mods_inv, expr_sim_inv_mods_env] >>
    `env.type_defs = get_tenv cx` by fs[env_consistent_def, env_context_consistent_def] >>
    metis_tac[env_consistent_var_type_evaluates, well_formed_type_def]) >>
  simp[]
QED

Theorem rest_word_membership_annotation:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es /\
  (bop = In \/ bop = NotIn) ==> ann = BaseT BoolT
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >>
  simp[well_typed_expr_def, well_typed_builtin_app_def] >>
  Cases_on `bop` >> gvs[well_typed_binop_def] >> metis_tac[]
QED

Theorem expr_body_pre_mods_type_evaluates:
  expr_body_pre_mods mods cenv cx env e es ==>
  IS_SOME (evaluate_type (get_tenv cx) (expr_type e))
Proof
  strip_tac >>
  `env_consistent env cx es` by metis_tac[expr_body_pre_mods_inv, expr_sim_inv_mods_env] >>
  `env.type_defs = get_tenv cx` by fs[env_consistent_def, env_context_consistent_def] >>
  `well_formed_type env.type_defs (expr_type e)` by
    (irule exprSafeOperandTheory.well_typed_expr_type_well_formed >>
     reverse conj_tac >- metis_tac[expr_body_pre_mods_well_typed] >>
     metis_tac[env_consistent_var_type_evaluates, well_formed_type_def]) >>
  metis_tac[well_formed_type_def]
QED
