(* Source and lowering facts for a linked unary word operand. *)
Theory bodyFullWordNotSource
Ancestors
  exprSimSource exprWordOperand exprBodyPreProps bodySimStmtFacts
  exprSimUnopProps vyperTypeInvariants vyperTypeExprSoundness vyperValue
  supportedExprTraverse allocLimitsProps vyperAST vyperTyping finite_map list
  exprSimHypsDefs vyperTypeSystem vyperTypeCallGraph compileEnv

Theorem expr_body_pre_mods_builtin_arg:
  expr_body_pre_mods mods cenv cx env (Builtin ann bi args) es /\ MEM e args /\
  ((!n. bi <> Slice n) \/ ~is_extcode e) /\
  expr_sim_inv_mods mods cenv cx env es' ==>
  expr_body_pre_mods mods cenv cx env e es'
Proof
  strip_tac >>
  `alloc_limits_expr cenv e` by
    (irule alloc_limits_builtin_arg >> gvs[expr_body_pre_mods_def] >> metis_tac[]) >>
  gvs[expr_body_pre_mods_def, well_typed_expr_def, int_calls_expr_def,
      byte_widths_expr_def, supported_expr_exists_def,
      supported_exprs_exists_every, EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            call_evaluation_safe_exprs_mem]
QED

Theorem not_typed_operand:
  well_typed_expr env (Builtin ann Not args) ==>
  ?e. args = [e] /\ ann = expr_type e /\
    (is_bool_type ann \/ is_uint256_type ann \/ is_bytes32_type ann \/
     is_flag_type ann) /\ is_word_type ann
Proof
  simp[well_typed_expr_def, well_typed_builtin_app_def] >>
  Cases_on `args` >> simp[] >> strip_tac >> gvs[] >>
  qspec_then `expr_type h` mp_tac not_type_cases >> simp[] >>
  strip_tac >> gvs[is_word_type_def]
QED

Theorem expr_body_pre_mods_lower_value_word_shape:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
  sa.cs_next_id <= sb.cs_next_id /\
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >>
  drule expr_body_pre_mods_well_typed >> strip_tac >>
  drule expr_body_pre_mods_inv >>
  disch_then (mp_tac o MATCH_MP expr_sim_inv_mods_env) >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    fs[env_consistent_def, env_context_consistent_def] >>
  drule lower_value_word_shape >> disch_then (qspec_then `env` mp_tac) >>
  simp[well_formed_type_def] >> metis_tac[env_consistent_var_type_evaluates]
QED

Theorem expr_body_pre_mods_word_value:
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) ==>
  ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    (qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
     simp[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) >>
  simp[value_runtime_typed_def] >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    fs[expr_body_pre_mods_def, expr_sim_inv_mods_def,
       env_consistent_def, env_context_consistent_def] >>
  metis_tac[]
QED

Theorem expr_body_pre_mods_flag_members:
  expr_body_pre_mods mods cenv cx env e es /\ expr_type e = FlagT nsid /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (FlagTV m) ==>
  cenv.ce_flag_n_members (nsid_to_string nsid) = m
Proof
  strip_tac >>
  `FLOOKUP (get_tenv cx) nsid = SOME (FlagArgs m)` by
    gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
  fs[expr_body_pre_mods_def, expr_sim_inv_mods_def]
QED
