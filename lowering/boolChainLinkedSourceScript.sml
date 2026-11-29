(* Source evaluation of the BoolChain wrapper in a linked unit. *)
Theory boolChainLinkedSource
Ancestors
  bodyFullWordNotSource exprBodyPreProps exprSimHash vyperTypeValues
  exprSimWordArgs vyperContext vyperValue vyperInterpreter vyperState
  vyperTypeSystem vyperAST

Theorem bool_chain_wrapper_linked_action:
  expr_body_pre_mods mods cenv cx env (Builtin ann (BoolChain d n) [e]) es ==>
  ann = BaseT BoolT /\ expr_type e = BaseT BoolT /\
  expr_body_pre_mods mods cenv cx env e es /\
  !gs. bind (eval_expr cx (Builtin ann (BoolChain d n) [e])) (read_result cx)
         (es with gas_obs := gs) =
       bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs)
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >> strip_tac >>
  `ann = BaseT BoolT /\ expr_type e = BaseT BoolT` by
    fs[Once well_typed_expr_def, well_typed_builtin_app_def] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _` (irule_at Any) >>
     simp[] >> metis_tac[expr_body_pre_mods_inv]) >>
  simp[] >> gen_tac >>
  simp[eval_expr_unary_builtin_action, precompile_builtin_def,
       is_self_codesize_def, builtin_args_length_ok_def, Once bind_def] >>
  Cases_on `bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs)` >>
  rename1 `bind (eval_expr cx e) _ _ = (arg_res,arg_state)` >>
  reverse (Cases_on `arg_res`) >- simp[bind_def] >>
  rename1 `bind (eval_expr cx e) _ _ = (INL v,arg_state)` >>
  `is_word_type (expr_type e)` by simp[compileEnvTheory.is_word_type_def] >>
  drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_mods_word_value) >>
  simp[evaluate_type_def] >>
  disch_then (strip_assume_tac o MATCH_MP value_has_type_BoolTV) >>
  gvs[bind_def, read_result_def, return_def, builtin_result_def, evaluate_builtin_def]
QED
