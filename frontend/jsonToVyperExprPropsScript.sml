Theory jsonToVyperExprProps
Ancestors
  jsonToVyperExpr vyperOriginFold vyperPinFoldProps vyperState
  vyperPinFold vyperEvalPureExpr vyperTypeArgFits vyperValueOperation vyperContext
  vyperTypeValues vyperValue

Theorem origin_retype_lengths[local,simp]:
  (!ty es. LENGTH (origin_retypes ty es) = LENGTH es) /\
  (!tys es. LENGTH (origin_retype_tuple tys es) = LENGTH es)
Proof
  conj_tac
  >- (gen_tac >> Induct >> simp[origin_retype_def]) >>
  Induct >> simp[origin_retype_def] >>
  Cases_on `es` >> simp[origin_retype_def]
QED

Theorem origin_retype_array_elem_evaluates[local]:
  IS_SOME (evaluate_type FEMPTY (ArrayT ty bd)) ==>
  ?tv. evaluate_type tenv ty = SOME tv
Proof
  strip_tac >>
  gvs[optionTheory.IS_SOME_EXISTS] >>
  drule evaluate_type_ArrayT_cases >>
  metis_tac[evaluate_type_empty_context]
QED

Theorem origin_retype_tree_pure_mutual[local]:
  (!ty e. pin_literal_tree e /\ pin_literal_tree (origin_retype ty e) /\
    arg_type_fits (expr_type e) ty ==>
    eval_pure_expr cx st (origin_retype ty e) = eval_pure_expr cx st e) /\
  (!ty es. pin_literal_trees es /\ pin_literal_trees (origin_retypes ty es) /\
    EVERY (\e. arg_type_fits (expr_type e) ty) es ==>
    eval_pure_exprs cx st (origin_retypes ty es) = eval_pure_exprs cx st es) /\
  (!tys es. pin_literal_trees es /\ pin_literal_trees (origin_retype_tuple tys es) /\
    arg_types_fit (MAP expr_type es) tys ==>
    eval_pure_exprs cx st (origin_retype_tuple tys es) = eval_pure_exprs cx st es)
Proof
  ho_match_mp_tac origin_retype_ind >>
  simp[origin_retype_def, pin_literal_tree_def, eval_pure_expr_def,
       vyperASTTheory.expr_type_def, vyperTypeSystemTheory.arg_type_fits_def] >>
  rpt strip_tac >>
  gvs[eval_pure_expr_def, read_result_def, return_def]
  >- (Cases_on `old_bd` >> Cases_on `bd` >>
      gvs[pin_literal_tree_def, eval_pure_expr_def,
          vyperTypeSystemTheory.arg_type_fits_def,
          vyperValueTheory.compatible_bound_def,
          builtin_args_length_ok_def, is_self_codesize_def,
          listTheory.EVERY_MEM] >>
      `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
        metis_tac[origin_retype_array_elem_evaluates] >>
      `?old_tv. evaluate_type (get_tenv cx) old_elem = SOME old_tv` by
        metis_tac[origin_retype_array_elem_evaluates] >>
      gvs[evaluate_builtin_def, make_array_value_def] >>
      drule_all (cj 1 arg_type_fits_default_value) >> simp[]) >>
  Cases_on `LENGTH tys = LENGTH es` >>
  gvs[pin_literal_tree_def, eval_pure_expr_def, builtin_args_length_ok_def,
      is_self_codesize_def, evaluate_builtin_def, compatible_bound_def]
QED

Theorem origin_retype_tree_eval_eq:
  pin_literal_tree e /\ pin_literal_tree (origin_retype ty e) /\
  arg_type_fits (expr_type e) ty ==>
  eval_expr cx (origin_retype ty e) st = eval_expr cx e st
Proof
  strip_tac >>
  `eval_pure_expr cx st (origin_retype ty e) = eval_pure_expr cx st e` by
    metis_tac[cj 1 origin_retype_tree_pure_mutual] >>
  `?v. eval_pure_expr cx st e = SOME (Value v)` by
    metis_tac[pin_literal_tree_pure] >>
  imp_res_tac pin_literal_tree_exact >>
  simp[]
QED

Theorem origin_fold_retype_eval_eq:
  pin_literal_tree (origin_fold_value e) /\
  pin_literal_tree (origin_retype ty (origin_fold_value e)) /\
  arg_type_fits (expr_type e) ty ==>
  eval_expr cx (origin_retype ty (origin_fold_value e)) st = eval_expr cx e st
Proof
  strip_tac >>
  metis_tac[origin_retype_tree_eval_eq, origin_fold_value_type,
            origin_fold_value_tree_sound]
QED

(* Agreement is relative to one evaluation context and state. Establishment
   targets every post-deployment state of a loaded, frontend-translated module. *)
Definition origin_table_agrees_def:
  origin_table_agrees origins cx st <=>
    !key e source.
      ALOOKUP origins key = SOME (e,source : json_expr) /\ pin_literal_tree e ==>
      (do r <- eval_expr cx (TopLevelName (expr_type e) key);
          read_result cx r od) st =
      (do r <- eval_expr cx e; read_result cx r od) st
End

Theorem origin_fold_value_literal_tree[local]:
  (!e. pin_literal_tree e ==> origin_fold_value e = e) /\
  (!es. pin_literal_trees es ==> origin_fold_values es = es)
Proof
  ho_match_mp_tac pin_literal_tree_ind >>
  simp[pin_literal_tree_def, origin_fold_value_def, origin_fold_builtin_def,
       pin_fold_builtin_def, pin_foldable_builtin_def]
QED

Theorem origin_lookup_retype_eval_eq:
  origin_table_agrees (expr_origins ctx) cx st /\
  expr_origin_key ctx source = SOME key /\
  lookup_origin_pair ctx source = SOME (e,origin) /\
  pin_literal_tree (origin_retype ty e) /\ arg_type_fits (expr_type e) ty ==>
  (do r <- eval_expr cx (origin_retype ty e); read_result cx r od) st =
  (do r <- eval_expr cx (TopLevelName (expr_type e) key);
      read_result cx r od) st
Proof
  strip_tac >>
  gvs[lookup_origin_pair_def, lookup_origin_entry_def,
      optionTheory.OPTION_BIND_def, AllCaseEqs()] >>
  `origin_fold_value e = e` by metis_tac[cj 1 origin_fold_value_literal_tree] >>
  `eval_expr cx (origin_retype ty e) st = eval_expr cx e st` by
    metis_tac[origin_fold_retype_eval_eq] >>
  gvs[origin_table_agrees_def, bind_def]
QED

Theorem fold_pin_constant_eval_eq:
  eval_expr cx (fold_pin_constant e) st = eval_expr cx e st
Proof
  Cases_on `origin_fold_value e` >> simp[fold_pin_constant_def] >>
  drule origin_fold_value_literal_sound >>
  disch_then (qspecl_then [`st`, `cx`] SUBST1_TAC) >>
  simp[vyperInterpreterTheory.evaluate_def, return_def]
QED
