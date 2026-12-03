(* Source-side precondition for a discarded expression in any active module. *)
Theory bodyExprStmtSourceMods
Ancestors
  bodyExprPreFacts bodyInvCodeProps bodyInvMetadataProps allocLimitsProps
  supportedStmts supportedStmtTraverse supportedExprTraverse
  vyperTypeCallGraph vyperTypeSystem exprSimHypsDefs bodySim

Theorem expr_stmt_source_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\
  supported_stmt (main_module mods) bindings (Expr e) /\
  type_stmt env ret_ty (Expr e) = SOME env' /\
  stmt_exprs_ok cenv (Expr e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Expr e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Expr e) ==>
      EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Expr e)) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  `supported_expr (main_module mods) e` by fs[Once supported_stmt_def] >>
  `well_typed_expr env e` by fs[Once type_stmt_def, AllCaseEqs()] >>
  drule_all_then strip_assume_tac supported_expr_body_calls_mods >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac contract_inv_cenv_modules >>
  `alloc_limits_expr cenv e` by fs[stmt_exprs_ok_def, allocLimitsTheory.alloc_limits_stmt_def] >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  irule stmt_expr_body_pre_mods >>
  gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, int_calls_stmt_def] >>
  qexists_tac `[]` >> simp[]
QED
