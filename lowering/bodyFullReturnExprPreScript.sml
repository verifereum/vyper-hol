(* Operand precondition for a linked value-return statement. *)
Theory bodyFullReturnExprPre
Ancestors
  bodyExprPreFacts bodyInvCodeProps bodyInvMetadataProps bodyInvSplit
  exprSimHypsDefs allocLimits allocLimitsProps compileUnit supportedProgram
  supportedStmts supportedStmtTraverse supportedExprTraverse
  vyperTypeSystem vyperTypeCallGraph vyperTypeCallStackSoundness

Theorem return_some_expr_pre_main:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Return (SOME e)) /\
  type_stmt env ret_ty (Return (SOME e)) = SOME env' /\
  expr_sim_inv_mods mods cenv cx env es /\
  stmt_exprs_ok cenv (Return (SOME e)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Return (SOME e)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (Return (SOME e)) /\
  call_evaluation_safe cx (int_calls_stmt (Return (SOME e))) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `supported_expr (main_module mods) e` by fs[supported_stmt_def] >>
  `well_typed_expr env e` by fs[type_stmt_def] >>
  drule_all_then strip_assume_tac supported_expr_body_calls_mods >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `alloc_limits_expr cenv e` by
    fs[stmt_exprs_ok_flat, alloc_limits_stmt_def, alloc_limits_expr_def] >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def,
     supported_expr_exists_def, int_calls_stmt_def, int_calls_expr_def] >>
  qexists_tac `[]` >> simp[]
QED
