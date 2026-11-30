(* Source-side precondition for a discarded expression in any active module. *)
Theory bodyExprStmtSourceMods
Ancestors
  bodyFullPreds bodyExprPreFacts bodyLinkedCallResolution
  bodyLinkedUnqualifiedCallProps bodyInvModuleProps bodyInvCodeProps
  bodyInvMetadataProps allocLimitsProps
  supportedStmts supportedStmtTraverse supportedExprTraverse
  vyperTypeCallGraph vyperTypeSystem whitelistCheckerDecls bodyStorageCases
  list pair exprSimHypsDefs bodySim

Theorem expr_stmt_source_pre_mods:
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods src tops cenv cx /\
  body_const_cells_agree mods cx env es /\ expr_sim_inv_mods mods cenv cx env es /\
  supported_stmt tops bindings (Expr e) /\ type_stmt env ret_ty (Expr e) = SOME env' /\
  stmt_exprs_ok cenv (Expr e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Expr e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Expr e) ==>
      EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Expr e)) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  `supported_expr tops e` by fs[Once supported_stmt_def] >>
  `well_typed_expr env e` by fs[Once type_stmt_def, AllCaseEqs()] >>
  `EVERY (\c. c IN FDOM env.fn_sigs) (int_calls_expr e)` by
    (drule_then ACCEPT_TAC (cj 1 well_typed_int_calls_fn_sigs)) >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (irule supported_body_calls_resolve >>
     qexistsl_tac [`cenv`, `ctx`, `env`, `es`, `exps`, `mods`] >> simp[] >>
     drule_then assume_tac supported_expr_main_calls >>
     drule_then assume_tac module_body_inv_lookup >>
     fs[EVERY_MEM, FORALL_PROD] >> gen_tac >> strip_tac >>
     irule checked_linked_unqualified_call >>
     `linked_fn_sigs_declared mods cx env.fn_sigs` by fs[expr_sim_inv_mods_def] >>
     qpat_x_assum `body_const_cells_agree _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [body_const_cells_agree_def]) >>
     metis_tac[]) >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac supported_expr_no_evm_run >>
  `alloc_limits_expr cenv e` by fs[stmt_exprs_ok_def, allocLimitsTheory.alloc_limits_stmt_def] >>
  `~is_extcode e` by metis_tac[alloc_limits_expr_not_extcode] >>
  irule stmt_expr_body_pre_mods >>
  gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, int_calls_stmt_def] >>
  qexists_tac `[]` >> simp[]
QED
