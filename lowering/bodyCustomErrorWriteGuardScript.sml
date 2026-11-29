(* State writes in a custom-error argument must come from a Pop subtree. *)
Theory bodyCustomErrorWriteGuard
Ancestors
  exprSimHypsDefs supportedStmtTraverse supportedExprTraverse
  vyperSubscriptOverlap vyperAST list finite_map option

Triviality unallocated_expression_write_root:
  IS_SOME (FLOOKUP env.bare_global_assignable key) /\
  FLOOKUP cenv.ce_module_vars key = NONE ==>
  (!e. MEM (WriteAcc (StateRef key)) (accesses_expr e) ==>
       supported_expr_exists (unallocated_bare_global_root cenv env) e) /\
  (!t. MEM (WriteAcc (StateRef key)) (accesses_target t) ==>
       unallocated_bare_global_root cenv env (Pop NoneT t)) /\
  (!es. MEM (WriteAcc (StateRef key)) (accesses_exprs es) ==>
       supported_exprs_exists (unallocated_bare_global_root cenv env) es) /\
  (!opt. MEM (WriteAcc (StateRef key)) (accesses_opt opt) ==>
       supported_opt_exists (unallocated_bare_global_root cenv env) opt) /\
  (!fields. MEM (WriteAcc (StateRef key)) (accesses_named_exprs fields) ==>
       supported_fields_exists (unallocated_bare_global_root cenv env) fields)
Proof
  strip_tac >> ho_match_mp_tac accesses_expr_ind >>
  simp[supported_expr_exists_def, accesses_expr_def, MEM_APPEND] >>
  rpt strip_tac >>
  gvs[unallocated_bare_global_root_def, accesses_expr_def, MEM_APPEND]
  >- (Cases_on `risky_builtin bt` >> fs[])
  >- (disj1_tac >> qexists_tac `key` >> simp[])
  >- (Cases_on `risky_call_target t` >> fs[]) >>
  qexists_tac `key` >> simp[]
QED

Theorem custom_error_raise_write_guard:
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Raise (RaiseCustomError err)) ==>
  !key. MEM (WriteAcc (StateRef key))
          (accesses_stmt (Raise (RaiseCustomError err))) /\
        IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
        IS_SOME (FLOOKUP cenv.ce_module_vars key)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `FLOOKUP cenv.ce_module_vars key` >> simp[] >>
  drule_all_then (assume_tac o cj 3) unallocated_expression_write_root >>
  fs[accesses_stmt_def, accesses_raise_reason_def,
     supported_stmt_expr_exists_def, supported_raise_exists_def,
     supported_exprs_exists_every] >>
  first_x_assum (qspec_then `custom_error_exprs err` mp_tac) >> simp[]
QED
