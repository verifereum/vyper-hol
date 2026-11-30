(* Constant getter replacements have neither read nor write roots. *)
Theory linkedGetterReplacementGuards
Ancestors
  exprSimHypsDefs supportedExprTraverse vyperSubscriptOverlap list

Theorem risky_only_no_unallocated_bare_global_root:
  (!e. EVERY ($= RiskyAcc) (accesses_expr e) ==>
       ~supported_expr_exists (unallocated_bare_global_root ce env) e) /\
  (!t. EVERY ($= RiskyAcc) (accesses_target t) ==>
       ~supported_target_exists (unallocated_bare_global_root ce env) t) /\
  (!es. EVERY ($= RiskyAcc) (accesses_exprs es) ==>
        ~supported_exprs_exists (unallocated_bare_global_root ce env) es) /\
  (!opt. EVERY ($= RiskyAcc) (accesses_opt opt) ==>
         ~supported_opt_exists (unallocated_bare_global_root ce env) opt) /\
  (!fs. EVERY ($= RiskyAcc) (accesses_named_exprs fs) ==>
        ~supported_fields_exists (unallocated_bare_global_root ce env) fs)
Proof
  ho_match_mp_tac accesses_expr_ind >>
  simp[supported_expr_exists_def, unallocated_bare_global_root_def,
       accesses_expr_def, EVERY_APPEND, var_access_distinct] >>
  rpt strip_tac >> gvs[EVERY_MEM, var_access_distinct] >>
  disj1_tac >> strip_tac >> first_x_assum drule >> simp[var_access_distinct]
QED
