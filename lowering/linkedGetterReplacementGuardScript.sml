Theory linkedGetterReplacementGuard
Ancestors
  supportedExprTraverse vyperSubscriptOverlap exprSimHypsDefs list

(* A replacement with no accesses has neither an unallocated read root nor
   an unallocated Pop write root, including under nested expressions. *)
Theorem access_free_expr_no_unallocated_root:
  accesses_expr e = [] ==>
  ~supported_expr_exists (unallocated_bare_global_root ce env) e
Proof
  `(!e. accesses_expr e = [] ==>
         ~supported_expr_exists (unallocated_bare_global_root ce env) e) /\
   (!t. accesses_target t = [] ==>
         ~supported_target_exists (unallocated_bare_global_root ce env) t) /\
   (!es. accesses_exprs es = [] ==>
          ~supported_exprs_exists (unallocated_bare_global_root ce env) es) /\
   (!opt. accesses_opt opt = [] ==>
           ~supported_opt_exists (unallocated_bare_global_root ce env) opt) /\
   (!fs. accesses_named_exprs fs = [] ==>
          ~supported_fields_exists (unallocated_bare_global_root ce env) fs)` by
    (ho_match_mp_tac accesses_expr_ind >>
     simp[supported_expr_exists_def, unallocated_bare_global_root_def,
          accesses_expr_def] >>
     rpt strip_tac >> fs[]) >>
  simp[]
QED
