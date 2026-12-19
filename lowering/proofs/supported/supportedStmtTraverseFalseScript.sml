Theory supportedStmtTraverseFalse
Ancestors supportedStmtTraverse supportedTraverseFalse supportedExprTraverse list

Theorem supported_stmt_exists_false:
  (!s. ~supported_stmt_expr_exists (\x. F) s) /\
  (!ss. ~supported_stmts_expr_exists (\x. F) ss)
Proof
  `(!p t. p = (\x. F) ==> ~supported_assignment_exists p t) /\
   (!p ts. p = (\x. F) ==> ~supported_assignments_exists p ts)` by
    (ho_match_mp_tac supported_assignment_exists_ind >>
     rw[supported_assignment_exists_def, supported_exists_false]) >>
  `!opt. ~supported_opt_exists (\x. F) opt` by
    (Cases >> simp[supported_expr_exists_def, supported_exists_false]) >>
  `!it. ~supported_iterator_exists (\x. F) it` by
    (Cases >> simp[supported_iterator_exists_def, supported_exists_false]) >>
  `!r. ~supported_assert_exists (\x. F) r` by
    (Cases >> simp[supported_assert_exists_def, supported_exists_false, EXISTS_MEM]) >>
  `!r. ~supported_raise_exists (\x. F) r` by
    (Cases >> simp[supported_raise_exists_def, supported_exists_false, EXISTS_MEM]) >>
  `(!p s. p = (\x. F) ==> ~supported_stmt_expr_exists p s) /\
   (!p ss. p = (\x. F) ==> ~supported_stmts_expr_exists p ss)` by
    (ho_match_mp_tac supported_stmt_expr_exists_ind >>
     rw[supported_stmt_expr_exists_def, supported_exists_false]) >>
  simp[]
QED
