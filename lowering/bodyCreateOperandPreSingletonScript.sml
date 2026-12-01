(* A reached invariant restores the single-file precondition on a Create operand. *)
Theory bodyCreateOperandPreSingleton
Ancestors
  exprSimSource exprSimHypsDefs supportedExprTraverse allocLimits
  vyperTypeCallGraph vyperTypeSystem vyperAST list bodyFullExprsListFacts
  exprListSplitProps[qualified,ignore_grammar]

Theorem body_exprs_full_ok_append_split:
  !xs ys cx. body_exprs_full_ok cx (xs ++ ys) ==>
    body_exprs_full_ok cx xs /\
    (!st vs en. eval_exprs cx xs st = (INL vs,en) ==> body_exprs_full_ok cx ys)
Proof
  mp_tac (Q.SPECL [`body_exprs_full_ok`, `body_expr_full_ok`]
    exprListSplitPropsTheory.expr_list_ok_append_split) >>
  simp[body_exprs_full_ok_nil, body_exprs_full_ok_cons]
QED
