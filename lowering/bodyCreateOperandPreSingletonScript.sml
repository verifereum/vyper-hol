(* A reached invariant restores the single-file precondition on a Create operand. *)
Theory bodyCreateOperandPreSingleton
Ancestors
  exprSimSource exprSimHypsDefs supportedExprTraverse allocLimits
  vyperTypeCallGraph vyperTypeSystem vyperAST list bodyFullExprsListFacts
  exprListSplitProps[qualified,ignore_grammar]

Theorem create_operand_pre_singleton:
  expr_body_pre cenv cx env (Call ann (CreateTarget kind salted rof ks) args dflt) es /\
  MEM e args /\ expr_sim_inv cenv cx env ee ==>
  expr_body_pre cenv cx env e ee
Proof
  simp[expr_body_pre_def, Once well_typed_expr_def, int_calls_expr_def,
       byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
       supported_exprs_exists_every, expr_has_evm_run_thm, EXISTS_MEM] >>
  strip_tac >>
  drule_all_then assume_tac well_typed_exprs_member >>
  drule_all_then assume_tac byte_widths_exprs_mem >>
  drule_all_then assume_tac alloc_limits_exprs_mem >>
  drule_all_then assume_tac call_evaluation_safe_exprs_mem >>
  drule_all_then assume_tac int_calls_exprs_every_mem >>
  simp[] >> metis_tac[]
QED

Theorem body_exprs_full_ok_append_split:
  !xs ys cx. body_exprs_full_ok cx (xs ++ ys) ==>
    body_exprs_full_ok cx xs /\
    (!st vs en. eval_exprs cx xs st = (INL vs,en) ==> body_exprs_full_ok cx ys)
Proof
  mp_tac (Q.SPECL [`body_exprs_full_ok`, `body_expr_full_ok`]
    exprListSplitPropsTheory.expr_list_ok_append_split) >>
  simp[body_exprs_full_ok_nil, body_exprs_full_ok_cons]
QED
