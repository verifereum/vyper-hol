(* Normal source-state transport for raw_call keyword evaluation. *)
Theory bodyFullRawCallKwargsSource
Ancestors
  exprSimRawCall exprSimSource exprSimWordArgs
  vyperEvalExprPreservesScopesDom vyperTypeSystem vyperTypeCallGraph vyperState
  exprBodyPreProps exprBodyPreCallSafetyProps bodySimStmtFacts[qualified]
  exprSimHypsDefs[qualified]

Theorem raw_call_kwargs_source_inv:
  !cenv cx env ann flags args dflt base kws es vs ee.
    expr_body_pre_mods mods cenv cx env (Call ann (RawCallTarget flags) args dflt) base /\
    expr_sim_inv_mods mods cenv cx env es /\ EVERY (\e. MEM e args) kws /\
    eval_exprs cx kws es = (INL vs,ee) ==>
    expr_sim_inv_mods mods cenv cx env ee /\ MAP FDOM ee.scopes = MAP FDOM es.scopes
Proof
  ntac 8 gen_tac >> Induct
  >- simp[eval_exprs_nil] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  reverse conj_tac
  >- metis_tac[eval_exprs_preserves_scopes_dom] >>
  drule eval_exprs_cons_cases >> strip_tac >> gvs[AllCaseEqs()] >>
  `well_typed_exprs env args /\ call_evaluation_safe cx (int_calls_exprs args)` by
    (drule_then assume_tac expr_body_pre_mods_well_typed >>
     drule_then assume_tac expr_body_pre_mods_call_evaluation_safe >>
     fs[well_typed_expr_def, int_calls_expr_def]) >>
  `well_typed_expr env h /\ call_evaluation_safe cx (int_calls_expr h)` by
    metis_tac[well_typed_exprs_member, call_evaluation_safe_exprs_mem] >>
  gvs[bind_def, AllCaseEqs()] >>
  drule_then SUBST_ALL_TAC read_result_state >>
  drule_all_then assume_tac bodySimStmtFactsTheory.expr_sim_inv_mods_eval_result >>
  metis_tac[]
QED
