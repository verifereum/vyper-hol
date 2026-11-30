(* Lift singleton full-body cases through the dispatcher's arity guard. *)
Theory bodyFullUnaryBuiltin
Ancestors
  bodyFullPreds exprSimHypsDefs vyperTypeBuiltins vyperTypeSystem vyperAST list
  bodyFullPredsMods[qualified]

Theorem unary_builtin_expr_full_ok:
  !cx ann bt es.
    (!m. builtin_args_length_ok bt m ==> m = 1) /\
    (!e. body_expr_full_ok_mods mods exps cx e ==> body_expr_full_ok_mods mods exps cx (Builtin ann bt [e])) /\
    (builtin_args_length_ok bt (LENGTH es) ==> body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (Builtin ann bt es)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `builtin_args_length_ok bt (LENGTH es)`
  >- (`LENGTH es = 1` by metis_tac[] >>
      gvs[LENGTH_EQ_1] >>
      qpat_x_assum `!e. body_expr_full_ok_mods _ _ _ e ==> _` irule >>
      fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  once_rewrite_tac[bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
      simp[cj 9 well_typed_expr_def] >>
      metis_tac[well_typed_builtin_app_length, LENGTH_MAP]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED
