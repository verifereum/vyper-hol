(* Any currently live path was live before the expression. *)
Theory bodyFullSubscriptReturnedLocal
Ancestors
  vyperEvalScopesProgress vyperTypeEnvPreservation pred_set option sum

Theorem subscript_original_path_live:
  MAP FDOM sc = MAP FDOM sc' /\ scopes_progress sc sc' /\
  lookup_scopes id sc' = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL v ==>
  ?initial old. lookup_scopes id sc = SOME initial /\
                evaluate_subscripts initial.type initial.value path = INL old
Proof
  strip_tac >>
  `IS_SOME (lookup_scopes id sc)` by
    (irule lookup_scopes_same_fdoms_some >>
     qexistsl_tac [`entry`,`sc'`] >> simp[]) >>
  Cases_on `lookup_scopes id sc` >> fs[] >>
  qpat_x_assum `scopes_progress sc sc'`
    (strip_assume_tac o REWRITE_RULE [scopes_progress_def]) >>
  first_x_assum drule_all >> strip_tac >> gvs[] >>
  gvs[PSUBSET_DEF, SUBSET_DEF] >>
  Cases_on `evaluate_subscripts entry.type x.value path` >>
  gvs[] >> first_x_assum (qspec_then `path` mp_tac) >> simp[]
QED
