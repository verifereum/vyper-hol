Theory bodyForRangeSourceMods
Ancestors
  exprBodyPreProps exprSimHypsDefs vyperTypeInvariants vyperState finite_map
  supportedExprTraverse allocLimitsProps

Theorem expr_sim_inv_mods_scope_lookup_none:
  expr_sim_inv_mods mods cenv cx env es /\ id NOTIN FDOM env.var_types ==>
  lookup_scopes id es.scopes = NONE
Proof
  strip_tac >> drule expr_sim_inv_mods_env >> strip_tac >>
  Cases_on `lookup_scopes id es.scopes` >> simp[] >>
  fs[env_consistent_def, env_scopes_consistent_def] >>
  qpat_assum `!id entry. lookup_scopes _ _ = SOME _ ==> _`
    (drule_then mp_tac) >> simp[FLOOKUP_DEF]
QED
