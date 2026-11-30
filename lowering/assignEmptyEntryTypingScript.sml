(* Type of a local destination at the reached assignment state. *)
Theory assignEmptyEntryTyping
Ancestors exprBodyPreProps exprSimHypsDefs vyperTypeInvariants finite_map option

Theorem assign_empty_entry_type:
  expr_sim_inv_mods mods cenv cx env es /\
  lookup_scopes id es.scopes = SOME entry /\ cenv.ce_var_type id = SOME ty ==>
  evaluate_type (get_tenv cx) ty = SOME entry.type
Proof
  strip_tac >>
  drule_then (strip_assume_tac o REWRITE_RULE [env_consistent_def, env_scopes_consistent_def])
    expr_sim_inv_mods_env >>
  `?ty'. FLOOKUP env.var_types id = SOME ty'` by
    (qpat_assum `!id e. lookup_scopes id es.scopes = SOME e ==> IS_SOME _`
       (qspecl_then [`id`,`entry`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o REWRITE_RULE [IS_SOME_EXISTS])) >>
  `cenv.ce_var_type id = SOME ty'` by fs[expr_sim_inv_mods_def] >>
  metis_tac[]
QED
