Theory bodyDeclareLocalInvariant
Ancestors
  bodyExprPreFacts exprSimHypsDefs stmtSimProps compileEnv
  finite_map placeTypingProps

(* The new local lies outside the source environment at the RHS cut. *)
Theorem expr_sim_inv_mods_declare_local:
  expr_sim_inv_mods mods cenv cx env es /\ id NOTIN FDOM env.var_types /\
  declare_local cenv id ty st = (c,st1) /\ cenv.ce_alloca_locals ==>
  expr_sim_inv_mods mods c cx env es
Proof
  strip_tac >>
  drule_then assume_tac declare_local_var_type >>
  drule_all_then strip_assume_tac declare_local_ptr >>
  qpat_x_assum `_ with <| ce_vars := _; ce_var_type := _;
                           ce_dynarray_capacity := _ |> = cenv`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [compile_env_component_equality]) >>
  `place_map_tables_agree_on_defined c env <=>
   place_map_tables_agree_on_defined cenv env` by
    (irule place_map_tables_agree_on_defined_cong >> simp[]) >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  `!n t. FLOOKUP env.var_types n = SOME t ==> n <> id` by
    (rpt gen_tac >> Cases_on `n = id` >> simp[flookup_thm]) >>
  `!n t. FLOOKUP env.var_types n = SOME t ==>
          ?p sz. FLOOKUP c.ce_vars n = SOME (PtrVar (Var p) sz)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!n. n <> id ==> FLOOKUP c.ce_vars n = _`
       (qspec_then `n` mp_tac) >>
     impl_tac >-
       (qpat_assum `!n t. FLOOKUP env.var_types n = SOME t ==> n <> id`
          (drule_then ACCEPT_TAC)) >>
     disch_then SUBST1_TAC >>
     qpat_assum `!n t. FLOOKUP env.var_types n = SOME t ==> ?p sz. _`
       (drule_then ACCEPT_TAC)) >>
  `!n t. FLOOKUP env.var_types n = SOME t ==> c.ce_var_type n = SOME t` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!n t. FLOOKUP env.var_types n = SOME t ==> n <> id`
       (drule_then assume_tac) >>
     simp[combinTheory.APPLY_UPDATE_THM] >>
     qpat_assum `!n t. FLOOKUP env.var_types n = SOME t ==> cenv.ce_var_type n = _`
       (drule_then ACCEPT_TAC)) >>
  asm_rewrite_tac[expr_sim_inv_mods_def]
QED
