(* Re-establish the linked source invariant when leaving a loop scope. *)
Theory bodyForPopInvariantMods
Ancestors
  bodyExprPreFacts exprSimHypsDefs vyperTypeEvalSoundness vyperTypeEvalProofs
  vyperTypeScopePop vyperTypeInvariants vyperTypeEnvPreservation
  vyperTypeEnvExtension exprOracleStorageInterfaces vyperTypeExprSoundness
  vyperTypeSystem vyperTypeCallGraph vyperTypeValues vyperInterpreter vyperState
  vyperEvalOutcomeSuffix vyperCallOutcomeStorage stmtPoppedKeys finite_map list

Theorem expr_sim_inv_mods_for_pop:
  expr_sim_inv_mods mods cenv cx env es /\ id NOTIN FDOM env.var_types /\
  evaluate_type (get_tenv cx) fty = SOME tyv /\ value_has_type tyv v /\
  type_stmts (extend_local env id fty F) ret_ty stmts = SOME env_b /\
  call_evaluation_safe cx (int_calls_stmts stmts) /\
  eval_stmts cx stmts
    (es with scopes :=
       (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v;
                         popped := []|>)) :: es.scopes) = (r2, es2) /\
  (r2 = INL () \/ r2 = INR ContinueException) /\ es2.scopes = sc :: rest ==>
  expr_sim_inv_mods mods cenv cx env (es2 with scopes := rest)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rule_assum_tac (REWRITE_RULE [scopes_CONS_updated]) >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  `env_consistent (extend_local env id fty F) cx
    (es with scopes updated_by CONS
      (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v; popped := []|>)))` by
    (irule push_scope_with_var_env_consistent >> simp[]) >>
  `well_formed_type_value tyv` by metis_tac[evaluate_type_well_formed_type_value] >>
  drule_all for_pushed_state_well_typed >>
  disch_then (qspec_then `id` assume_tac) >>
  `accounts_well_typed
    (es with scopes updated_by CONS
      (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v; popped := []|>))).accounts` by
    simp[] >>
  drule_all (cj 2 eval_scc_type_sound_mutual) >> strip_tac >>
  `env_maps_wf env` by metis_tac[env_consistent_env_maps_wf] >>
  `env_consistent env cx (es2 with scopes := TL es2.scopes)` by
    (qpat_assum `r2 = _ \/ r2 = _` strip_assume_tac >>
     rpt BasicProvers.VAR_EQ_TAC >>
     qpat_x_assum `sum_CASE _ _ _` mp_tac >> simp[NoAsms] >> strip_tac
     >- (irule for_body_env_consistent_after_pop >> metis_tac[]) >>
     irule for_body_env_extends_consistent_after_pop >> metis_tac[]) >>
  `state_well_typed (es2 with scopes := TL es2.scopes)` by
    (irule scope_bracket_preserves_swt >> metis_tac[]) >>
  drule_then assume_tac (cj 2 eval_outcome_suffix_mutual) >>
  `outcomes_accounts_typed es2.outcomes` by
    (rw[outcomes_accounts_typed_def] >>
     drule_then irule outcome_suffix_EVERY >> gvs[outcomes_accounts_typed_def]) >>
  `IS_SOME es2.outcomes` by
    (irule outcome_suffix_IS_SOME >>
     goal_assum (drule_at (Pat `outcome_suffix _ _`)) >> simp[]) >>
  `popped_keys_indexed es2.scopes` by
    (irule (cj 2 eval_stmts_popped_keys_indexed) >>
     goal_assum (drule_at (Pat `eval_stmts _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `type_stmts _ _ _ = _`)) >>
     simp[runtime_consistent_def, popped_keys_indexed_def, FLOOKUP_UPDATE] >>
     qpat_assum `popped_keys_indexed es.scopes`
       (ACCEPT_TAC o REWRITE_RULE [popped_keys_indexed_def])) >>
  gvs[expr_sim_inv_mods_def, popped_keys_indexed_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED
