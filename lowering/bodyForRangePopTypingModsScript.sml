(* Source typing for resuming a linked loop after its iteration scope is popped. *)
Theory bodyForRangePopTypingMods
Ancestors
  bodyForPopInvariantMods exprSimHypsDefs vyperEvalPreservesScopes
  vyperInterpreter vyperState finite_map list

val _ = Parse.hide "body";

Theorem range_body_pop_typing_mods:
  expr_sim_inv_mods mods cenv cx env es /\ lookup_scopes id es.scopes = NONE /\
  id NOTIN FDOM env.var_types /\
  evaluate_type (get_tenv cx) fty = SOME tyv /\ value_has_type tyv v /\
  type_stmts (extend_local env id fty F) ret_ty body = SOME env_b /\
  call_evaluation_safe cx (int_calls_stmts body) /\
  eval_stmts cx body
    ((es with scopes :=
       (FEMPTY |+ (id, <|assignable := F; type := tyv; value := v;
                         popped := []|>)) :: es.scopes) with gas_obs := gs) = (raw,pre) /\
  pre.scopes = sc :: rest /\ (raw = INL () \/ raw = INR ContinueException) ==>
  expr_sim_inv_mods mods cenv cx env (pre with scopes := rest) /\
  lookup_scopes id rest = NONE
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >> conj_tac
  >- (qabbrev_tac `binding =
        FEMPTY |+ (id, <|assignable := F; type := tyv; value := v; popped := []|>)` >>
      `((es with scopes := binding :: es.scopes) with gas_obs := gs) =
       (es with gas_obs := gs) with scopes updated_by CONS binding` by
        simp[evaluation_state_component_equality] >>
      `expr_sim_inv_mods mods cenv cx env (es with gas_obs := gs)` by
        simp[expr_sim_inv_mods_gas_obs] >>
      qpat_x_assum `_ with gas_obs := _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
      unabbrev_all_tac >>
      drule_all (REWRITE_RULE [bodyExprPreFactsTheory.scopes_CONS_updated] expr_sim_inv_mods_for_pop) >>
      simp[]) >>
  drule eval_stmts_preserves_scopes_dom >> simp[preserves_scopes_dom_def] >>
  strip_tac >> irule lookup_scopes_none_map_fdom >>
  qexists_tac `es.scopes` >> simp[]
QED
