Theory bodyFullSubscriptLocalViewSource
Ancestors
  exprSimSubscriptArraySource exprBodyPreProps exprBodyPreTypingProps
  exprBodyPreCallSafetyProps exprSimSource vyperTypeEvalStoragePreservation
  vyperTypeEvalCaseProofs vyperPlaceResultTyping vyperTypeCallStackSoundness
  vyperStatePreservation vyperTypeSystem vyperTypeValues vyperTypeInvariants
  exprSimHypsDefs vyperTypeCallGraph vyperState vyperTypeExprSoundness
  bodySimStmtFacts

(* The local view uses only source typing of the base, not the base's
   allocation precondition. Popped keys are preserved at both cuts. *)
Theorem subscript_local_view_source:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs1) = (INL (PlaceR p),mid) /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs2) = (INL key,fin) ==>
  expr_sim_inv_mods mods ce cx env mid /\ popped_keys_indexed fin.scopes /\
  ?tv. evaluate_type (get_tenv cx) (expr_type obj) = SOME tv /\
       runtime_place_typed cx mid p tv
Proof
  strip_tac >>
  `expr_sim_inv_mods mods ce cx env (es with gas_obs := gs1)` by
    (simp[] >> metis_tac[expr_body_pre_mods_inv]) >>
  `expr_body_pre_mods mods ce cx env (Subscript ann obj idx) (es with gas_obs := gs1)` by
    fs[expr_body_pre_mods_def] >>
  drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  `env_consistent env cx (es with gas_obs := gs1)` by metis_tac[expr_sim_inv_mods_env] >>
  `env.type_defs = get_tenv cx` by metis_tac[env_consistent_type_defs_get_tenv] >>
  `well_typed_expr env obj` by
    (qpat_assum `well_typed_expr env (Subscript _ _ _)` mp_tac >>
     simp[NoAsms, Once well_typed_expr_def] >> strip_tac >>
     drule type_place_expr_vtype_annotation >> simp[] >>
     Cases_on `vt` >> gvs[vtype_annotation_ok_def] >>
     strip_tac >> gvs[] >> irule type_place_expr_context_value_typed >>
     conj_tac >- (qexists `ArrayT et bd` >> simp[]) >>
     qexists `cx` >> fs[env_consistent_def]) >>
  `call_evaluation_safe cx (int_calls_expr obj)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (Subscript _ _ _) (es with gas_obs := gs1)`
       (mp_tac o MATCH_MP expr_body_pre_mods_call_evaluation_safe) >>
     simp[int_calls_expr_def] >> metis_tac[call_evaluation_safe_append_left]) >>
  conj_tac
  >- (irule expr_sim_inv_mods_eval_result >> qexists_tac `obj` >>
      qexistsl [`es with gas_obs := gs1`,`INL (PlaceR p)`] >> simp[]) >>
  drule_all_then strip_assume_tac eval_expr_success_storage_facts >>
  conj_tac
  >- (`popped_keys_indexed mid.scopes` by
        (irule eval_expr_popped_keys_indexed >> goal_assum (drule_at Any) >>
         fs[expr_sim_inv_mods_def]) >>
      qpat_assum `bind _ _ _ = _` (mp_then Any mp_tac bind_split) >>
      simp[sumTheory.sum_distinct] >> strip_tac >>
      drule read_result_state >> disch_then (SUBST_ALL_TAC o SYM) >>
      irule eval_expr_popped_keys_indexed >> goal_assum (drule_at Any) >>
      fs[runtime_consistent_def]) >>
  qpat_x_assum `eval_result_typed _ _ _` mp_tac >>
  simp[]
QED
