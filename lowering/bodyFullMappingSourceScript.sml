(* Linked source typing and readiness at the base/key boundary. *)
Theory bodyFullMappingSource
Ancestors
  bodyFullSubscriptLinkedPre bodyFullPreds bodySimStmtFacts exprSimSource
  exprSimMapDefs exprSimHypsDefs exprBodyPreProps vyperTypeSystem
  vyperEvalOutcomeSuffix vyperTypeEvalSoundness vyperTypeEvalCaseProofs
  vyperTypeExprSoundness vyperPlaceResultTyping
  vyperCallOutcomeStorage vyperTypeInvariants

Theorem expr_map_pre_mods_eval_result:
  expr_map_pre_mods mods cenv cx env e es /\ eval_expr cx e es = (res,es') ==>
  expr_sim_inv_mods mods cenv cx env es' /\
  !vt tv. type_place_expr env e = SOME vt /\ res = INL tv ==>
          eval_result_typed (env,cx,es') tv vt
Proof
  strip_tac >>
  `IS_SOME es'.outcomes` by
    (irule eval_expr_outcomes_some >>
     gvs[expr_map_pre_mods_def, expr_sim_inv_mods_def] >> metis_tac[]) >>
  qpat_x_assum `expr_map_pre_mods _ _ _ _ _ _` mp_tac >>
  simp[expr_map_pre_mods_def, expr_sim_inv_mods_def] >> strip_tac >>
  drule_all eval_expr_popped_keys_indexed >> strip_tac >>
  qspecl_then [`cx`, `e`] (mp_tac o CONJUNCT1)
    (cj 5 eval_scc_type_sound_mutual) >>
  disch_then (qspecl_then [`env`, `es`, `res`, `es'`] mp_tac) >>
  (impl_tac >- gvs[]) >> strip_tac >>
  `outcomes_accounts_typed es'.outcomes` by
    (rw[outcomes_accounts_typed_def] >>
     drule (cj 5 eval_outcome_suffix_mutual) >> strip_tac >>
     drule_then irule outcome_suffix_EVERY >>
     gvs[outcomes_accounts_typed_def]) >>
  rename1 `type_place_expr env e = SOME (HashMapT kt vty)` >>
  qpat_x_assum `!vt. type_place_expr env e = SOME vt ==> _`
    (qspec_then `HashMapT kt vty` mp_tac) >>
  simp[] >> Cases_on `res` >> gvs[] >> metis_tac[]
QED

Theorem mapping_index_value_type_mods:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,es') ==>
  ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v
Proof
  strip_tac >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> strip_tac >>
  drule expr_sim_inv_mods_env >>
  disch_then (assume_tac o MATCH_MP env_consistent_type_defs_get_tenv) >>
  gvs[value_runtime_typed_def]
QED

Theorem mapping_subscript_nested_types:
  expr_map_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  type_place_expr env obj = SOME (HashMapT kt vt) ==>
  expr_type idx = kt /\ hashmap_key_type kt /\ ?ikt ivt. vt = HashMapT ikt ivt
Proof
  strip_tac >>
  qpat_x_assum `expr_map_pre_mods _ _ _ _ _ _` mp_tac >>
  simp[expr_map_pre_mods_def, Once well_typed_expr_def, subscript_vtype_def,
       AllCaseEqs()] >> metis_tac[]
QED

Theorem expr_map_pre_mods_gas_obs[simp]:
  expr_map_pre_mods mods cenv cx env e (es with gas_obs := gs) <=>
  expr_map_pre_mods mods cenv cx env e es
Proof
  simp[expr_map_pre_mods_def]
QED
