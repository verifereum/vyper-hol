(* Source typing and readiness at a linked mapping subscript. *)
Theory bodyFullSubscriptMapSource
Ancestors
  exprSimSubscriptMap exprSimMapDefs exprSimHypsDefs exprBodyPreProps exprSimSource
  placeTypingProps exprLowering vyperTypeSystem vyperTypeExprResult
  vyperTypeEvalSoundness vyperTypeInvariants vyperTypeCallStackSoundness
  vyperEvalOutcomeSuffix vyperPlaceResultTyping vyperInterpreter vyperState

Theorem expr_map_pre_mods_checked_type:
  expr_map_pre_mods mods cenv cx env obj es /\
  place_type cenv obj = MapPT kt vt ==>
  type_place_expr env obj = SOME (HashMapT kt vt)
Proof
  strip_tac >>
  `place_map_tables_agree_on_defined cenv env /\
   ?bkt bvt. type_place_expr env obj = SOME (HashMapT bkt bvt)` by
    fs[expr_map_pre_mods_def, expr_sim_inv_mods_def] >>
  drule_all place_type_checked_place_on_defined >>
  simp[value_type_place_def] >> strip_tac >> gvs[]
QED

Theorem expr_map_pre_mods_eval_result:
  expr_map_pre_mods mods cenv cx env e es /\ eval_expr cx e es = (res, es') ==>
  expr_sim_inv_mods mods cenv cx env es' /\
  !vt tv. type_place_expr env e = SOME vt /\ res = INL tv ==>
          eval_result_typed (env,cx,es') tv vt
Proof
  strip_tac >>
  `IS_SOME es'.outcomes` by
    (irule eval_expr_outcomes_some >> goal_assum (drule_at Any) >>
     fs[expr_map_pre_mods_def, expr_sim_inv_mods_def]) >>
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
     drule_then irule outcome_suffix_EVERY >> gvs[outcomes_accounts_typed_def]) >>
  rename1 `type_place_expr env e = SOME (HashMapT kt vty)` >>
  qpat_x_assum `!vt. type_place_expr env e = SOME vt ==> _`
    (qspec_then `HashMapT kt vty` mp_tac) >>
  simp[] >> Cases_on `res` >> gvs[] >> metis_tac[]
QED

Theorem mapping_leaf_key_type:
  well_typed_expr env (Subscript ann obj idx) /\
  type_place_expr env obj = SOME (HashMapT kt vt) ==>
  arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\ vt = Type ann /\
  IS_SOME (evaluate_type env.type_defs ann)
Proof
  strip_tac >>
  `~well_typed_expr env obj` by
    metis_tac[well_typed_expr_not_hashmap_place] >>
  qpat_x_assum `well_typed_expr env (Subscript ann obj idx)` mp_tac >>
  simp[cj 7 well_typed_expr_def, subscript_vtype_def, well_formed_type_def] >>
  metis_tac[]
QED

Theorem expr_map_pre_mods_gas_obs[simp]:
  expr_map_pre_mods mods cenv cx env e (es with gas_obs := gs) <=>
  expr_map_pre_mods mods cenv cx env e es
Proof
  simp[expr_map_pre_mods_def]
QED

Theorem mapping_base_endpoint_types:
  expr_map_pre_mods mods cenv cx env e es /\
  type_place_expr env e = SOME (HashMapT kt vt) /\
  eval_expr cx e (es with gas_obs := gs) = (INL (HashMapRef tr slot kt' vt'),em) ==>
  kt' = kt /\ vt' = vt
Proof
  strip_tac >>
  `expr_map_pre_mods mods cenv cx env e (es with gas_obs := gs)` by simp[] >>
  drule_all expr_map_pre_mods_eval_result >> strip_tac >>
  first_x_assum (qspec_then `HashMapT kt vt` mp_tac) >>
  simp[eval_result_typed_mapping]
QED
