(* Linked source typing and readiness at the base/key boundary. *)
Theory bodyFullMappingSource
Ancestors
  bodyFullSubscriptLinkedPre bodyFullPreds bodySimStmtFacts exprSimSource
  exprSimMapDefs exprSimHypsDefs exprBodyPreProps vyperTypeSystem
  vyperEvalOutcomeSuffix vyperTypeEvalSoundness vyperTypeEvalCaseProofs
  vyperTypeExprSoundness vyperPlaceResultTyping
  vyperCallOutcomeStorage vyperTypeInvariants

Theorem mapping_subscript_nested_types:
  expr_map_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  type_place_expr env obj = SOME (HashMapT kt vt) ==>
  arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\ ?ikt ivt. vt = HashMapT ikt ivt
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
