Theory bodyAttributeValueTyping
Ancestors
  exprBodyPreProps exprSimHyps loweringPosts typedMemoryCopy
  logArgumentTypeEval vyperTypeEvalCaseProofs vyperTypeEvalSoundness vyperTypeExprSoundness
  vyperTypeSystem vyperTypeInvariants exprSimHypsDefs vyperState
  vyperAST vyperInterpreter vyperTyping compileEnv valueEncoding allocLimits

Theorem attribute_value_read_typed_mods[local]:
  expr_body_pre_mods mods ce cx env (Attribute ann e id) es /\
  evaluate_type (get_tenv cx) ann = SOME rt /\
  eval_expr cx (Attribute ann e id) (es with gas_obs := gs) = (INL tv,ee) /\
  read_result cx tv ee = (INL v,ee) ==>
  value_has_type rt v
Proof
  strip_tac >>
  `bind (eval_expr cx (Attribute ann e id)) (read_result cx)
        (es with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
  drule_at (Pat `bind _ _ _ = _`) (REWRITE_RULE [ETA_AX] eval_expr_read_type_sound) >>
  disch_then (qspec_then `env` mp_tac) >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
  simp[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  rpt strip_tac >>
  `env.type_defs = get_tenv cx` by metis_tac[env_consistent_type_defs_get_tenv] >>
  qpat_x_assum `value_runtime_typed _ _ _` mp_tac >>
  simp[value_runtime_typed_def, expr_type_def]
QED

Theorem attribute_value_of_vv_typing_mods:
  expr_body_pre_mods mods ce cx env (Attribute ann e id) es ==>
  (?rt. evaluate_type (get_tenv cx) ann = SOME rt /\
        !gs tv ee v. eval_expr cx (Attribute ann e id) (es with gas_obs := gs) = (INL tv,ee) /\
          read_result cx tv ee = (INL v,ee) ==> value_has_type rt v) /\
  (!rt. evaluate_type (get_tenv cx) ann = SOME rt /\ ~is_word_type ann ==>
        type_memory_bytes ce ann = type_memory_size rt /\ type_memory_size rt < 2 ** 64)
Proof
  strip_tac >> conj_tac
  >- (drule_then assume_tac expr_body_pre_mods_well_typed >>
      drule_then assume_tac expr_body_pre_mods_inv >>
      drule_then assume_tac expr_sim_inv_mods_env >>
      `env.type_defs = get_tenv cx` by metis_tac[env_consistent_type_defs_get_tenv] >>
      drule_all checked_expr_type_well_formed >>
      simp[well_formed_type_def, expr_type_def, optionTheory.IS_SOME_EXISTS] >>
      disch_then (qx_choose_then `rt` assume_tac) >>
      qexists_tac `rt` >> simp[] >> rpt strip_tac >>
      irule attribute_value_read_typed_mods >> goal_assum (drule_at Any) >> metis_tac[]) >>
  rpt strip_tac >>
  `type_memory_bytes ce ann = type_memory_size rt` by
    (irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
     qpat_assum `expr_body_pre_mods _ _ _ _ _ _`
       (mp_tac o MATCH_MP expr_body_pre_mods_inv) >>
     simp[expr_sim_inv_mods_def] >> rpt strip_tac >>
     qpat_x_assum `!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==> _`
       (drule_then strip_assume_tac) >> simp[]) >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
  simp[expr_body_pre_mods_def] >> strip_tac >>
  drule alloc_limits_expr_type_alloc_ok >> simp[expr_type_def, type_alloc_ok_def]
QED
