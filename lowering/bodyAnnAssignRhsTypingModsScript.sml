Theory bodyAnnAssignRhsTypingMods
Ancestors
  aggregateEvaluatedLayout bodyCopyReadPhysicalTypeMods bodyCopyAtomicRhsTypeMods
  exprBodyPreProps exprSimHyps exprSimHypsDefs internalReturnMemoryMem
  logArgumentTypeEval vyperTypeEvalSoundness vyperTypeEvalCaseProofs
  vyperTypeEvalProofs vyperTypeExprSoundness vyperTypeInvariants vyperTypeSystem
  vyperTypeArgFits vyperAST vyperValue vyperState allocLimits loweringPosts exprLowering finite_map

Theorem annassign_rhs_post_type_mods:
  expr_body_pre_mods mods ce cx env e es ==>
  ?rt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME rt /\
    (~is_word_type (post_value_type ce e) ==>
      type_memory_bytes ce (post_value_type ce e) = type_memory_size rt /\
      type_memory_size rt < 2 ** 64)
Proof
  strip_tac >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  drule expr_sim_inv_mods_env >> strip_tac >>
  drule_then assume_tac env_consistent_type_defs_get_tenv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `?dt. evaluate_type (get_tenv cx) (expr_type e) = SOME dt` by
    (drule_all checked_expr_type_well_formed >>
     simp[well_formed_type_def,optionTheory.IS_SOME_EXISTS]) >>
  `?rt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME rt` by
    suspend "evaluates" >>
  qexists_tac `rt` >> simp[] >> strip_tac >>
  `arg_type_fits (post_value_type ce e) (expr_type e)` by
    (Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
     >- (gvs[] >> simp[post_value_type_def] >> IF_CASES_TAC
         >- simp[expr_type_def] >>
         irule copy_lowered_fits_mods >> simp[] >>
         qexistsl_tac [`cx`,`env`,`es`,`mods`] >> simp[]) >>
     `post_value_type ce e = expr_type e` by metis_tac[post_value_type_not_int_call] >>
     simp[]) >>
  `type_alloc_ok ce (expr_type e)` by
    (irule alloc_limits_expr_type_alloc_ok >> fs[expr_body_pre_mods_def]) >>
  `~is_word_type (expr_type e)` by metis_tac[arg_type_fits_word_type] >>
  `type_memory_bytes ce (expr_type e) = type_memory_size dt` by
    (drule_then strip_assume_tac expr_sim_inv_mods_memory_layout >> simp[]) >>
  `type_memory_size rt <= type_memory_size dt` by
    (irule (cj 1 arg_fits_evaluated_memory_size) >>
     qexistsl_tac [`post_value_type ce e`,`get_tenv cx`,`expr_type e`] >> simp[]) >>
  drule_then strip_assume_tac expr_sim_inv_mods_memory_layout >>
  gvs[type_alloc_ok_def]
QED

Resume annassign_rhs_post_type_mods[evaluates]:
  Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- (gvs[expr_type_def] >> simp[post_value_type_def] >> IF_CASES_TAC
      >- simp[] >>
      rename1 `IntCall abstract fid` >> PairCases_on `fid` >>
      `?sg. FLOOKUP env.fn_sigs (fid0,fid1) = SOME sg` by
        fs[Once well_typed_expr_def] >>
      drule_all expr_sim_inv_mods_return_type >>
      simp[lowered_value_type_def] >> disch_then SUBST1_TAC >>
      `fn_sigs_consistent env.fn_sigs cx /\ functions_well_typed cx` by
        fs[env_consistent_def,env_context_consistent_def,expr_sim_inv_mods_def] >>
      qpat_x_assum `fn_sigs_consistent _ _` mp_tac >>
      simp[fn_sigs_consistent_def] >> disch_then drule >> strip_tac >>
      `IS_SOME (FLOOKUP env.fn_sigs (fid0,fid1))` by simp[] >>
      drule_all callable_body_typing_from_env_consistent >> simp[] >> metis_tac[]) >>
  metis_tac[post_value_type_not_int_call]
QED

Finalise annassign_rhs_post_type_mods

Theorem annassign_rhs_read_type_mods:
  expr_body_pre_mods mods ce cx env e es /\
  vyperState$bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,mid) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME rt ==>
  value_has_type rt v
Proof
  strip_tac >>
  `(expr_body_pre_mods mods ce cx env e (es with gas_obs := gs) <=>
    expr_body_pre_mods mods ce cx env e es)` by
    simp_tac (srw_ss()) [expr_body_pre_mods_def,expr_sim_inv_mods_def] >>
  `expr_body_pre_mods mods ce cx env e (es with gas_obs := gs)` by simp[] >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ _ es` kall_tac >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  drule expr_sim_inv_mods_env >> strip_tac >>
  drule_then assume_tac env_consistent_type_defs_get_tenv >>
  `value_runtime_typed env (post_value_type ce e) v` suffices_by
    fs[value_runtime_typed_def] >>
  Cases_on `post_value_type ce e = expr_type e`
  >- (simp[] >>
      drule_at (Pat `vyperState$bind _ _ _ = _`) (REWRITE_RULE [ETA_AX] eval_expr_read_type_sound) >>
      disch_then (qspec_then `env` mp_tac) >>
      fs[expr_body_pre_mods_def,expr_sim_inv_mods_def]) >>
  `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv` by
    metis_tac[post_value_type_not_int_call] >>
  gvs[] >>
  `~(is_word_type ty \/ is_bytestring_type ty)` by
    (strip_tac >> gvs[expr_type_def]) >>
  simp[] >> irule (REWRITE_RULE [ETA_AX] copy_intcall_read_lowered_mods) >>
  conj_tac >- metis_tac[expr_body_pre_mods_well_typed] >>
  qexistsl_tac [`cx`,`es with gas_obs := gs`,`mid`,`mods`] >> simp[]
QED
