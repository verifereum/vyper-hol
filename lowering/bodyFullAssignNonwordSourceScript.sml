(* Physical source resources at the entry to a nonword immutable store. *)
Theory bodyFullAssignNonwordSource
Ancestors
  valueInfMemory[qualified]
  bodyCopyReadPhysicalTypeMods exprValAtBytestringRetag exprBodyPreProps
  bodyFullBopRestWordSource immutableAssignRepresentation placeMemoryTypeInterfaces
  assignBasePtrBoundary valueTypingMemoryProps typedMemoryCopy exprSimLayoutTransport
  option finite_map words arithmetic bodyPtrDefs loweringPosts
  exprSimHypsDefs vyperTypeEvalCaseProofs vyperTypeSystem vyperTypeArgFits
  vyperTypeInvariants vyperTypeEnv vyperTypeExprSoundness vyperAST
  venomState vyperState exprLowering valueCopyBytes assignRelayoutCaller

Theorem assign_nonword_physical_source:
  ~is_word_type ity /\
  assignable_type env.type_defs (expr_type e) /\
  type_widens_to env.type_defs (expr_type e) ity /\
  expr_body_pre_mods mods ce cx env e es /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) /\
  expr_post (H:(bool # bytes32 # type_value) list # num list)
    ctx func ce cx e es sa su s0 ee v op z /\
  ptr_val_ok cx (post_value_type ce e) v op G tn z /\
  (~is_word_type (post_value_type ce e) ==> ptr_buf_ok ce e op G z) ==>
  ?itv stv p (w:bytes32).
    evaluate_type (get_tenv cx) ity = SOME itv /\
    evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv /\
    type_widens_to (get_tenv cx) (lowered_value_type ce e) ity /\
    ~is_word_type (lowered_value_type ce e) /\
    value_has_type stv v /\ val_wf stv v /\
    type_memory_bytes ce ity = type_memory_size itv /\
    0 < type_memory_size itv /\
    type_memory_bytes ce (lowered_value_type ce e) = type_memory_size stv /\
    0 < type_memory_size stv /\
    op = Var p /\ lookup_var p z = SOME w /\
    ptr_covers G tn p z (type_memory_size stv) /\
    (!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
           val_in_memory stv v (w2n w) mem) /\
    expr_val_at ce cx (lowered_value_type ce e) sa su ee v op z
Proof
  strip_tac >>
  `expr_sim_inv_mods mods ce cx env es` by (drule expr_body_pre_mods_inv >> simp[]) >>
  `well_typed_expr env e` by (drule expr_body_pre_mods_well_typed >> simp[]) >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >> metis_tac[env_consistent_type_defs_get_tenv]) >>
  `~is_word_type (expr_type e)` by metis_tac[return_source_word_widens_eq] >>
  drule_all_then (map_every assume_tac o CONJUNCTS) copy_read_physical_type_gas_obs_mods >>
  pop_assum (qx_choosel_then [`pt`,`rt`] strip_assume_tac) >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule copy_lowered_fits_mods >> qexistsl [`cx`,`env`,`es`,`mods`] >> simp[]) >>
  `~is_word_type (lowered_value_type ce e)` by metis_tac[compatible_word_type] >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e)` by
    (simp[type_widens_to_def] >> metis_tac[assignable_type_well_formed]) >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) ity` by
    metis_tac[type_widens_to_trans] >>
  drule_all_then (qx_choose_then `itv` strip_assume_tac) type_widens_to_value_has_type >>
  `?etv. evaluate_type (get_tenv cx) (expr_type e) = SOME etv` by
    metis_tac[expr_body_pre_mods_type_evaluates, IS_SOME_EXISTS] >>
  `0 < type_memory_size etv /\ 0 < type_memory_size itv` by
    (irule immutable_assign_widened_memory_positive >>
     qexistsl [`ity`,`expr_type e`,`get_tenv cx`] >> fs[]) >>
  `0 < type_memory_size rt` by
    (drule_all type_widens_to_zero_memory_size >> decide_tac) >>
  `type_memory_bytes ce ity = type_memory_size itv` by
    (irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
     qpat_assum `expr_sim_inv_mods mods ce cx env es`
       (strip_assume_tac o REWRITE_RULE[expr_sim_inv_mods_def]) >>
     simp[] >> rpt strip_tac >>
     qpat_assum `!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==> _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `expr_val_at ce cx (post_value_type ce e) sa su ee v op z` by fs[expr_post_def] >>
  `expr_val_at ce cx (lowered_value_type ce e) sa su ee v op z` by
    (Cases_on `post_value_type ce e = lowered_value_type ce e` >- fs[] >>
     irule expr_val_at_bytestring_retag >> fs[] >>
     qexistsl [`post_value_type ce e`,`pt`] >> simp[]) >>
  `?w. eval_operand op z = SOME w` by
    (qpat_assum `expr_val_at ce cx (lowered_value_type ce e) _ _ _ _ _ _`
       (qspec_then `rt` mp_tac o REWRITE_RULE[expr_val_at_def]) >>
     simp[] >> metis_tac[]) >>
  `!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
         val_in_memory pt v (w2n w) mem` by fs[ptr_val_ok_def, ptr_mem_ok_def] >>
  `!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
         val_in_memory rt v (w2n w) mem` by
    (Cases_on `post_value_type ce e = lowered_value_type ce e` >- gvs[] >>
     rpt strip_tac >> irule bytestring_val_in_memory_transfer >> fs[] >>
     qexistsl [`post_value_type ce e`,`lowered_value_type ce e`,`get_tenv cx`,`pt`] >> fs[]) >>
  `op_taint tn op = {}` by fs[ptr_val_ok_def] >>
  `?p. op = Var p /\ ptr_covers G tn p z (type_memory_size rt)` by
    (irule ptr_buf_ok_read_covers >> simp[] >> qexistsl [`ce`,`e`] >> simp[]) >>
  `lookup_var p z = SOME w` by fs[eval_operand_def] >>
  qexistsl [`itv`,`rt`,`p`,`w`] >> simp[] >>
  irule (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >> simp[] >> qexistsl_tac [`z.vs_memory`,`w2n w`] >> simp[mem_agree_outside_def]
QED
