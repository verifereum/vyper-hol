(* Physical typing at the successful RHS cut of a linked immutable write. *)
Theory bodyAssignImmutableRhsTyping
Ancestors
  annassignRelayoutSource[qualified]
  bodyCopyReadPhysicalTypeMods bodyFullWordNotSource exprBodyPreProps
  vyperTypeEvalCaseProofs valueTypingMemoryProps vyperTypeArgFits
  typedMemoryCopy loweringPosts vyperTypeSystem exprSimLayoutTransport
  assignRelayoutCaller compileEnv vyperAST immutableAssignRepresentation
  placeMemoryTypeInterfaces arithmetic

Theorem immutable_rhs_linked_cut:
  expr_body_pre_mods mods ce cx env e es /\
  assignable_type env.type_defs (expr_type e) /\
  type_widens_to env.type_defs (expr_type e) ty /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) ==>
  type_widens_to (get_tenv cx) (lowered_value_type ce e) ty /\
  type_widens_to (get_tenv cx) (lowered_value_type ce e) (post_value_type ce e) /\
  (is_word_type ty ==> expr_type e = ty /\ lowered_value_type ce e = ty /\
                      post_value_type ce e = ty) /\
  (post_value_type ce e = lowered_value_type ce e \/
   is_bytestring_type (post_value_type ce e) /\ is_bytestring_type (lowered_value_type ce e)) /\
  ?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv /\
        value_has_type stv v /\ val_wf stv v /\
        0 < type_memory_size stv /\
        (!dtv. evaluate_type (get_tenv cx) ty = SOME dtv ==> 0 < type_memory_size dtv)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env, env_consistent_type_defs_get_tenv] >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule copy_lowered_fits_mods >> qexistsl [`cx`,`env`,`es`,`mods`] >> simp[]) >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e)` by
    (simp[type_widens_to_def] >> metis_tac[assignable_type_well_formed]) >>
  conj_tac >- metis_tac[type_widens_to_trans] >>
  conj_tac
  >- (Cases_on `e` >> simp[post_value_type_def] >>
      rename1 `Call ann tgt args drv` >> Cases_on `tgt` >>
      simp[post_value_type_def] >> gvs[expr_type_def] >> IF_CASES_TAC >> simp[]) >>
  conj_tac >- (strip_tac >> imp_res_tac type_widens_to_word >> simp[]) >>
  qsuff_tac `(post_value_type ce e = lowered_value_type ce e \/
              is_bytestring_type (post_value_type ce e) /\ is_bytestring_type (lowered_value_type ce e)) /\
             ?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv /\
                   value_has_type stv v /\ val_wf stv v`
  >- (disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
      conj_tac >- first_assum ACCEPT_TAC >> qexists `stv` >> simp[] >>
      `?etv. evaluate_type (get_tenv cx) (expr_type e) = SOME etv` by
        metis_tac[bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates,
                  optionTheory.IS_SOME_EXISTS] >>
      `0 < type_slot_size etv` by metis_tac[assignable_type_slot_size_pos] >>
      `0 < type_memory_size etv` by simp[valueEncodingPropsTheory.type_memory_size_slots] >>
      drule_all type_widens_to_zero_memory_size >> strip_tac >>
      `0 < type_memory_size stv` by decide_tac >> simp[] >> rpt strip_tac >>
      `type_widens_to (get_tenv cx) (lowered_value_type ce e) ty` by
        metis_tac[type_widens_to_trans] >>
      drule_all_then mp_tac type_widens_to_zero_memory_size >> simp[]) >>
  Cases_on `is_word_type (expr_type e)`
  >- (`lowered_value_type ce e = expr_type e` by metis_tac[type_widens_to_word] >>
      drule_all_then strip_assume_tac expr_body_pre_mods_word_value >>
      simp[] >> metis_tac[annassignRelayoutSourceTheory.assignable_arg_val_wf]) >>
  drule_all_then strip_assume_tac copy_read_physical_type_gas_obs_mods >>
  simp[] >> metis_tac[annassignRelayoutSourceTheory.assignable_arg_val_wf]
QED
