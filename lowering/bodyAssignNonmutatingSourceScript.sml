(* Source typing and frame facts for a nonmutating assignment-target walk. *)
Theory bodyAssignNonmutatingSource
Ancestors
  targetPureWalkSource targetPureWalkScopes targetIndexPreProjection
  s1PrefixSyntaxCalls exprBodyPreProps exprBodyPreCallSafetyProps
  whitelistCheckerDecls vyperTypeInvariants vyperMachineFrame vyperState
  bodyCopyReadPhysicalTypeMods bodySimStmtFacts loweringPosts finite_map list

Theorem nonmutating_target_source_frame:
  contract_inv mods exps ctx cenv cx /\
  body_const_cells_agree mods cx env mid /\
  target_indices_pre_mods mods cenv cx env bt /\
  expr_sim_inv_mods mods cenv cx env mid /\
  ~expr_can_mutate cenv (target_to_expr bt) /\
  EVERY (source_body_call_supported cx) (int_calls_target bt) /\
  eval_base_place cx bt mid = (INL pv,ee) ==>
  ee = mid with <|gas_obs := ee.gas_obs; outcomes := ee.outcomes;
    requests := ee.requests; logs := ee.logs; storage_trace := ee.storage_trace|>
Proof
  strip_tac >>
  `fn_sigs_live env.fn_sigs cx` by
    (drule expr_sim_inv_mods_env >> simp[env_consistent_def,env_context_consistent_def]) >>
  `EVERY (\c. context_function_live cx c) (int_calls_target bt)` by
    (simp[int_calls_target_indices,EVERY_MEM] >> rpt strip_tac >>
     drule target_indices_pre_mods_index >> disch_then drule_all >>
     disch_then (assume_tac o MATCH_MP expr_body_pre_mods_well_typed) >>
     drule (cj 1 well_typed_int_calls_fn_sigs) >> simp[EVERY_MEM] >>
     strip_tac >>
     qpat_assum `fn_sigs_live _ _` (irule o REWRITE_RULE [fn_sigs_live_def]) >>
     qexists_tac `env.fn_sigs ' c` >> simp[FLOOKUP_DEF]) >>
  `EVERY (\c. source_body_call_supported cx c /\ context_function_live cx c)
      (int_calls_target bt)` by fs[EVERY_MEM] >>
  drule_all_then assume_tac target_walk_source_frame_mods >>
  drule_all_then assume_tac target_walk_scopes >>
  fs[machine_frame_def,evaluation_state_component_equality]
QED

Theorem linked_rhs_read_post_typed:
  expr_body_pre_mods mods ce cx env e es /\
  vyperState$bind (eval_expr cx e) (read_result cx) es = (INL v,es') ==>
  value_runtime_typed env (post_value_type ce e) v
Proof
  strip_tac >> Cases_on `post_value_type ce e = expr_type e`
  >- (drule_all_then mp_tac (CONV_RULE (DEPTH_CONV ETA_CONV) expr_body_pre_eval_mods) >> simp[]) >>
  `post_value_type ce e = lowered_value_type ce e` by
    (`?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv` by
       metis_tac[post_value_type_not_int_call] >>
     gvs[] >> Cases_on `is_word_type ty \/ is_bytestring_type ty` >> gvs[vyperASTTheory.expr_type_def]) >>
  simp[] >> irule copy_read_lowered_type_mods >>
  fs[exprSimHypsDefsTheory.expr_body_pre_mods_def] >>
  qexistsl_tac [`cx`,`es'`,`es`,`mods`] >> simp[]
QED
