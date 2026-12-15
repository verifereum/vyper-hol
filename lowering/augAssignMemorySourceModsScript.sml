(* The RHS preserves the live path of the captured ordinary memory place. *)
Theory augAssignMemorySourceMods
Ancestors targetRecheckLocal augAssignLinkedLoad bodySimAugPlaceLoad bodySimStmtFacts targetOverlapAccess
  vyperState vyperValue vyperTypeSystem vyperPlaceFrames exprSimHypsDefs
  compileEnv targetPlaceSim stmtSimAugAssignPlaceMemory allocLimits vyperSubscriptOverlap list

Theorem aug_memory_selected_type[local]:
  lookup_scopes id st.scopes = SOME entry /\
  place_type_value cx (MemoryPlace id path) st = (INL ptv,st) ==>
  subscripts_type entry.type path = SOME ptv
Proof
  strip_tac >>
  qpat_x_assum `place_type_value _ _ _ = _` mp_tac >>
  Cases_on `subscripts_type entry.type path` >>
  simp[place_type_value_def,get_scopes_def,bind_def,lift_option_type_def,return_def,raise_def]
QED

Theorem aug_word_type_no_subscript[local]:
  is_word_type ty /\ evaluate_type tenv ty = SOME tv ==>
  !h. subscript_type tv h = NONE
Proof
  Cases_on `ty` >> simp[is_word_type_def] >>
  simp[vyperValueTheory.evaluate_type_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[is_word_type_def] >>
  Cases_on `h` >> simp[subscript_type_def] >>
  rename1 `ValueSubscript v` >> Cases_on `v` >> simp[subscript_type_def]
QED

Theorem augassign_memory_current_source_mods:
  expr_sim_inv_mods mods cenv cx env st /\
  expr_body_pre_mods mods cenv cx env e (st with gas_obs := gs) /\
  target_root bt = NameTarget id /\ ~aug_assign_overlap cenv bt e /\
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL old /\
  place_type_value cx (MemoryPlace id path) st = (INL ptv,st) /\
  bind (eval_expr cx e) (read_result cx) (st with gas_obs := gs) = (INL rhs,ee) ==>
  expr_sim_inv_mods mods cenv cx env ee /\
  ?entry' old'. lookup_scopes id ee.scopes = SOME entry' /\
    evaluate_subscripts entry'.type entry'.value path = INL old'
Proof
  strip_tac >>
  conj_tac
  >- (drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> simp[]) >>
  `lookup_scopes id (st with gas_obs := gs).scopes = SOME entry` by simp[] >>
  Cases_on `path`
  >- (drule_all aug_place_rhs_entry_type >>
      simp[evaluate_subscripts_def] >> metis_tac[]) >>
  drule_all aug_memory_selected_type >> disch_tac >>
  `~var_is_prim_word cenv (LocalRef id)` by
    (Cases_on `cenv.ce_var_type id` >> simp[var_is_prim_word_def,target_place_type_def] >>
     rename1 `cenv.ce_var_type id = SOME root_ty` >>
     `evaluate_type (get_tenv cx) root_ty = SOME entry.type` by
       (drule_all augassign_linked_local_entry >> strip_tac >> simp[]) >>
     strip_tac >>
     drule_all aug_word_type_no_subscript >> disch_tac >> fs[subscripts_type_def]) >>
  `~MEM (WriteAcc (LocalRef id)) (accesses_expr e)` by
    (drule (Q.SPEC `cenv.ce_modules` target_root_local_nonconstant_read) >>
     fs[aug_assign_overlap_def, EXISTS_MEM, expr_accesses_def, MEM_APPEND] >> metis_tac[]) >>
  drule_all (REWRITE_RULE [ETA_AX] aug_place_rhs_memory_entry) >>
  simp[] >> metis_tac[]
QED
