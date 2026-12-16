Theory intCallAfterDefaultsFrame
Ancestors bodyIntCallDefaultStageFrameMods stateRelProj sourceLogFrames
  vyperFiniteStoragePreservation exprLowering exprLoweringProps
  loweringStateRelDefs loweringPosts bodyPtrDefs vyperTypeEvalProofs

Theorem intcall_defaults_stmt_state_rel:
  ALOOKUP ce.ce_modules ce.ce_module = SOME tops /\
  stmt_state_rel H ctx func (cenv_without_defaults (ce with ce_module := src) tag)
    (cx with stk updated_by f) es s ==>
  stmt_state_rel H ctx func ce cx es s
Proof
  strip_tac >>
  qpat_x_assum `stmt_state_rel _ _ _ _ _ _ _` mp_tac >>
  simp[stmt_state_rel_def, state_rel_def, accounts_rel_def, storage_vars_rel_def,
       transient_vars_rel_def, immutable_alloca_sep_def, immutable_decl_sep_alt,
       local_region_def, local_ptrs_rel_def, immutable_base_zero_def,
       immutables_rel_def, logs_rel_eq, get_module_code_stk_irrelevant,
       get_tenv_stk_irrelevant, vyperTypeInvariantsTheory.lookup_var_slot_from_layout_context,
       cenv_without_defaults_def] >>
  strip_tac >>
  qpat_assum `!src' tops'. ALOOKUP ce.ce_modules src' = SOME tops' ==> _`
    (qspecl_then [`ce.ce_module`,`tops`] mp_tac) >>
  asm_rewrite_tac[] >> metis_tac[]
QED
