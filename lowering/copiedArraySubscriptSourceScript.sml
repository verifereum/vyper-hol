(* Source preconditions on either side of a copied array's base evaluation. *)
Theory copiedArraySubscriptSource
Ancestors
  bodyFullSubscriptSlotSource exprSimSubscriptMap bodySimStmtFacts
  bodyFullPreds exprBodyPreProps exprSimHypsDefs
  exprSimSubscriptArraySource vyperTypeCallGraph
  vyperTypeCallStackSoundness vyperTypeSystem supportedExprTraverse allocLimits list

Theorem copied_array_subscript_base_pre_mods:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\ copies_subscript_base ce obj idx ==>
  expr_body_pre_mods mods ce cx env obj es
Proof
  strip_tac >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  `ALL_DISTINCT (MAP FST ce.ce_modules)` by
    fs[expr_body_pre_mods_def, expr_sim_inv_mods_def, bare_globals_layout_def] >>
  drule_all_then assume_tac copies_subscript_base_not_array_slot_base >>
  gvs[expr_body_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
      Once supported_expr_exists_def] >>
  metis_tac[supported_expr_exists_def]
QED

Theorem copied_array_subscript_index_pre_mods:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\ body_const_cells_agree mods cx env es /\
  eval_expr cx obj (es with gas_obs := gs) = (INL raw,mid) ==>
  expr_body_pre_mods mods ce cx env idx mid /\ body_const_cells_agree mods cx env mid
Proof
  strip_tac >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  `expr_sim_inv_mods mods ce cx env (es with gas_obs := gs)` by
    (simp[] >> drule expr_body_pre_mods_inv >> simp[]) >>
  `body_const_cells_agree mods cx env (es with gas_obs := gs)` by simp[] >>
  conj_tac
  >- (`expr_sim_inv_mods mods ce cx env mid` by
        (drule_all expr_sim_inv_mods_eval_result >> simp[]) >>
      irule expr_subscript_pre_index_mods >> simp[] >>
      qexistsl_tac [`ann`,`es`,`obj`] >> simp[]) >>
  irule body_const_cells_agree_expr >>
  goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >> simp[]
QED
