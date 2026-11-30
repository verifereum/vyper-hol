(* Linked readiness at the two operands of a no-copy array subscript. *)
Theory bodyFullSubscriptBindSource
Ancestors
  bodyFullSubscriptSlotSource bodySimStmtFacts exprBodyPreProps
  exprSimHypsDefs exprSimSubscriptArraySource vyperTypeSystem
  vyperTypeCallStackSoundness vyperTypeCallGraph allocLimits supportedExprTraverse list
  gasContext exprSimDefs vyperExprNoControl vyperTypeEvalSoundness
  vyperTypeEvalCaseProofs vyperTypeExprSoundness vyperTypeInvariants

Theorem linked_array_subscript_nonslot_pre:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\ ~array_slot_base cenv obj ==>
  expr_body_pre_mods mods cenv cx env obj es
Proof
  strip_tac >> drule_all linked_array_subscript_base_typed >> strip_tac >>
  gvs[expr_body_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
      Once supported_expr_exists_def] >>
  metis_tac[supported_expr_exists_def]
QED

Theorem linked_subscript_base_nonconstant:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es ==>
  ~const_name_root_mods mods obj
Proof
  simp[expr_body_pre_mods_def, Once supported_expr_exists_def] >>
  strip_tac >> Cases_on `obj` >> gvs[Once supported_expr_exists_def]
QED

Theorem linked_array_subscript_index_after_base:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs) = (INL raw,mid) ==>
  expr_body_pre_mods mods cenv cx env idx mid
Proof
  strip_tac >> drule_all linked_array_subscript_base_typed >> strip_tac >>
  `expr_sim_inv_mods mods cenv cx env mid` by
    (irule expr_sim_inv_mods_eval_result >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >>
     simp[] >> metis_tac[expr_body_pre_mods_inv]) >>
  `well_typed_expr env idx` by
    (drule expr_body_pre_mods_well_typed >> simp[Once well_typed_expr_def]) >>
  gvs[expr_body_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
      Once supported_expr_exists_def] >>
  metis_tac[supported_expr_exists_def, call_evaluation_safe_append_right]
QED

Theorem linked_array_subscript_base_admissible:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd ==>
  gas_admissible (eval_expr cx obj) expr_vv_res_ok es
Proof
  strip_tac >> drule_all linked_array_subscript_base_typed >> strip_tac >>
  rw[gas_admissible_def] >>
  qspecl_then [`cx`,`obj`] (mp_tac o CONJUNCT1)
    (cj 5 eval_scc_type_sound_mutual) >>
  disch_then (qspecl_then [`env`,`es with gas_obs := gs`,`res`,`ee`] mp_tac) >>
  impl_tac >- gvs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  Cases_on `res` >> simp[expr_vv_res_ok_def] >> strip_tac
  >- (rename1 `eval_result_typed _ raw _` >>
      Cases_on `raw` >> gvs[eval_result_typed_def]) >>
  drule (cj 1 eval_expr_no_control) >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[no_control_exc_def, no_type_error_result_def] >>
  rename1 `Error err` >> Cases_on `err` >> gvs[]
QED
