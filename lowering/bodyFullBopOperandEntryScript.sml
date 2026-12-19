Theory bodyFullBopOperandEntry
Ancestors
  bodyFullPredsMods bodyFullPostsMods bodySimStmtFacts exprBodyPreCallSafetyProps
  exprBodyPreProps exprSimSource exprSimHypsDefs gasContext vyperTypeSoundness
  vyperExprNoControl vyperTypeSystem vyperTypeCallStackSoundness supportedExprTraverse
  allocLimits vyperAST vyperState exprSimDefs vyperTypeCallGraph
  bodyFullPreds bodyInvSplit bodyFullShadowBodyInv bodySimFull
  vyperTypeInvariants vyperTypeExprSoundness vyperTypeEvalSoundness list

Theorem bop_operand_pre_mods:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es ==>
  expr_body_pre_mods mods cenv cx env e1 es /\
  !mid. expr_sim_inv_mods mods cenv cx env mid ==>
        expr_body_pre_mods mods cenv cx env e2 mid
Proof
  simp[expr_body_pre_mods_def, well_typed_expr_def, well_typed_builtin_app_def,
       int_calls_expr_def, byte_widths_expr_def, alloc_limits_expr_def,
       expr_has_evm_run_def, supported_expr_exists_def, expr_evm_run_root_def,
       EVERY_APPEND] >>
  metis_tac[call_evaluation_safe_append_left, call_evaluation_safe_append_right]
QED

Theorem bop_operand_sim_full_mods:
  body_expr_full_ok_mods mods exps cx e /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods src tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env e es ==>
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es
Proof
  strip_tac >> rewrite_tac[GSYM expr_sim_full_mods_widened] >>
  qpat_x_assum `body_expr_full_ok_mods _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [body_expr_full_ok_mods_def]) >>
  metis_tac[]
QED

Theorem expr_body_pre_mods_value_admissible:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >> Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `INR exc` >>
  `no_type_error_result (INR exc : value + vyperState$exception)` by
    (drule_at (Pat `bind _ _ _ = _`) (SRULE [SF ETA_ss] eval_expr_read_type_sound) >>
     disch_then (qspec_then `env` mp_tac) >>
     (impl_tac >- fs[expr_body_pre_mods_def, expr_sim_inv_mods_def]) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `no_control_exc exc` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >> simp[NoAsms, bind_def, AllCaseEqs()] >>
     strip_tac >> metis_tac[cj 1 eval_expr_no_control, read_result_no_control]) >>
  Cases_on `exc` >> gvs[no_control_exc_def, no_type_error_result_def, expr_res_ok_def] >>
  Cases_on `e'` >> gvs[]
QED

Theorem bop_second_operand_source_mods:
  body_exprs_full_ok_mods mods exps cx [e1;e2] /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env e1 (es with gas_obs := obs) /\
  (!mid. expr_sim_inv_mods mods cenv cx env mid ==>
         expr_body_pre_mods mods cenv cx env e2 mid) /\
  bind (eval_expr cx e1) (read_result cx) (es with gas_obs := obs) = (INL v,mid) ==>
  body_expr_full_ok_mods mods exps cx e2 /\
  body_const_cells_agree mods cx env mid /\
  expr_body_pre_mods mods cenv cx env e2 mid
Proof
  strip_tac >> conj_tac
  >- (qpat_x_assum `body_exprs_full_ok_mods _ _ _ _` mp_tac >>
      simp[body_exprs_full_ok_mods_def] >> strip_tac >> first_x_assum irule >>
      qpat_x_assum `bind _ _ _ = _` mp_tac >>
      simp[bind_def, AllCaseEqs()] >> metis_tac[]) >>
  conj_tac
  >- (irule body_const_cells_agree_expr_read >>
      qpat_assum `bind _ _ _ = _` (irule_at Any) >>
      fs[expr_body_pre_mods_def]) >>
  first_x_assum irule >>
  drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) >> simp[]
QED
