(* Forced scalar operands in the linked-module body invariant. *)
Theory bodyCalldataSliceSource
Ancestors
  exprSimSource exprBodyPreProps exprSimHypsDefs exprSimDefs gasContext
  vyperTypeEvalSoundness vyperTypeEvalCaseProofs vyperExprNoControl
  exprWordOperand vyperValue vyperInterpreter vyperState vyperTypeExprSoundness
  vyperTypeSystem vyperTypeInvariants finite_map
Libs monadsyntax

Theorem linked_forced_expr_type_sound:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (res,ee) ==>
  no_type_error_result res /\
  (case res of
     INL v => ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
                   value_has_type tv v
   | INR _ => T)
Proof
  strip_tac >>
  `well_typed_expr env e /\ env_consistent env cx (es with gas_obs := gs) /\
   state_well_typed (es with gas_obs := gs) /\ context_well_typed cx /\
   accounts_well_typed (es with gas_obs := gs).accounts /\
   functions_well_typed cx /\ call_evaluation_safe cx (int_calls_expr e)` by
    fs[expr_body_pre_mods_def,expr_sim_inv_mods_def] >>
  drule_at (Pat `bind _ _ _ = _`)
    (CONV_RULE (DEPTH_CONV ETA_CONV) eval_expr_read_type_sound) >>
  disch_then (qspec_then `env` mp_tac) >>
  simp[] >> strip_tac >>
  drule env_consistent_type_defs_get_tenv >> strip_tac >>
  Cases_on `res` >> gvs[value_runtime_typed_def]
QED

Theorem linked_forced_expr_admissible:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >>
  drule_all linked_forced_expr_type_sound >> strip_tac >>
  Cases_on `res` >> gvs[expr_res_ok_def] >> rename1 `INR exc` >>
  `no_control_exc exc` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[NoAsms,bind_def,AllCaseEqs()] >> strip_tac >>
     metis_tac[cj 1 eval_expr_no_control,read_result_no_control]) >>
  Cases_on `exc` >> gvs[no_control_exc_def,no_type_error_result_def] >>
  Cases_on `e'` >> gvs[]
QED

Theorem linked_word_lower_value_fresh:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  !z. op = Var z ==> not_fresh_at sb z
Proof
  strip_tac >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  drule expr_sim_inv_mods_env >> strip_tac >>
  drule env_consistent_type_defs_get_tenv >> strip_tac >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t` by
    (simp[well_formed_type_def] >> metis_tac[env_consistent_var_type_evaluates]) >>
  drule lower_value_word_shape >> disch_then (qspec_then `env` mp_tac) >>
  simp[] >> metis_tac[expr_body_pre_mods_well_typed]
QED
