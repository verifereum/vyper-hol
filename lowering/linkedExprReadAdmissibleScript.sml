(* Admissibility of forcing an expression under the linked source precondition. *)
Theory linkedExprReadAdmissible
Ancestors
  exprSimSource exprSimHypsDefs exprSimDefs gasContext vyperTypeEvalSoundness
  vyperExprNoControl vyperState vyperInterpreter vyperTypeInvariants vyperTypeExprSoundness

Theorem linked_expr_read_admissible:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >> Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `INR exc` >>
  `no_type_error_result (INR exc)` by
    (drule_at (Pat `bind _ _ _ = _`) (REWRITE_RULE [ETA_AX] eval_expr_read_type_sound) >>
     disch_then (qspec_then `env` mp_tac) >>
     gvs[expr_body_pre_mods_def, expr_sim_inv_mods_def, no_type_error_result_def]) >>
  `no_control_exc exc` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[NoAsms, bind_def, AllCaseEqs()] >> strip_tac >>
     metis_tac[cj 1 eval_expr_no_control, read_result_no_control]) >>
  Cases_on `exc` >> gvs[expr_res_ok_def, no_control_exc_def, no_type_error_result_def] >>
  rename1 `Error err` >> Cases_on `err` >> gvs[]
QED
