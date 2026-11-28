(* Linked source facts for the word operands of literal membership. *)
Theory bodyLiteralWordOperandPre
Ancestors
  exprSimBopInLiteralWord exprSimSource exprSimHypsDefs exprBodyPreProps
  bodySimStmtFacts vyperState list finite_map

Theorem expr_body_pre_mods_builtin_arg:
  expr_body_pre_mods mods cenv cx env (Builtin ann bi args) es /\ MEM e args /\
  ((!n. bi <> Slice n) \/ ~is_extcode e) /\ expr_sim_inv_mods mods cenv cx env es' ==>
  expr_body_pre_mods mods cenv cx env e es'
Proof
  strip_tac >>
  `alloc_limits_expr cenv e` by
    (irule exprSimSourceTheory.alloc_limits_builtin_arg >>
     fs[expr_body_pre_mods_def] >> metis_tac[]) >>
  gvs[expr_body_pre_mods_def, vyperTypeSystemTheory.well_typed_expr_def,
      vyperTypeCallGraphTheory.int_calls_expr_def, byte_widths_expr_def,
      supportedExprTraverseTheory.supported_expr_exists_def,
      supportedExprTraverseTheory.supported_exprs_exists_every, EXISTS_MEM] >>
  imp_res_tac exprSimSourceTheory.int_calls_exprs_every_mem >>
  gvs[supportedExprTraverseTheory.expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[exprSimSourceTheory.well_typed_exprs_member,
    exprSimSourceTheory.byte_widths_exprs_mem, exprSimSourceTheory.call_evaluation_safe_exprs_mem]
QED

Theorem literal_body_operand_pre_mods:
  expr_body_pre_mods mods cenv cx env
    (Builtin ann (Bop bop) [e1; Builtin a (MakeArray t n) elems]) es /\
  MEM e (e1::elems) /\ expr_sim_inv_mods mods cenv cx env es' ==>
  expr_body_pre_mods mods cenv cx env e es'
Proof
  strip_tac >> gvs[]
  >- (irule expr_body_pre_mods_builtin_arg >>
      qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (Bop _) _) _` (irule_at Any) >>
      simp[]) >>
  `expr_body_pre_mods mods cenv cx env (Builtin a (MakeArray t n) elems) es'` by
    (irule expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (Bop _) _) _` (irule_at Any) >>
     simp[]) >>
  irule expr_body_pre_mods_builtin_arg >>
  qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (MakeArray _ _) _) _` (irule_at Any) >> simp[]
QED

Theorem literal_body_typing_mods:
  expr_body_pre_mods mods cenv cx env
    (Builtin ann (Bop bop) [e1; Builtin a (MakeArray t n) elems]) es /\
  (bop = In \/ bop = NotIn) ==>
  ann = BaseT BoolT /\ a = ArrayT (expr_type e1) n /\ t = SOME (expr_type e1) /\
  compatible_bound n (LENGTH elems) /\
  EVERY (\e. expr_type e = expr_type e1) elems
Proof
  simp[expr_body_pre_mods_def, vyperTypeSystemTheory.well_typed_expr_def,
       vyperTypeSystemTheory.well_typed_builtin_app_def, vyperASTTheory.expr_type_def] >>
  metis_tac[literal_membership_typing]
QED

Theorem literal_word_compile_shape:
  lower_value compile_expr cenv ty e sa = (op, sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
  sa.cs_next_id <= sb.cs_next_id /\
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  `env.type_defs = get_tenv cx` by
    fs[vyperTypeInvariantsTheory.env_consistent_def,
       vyperTypeInvariantsTheory.env_context_consistent_def] >>
  drule exprWordOperandTheory.lower_value_word_shape >>
  disch_then (qspec_then `env` mp_tac) >>
  simp[vyperTypeSystemTheory.well_formed_type_def] >>
  metis_tac[exprSimSourceTheory.env_consistent_var_type_evaluates]
QED

Theorem literal_operand_admissible_mods:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gasContextTheory.gas_admissible_def] >>
  Cases_on `res` >> gvs[exprSimDefsTheory.expr_res_ok_def] >>
  rename1 `INR exc` >>
  `no_type_error_result (INR exc : value + exception)` by
    (drule_at (Pat `bind _ _ _ = _`)
       (CONV_RULE (DEPTH_CONV ETA_CONV) vyperTypeEvalSoundnessTheory.eval_expr_read_type_sound) >>
     disch_then (qspec_then `env` mp_tac) >>
     fs[expr_body_pre_mods_def, expr_sim_inv_mods_def]) >>
  `no_control_exc exc` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[NoAsms, bind_def, AllCaseEqs()] >> strip_tac >>
     metis_tac[cj 1 vyperExprNoControlTheory.eval_expr_no_control,
               vyperExprNoControlTheory.read_result_no_control]) >>
  Cases_on `exc` >> gvs[vyperExprNoControlTheory.no_control_exc_def,
                         vyperTypeExprSoundnessTheory.no_type_error_result_def] >>
  Cases_on `e'` >> gvs[]
QED

Theorem literal_operand_read_mods:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tv ==>
  expr_sim_inv_mods mods cenv cx env ee /\ value_has_type tv v
Proof
  strip_tac >>
  drule_all_then strip_assume_tac (CONV_RULE (DEPTH_CONV ETA_CONV) expr_body_pre_eval_mods) >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def,
      vyperTypeInvariantsTheory.env_consistent_def,
      vyperTypeInvariantsTheory.env_context_consistent_def]
QED
