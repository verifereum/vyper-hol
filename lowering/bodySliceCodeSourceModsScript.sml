(* Linked source facts at the tail-first code Slice cuts. *)
Theory bodySliceCodeSourceMods
Ancestors
  exprSimSliceSource exprSimSource exprBodyPreProps bodySimStmtFacts exprSimHypsDefs
  exprSimProps exprLowering compileEnv vyperExprNoControl vyperTypeInvariants finite_map
  vyperState exprSimPrecompiles
  exprSimWordArgs exprSimSliceExtcodeContinue gasContext vyperTypeEvalSoundness
  vyperTypeExprSoundness vyperEvalExprPreservesScopesDom
Libs monadsyntax

Theorem slice_code_pre_children_mods:
  expr_body_pre_mods mods cenv cx env
    (Builtin a (Slice n) [Builtin ct (Acc Code) [addr];start;len]) es /\
  expr_sim_inv_mods mods cenv cx env mid ==>
  expr_body_pre_mods mods cenv cx env start mid /\
  expr_body_pre_mods mods cenv cx env len mid /\
  expr_body_pre_mods mods cenv cx env addr mid
Proof
  strip_tac >>
  `alloc_limits_expr cenv addr /\ alloc_limits_expr cenv start /\
   alloc_limits_expr cenv len` by
    (qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
     simp[expr_body_pre_mods_def] >> strip_tac >>
     qpat_x_assum `alloc_limits_expr _ _` mp_tac >>
     simp[Once allocLimitsTheory.alloc_limits_expr_def,
          exprLoweringTheory.is_extcode_def,exprLoweringTheory.extcode_addr_expr_def] >>
     simp[allocLimitsTheory.alloc_limits_expr_def]) >>
  fs[expr_body_pre_mods_def,vyperTypeSystemTheory.well_typed_expr_def,
     vyperTypeCallGraphTheory.int_calls_expr_def,byte_widths_expr_def,
     supportedExprTraverseTheory.supported_expr_exists_def,
     supportedExprTraverseTheory.supported_exprs_exists_every,listTheory.EXISTS_MEM,
     supportedExprTraverseTheory.expr_has_evm_run_thm] >>
  metis_tac[vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_left,
            vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_right]
QED

Theorem slice_read_admissible_mods:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >> Cases_on `res` >> simp[exprSimDefsTheory.expr_res_ok_def] >>
  rename1 `INR exc` >>
  `no_type_error_result (INR exc)` by
    (drule_at (Pat `bind _ _ _ = _`)
       (REWRITE_RULE [ETA_AX] eval_expr_read_type_sound) >>
     disch_then (qspec_then `env` mp_tac) >>
     (impl_tac >- fs[expr_body_pre_mods_def,expr_sim_inv_mods_def]) >>
     strip_tac >> gvs[] >> pop_assum mp_tac >>
     simp[no_type_error_result_def]) >>
  `no_control_exc exc` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[NoAsms,bind_def,AllCaseEqs()] >> strip_tac
     >- (metis_tac[read_result_no_control]) >>
     metis_tac[cj 1 eval_expr_no_control]) >>
  Cases_on `exc` >> gvs[vyperExprNoControlTheory.no_control_exc_def,
    no_type_error_result_def] >>
  Cases_on `e'` >> gvs[]
QED

Theorem slice_read_success_mods:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) ==>
  expr_sim_inv_mods mods cenv cx env ee /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  value_runtime_typed env (expr_type e) v
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    (fs[expr_body_pre_mods_def,expr_sim_inv_mods_def] >> (metis_tac[])) >>
  drule_all_then strip_assume_tac (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >>
  drule_then mp_tac (REWRITE_RULE [ETA_AX] forced_eval_expr_preserves_scopes_dom) >> simp[]
QED

Theorem slice_uint_read_post_mods:
  expr_body_pre_mods mods cenv cx env e es /\ expr_type e = BaseT (UintT 256) /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s ee v op t ==>
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  ?i. v = IntV (&i) /\ i < dimword (:256) /\ eval_operand op t = SOME (n2w i)
Proof
  strip_tac >> drule_all slice_read_success_mods >> strip_tac >> simp[] >>
  qpat_x_assum `value_runtime_typed _ _ _` mp_tac >>
  simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def,
       vyperValueTheory.evaluate_type_def, vyperTypingTheory.value_has_type_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  rename1 `0 <= j` >>
  `?i:num. j = &i` by metis_tac[integerTheory.INT_OF_NUM] >> gvs[] >>
  `word_value (IntV (&i))` by simp[loweringSliceTheory.word_value_def] >>
  `eval_operand op t = SOME (val_to_w256 (IntV (&i)))` by
    (drule expr_post_word_operand >>
     simp[compileEnvTheory.is_word_type_def, vyperValueTheory.evaluate_type_def]) >>
  gvs[valueEncodingTheory.val_to_w256_def, wordsTheory.dimword_def,
      integer_wordTheory.i2w_def]
QED

Theorem slice_address_read_post_mods:
  expr_body_pre_mods mods cenv cx env e es /\ expr_type e = BaseT AddressT /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s ee v op t ==>
  expr_sim_inv_mods mods cenv cx env ee /\ MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  ?bs. v = BytesV bs /\ LENGTH bs = 20 /\
    eval_operand op t = SOME (typed_val_to_w256 (BaseTV AddressT) (BytesV bs))
Proof
  strip_tac >> drule_all slice_read_success_mods >> strip_tac >> simp[] >>
  qpat_x_assum `value_runtime_typed _ _ _` mp_tac >>
  simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def,
       vyperValueTheory.evaluate_type_def, vyperTypingTheory.value_has_type_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  irule expr_post_typed_stack_operand >> goal_assum (drule_at Any) >>
  simp[compileEnvTheory.is_word_type_def, vyperValueTheory.evaluate_type_def]
QED

Theorem slice_lower_word_shape_mods:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  (!x. op = Var x ==> not_fresh_at sb x) /\ (!l. op <> Label l)
Proof
  strip_tac >>
  `well_typed_expr env e` by metis_tac[expr_body_pre_mods_well_typed] >>
  `env_consistent env cx es` by
    metis_tac[expr_body_pre_mods_inv,expr_sim_inv_mods_env] >>
  `!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t` by
    (`env.type_defs = get_tenv cx` by
       fs[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def] >>
     rpt strip_tac >> simp[vyperTypeSystemTheory.well_formed_type_def] >>
     metis_tac[env_consistent_var_type_evaluates]) >>
  drule exprWordOperandTheory.lower_value_word_shape >>
  disch_then (qspec_then `env` mp_tac) >> simp[] >> metis_tac[]
QED
