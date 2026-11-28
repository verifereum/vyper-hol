(* Word operands observed at a linked slice cut. *)
Theory bodySliceUintReadMods
Ancestors
  bodySimStmtFacts[qualified] exprSimSliceOrdinaryContinue exprSimSource
  exprSimHypsDefs exprBodyPreProps exprWordOperand logArgumentTypeEval
  exprSimWordArgs exprSimAbiDecodeCompose[qualified]
  vyperTypeExprSoundness vyperTyping vyperValue valueEncoding
  integer_word words loweringSlice vyperInterpreter

Theorem slice_uint_read_post_mods:
  expr_body_pre_mods mods cenv cx env e es /\ expr_type e = BaseT (UintT 256) /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s ee v op t ==>
  expr_sim_inv_mods mods cenv cx env ee /\ MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  ?i. v = IntV (&i) /\ i < dimword (:256) /\ eval_operand op t = SOME (n2w i)
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
  simp[] >> strip_tac >>
  `MAP FDOM es.scopes = MAP FDOM ee.scopes` by
    (drule (SRULE [SF ETA_ss] forced_eval_expr_preserves_scopes_dom) >> simp[]) >>
  qpat_x_assum `value_runtime_typed _ _ _` mp_tac >>
  simp[value_runtime_typed_def, evaluate_type_def, value_has_type_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >> Cases_on `v` >> gvs[value_has_type_def] >>
  rename1 `0 <= j` >>
  `?i:num. j = &i` by metis_tac[integerTheory.INT_OF_NUM] >> gvs[] >>
  `word_value (IntV (&i))` by simp[word_value_def] >>
  `eval_operand op t = SOME (val_to_w256 (IntV (&i)))` by
    (drule expr_post_word_operand >> simp[compileEnvTheory.is_word_type_def,evaluate_type_def]) >>
  gvs[val_to_w256_def,dimword_def,i2w_def]
QED

Theorem lower_value_word_shape_mods:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  `env_consistent env cx es` by
    (drule expr_body_pre_mods_inv >> metis_tac[expr_sim_inv_mods_env]) >>
  `!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t` by
    metis_tac[consistent_variable_type_well_formed] >>
  drule_all exprWordOperandTheory.lower_value_word_shape >> simp[]
QED
