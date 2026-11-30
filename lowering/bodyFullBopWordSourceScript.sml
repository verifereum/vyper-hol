Theory bodyFullBopWordSource
Ancestors
  bodyFullBopOperandEntry exprBodyPreProps bodySimStmtFacts bodyPtrBopSource
  bodyFullBopRestWordSource[qualified] exprSimAbiDecodeCompose[qualified]
  exprBopSimProps exprSimSource exprSimHyps exprSimHypsDefs[qualified]
  vyperTypeSystem vyperState compileEnv

Theorem bop_pair_source_facts_mods:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es /\
  is_word_type (expr_type e1) /\ is_word_type (expr_type e2) /\
  bind (eval_expr cx e1) (read_result cx) (es with gas_obs := gs) =
        (INL v1,es1) /\
  bind (eval_expr cx e2) (read_result cx) (es1 with gas_obs := gs') =
        (INL v2,es2) ==>
  well_typed_binop ann bop (expr_type e1) (expr_type e2) /\
  is_word_type ann /\ is_word_type (expr_type e1) /\ is_word_type (expr_type e2) /\
  type_bits (expr_type e1) MOD 8 = 0 /\
  (bop = Exp ==> IS_SOME (expr_int_literal e1) \/
    ?n. expr_int_literal e2 = SOME n /\ 0 <= n) /\
  (!n. expr_int_literal e1 = SOME n ==> v1 = IntV n) /\
  (!n. expr_int_literal e2 = SOME n ==> v2 = IntV n) /\
  (bop = ShL \/ bop = ShR ==> ?i. v2 = IntV i /\ 0 <= i) /\
  (?tv1. evaluate_type (get_tenv cx) (expr_type e1) = SOME tv1 /\
         value_has_type tv1 v1) /\
  (?tv2. evaluate_type (get_tenv cx) (expr_type e2) = SOME tv2 /\
         value_has_type tv2 v2) /\
  expr_res_ok (bop_result cx ann bop [expr_type e1;expr_type e2] v1 v2 es2) /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  MAP FDOM es1.scopes = MAP FDOM es2.scopes
Proof
  strip_tac >> drule bop_operand_pre_mods >> strip_tac >>
  `well_typed_expr env (Builtin ann (Bop bop) [e1;e2])` by
    metis_tac[expr_body_pre_mods_well_typed] >>
  `well_typed_binop ann bop (expr_type e1) (expr_type e2)` by
    (qpat_assum `well_typed_expr _ (Builtin _ (Bop _) [_;_])` mp_tac >>
     simp[NoAsms, well_typed_expr_def, well_typed_builtin_app_def]) >>
  `expr_sim_inv_mods mods cenv cx env es` by
    metis_tac[expr_body_pre_mods_inv] >>
  `env_consistent env cx es` by metis_tac[expr_sim_inv_mods_env] >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `expr_body_pre_mods mods cenv cx env e1 (es with gas_obs := gs)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods mods cenv cx env es1 /\
   value_runtime_typed env (expr_type e1) v1` by
    metis_tac[REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods] >>
  `expr_body_pre_mods mods cenv cx env e2 es1` by metis_tac[] >>
  `expr_body_pre_mods mods cenv cx env e2 (es1 with gas_obs := gs')` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `value_runtime_typed env (expr_type e2) v2` by
    metis_tac[REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods] >>
  `(?tv1. evaluate_type (get_tenv cx) (expr_type e1) = SOME tv1 /\
     value_has_type tv1 v1) /\
   (?tv2. evaluate_type (get_tenv cx) (expr_type e2) = SOME tv2 /\
     value_has_type tv2 v2)` by
    gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
  `MAP FDOM es.scopes = MAP FDOM es1.scopes /\
   MAP FDOM es1.scopes = MAP FDOM es2.scopes` by
    (conj_tac
     >- (qpat_assum `bind (eval_expr _ e1) _ _ = _`
           (mp_tac o MATCH_MP (REWRITE_RULE [ETA_THM] bop_value_scopes_dom)) >> simp[])
     >- (qpat_assum `bind (eval_expr _ e2) _ _ = _`
           (mp_tac o MATCH_MP (REWRITE_RULE [ETA_THM] bop_value_scopes_dom)) >> simp[])) >>
  `!n. expr_int_literal e1 = SOME n ==> v1 = IntV n` by
    (qpat_assum `bind (eval_expr _ e1) _ _ = _`
       (strip_assume_tac o MATCH_MP (REWRITE_RULE [ETA_THM] eval_expr_read_INL)) >>
     metis_tac[eval_expr_int_literal_agrees]) >>
  `!n. expr_int_literal e2 = SOME n ==> v2 = IntV n` by
    (qpat_assum `bind (eval_expr _ e2) _ _ = _`
       (strip_assume_tac o MATCH_MP (REWRITE_RULE [ETA_THM] eval_expr_read_INL)) >>
     metis_tac[eval_expr_int_literal_agrees]) >>
  `bop = Exp ==> IS_SOME (expr_int_literal e1) \/
      ?n. expr_int_literal e2 = SOME n /\ 0 <= n` by
    (qpat_assum `well_typed_expr _ (Builtin _ (Bop _) [_;_])` mp_tac >>
     simp[NoAsms, well_typed_expr_def, well_typed_builtin_app_def, expr_int_literal_value] >>
     rpt strip_tac >> gvs[builtin_operands_ok_def] >>
     drule power_operands_ok_literal >> simp[nonneg_int_literal_def] >>
     Cases_on `int_literal_value e2` >> simp[]) >>
  `bop = ShL \/ bop = ShR ==> ?i. v2 = IntV i /\ 0 <= i` by
    (`bop = ShL \/ bop = ShR ==> shift_amount_ok e2` by
       (qpat_assum `well_typed_expr _ (Builtin _ (Bop _) [_;_])` mp_tac >>
        simp[NoAsms, well_typed_expr_def, well_typed_builtin_app_def] >>
        rpt strip_tac >> gvs[builtin_operands_ok_def]) >>
     strip_tac >>
     qpat_assum `bind (eval_expr _ e2) _ _ = _`
       (strip_assume_tac o MATCH_MP (REWRITE_RULE [ETA_THM] eval_expr_read_INL)) >>
     metis_tac[eval_expr_shift_amount]) >>
  `is_word_type ann` by
    (Cases_on `bop` >> gvs[well_typed_binop_def, is_word_type_def]) >>
  `type_bits (expr_type e1) MOD 8 = 0` by
    (irule byte_widths_expr_type >>
     qpat_assum `expr_body_pre_mods _ _ _ _ e1 _` mp_tac >>
     simp[NoAsms, exprSimHypsDefsTheory.expr_body_pre_mods_def]) >>
  `IS_SOME (evaluate_type (get_tenv cx) ann)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (Bop _) [_;_]) _`
       (mp_tac o MATCH_MP
         bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates) >>
     simp[vyperASTTheory.expr_type_def]) >>
  `expr_res_ok (bop_result cx ann bop [expr_type e1;expr_type e2] v1 v2 es2)` by
    (irule bop_typed_source_result_ok >> simp[] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  simp[] >> metis_tac[]
QED
