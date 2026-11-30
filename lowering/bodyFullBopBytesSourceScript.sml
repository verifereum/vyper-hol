Theory bodyFullBopBytesSource
Ancestors
  exprSimHypsDefs exprSimHyps exprBodyPreProps bodySimStmtFacts
  exprBopSimProps exprSimAbiDecodeCompose vyperTypeExprSoundness
  vyperTypeCallStackSoundness vyperTypeSystem vyperTypeInvariants
  vyperTypeCallGraph allocLimits exprSimSource compileEnv

Theorem bytes_bop_operand_pres[local]:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es ==>
  expr_body_pre_mods mods cenv cx env e1 es /\
  !mid. expr_sim_inv_mods mods cenv cx env mid ==>
        expr_body_pre_mods mods cenv cx env e2 mid
Proof
  simp[expr_body_pre_mods_def, well_typed_expr_def, well_typed_builtin_app_def,
       int_calls_expr_def, byte_widths_expr_def, alloc_limits_expr_def,
       supportedExprTraverseTheory.expr_has_evm_run_def,
       supportedExprTraverseTheory.supported_expr_exists_def,
       supportedExprTraverseTheory.expr_evm_run_root_def,
       listTheory.EVERY_APPEND] >>
  strip_tac >>
  metis_tac[call_evaluation_safe_append_left, call_evaluation_safe_append_right]
QED

Theorem bytes_bop_operand_result[local]:
  expr_body_pre_mods mods cenv cx env e es /\
  (?gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
        (INL v,ee)) ==>
  expr_sim_inv_mods mods cenv cx env ee /\
  (?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
        value_has_type tv v) /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  (shift_amount_ok e ==> ?i. v = IntV i /\ 0 <= i)
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    simp[abi_decode_pre_mods_gas_obs] >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> simp[] >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >>
     simp[env_consistent_def, env_context_consistent_def]) >>
  gvs[value_runtime_typed_def] >>
  conj_tac >- (drule (REWRITE_RULE [ETA_AX] bop_value_scopes_dom) >> simp[]) >>
  strip_tac >> drule (REWRITE_RULE [ETA_AX] eval_expr_read_INL) >> strip_tac >>
  drule_all eval_expr_shift_amount >> simp[]
QED

Theorem bytes_bop_word_result[local]:
  MEM bop [And;Or;XOr;ShL;ShR] /\
  well_typed_binop ann bop (BaseT (BytesT (Fixed m))) t2 /\
  is_word_type (BaseT (BytesT (Fixed m))) ==> is_word_type ann
Proof
  Cases_on `bop` >> simp[well_typed_binop_def, is_word_type_def, is_int_type_def] >>
  rpt strip_tac >> gvs[is_word_type_def]
QED

Theorem bop_bytes_pair_source_facts_mods:
  expr_body_pre_mods mods cenv cx env (Builtin ann (Bop bop) [e1;e2]) es /\
  expr_type e1 = BaseT (BytesT (Fixed m)) /\ is_word_type (expr_type e1) /\
  MEM bop [And;Or;XOr;ShL;ShR] /\
  bind (eval_expr cx e1) (read_result cx) (es with gas_obs := gs1) = (INL v1,mid) /\
  bind (eval_expr cx e2) (read_result cx) (mid with gas_obs := gs2) = (INL v2,fin) ==>
  well_typed_binop ann bop (expr_type e1) (expr_type e2) /\
  is_word_type ann /\
  (?tv1. evaluate_type (get_tenv cx) (expr_type e1) = SOME tv1 /\ value_has_type tv1 v1) /\
  (?tv2. evaluate_type (get_tenv cx) (expr_type e2) = SOME tv2 /\ value_has_type tv2 v2) /\
  (bop = ShL \/ bop = ShR ==> ?i. v2 = IntV i /\ 0 <= i) /\
  MAP FDOM es.scopes = MAP FDOM mid.scopes /\
  MAP FDOM mid.scopes = MAP FDOM fin.scopes
Proof
  strip_tac >>
  drule expr_body_pre_mods_well_typed >>
  simp[well_typed_expr_def, well_typed_builtin_app_def] >> strip_tac >>
  drule bytes_bop_operand_pres >> strip_tac >>
  `expr_sim_inv_mods mods cenv cx env mid /\
   (?tv1. evaluate_type (get_tenv cx) (expr_type e1) = SOME tv1 /\ value_has_type tv1 v1) /\
   MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (drule_at (Pat `expr_body_pre_mods _ _ _ _ e1 _`) bytes_bop_operand_result >>
     disch_then (qspecl_then [`v1`,`mid`] mp_tac) >> simp[] >> metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env e2 mid` by simp[] >>
  `expr_sim_inv_mods mods cenv cx env fin /\
   (?tv2. evaluate_type (get_tenv cx) (expr_type e2) = SOME tv2 /\ value_has_type tv2 v2) /\
   MAP FDOM mid.scopes = MAP FDOM fin.scopes /\
   (shift_amount_ok e2 ==> ?i. v2 = IntV i /\ 0 <= i)` by
    (drule_at (Pat `expr_body_pre_mods _ _ _ _ e2 _`) bytes_bop_operand_result >>
     disch_then (qspecl_then [`v2`,`fin`] mp_tac) >> simp[] >> metis_tac[]) >>
  `is_word_type ann` by
    (qpat_assum `expr_type e1 = BaseT _` SUBST_ALL_TAC >>
     drule_all bytes_bop_word_result >> simp[]) >>
  simp[] >> strip_tac >> gvs[builtin_operands_ok_def]
QED
