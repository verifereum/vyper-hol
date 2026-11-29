(* Compile interval splitting for the three operands of AddMod and MulMod. *)
Theory bodyFullBuiltinWordModPrepare
Ancestors
  bodyFullShared exprSimWordBuiltins exprLoweringProps gasShadowCompileStmtHelpers
  exprBodyPreProps vyperTyping vyperTypeSystem list compileEnv exprLowering
  gasShadowState builtinMath fragExec

Theorem modular_read_types:
  (bt = AddMod \/ bt = MulMod) /\
  expr_body_pre_mods mods cenv cx env (Builtin ann bt args) es ==>
  ?e1 e2 e3. args = [e1;e2;e3] /\ ann = BaseT (UintT 256) /\
    expr_type e1 = BaseT (UintT 256) /\
    expr_type e2 = BaseT (UintT 256) /\
    expr_type e3 = BaseT (UintT 256)
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >>
  simp[well_typed_expr_def] >> strip_tac >>
  `ann = BaseT (UintT 256) /\
   MAP expr_type args = [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)]` by
    (first_assum (mp_then Any mp_tac (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO]
       (SPEC_ALL word_builtin_modular_types))) >> simp[]) >>
  fs[MAP_EQ_CONS, MAP_EQ_NIL] >> metis_tac[]
QED

Theorem modular_suffix_extends[local]:
  (bt = AddMod \/ bt = MulMod) /\
  (if bt = AddMod then compile_addmod else compile_mulmod) x y z s3 = (op,sb) ==>
  cs_extends s3 sb
Proof
  strip_tac >> gvs[compile_addmod_def, compile_mulmod_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> gvs[] >>
  metis_tac[cs_appends_emit_helpers, cs_appends_def, cs_extends_trans]
QED

Theorem modular_read_code_split[local]:
  lower_value compile_expr cenv ty e1 sa = (x,s1) /\
  lower_value compile_expr cenv ty e2 s1 = (y,s2) /\
  lower_value compile_expr cenv ty e3 s2 = (z,s3) /\
  cs_extends s3 sb /\ fn_has_code sa sb func ==>
  fn_has_code sa s1 func /\ fn_has_code s1 s2 func /\
  fn_has_code s2 s3 func /\ fn_has_code s3 sb func
Proof
  strip_tac >> imp_res_tac (cj 2 compile_expr_grows) >>
  `cs_extends s2 sb` by metis_tac[cs_extends_trans] >>
  `cs_extends s1 sb` by metis_tac[cs_extends_trans] >>
  drule_all_then strip_assume_tac fn_has_code_split >>
  `fn_has_code s1 s2 func /\ fn_has_code s2 sb func` by metis_tac[fn_has_code_split] >>
  metis_tac[fn_has_code_split]
QED

Theorem modular_read_geometry:
  (bt = AddMod \/ bt = MulMod) /\
  lower_value compile_expr cenv ty (Builtin ann bt [e1;e2;e3]) sa = (op,sb) /\
  lower_value compile_expr (gas_shadow_env T cenv) ty
    (gas_shadow_expr (Builtin ann bt [e1;e2;e3])) sha = (op,shb) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shfunc ==>
  ?x y z s1 s2 s3 sh1 sh2 sh3.
    lower_value compile_expr cenv ty e1 sa = (x,s1) /\
    lower_value compile_expr cenv ty e2 s1 = (y,s2) /\
    lower_value compile_expr cenv ty e3 s2 = (z,s3) /\
    (if bt = AddMod then compile_addmod else compile_mulmod) x y z s3 = (op,sb) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1) sha = (x,sh1) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e2) sh1 = (y,sh2) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e3) sh2 = (z,sh3) /\
    gas_shadow_state s1 sh1 /\ gas_shadow_state s2 sh2 /\ gas_shadow_state s3 sh3 /\
    fn_has_code sa s1 func /\ fn_has_code s1 s2 func /\
    fn_has_code s2 s3 func /\ fn_has_code s3 sb func /\
    fn_has_code sha sh1 shfunc /\ fn_has_code sh1 sh2 shfunc /\ fn_has_code sh2 sh3 shfunc
Proof
  strip_tac >>
  `gas_shadow_builtin bt = bt` by gvs[gasShadowTheory.gas_shadow_builtin_def] >>
  fs[gasShadowTheory.gas_shadow_expr_def] >>
  qpat_assum `lower_value _ _ _ (Builtin _ _ [e1;e2;e3]) _ = _`
    (mp_then Any mp_tac lower_value_ternary_modular) >> simp[] >> strip_tac >>
  qpat_assum `lower_value _ _ _ (Builtin _ _ (gas_shadow_expr e1::_)) _ = _`
    (mp_then Any mp_tac lower_value_ternary_modular) >> simp[] >> strip_tac >>
  rename1 `lower_value _ _ _ e1 sa = (x,s1)` >>
  rename1 `lower_value _ _ _ e2 s1 = (y,s2)` >>
  rename1 `lower_value _ _ _ e3 s2 = (z,s3)` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e1) sha = (u,sh1)` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e2) sh1 = (v,sh2)` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e3) sh2 = (w,sh3)` >>
  `u = x /\ gas_shadow_state s1 sh1` by
    (irule gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e1 sa = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e1) sha = _` (irule_at Any) >>
     simp[gas_shadow_stmt_lower_value_env]) >>
  `v = y /\ gas_shadow_state s2 sh2` by
    (irule gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e2 s1 = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e2) sh1 = _` (irule_at Any) >>
     simp[gas_shadow_stmt_lower_value_env]) >>
  `w = z /\ gas_shadow_state s3 sh3` by
    (irule gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e3 s2 = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e3) sh2 = _` (irule_at Any) >>
     simp[gas_shadow_stmt_lower_value_env]) >>
  qexistsl [`sh1`,`sh2`,`sh3`] >> gvs[] >>
  `cs_extends s3 sb /\ cs_extends sh3 shb` by
    (map_every (fn b => imp_res_tac (SIMP_RULE (srw_ss()) []
       (Q.INST [`bt` |-> b] modular_suffix_extends))) [`AddMod`,`MulMod`] >> simp[]) >>
  `fn_has_code sa s1 func /\ fn_has_code s1 s2 func /\
   fn_has_code s2 s3 func /\ fn_has_code s3 sb func` by
    (irule modular_read_code_split >> rpt (goal_assum (drule_at Any))) >>
  `fn_has_code sha sh1 shfunc /\ fn_has_code sh1 sh2 shfunc /\
   fn_has_code sh2 sh3 shfunc /\ fn_has_code sh3 shb shfunc` by
    (irule modular_read_code_split >> rpt (goal_assum (drule_at Any))) >> simp[]
QED
