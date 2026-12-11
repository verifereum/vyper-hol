Theory bodyFullExtendCodeCuts
Ancestors
  stmtLoweringMono bodyFullShared gasShadowCompileStmtHelpers gasShadowCompilePure
  gasShadowState gasShadow loweringPosts stmtLowering exprLowering
  exprLoweringProps fragExec compileEnv

Triviality extend_stmt_env:
  stmt_env cenv lctx ret_ty (Extend target e) sa = (ce,sb) <=>
  ce = cenv /\ compile_stmt cenv lctx ret_ty (Extend target e) sa = ((),sb)
Proof
  Cases_on `compile_stmt cenv lctx ret_ty (Extend target e) sa` >>
  rename1 `compile_stmt _ _ _ _ _ = (u,sf)` >> Cases_on `u` >>
  simp[stmt_env_def, declare_stmt_local_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, EQ_SYM_EQ]
QED

Theorem extend_paired_code_cuts:
  stmt_env cenv lctx ret_ty (Extend target e) sa = (ce,sb) /\
  stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Extend target e))
    shadow_sa = (gas_shadow_env T ce,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  ce = cenv /\
  ?r ancestors sp shadow_sp.
    compile_target_reference compile_expr cenv target sa = ((r,ancestors),sp) /\
    compile_target_reference compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target target) shadow_sa = ((r,ancestors),shadow_sp) /\
    compile_get_target_ptr compile_expr cenv target sa = (r,sp) /\
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target target) shadow_sa = (r,shadow_sp) /\
    gas_shadow_state sp shadow_sp /\
    ci_mono sa sp /\ ci_mono shadow_sa shadow_sp /\
    ci_mono sp sb /\ ci_mono shadow_sp shadow_sb /\
    fn_has_code sa sp func /\ fn_has_code shadow_sa shadow_sp shadow_func /\
    fn_has_code sp sb func /\ fn_has_code shadow_sp shadow_sb shadow_func /\
    (!dst loc elem cap src_ty src_bound.
      r = (dst,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))) /\
      lowered_value_type cenv e = ArrayT src_ty src_bound ==>
      ?vv sm shadow_sm sr.
        compile_expr cenv (expr_type e) e sp = (vv,sm) /\
        compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e)
          shadow_sp = (vv,shadow_sm) /\
        gas_shadow_state sm shadow_sm /\
        (if target_argument_overlap cenv.ce_modules target e then
           compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
        compile_extend_array cenv dst loc elem cap src_ty vv sr = ((),sb) /\
        ci_mono sp sm /\ ci_mono sm sr /\ ci_mono sr sb /\
        fn_has_code sp sm func /\ fn_has_code shadow_sp shadow_sm shadow_func /\
        fn_has_code sm sr func /\ fn_has_code sr sb func)
Proof
  simp[gas_shadow_stmt_def, extend_stmt_env] >> strip_tac >>
  qpat_x_assum `compile_stmt cenv _ _ (Extend target e) sa = _`
    (mp_then Any (qx_choosel_then [`r`,`ancestors`,`sp`] strip_assume_tac) compile_extend_cuts) >>
  qpat_x_assum `compile_stmt _ _ _ _ shadow_sa = _`
    (mp_then Any (qx_choosel_then [`shadow_r`,`shadow_ancestors`,`shadow_sp`] strip_assume_tac)
      compile_extend_cuts) >>
  `(shadow_r,shadow_ancestors) = (r,ancestors) /\ gas_shadow_state sp shadow_sp` by
    (irule gas_shadow_step >>
     qpat_assum `compile_target_reference _ cenv _ sa = _` (irule_at Any) >>
     qpat_assum `compile_target_reference _ _ _ shadow_sa = _` (irule_at Any) >>
     simp[gas_shadow_stmt_target_reference]) >>
  fs[] >>
  `fn_has_code sa sp func /\ fn_has_code sp sb func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `fn_has_code shadow_sa shadow_sp shadow_func /\ fn_has_code shadow_sp shadow_sb shadow_func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!dst loc elem cap src_ty src_bound.
    _ ==> ?vv sm sr. compile_expr cenv _ _ sp = _ /\ _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_ty`,`src_bound`] mp_tac) >>
  simp[] >> disch_then (qx_choosel_then [`vv`,`sm`,`sr`] strip_assume_tac) >>
  qpat_x_assum `!dst loc elem cap src_ty src_bound.
    _ ==> ?vv sm sr. compile_expr _ _ (gas_shadow_expr e) shadow_sp = _ /\ _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_ty`,`src_bound`] mp_tac) >>
  simp[] >> disch_then (qx_choosel_then [`shadow_vv`,`shadow_sm`,`shadow_sr`] strip_assume_tac) >>
  `shadow_vv = vv /\ gas_shadow_state sm shadow_sm` by
    (irule gas_shadow_step >>
     qpat_assum `compile_expr cenv _ _ sp = _` (irule_at Any) >>
     qpat_assum `compile_expr _ _ _ shadow_sp = _` (irule_at Any) >>
     simp[gas_shadow_stmt_compile_expr_env]) >>
  qpat_x_assum `shadow_vv = vv` SUBST_ALL_TAC >>
  qexists_tac `shadow_sm` >> simp[] >>
  metis_tac[fn_has_code_split, cs_extends_trans, ci_mono_def]
QED
