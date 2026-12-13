(* Request-prefix companion to bodyFullConvertBytesJoint. *)
Theory s1PrefixConvertBytesJoint
Ancestors
  s1PrefixPreds s1PrefixDefs s1PrefixOfVV
  exprSimConvertBytes externalEntryShape gasShadowCompileStmtHelpers
  gasShadowState exprLoweringProps exprLowering compileEnv vyperState

Theorem convert_bytes_operand_cs_extends[local]:
  !cenv ty ann dst e sa.
    is_bytestring_type dst /\ is_bytestring_type (expr_type e) ==>
    cs_extends (SND (lower_value compile_expr cenv (expr_type e) e sa))
      (SND (compile_expr cenv ty (TypeBuiltin ann Convert dst [e]) sa))
Proof
  rpt strip_tac >>
  Cases_on `compile_expr cenv (expr_type e) e sa` >>
  rename1 `compile_expr _ _ _ _ = (src,s0)` >>
  Cases_on `unwrap_value cenv src s0` >>
  rename1 `unwrap_value _ _ _ = (x,sm)` >>
  simp[compile_convert_bytestring_shape, lower_value_def, comp_bind_def] >>
  Cases_on `type_memory_bytes cenv (lowered_value_type cenv e) < type_memory_bytes cenv dst`
  >- (Cases_on `compile_bytestring_widen_copy (type_memory_bytes cenv dst) x
          (type_memory_bytes cenv (lowered_value_type cenv e)) sm` >>
      simp[oneline as_ptr_val_def] >>
      metis_tac[cj 1 compile_bytestring_widen_copy_labels, pairTheory.SND]) >>
  Cases_on `compile_type_convert x (mk_convert_op (expr_type e) dst) sm` >>
  simp[] >> metis_tac[cj 1 compile_type_convert_labels, pairTheory.SND]
QED

Theorem convert_bytes_vv_sim_prefix:
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_body_pre cenv cx env (TypeBuiltin ann Convert dst [e]) es /\
  body_expr_full_ok cx e /\
  body_expr_prefix_ok cx e /\
  is_bytestring_type dst ==>
  expr_vv_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin ann Convert dst [e]) es
Proof
  strip_tac >> drule exprSimConvertTheory.expr_body_pre_convert >> strip_tac >> gvs[] >>
  `is_bytestring_type (expr_type e)` by
    metis_tac[exprSimConvertBytesTheory.valid_conversion_to_bytestring] >>
  `expr_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es` by
    (qpat_x_assum `body_expr_prefix_ok _ _` mp_tac >>
     simp[Once body_expr_prefix_ok_def] >> metis_tac[]) >>
  rewrite_tac[expr_vv_sim_prefix_def, expr_vv_sim_full_pre_def] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `lower_value compile_expr cenv (expr_type e) e sa` >>
  rename1 `lower_value compile_expr cenv (expr_type e) e sa = (x,sm)` >>
  `?shadow_sm. lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
      (gas_shadow_expr e) shadow_sa = (x,shadow_sm) /\
      gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (lower_value compile_expr cenv (expr_type e) e)
       (lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
         (gas_shadow_expr e))` by irule gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o
                REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e) shadow_sa` >> simp[]) >>
  `cs_extends sa sm /\ cs_extends shadow_sa shadow_sm` by
    metis_tac[compile_expr_grows] >>
  `cs_extends sm sb /\ cs_extends shadow_sm shadow_sb` by
    (qpat_assum `compile_expr _ _ (gas_shadow_expr (TypeBuiltin _ Convert _ [_])) _ = _`
       (assume_tac o REWRITE_RULE [gasShadowTheory.gas_shadow_expr_def, listTheory.MAP]) >>
     mp_tac (Q.SPECL [`cenv`,`ty`,`ann`,`ann`,`e`,`sa`] convert_bytes_operand_cs_extends) >>
     mp_tac (Q.SPECL [`gas_shadow_env T cenv`,`ty`,`ann`,`ann`,
       `gas_shadow_expr e`,`shadow_sa`] convert_bytes_operand_cs_extends) >>
     simp[gasShadowTheory.gas_shadow_expr_type]) >>
  `fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[exprSimSourceTheory.expr_body_pre_gas_admissible] >>
  qpat_x_assum `expr_sim_prefix _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE[expr_sim_prefix_def, expr_sim_full_pre_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`x`,`s0`,`G0`,`tn0`] mp_tac) >>
  simp[] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  ONCE_REWRITE_TAC[GSYM gas_prefix_full_bind_read_result] >>
  rewrite_tac[exprSimConvertTheory.eval_expr_convert_action] >>
  `!qe. SND (bind (bind (eval_expr cx e) (read_result cx))
                (\v ee. (convert_result cx (expr_type e) ann v,ee)) qe) =
        SND (bind (eval_expr cx e) (read_result cx) qe)` by
    (gen_tac >> Cases_on `bind (eval_expr cx e) (read_result cx) qe` >>
     rename1 `_ = (res,ee)` >> Cases_on `res` >> simp[bind_def]) >>
  drule_then (fn th => once_rewrite_tac[th]) gas_prefix_full_state_cong >>
  first_assum ACCEPT_TAC
QED
