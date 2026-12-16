Theory exprSimShift
Ancestors
  exprSimWordBuiltins exprLowering exprLoweringProps compileEnv
  vyperAST list builtinMath builtinSimple freshWrites emitHelper
  exprSimAccounts exprSimHypsDefs exprBopLowering

Theorem straight_fresh_shift[local]:
  straight_fresh (compile_shift x n signed signed_amount)
Proof
  rw[compile_shift_def, compile_select_def] >>
  rpt (FIRST [IF_CASES_TAC,
              irule straight_fresh_bind >> rw[],
              irule straight_fresh_emit_op >> simp[fresh_write_op_def]])
QED

Theorem compile_expr_shift_pair[local]:
  !cenv ty ann a b sa.
    ?x s1 y s2.
      lower_value compile_expr cenv (expr_type a) a sa = (x,s1) /\
      lower_value compile_expr cenv (expr_type b) b s1 = (y,s2) /\
      compile_expr cenv ty (Builtin ann Shift [a;b]) sa =
        as_stack_val ann
          (compile_shift x y (is_signed_type (expr_type a))
                             (is_signed_type (expr_type b)) s2)
Proof
  rpt gen_tac >>
  `~names_builtin Shift [a;b]` by
    (Cases_on `a` >> simp[names_builtin_def] >> Cases_on `b` >> simp[names_builtin_def]) >>
  asm_simp_tac (srw_ss()) [compile_expr_builtin_dispatch] >>
  simp[Once (CONJUNCT1 (CONJUNCT2 compile_expr_raw_def)),
       compile_builtin_dispatch_body_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[lower_value_child_call, vyperASTTheory.expr_size_def, listTheory.list_size_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem lower_value_shift[local]:
  lower_value compile_expr cenv ty (Builtin ann Shift [a;b]) sa = (op,sb) ==>
  ?x s1 y s2.
    lower_value compile_expr cenv (expr_type a) a sa = (x,s1) /\
    lower_value compile_expr cenv (expr_type b) b s1 = (y,s2) /\
    compile_shift x y (is_signed_type (expr_type a))
                      (is_signed_type (expr_type b)) s2 = (op,sb)
Proof
  strip_tac >>
  qspecl_then [`cenv`,`ty`,`ann`,`a`,`b`,`sa`] strip_assume_tac compile_expr_shift_pair >>
  qpat_x_assum `lower_value _ _ _ (Builtin _ Shift _) _ = _` mp_tac >>
  asm_simp_tac (srw_ss()) [Once lower_value_def, comp_bind_def] >>
  Cases_on `compile_shift x y (is_signed_type (expr_type a))
                               (is_signed_type (expr_type b)) s2` >>
  simp[as_stack_val_pair, unwrap_value_def, comp_return_def] >> metis_tac[]
QED

Theorem compile_shift_stack[local]:
  compile_expr cenv ty (Builtin ann Shift [a;b]) sa = (vv,sb) ==>
  ?op. vv = StackValue ann op
Proof
  qspecl_then [`cenv`,`ty`,`ann`,`a`,`b`,`sa`] strip_assume_tac compile_expr_shift_pair >>
  Cases_on `compile_shift x y (is_signed_type (expr_type a))
                               (is_signed_type (expr_type b)) s2` >>
  rw[as_stack_val_pair] >> metis_tac[]
QED

Theorem compile_shift_extends[local]:
  compile_shift x y signed signed_amount s = (op,t) ==> cs_extends s t
Proof
  strip_tac >>
  drule (REWRITE_RULE [straight_fresh_def] straight_fresh_shift) >>
  strip_tac >> irule cs_extends_same_block >>
  simp[rich_listTheory.IS_PREFIX_APPEND]
QED

Theorem lower_value_binary_word_builtin:
  (bt = PowMod256 \/ bt = Shift) /\
  lower_value compile_expr cenv ty (Builtin ann bt [a;b]) sa = (op,sb) ==>
  ?x s1 y s2.
    lower_value compile_expr cenv (if bt = Shift then expr_type a else ty)
      a sa = (x,s1) /\
    lower_value compile_expr cenv (if bt = Shift then expr_type b else ty)
      b s1 = (y,s2) /\
    (if bt = Shift then
       compile_shift x y (is_signed_type (expr_type a)) (is_signed_type (expr_type b))
     else compile_pow_mod256 x y) s2 = (op,sb) /\
    cs_extends s2 sb
Proof
  strip_tac >> gvs[]
  >- (drule lower_value_pow_mod256 >> strip_tac >>
      goal_assum (drule_at Any) >> simp[] >>
      fs[compile_pow_mod256_def] >>
      metis_tac[exprSimAccountsTheory.emit_op_extends_next_var]) >>
  drule lower_value_shift >> strip_tac >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[compile_shift_extends]
QED

Theorem compile_binary_word_builtin_stack:
  (bt = PowMod256 \/ bt = Shift) /\
  compile_expr cenv ty (Builtin ann bt [a;b]) sa = (vv,sb) ==>
  ?op. vv = StackValue ann op
Proof
  strip_tac >> gvs[]
  >- (drule_at Any compile_word_builtin_stack >> simp[]) >>
  irule compile_shift_stack >> metis_tac[]
QED
