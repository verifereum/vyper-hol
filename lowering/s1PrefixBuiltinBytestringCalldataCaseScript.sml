Theory s1PrefixBuiltinBytestringCalldataCase
Ancestors
  s1PrefixPreds bodyFullBuiltinBytestringCalldataCase vyperContext list
  exprBodyPreProps[qualified] exprOpenFirstOperand[qualified]
  exprSimCalldataSlice[qualified]

(* Typing identifies the unary operand; its prefix judgment supplies both runs. *)
Theorem calldata_slice_body_operand_prefix:
  (builtin_args_length_ok (CalldataSlice n) (LENGTH args) ==>
     body_exprs_full_ok cx args) /\
  (builtin_args_length_ok (CalldataSlice n) (LENGTH args) ==>
     body_exprs_prefix_ok cx args) /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
    body_const_cells_agree [(NONE,tops)] cx env es /\
    expr_body_pre cenv cx env (Builtin ann (CalldataSlice n) args) es ==>
  ?e m. args = [e] /\ expr_type e = BaseT (UintT 256) /\
    ann = BaseT (BytesT (Dynamic m)) /\ 0 < n /\ n <= m /\ m < 2 ** 256 /\ n < 2 ** 256 /\
    expr_body_pre cenv cx env e es /\
    expr_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es /\
    expr_vv_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es
Proof
  strip_tac >>
  drule exprBodyPrePropsTheory.expr_body_pre_static_facts >> strip_tac >>
  drule exprSimCalldataSliceTheory.calldata_slice_typing >> strip_tac >>
  qpat_x_assum `args = [_]` SUBST_ALL_TAC >>
  `n < 2 ** 256` by metis_tac[arithmeticTheory.LESS_EQ_LESS_TRANS] >>
  `expr_body_pre cenv cx env e es` by
    (drule exprOpenFirstOperandTheory.expr_body_pre_builtin_head >> simp[]) >>
  `body_expr_prefix_ok cx e` by
    fs[builtin_args_length_ok_def, body_exprs_prefix_ok_def] >>
  qexistsl_tac [`e`, `m`] >> simp[] >>
  qpat_x_assum `body_expr_prefix_ok cx e`
    (strip_assume_tac o CONJUNCT1 o ONCE_REWRITE_RULE [body_expr_prefix_ok_def]) >>
  first_x_assum irule >> metis_tac[]
QED
