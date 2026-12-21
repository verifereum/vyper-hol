(* The calldata slice consumes its unary child's joint judgment. *)
Theory bodyFullBuiltinBytestringCalldataCase
Ancestors
  bodyFullShadowBodyInv bodyFullPreds bodySimFull exprSimCalldataSlice exprSimHypsDefs
  vyperContext vyperAST list
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] bodyFullPostsMods[qualified]
  bodyFullWordNotSource[qualified] bodySimFullMainWidenedFacts[qualified,ignore_grammar]
  exprBodyPreProps[qualified]

Theorem calldata_slice_body_operand_full:
  (builtin_args_length_ok (CalldataSlice n) (LENGTH args) ==>
     body_exprs_full_ok_mods mods exps cx args) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin ann (CalldataSlice n) args) es ==>
  ?e m. args = [e] /\ expr_type e = BaseT (UintT 256) /\
    ann = BaseT (BytesT (Dynamic m)) /\ 0 < n /\ n <= m /\ m < 2 ** 256 /\ n < 2 ** 256 /\
    expr_body_pre_mods mods cenv cx env e es /\
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es
Proof
  strip_tac >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  disch_then (strip_assume_tac o MATCH_MP calldata_slice_typing) >>
  qpat_x_assum `args = [e]` SUBST_ALL_TAC >>
  `n < 2 ** 256` by metis_tac[arithmeticTheory.LESS_EQ_LESS_TRANS] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (`expr_sim_inv_mods mods cenv cx env es` by
       (drule_then ACCEPT_TAC exprBodyPrePropsTheory.expr_body_pre_mods_inv) >>
     irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ (CalldataSlice _) _) _`
       (irule_at Any) >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    (qpat_x_assum `builtin_args_length_ok _ _ ==> _` mp_tac >>
     simp[builtin_args_length_ok_def, bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  qexistsl_tac [`e`, `m`] >> simp[] >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
  disch_then (fn th => rewrite_tac [GSYM th, GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  qpat_x_assum `body_expr_full_ok_mods _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  qpat_x_assum `!DF lo d PG src tops ctx sc f sf ce en ty st. _ ==>
    expr_sim_full_mods F _ _ _ _ _ _ /\ _` irule >>
  metis_tac[]
QED
