Theory bodyFullSubscriptTuple
Ancestors exprSimAttributeProps[qualified,ignore_grammar] context[qualified,ignore_grammar]
  bodyFullSubscriptTupleSource bodyFullAttributeAdd bodyPtrAttributeCase
  exprSimTuple exprSimSource exprSimUnwrap exprSimHyps bodySimFull gasOutcomeFullCompose
  gasShadowCompilePure gasShadowCompileStmtHelpers
  gasShadow gasShadowState gasShadowCompile gasExemptCert vyperStorageTrace
  vyperStorageFootprint emitHelperProps exprLoweringProps fragExec
  loweringPosts compileEnv valueEncoding vyperTyping vyperInterpreter
  vyperState vyperAST stateRelProj tupleMemoryLayout typedCopyLayoutPtr
  exprSimHypsDefs[qualified] bodyFullPostsMods bodySubscriptTupleVVMods
  linkedValueSimulation exprBodyPreProps

Theorem subscript_tuple_vv_sim_full:
  !DF lo d ctx shadow_ctx PG func shadow_func cenv cx env ty ann obj idx es tys.
    expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
    expr_type obj = TupleT tys /\ place_type cenv obj = ValPT (TupleT tys) /\
    post_value_type cenv obj = expr_type obj /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty obj es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript ann obj idx) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_vv_sim_full_linked_layout >>
  `expr_vv_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx ty obj es` by fs[] >>
  qpat_assum `!ty e cfg. expr_vv_sim_full_mods F cfg cenv cx ty e es <=> _`
    (fn th => pure_once_rewrite_tac [GSYM th]) >>
  irule subscript_tuple_vv_sim_full_mods >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`env`, `mods`] >> first_assum ACCEPT_TAC
QED
