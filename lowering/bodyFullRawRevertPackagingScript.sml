(* Packaging the RawRevert value judgment using the shared stack conversion. *)
Theory bodyFullRawRevertPackaging
Ancestors
  bodyFullShadowBodyInv bodyFullTerminalStack
  bodyFullPreds bodyFullExprGeneric
  vyperSystemControl exprLowering builtinSystem compileEnv vyperAST
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  bodyFullPostsMods[qualified]
Libs
  pairLib

Theorem raw_revert_body_full_from_value:
  (!cx ann args dflt DF lo d PG tops ctx shadow_ctx func shadow_func
      cenv env ty es.
    (!cenv ty e.
       gas_shadow_compiles (lower_value compile_expr cenv ty e)
         (lower_value compile_expr cenv ty (gas_shadow_expr e))) /\
    body_exprs_full_ok_mods mods exps cx args /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Call ann RawRevert args dflt) es ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Call ann RawRevert args dflt) es) ==>
  !cx ann es dflt.
    (!cenv ty e.
       gas_shadow_compiles (lower_value compile_expr cenv ty e)
         (lower_value compile_expr cenv ty (gas_shadow_expr e))) /\
    body_exprs_full_ok_mods mods exps cx es ==>
    body_expr_full_ok_mods mods exps cx (Call ann RawRevert es dflt)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac[bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `cenv.ce_module = src` by fs[bodyInvSplitTheory.module_body_inv_def] >> gvs[] >>
  rename1 `expr_body_pre_mods _ _ _ _ (Call ann RawRevert args dflt) est` >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Call ann RawRevert args dflt) est` by metis_tac[] >>
  simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  irule expr_vv_sim_full_mods_of_terminal_stack >>
  simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened, raw_revert_no_success] >>
  gen_tac >> Cases_on `args`
  >- (simp[Once compile_expr_def, compile_call_def] >> pairarg_tac >> simp[]) >>
  rename1 `compile_expr _ _ (Call _ RawRevert (_::rest) _) _` >>
  Cases_on `rest`
  >- (simp[Once compile_expr_def, compile_call_def] >>
      pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
  simp[Once compile_expr_def, compile_call_def] >> pairarg_tac >> simp[]
QED
