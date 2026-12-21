(* Introduce a full body judgment from a guarded word-valued stack simulation. *)
Theory bodyFullWordStackBuiltin
Ancestors
  bodyFullPreds bodyFullExprGeneric exprLoweringProps loweringPosts
  exprLowering compileEnv vyperInterpreter vyperAST vyperTypeSystem
  bodyFullWordStackMods bodyFullPostsMods[qualified]
  bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]

Theorem word_stack_builtin_body_full_intro:
  !cx ann bi args.
    (!t n. bi <> MakeArray t n) /\
    (!DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es.
      (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
      shadow_body_inv_mods mods exps ctx shadow_ctx /\
      body_const_cells_agree mods cx env es /\
      expr_body_pre_mods mods cenv cx env (Builtin ann bi args) es ==>
      is_word_type (post_value_type cenv (Builtin ann bi args)) /\
      (!sa. ?tp op sb.
        compile_expr cenv ty (Builtin ann bi args) sa = (StackValue tp op,sb)) /\
      expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx ty (Builtin ann bi args) es) ==>
    body_expr_full_ok_mods mods exps cx (Builtin ann bi args)
Proof
  rpt gen_tac >> strip_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  rpt gen_tac >> strip_tac >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >> gvs[] >>
  qpat_x_assum `!DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es. _`
    (drule_all_then strip_assume_tac) >>
  simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  irule expr_vv_sim_full_mods_of_word_stack >>
  simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  metis_tac[eval_expr_builtin_value]
QED
