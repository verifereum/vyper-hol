(* The guarded VV judgment supplies both simulation conjuncts for ExtCall. *)
Theory bodyFullExtCallBodyOfVV
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodyFullOfVV bodySimFull bodySim exprSimHyps exprSimSource
  exprSimHypsDefs loweringPosts vyperInterpreter vyperTypeSystem vyperState vyperAST
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] bodyFullPostsMods[qualified]
  bodySimFullMainWidenedScratch[qualified,ignore_grammar]
  bodyAnnAssignRhsTypingMods[qualified,ignore_grammar]

Theorem extcall_body_full_ok_of_vv:
  !cx ann stat skip sig opts args dflt.
    (!DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es.
       (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
       shadow_body_inv_mods mods exps ctx shadow_ctx /\
       body_const_cells_agree mods cx env es /\
       expr_body_pre_mods mods cenv cx env (Call ann (ExtCall stat skip sig opts) args dflt) es ==>
       expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
         cenv cx ty (Call ann (ExtCall stat skip sig opts) args dflt) es) ==>
    body_expr_full_ok_mods mods exps cx (Call ann (ExtCall stat skip sig opts) args dflt)
Proof
  rpt gen_tac >> disch_then (mk_asm "vv") >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  rpt gen_tac >> strip_tac >>
  `cenv_module_pins_mods mods cenv` by
    fs[bodyInvSplitTheory.contract_inv_def] >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by
    fs[bodyInvSplitTheory.module_body_inv_def] >>
  drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >>
  strip_tac >>
  simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  conj_asm2_tac >- (
    irule expr_sim_full_of_vv >> simp[] >>
    drule_then strip_assume_tac bodyAnnAssignRhsTypingModsTheory.annassign_rhs_post_type_mods >>
    conj_tac >- (rpt strip_tac >> gvs[]) >>
    qexists_tac `rt` >> reverse conj_tac
    >- fs[post_value_type_def] >>
    rpt gen_tac >> strip_tac >>
    `vyperState$bind (eval_expr cx (Call ann (ExtCall stat skip sig opts) args dflt))
       (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
    drule_all_then ACCEPT_TAC bodyAnnAssignRhsTypingModsTheory.annassign_rhs_read_type_mods) >>
  asm "vv" irule >> metis_tac[]
QED
