(* Link checked call signatures to source declarations, including deploy entries. *)
Theory bodyLinkedCallResolution
Ancestors
  bodyCallSupport bodyInvSplit bodyMainModuleProps bodyInvCodeProps
  exprSimHypsDefs supportedDecls supportedProgram supportedExprTraverse
  vyperTypeContract whitelistCheckerDecls
  vyperTypeCallGraph vyperTypeInvariants alist finite_map list pair

Theorem supported_body_calls_resolve:
  contract_inv mods exps ctx cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\
  EVERY (\c. c IN FDOM env.fn_sigs) calls /\
  EVERY (\c. FST c = NONE ==>
    IS_SOME (supported_function_decl (main_module mods) c Internal)) calls ==>
  EVERY (source_body_call_supported cx) calls
Proof
  strip_tac >>
  drule_then assume_tac contract_inv_main_module >>
  drule_then assume_tac contract_inv_module_codes >>
  fs[EVERY_MEM, FORALL_PROD] >>
  map_every qx_gen_tac [`src`, `name`] >> strip_tac >>
  Cases_on `src`
  >- (simp[source_body_call_supported_def, supported_linked_callee_def] >>
      fs[contract_inv_def] >> res_tac >> simp[]) >>
  rename1 `MEM (SOME sid,name) calls` >>
  `fn_sigs_consistent env.fn_sigs cx /\ fn_sigs_live env.fn_sigs cx /\
    linked_fn_sigs_declared mods cx env.fn_sigs` by
    fs[expr_sim_inv_mods_def, env_consistent_def, env_context_consistent_def] >>
  `(SOME sid,name) IN FDOM env.fn_sigs` by
    (qpat_assum `!src fn. MEM (src,fn) calls ==> _ IN FDOM _`
       (qspecl_then [`SOME sid`,`name`] mp_tac) >> simp[]) >>
  `?sig. FLOOKUP env.fn_sigs (SOME sid,name) = SOME sig` by
    simp[FLOOKUP_DEF] >>
  pop_assum strip_assume_tac >>
  `?target. get_module_code cx (SOME sid) = SOME target` by
    (qpat_assum `fn_sigs_consistent _ _` mp_tac >>
     simp_tac bool_ss [fn_sigs_consistent_def] >>
     disch_then (qspecl_then [`SOME sid`,`name`,`sig`] mp_tac) >>
     simp[] >> strip_tac >> goal_assum drule) >>
  `!ts. mods <> [(NONE,ts)]` by (rpt strip_tac >> gvs[ALOOKUP_def]) >>
  `context_function_live cx (SOME sid,name)` by
    (qpat_assum `fn_sigs_live _ _` mp_tac >>
     simp_tac bool_ss [fn_sigs_live_def] >>
     disch_then (qspecl_then [`(SOME sid,name)`,`sig`] mp_tac) >> simp[]) >>
  qpat_x_assum `linked_fn_sigs_declared _ _ _` mp_tac >>
  simp[linked_fn_sigs_declared_def] >>
  disch_then (qspecl_then [`SOME sid`, `name`, `sig`] mp_tac) >>
  simp[] >> strip_tac >>
  `cx_tops cx = main_module mods` by simp[gasContextTheory.cx_tops_def] >>
  `supported_module_headers tops /\
    supported_declaration_body (main_module mods)
      (FunctionDecl vis mut nr raw name args dflts sig.ret_ty ss) /\
    (cx.in_deploy ==> supported_deploy_declaration (main_module mods)
      (FunctionDecl vis mut nr raw name args dflts sig.ret_ty ss))` by
    (fs[contract_inv_def] >> res_tac >> simp[]) >>
  simp[source_body_call_supported_def] >>
  conj_tac
  >- (simp[supported_linked_callee_def] >>
      drule_then assume_tac supported_function_decl_exists >>
      Cases_on `vis` >> fs[include_fn_sig_def]) >>
  qexistsl [`vis`, `raw`] >> simp[]
QED
