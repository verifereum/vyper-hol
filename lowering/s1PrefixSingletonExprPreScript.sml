Theory s1PrefixSingletonExprPre
Ancestors
  bodyFullPredsMods bodyFullPostsMods bodyInvCodeProps contractInvContextProps
  bodySim exprSimHypsDefs alist vyperTypeSystem list bodyCallSupport vyperContext

Theorem body_inv_expr_body_pre_iff:
  body_inv tops ctx cenv cx ==>
  (expr_body_pre_mods [(NONE,tops)] cenv cx env e es <=>
   expr_body_pre cenv cx env e es)
Proof
  strip_tac >>
  drule_then assume_tac body_inv_contract >>
  drule_then assume_tac contract_inv_singleton_source_modules >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then strip_assume_tac body_inv_module_locations >>
  drule_then strip_assume_tac body_inv_main_code >>
  drule_then assume_tac body_inv_unit_immutable_layout >>
  `immutable_section_layout_mods [(NONE,tops)] cenv` by
    (qpat_assum `cenv.ce_modules = _` (fn eq =>
       qpat_assum `immutable_section_layout_mods cenv.ce_modules cenv`
         (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e) ==>
   EVERY (\c. FST c = NONE) (int_calls_expr e)` by
    (simp[EVERY_MEM, pairTheory.FORALL_PROD, source_body_call_supported_def,
          get_module_code_def, ALOOKUP_def] >>
     rpt strip_tac >> res_tac >> gvs[AllCaseEqs()]) >>
  simp[expr_body_pre_split_def, expr_sim_inv_mods_singleton] >>
  eq_tac >- (strip_tac >>
    fs[expr_body_pre_mods_def, type_env_def, type_env_all_modules_def,
       finite_mapTheory.FUNION_FEMPTY_2] >>
    mp_tac expr_sim_inv_mods_singleton >> simp[]) >>
  simp[]
QED
