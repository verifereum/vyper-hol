Theory s1PrefixIntCallDefaultsView
Ancestors
  bodySim bodyInvSplit exprLowering bodyCallSupport vyperContext alist
  bodyIntCallDefaultAllocationFrame exprSimHypsDefs constSubstCorrect allocLimits list

Theorem body_inv_without_defaults:
  body_inv tops ctx ce cx ==>
  body_inv tops ctx (cenv_without_defaults ce name)
    (cx with stk updated_by CONS (NONE,name))
Proof
  simp[body_inv_split_def, contract_inv_def, module_body_inv_def,
       cenv_module_pins_split_def, cenv_module_pins_mods_def,
       immutable_section_layout_mods_def, linked_body_calls_resolved_def,
       cenv_without_defaults_def, get_tenv_def, ALOOKUP_def, ALOOKUP_FILTER,
       compileEnvTheory.nsid_to_string_def] >>
  rpt strip_tac >> gvs[] >> res_tac >> fs[]
QED

Theorem default_pres_without_defaults:
  EVERY (\e. expr_body_pre_mods mods ce cx env e st) ds /\
  well_typed_exprs (defaults_env env) ds ==>
  EVERY (\e. expr_body_pre_mods mods (cenv_without_defaults ce key) cx env e st) ds
Proof
  strip_tac >>
  `!es c. alloc_limits_exprs c es = EVERY (alloc_limits_expr c) es` by
    (Induct >> simp[alloc_limits_expr_def]) >>
  `EVERY (alloc_limits_expr ce) ds` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `EVERY (\e. expr_body_pre_mods _ _ _ _ e _) ds`
       (drule_then (strip_assume_tac o REWRITE_RULE [expr_body_pre_mods_def]) o
        BETA_RULE o REWRITE_RULE [EVERY_MEM]) >> first_assum ACCEPT_TAC) >>
  `EVERY (alloc_limits_expr (cenv_without_defaults ce key)) ds` by
    (qpat_assum `!es c. alloc_limits_exprs c es = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     `alloc_limits_exprs (cenv_without_defaults ce key) ds = alloc_limits_exprs ce ds` by
       (irule intcall_args_pure_allocs_frame >> simp[cenv_without_defaults_def] >>
        qexists_tac `env` >> first_assum ACCEPT_TAC) >>
     fs[]) >>
  `place_map_tables_agree_on_defined (cenv_without_defaults ce key) env =
   place_map_tables_agree_on_defined ce env` by
    (irule placeTypingPropsTheory.place_map_tables_agree_on_defined_cong >>
     simp[cenv_without_defaults_def]) >>
  `unallocated_bare_global_root (cenv_without_defaults ce key) env =
      unallocated_bare_global_root ce env` by
    (simp[FUN_EQ_THM] >> Cases >>
     simp[unallocated_bare_global_root_def,cenv_without_defaults_def]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_assum `EVERY (\e. expr_body_pre_mods _ _ _ _ e _) ds`
    (drule_then mp_tac o BETA_RULE o REWRITE_RULE [EVERY_MEM]) >>
  qpat_assum `EVERY (alloc_limits_expr (cenv_without_defaults ce key)) ds`
    (drule_then assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp_tac bool_ss [expr_body_pre_mods_def] >>
  strip_tac >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    (qpat_assum `expr_sim_inv_mods mods ce cx env st` mp_tac >>
     qpat_assum `place_map_tables_agree_on_defined _ _ = _` (fn th =>
        simp_tac (srw_ss()) [expr_sim_inv_mods_def, bare_globals_layout_def,
          th, cenv_without_defaults_def]) >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC),
    asm_rewrite_tac []]
QED
