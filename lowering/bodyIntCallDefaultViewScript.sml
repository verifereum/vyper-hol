(* The defaults view retains the caller's storage and locals while the
   compiler erases the current entry from its defaults table. *)
Theory bodyIntCallDefaultView
Ancestors
  exprSimHypsDefs bodyCallSupport placeTypingProps compileEnv exprLowering
  vyperTypeEvalProofs vyperTypeInvariants vyperLookupStorage vyperContext
  bodyLinkedCallResolution bodyStorageCases exprSimSource exprBodyPreProps
  whitelistCheckerDecls vyperTypeCallGraph vyperTypeContract
  externalBodyWidths supportedProgram supportedExprTraverse compileUnit list vyperTypeSystem

Theorem expr_sim_inv_mods_defaults_view:
  expr_sim_inv_mods mods ce cx env st ==>
  expr_sim_inv_mods mods
    (cenv_without_defaults (ce with ce_module := src) key)
    (cx with stk updated_by CONS (src,name)) (env with current_src := src) st
Proof
  `env_consistent env cx st ==>
   env_consistent (env with current_src := src) (cx with stk updated_by CONS (src,name)) st` by
    (simp[env_consistent_def, env_context_consistent_def, env_scopes_consistent_def,
          env_immutables_consistent_def, current_module_def, get_tenv_stk_irrelevant,
          get_module_code_stk_irrelevant, fn_sigs_consistent_def,
          fn_sigs_declared_complete_def, toplevel_vtypes_complete_def, bare_globals_complete_def,
          bare_global_assignable_complete_def, flag_members_complete_def] >>
     strip_tac >> gvs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `place_map_tables_agree_on_defined
      (cenv_without_defaults (ce with ce_module := src) key) (env with current_src := src) =
    place_map_tables_agree_on_defined ce env` by
    (irule place_map_tables_agree_on_defined_cong >> simp[cenv_without_defaults_def]) >>
  simp[expr_sim_inv_mods_def, get_module_code_stk_irrelevant, get_tenv_stk_irrelevant,
       functions_well_typed_stk_irrelevant, context_well_typed_stk_irrelevant,
       bare_globals_layout_def, cenv_without_defaults_def] >>
  strip_tac >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> rename1 `FLOOKUP env.bare_globals (owner,id) = SOME ty` >>
      qpat_assum `!s id t. FLOOKUP env.bare_globals (s,id) = SOME t /\ _ ==> _`
        (qspecl_then [`owner`, `id`, `ty`] mp_tac) >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem selected_default_expr_widths:
  env_consistent env cx st /\ well_typed_expr (defaults_env env) e ==>
  byte_widths_expr e
Proof
  strip_tac >> irule well_typed_expr_byte_widths >>
  qpat_assum `well_typed_expr _ e` (irule_at Any) >>
  fs[defaults_env_def, env_consistent_def, env_context_consistent_def] >> simp[]
  >> (bossLib.gvs [])
QED

Theorem selected_default_decode_occurs:
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  supported_exprs_exists (expr_abi_decode_target_root target) dflts ==>
  EXISTS (occurs_abi_decode_target target o SND) mods
Proof
  strip_tac >> simp[EXISTS_MEM, pairTheory.EXISTS_PROD] >>
  qexistsl_tac [`src`, `tops`] >> conj_tac >- metis_tac[alistTheory.ALOOKUP_MEM] >>
  simp[occurs_abi_decode_target_def, EXISTS_MEM] >>
  qexists_tac `FunctionDecl vis mut nr rr name args dflts ret ss` >>
  simp[declaration_abi_decode_target_def]
QED
