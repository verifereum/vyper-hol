Theory linkedCheckedBodyCalls
Ancestors
  bodyCallSupport whitelistCheckerDecls vyperTypeContractContext
  vyperTypeContractStaticMaps vyperTypeContract vyperTypeSystem
  vyperTypeCallGraph vyperAST finite_map option list pair linkedMainConstructorCalls

Theorem check_contract_linked_body_calls_resolved:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  check_contract F cx.layouts cx.txn.target mods = SOME runtime_art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods ==>
  linked_body_calls_resolved mods cx
Proof
  strip_tac >> PURE_REWRITE_TAC [linked_body_calls_resolved_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `function_live cx.layouts cx.txn.target mods
      (live_functions cx.layouts cx.txn.target mods) (src,name)` by
    (qpat_assum `context_function_live cx (src,name)` mp_tac >>
     qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME mods`
       (fn th => simp_tac (srw_ss()) [th, context_function_live_def])) >>
  `!b checked_art. check_contract b cx.layouts cx.txn.target mods = SOME checked_art /\
      check_function_body_in_mode b vis ==>
      EVERY (\call. call IN FDOM checked_art.cta_fn_sigs) (function_int_calls dflts ss)` by
    (rpt gen_tac >> strip_tac >>
     drule_all check_contract_function_body_MEM >>
     simp[check_function_body_def] >> strip_tac >>
     qpat_assum `IS_SOME (type_stmts _ ret ss)` (strip_assume_tac o
       REWRITE_RULE [IS_SOME_EXISTS]) >>
     drule (cj 2 type_stmt_int_calls_fn_sigs) >>
     simp[function_entry_env_fn_sigs] >> strip_tac >>
     qpat_assum `well_typed_exprs (defaults_env _) dflts`
       (mp_tac o MATCH_MP (cj 4 well_typed_int_calls_fn_sigs)) >>
     simp[defaults_env_def, function_entry_env_fn_sigs, function_int_calls_def, EVERY_APPEND]) >>
  simp_tac std_ss [EVERY_MEM, FORALL_PROD, FST, SND] >>
  map_every qx_gen_tac [`call_src`, `call_name`] >> strip_tac >>
  qabbrev_tac `call_art = if vis = Deploy then art else runtime_art` >>
  qabbrev_tac `call_cx = if vis = Deploy then cx else cx with in_deploy := F` >>
  `check_contract call_cx.in_deploy cx.layouts cx.txn.target mods = SOME call_art /\
   check_function_body_in_mode call_cx.in_deploy vis` by
    (Cases_on `vis = Deploy` >>
     simp[Abbr `call_art`, Abbr `call_cx`, check_function_body_in_mode_def] >>
     fs[check_function_body_in_mode_def]) >>
  `?sig. FLOOKUP call_art.cta_fn_sigs (call_src,call_name) = SOME sig` by
    (simp[FLOOKUP_DEF] >>
     qpat_assum `!b checked_art. _ ==> EVERY _ _`
       (qspecl_then [`call_cx.in_deploy`, `call_art`] mp_tac) >>
     simp[EVERY_MEM] >> disch_then (qspec_then `(call_src,call_name)` mp_tac) >>
     asm_rewrite_tac[]) >>
  qpat_assum `check_contract call_cx.in_deploy _ _ _ = SOME call_art`
    (mp_tac o MATCH_MP (Q.INST [`cx` |-> `call_cx`] check_contract_linked_fn_sigs_declared)) >>
  simp[linked_fn_sigs_declared_def] >>
  disch_then (qspecl_then [`call_src`, `call_name`, `sig`] mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`target_tops`,`target_vis`,`target_mut`,`target_nr`,
                              `target_raw`,`target_args`,`target_defaults`,`target_body`]
    strip_assume_tac) >>
  qexists_tac `target_tops` >> simp[supported_linked_callee_def] >>
  `IS_SOME (supported_function_decl target_tops (NONE,call_name) target_vis)` by
    (irule supported_function_decl_exists >> goal_assum (drule_at Any)) >>
  Cases_on `target_vis` >> fs[include_fn_sig_def] >>
  `vis = Deploy /\ cx.in_deploy` by
    (Cases_on `vis = Deploy` >> gvs[Abbr `call_cx`]) >>
  Cases_on `call_src` >> simp[] >>
  `call_name = "__init__"` by
    (drule_all_then mp_tac check_contract_toplevel_decl_MEM_checked >>
     simp[check_toplevel_decl_def, function_header_ok_def]) >>
  qpat_x_assum `MEM (FunctionDecl Deploy target_mut _ _ _ _ _ _ _) target_tops` kall_tac >>
  gvs[] >>
  drule_all_then mp_tac checked_function_no_main_constructor_call >> simp[]
QED
