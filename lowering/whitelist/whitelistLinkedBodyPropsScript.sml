Theory whitelistLinkedBodyProps
Ancestors
  compileUnit alist list pair finite_map supportedExprs supportedTypes
  vyperTypeContractContext e2eDefs supportedProgram vyperAST vyperTypeContract
  vyperImportRefs vyperImportRefsProps vyperTypeContractStaticMaps
  whitelistCheckerDecls whitelistLinkedBodyEnv whitelistLinkedBodyCalls
  whitelistLinkedBodyExprs whitelistLinkedBodyData whitelistLinkedBodyTypes
  linkedTypedBodySupport bodyCheckedLinkedSupportMods[qualified]

Theorem checked_main_lookup:
  check_contract mode layouts addr mods = SOME art ==>
  ALOOKUP mods NONE = SOME (main_module mods)
Proof
  disch_then (mp_tac o MATCH_MP check_contract_main_module_present) >>
  Cases_on `ALOOKUP mods NONE` >> simp[main_module_def]
QED

(* Only unqualified data facts depend on the selected module's declarations. *)
Theorem linked_body_data_env_on_main:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ linked_body_data_env tops src env ==>
  linked_body_data_env (main_module mods) src env
Proof
  strip_tac >> Cases_on `src = NONE`
  >- (drule_then assume_tac checked_main_lookup >> gvs[]) >>
  fs[linked_body_data_env_def] >> first_assum ACCEPT_TAC
QED

Theorem checked_main_structs_nonempty:
  check_contract mode layouts addr mods = SOME art ==>
  !name. ~MEM (StructDecl name []) (main_module mods)
Proof
  strip_tac >> drule_then assume_tac checked_main_lookup >>
  drule_all_then ACCEPT_TAC bodyCheckedLinkedSupportModsTheory.linked_main_structs_nonempty
QED

Theorem checked_main_body_type_facts:
  check_contract mode layouts addr mods = SOME art ==>
  linked_body_type_facts (main_module mods) (src:num option) (type_env_all_modules mods)
Proof
  strip_tac >> drule checked_main_lookup >> strip_tac >>
  drule_all linked_checked_body_type_facts >>
  simp[linked_body_type_facts_def] >> metis_tac[]
QED

Theorem checked_owner_function_imports:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops ==>
  src = NONE \/ (EVERY (imported_type_refs_ok o SND) args /\
                 imported_exprs_refs_ok dflts /\ imported_stmts_refs_ok ss)
Proof
  strip_tac >> Cases_on `src` >> simp[] >>
  drule ALOOKUP_MEM >> strip_tac >>
  drule_all check_contract_imported_toplevel_refs_ok >>
  simp[EVERY_MEM] >>
  disch_then (qspec_then `FunctionDecl vis mut nr rr name args dflts ret ss` mp_tac) >>
  simp[imported_toplevel_refs_ok_def, EVERY_MEM]
QED

Triviality checked_assignable_globals:
  check_contract mode layouts (addr:160 word) mods = SOME art ==>
  !k ty. FLOOKUP art.cta_bare_global_assignable k = SOME ty ==>
         FLOOKUP art.cta_bare_globals k = SOME ty
Proof
  strip_tac >> gen_tac >> PairCases_on `k` >> rpt strip_tac >>
  Cases_on `mode`
  >- (mp_tac (Q.INST [`sources` |-> `[(addr,mods)]`,
                       `tx` |-> `empty_call_txn with target := addr`]
                check_contract_bare_global_assignable_consistent_deploy) >>
      simp[] >> disch_then drule >> strip_tac >> simp[]) >>
  mp_tac (Q.INST [`sources` |-> `[(addr,mods)]`,
                   `tx` |-> `empty_call_txn with target := addr`]
            check_contract_bare_global_assignable_consistent_initial) >>
  simp[] >> disch_then drule >> strip_tac >> simp[]
QED

Triviality checked_entry_var_type:
  params_ok (type_env_all_modules mods) args /\
  FLOOKUP (function_entry_env art mods src vis args).var_types x = SOME ty ==>
  assignable_type (type_env_all_modules mods) ty
Proof
  simp[function_entry_env_def, params_ok_def] >> strip_tac >>
  drule_all FOLDL_extend_local_args_var_types_range >>
  simp[artifact_env_def] >> strip_tac >> gvs[EVERY_MEM, FORALL_PROD] >>
  first_x_assum drule >> simp[]
QED

Theorem checked_main_function_entry_env:
  check_contract mode am.layouts tx.target mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ (src = NONE ==> layouts_agree tops am tx) /\
  params_ok (type_env_all_modules mods) args /\
  env = (function_entry_env art mods src vis args with fn_sigs := fs) /\
  linked_body_calls_env (main_module mods) src env ==>
  linked_body_env (main_module mods) src (type_env_all_modules mods) env
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_then (qspec_then `src` assume_tac) (GEN_ALL checked_main_body_type_facts) >>
  `linked_body_type_facts tops src (type_env_all_modules mods)` by
    (drule_all linked_checked_body_type_facts >> simp[]) >>
  `env.type_defs = type_env_all_modules mods /\
   env.toplevel_vtypes = art.cta_toplevel_vtypes /\
   env.bare_globals = art.cta_bare_globals /\
   env.bare_global_assignable = art.cta_bare_global_assignable /\
   env.event_fields = art.cta_event_fields` by
    simp[function_entry_env_def, artifact_env_def, FOLDL_extend_local_args_static] >>
  `linked_body_data_env tops src env` by
    (irule linked_checked_data_env >> simp[] >>
     qexistsl_tac [`am`, `art`, `mode`, `mods`, `tx`] >> simp[] >>
     fs[linked_body_type_facts_def]) >>
  `linked_body_data_env (main_module mods) src env` by
    drule_all_then ACCEPT_TAC linked_body_data_env_on_main >>
  rewrite_tac[linked_body_env_def] >> pure_asm_rewrite_tac[] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> drule_all checked_entry_var_type >> simp[]) >>
  drule checked_assignable_globals >> simp[]
QED

Triviality linked_checked_body_supported:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  am.layouts = layouts /\ tx.target = addr /\
  (src = NONE ==> layouts_agree tops am tx) /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (mode ==> vis = Deploy) /\
  check_function_body layouts addr mods art src vis mut nr args dflts ret ss ==>
  supported_function_body (main_module mods) vis args ss /\
  (vis <> Deploy ==> EVERY (supported_pure_expr (main_module mods)) dflts)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  gvs[] >>
  drule_all_then assume_tac checked_owner_function_imports >>
  Q.SUBGOAL_THEN `src = NONE \/ imported_stmts_refs_ok ss` assume_tac
  >- metis_tac[] >>
  Q.SUBGOAL_THEN `src = NONE \/ imported_exprs_refs_ok dflts` assume_tac
  >- metis_tac[] >>
  drule_all linked_checked_body_calls >> strip_tac >>
  qabbrev_tac `entry = function_entry_env art mods src vis args` >>
  qabbrev_tac `env = entry with fn_sigs := fs` >>
  qpat_assum `check_function_body _ _ _ _ _ _ _ _ _ _ _ _`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac o
     SIMP_RULE bool_ss [check_function_body_def, LET_THM]) >>
  `linked_body_env (main_module mods) src (type_env_all_modules mods) env` by
    (irule checked_main_function_entry_env >> simp[] >>
     qexistsl_tac [`am`, `args`, `art`, `fs`, `mode`, `tx`, `vis`] >>
     simp[Abbr `env`, Abbr `entry`]) >>
  `FDOM env.var_types = set (MAP FST args)` by
    simp[Abbr `env`, Abbr `entry`, function_entry_env_var_types_fdom] >>
  `ALL_DISTINCT (MAP FST args)` by fs[params_ok_def] >>
  `src = NONE ==> ALOOKUP mods NONE = SOME (main_module mods)` by
    (drule checked_main_lookup >> simp[]) >>
  `src = NONE ==> !name. ~MEM (StructDecl name []) (main_module mods)` by
    (drule checked_main_structs_nonempty >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `IS_SOME (type_stmts env ret ss)`
        (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
      irule (INST_TYPE [alpha |-> ``:160 word``]
        checked_linked_typed_body_supported_on_main) >>
      simp[] >> rename1 `type_stmts env ret ss = SOME out` >>
      qexistsl_tac [`tx.target`, `art`, `env`, `am.layouts`, `mode`, `mods`,
                    `out`, `ret`, `src`] >>
      pure_asm_rewrite_tac[] >> simp[]) >>
  strip_tac >>
  `~mode` by metis_tac[] >>
  `env = entry` by simp[Abbr `env`] >>
  `linked_body_env (main_module mods) src (type_env_all_modules mods) (defaults_env entry)` by
    metis_tac[linked_body_env_defaults] >>
  drule linked_well_typed_expr_supported >>
  disch_then (qspec_then `type_env_all_modules mods`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  `well_typed_exprs (defaults_env entry) dflts` by simp[Abbr `entry`] >>
  qpat_assum `!env es. well_typed_exprs env es ==> _`
    (qspecl_then [`defaults_env entry`, `dflts`] mp_tac) >> simp[]
QED

Theorem check_contract_linked_supported_function_body:
  check_contract F cx.layouts cx.txn.target mods = SOME runtime_art /\
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  am.layouts = cx.layouts /\
  ALOOKUP mods src = SOME tops /\
  (src = NONE ==> layouts_agree tops am cx.txn) /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (src = NONE \/ context_function_live cx (src,name)) ==>
  supported_declaration_body (main_module mods) (FunctionDecl vis mut nr rr name args dflts ret ss) /\
  (cx.in_deploy ==> supported_deploy_declaration (main_module mods)
    (FunctionDecl vis mut nr rr name args dflts ret ss))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `!mode a. check_contract mode cx.layouts cx.txn.target mods = SOME a /\
    (mode ==> vis = Deploy) /\
    check_function_body cx.layouts cx.txn.target mods a src vis mut nr args dflts ret ss ==>
    supported_function_body (main_module mods) vis args ss /\
    (vis <> Deploy ==> EVERY (supported_pure_expr (main_module mods)) dflts)` by
    (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
     mp_tac (Q.INST [`layouts` |-> `(cx:evaluation_context).layouts`,
                    `addr` |-> `cx.txn.target`, `tx` |-> `cx.txn`, `art` |-> `a`]
             linked_checked_body_supported) >> simp[]) >>
  `function_live cx.layouts cx.txn.target mods
     (live_functions cx.layouts cx.txn.target mods) (src,name)` by
    (Cases_on `src`
     >- (irule module_allocated_function_live >> qexists_tac `tops` >> simp[] >>
         irule check_contract_main_module_allocated >>
         qexistsl_tac [`runtime_art`, `F`, `mods`] >> simp[]) >>
     qpat_x_assum `_ = NONE \/ context_function_live _ _` mp_tac >>
     simp[context_function_live_def]) >>
  Cases_on `vis = Deploy`
  >- (qpat_x_assum `vis = Deploy` SUBST_ALL_TAC >>
      simp[supported_declaration_body_def, supported_deploy_declaration_def] >>
      strip_tac >>
      `check_contract T cx.layouts cx.txn.target mods = SOME art` by fs[] >>
      `check_function_body cx.layouts cx.txn.target mods art src Deploy mut nr args dflts ret ss` by
        (irule check_contract_live_deploy_function_body_MEM >> simp[] >>
         qexistsl_tac [`name`, `rr`] >> simp[]) >>
      `supported_function_body (main_module mods) Deploy args ss` by
        (qpat_assum `!mode a. _` (qspecl_then [`T`, `art`] mp_tac) >> simp[]) >>
      `params_ok (type_env_all_modules mods) args` by fs[check_function_body_def] >>
      drule_all checked_owner_function_imports >> strip_tac >>
      `linked_body_type_facts (main_module mods) src (type_env_all_modules mods)` by
        (drule (GEN_ALL checked_main_body_type_facts) >>
         disch_then (qspec_then `src` ACCEPT_TAC)) >>
      fs[supported_value_type_def, EVERY_MEM, FORALL_PROD, params_ok_def,
         linked_body_type_facts_def] >> metis_tac[]) >>
  `check_function_body cx.layouts cx.txn.target mods runtime_art src vis mut nr args dflts ret ss` by
    (irule check_contract_function_body_MEM >> simp[check_function_body_in_mode_def] >>
     conj_tac >- (qexists_tac `F` >> simp[]) >>
     qexistsl_tac [`name`, `rr`] >> simp[]) >>
  `supported_function_body (main_module mods) vis args ss /\
   EVERY (supported_pure_expr (main_module mods)) dflts` by
    (qpat_assum `!mode a. _` (qspecl_then [`F`, `runtime_art`] mp_tac) >> simp[]) >>
  `EVERY (supported_default_expression (main_module mods)) dflts` by
    (simp[EVERY_MEM, supported_default_expression_def, supported_expr_def] >>
     rpt strip_tac >> disj1_tac >>
     fs[EVERY_MEM] >> first_x_assum irule >> simp[]) >>
  Cases_on `vis` >> gvs[supported_declaration_body_def, supported_pure_exprs_every,
                        supported_deploy_declaration_def]
QED
