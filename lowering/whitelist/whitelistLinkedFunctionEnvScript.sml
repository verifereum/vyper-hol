Theory whitelistLinkedFunctionEnv
Ancestors
  compileUnit alist list pair finite_map e2eDefs vyperAST vyperTypeContract
  vyperImportRefs vyperImportRefsProps vyperTypeContractContext
  vyperTypeContractStaticMaps whitelistLinkedBodyEnv whitelistLinkedBodyData
  whitelistLinkedBodyTypes

Theorem checked_main_lookup:
  check_contract mode layouts addr mods = SOME art ==>
  ALOOKUP mods NONE = SOME (main_module mods)
Proof
  disch_then (mp_tac o MATCH_MP check_contract_main_module_present) >>
  Cases_on `ALOOKUP mods NONE` >> simp[main_module_def]
QED

Theorem checked_main_structs_nonempty:
  check_contract mode layouts addr mods = SOME art ==>
  !name. ~MEM (StructDecl name []) (main_module mods)
Proof
  strip_tac >> drule checked_main_lookup >> strip_tac >> rpt strip_tac >>
  drule_all check_contract_toplevel_decl_MEM_checked >> simp[check_toplevel_decl_def]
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
    (Cases_on `src` >> qpat_assum `linked_body_data_env tops _ _` mp_tac
     >- (qpat_assum `ALOOKUP mods NONE = SOME tops`
           (fn th => simp_tac bool_ss [main_module_def, th, optionTheory.option_case_def])) >>
     simp_tac bool_ss [linked_body_data_env_def, optionTheory.NOT_SOME_NONE] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  rewrite_tac[linked_body_env_def] >> pure_asm_rewrite_tac[] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> drule_all checked_entry_var_type >> simp[]) >>
  drule checked_assignable_globals >> simp[]
QED
