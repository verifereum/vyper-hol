(* The checker identifies the owner, but syntax support uses the main module. *)
Theory bodySelectedCheckedSyntaxMods
Ancestors
  linkedTypedBodySupport linkedConstantSubstitutionIdempotence linkedConstAnnotations
  constSubstModsCorrect vyperImportRefsProps compileUnit supportedProgram
  supportedStmtTraverse vyperTypeContract vyperTypeContractStaticMaps vyperTypeSystem
  finite_map alist option bodyCheckedLinkedSupportMods[qualified]

Theorem selected_checked_substituted_stmts_supported:
  check_contract mode layouts addr mods = SOME art /\
  check_function_body layouts addr mods art src vis mut nr args dflts ret ss /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr raw name args dflts ret ss) tops /\
  b = subst_consts_stmts_mods (consts_env_mods mods) ss /\
  linked_body_env (main_module mods) src (type_env_all_modules mods) env /\
  FDOM env.var_types = set (MAP FST args) /\ ALL_DISTINCT (MAP FST args) /\
  IS_SOME (type_stmts env ret b) ==>
  supported_stmts (main_module mods)
    (args ++ supported_stmts_bindings T b ++ supported_stmts_bindings F b) b
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALOOKUP mods NONE = SOME (main_module mods)` by
    (drule check_contract_main_module_present >>
     Cases_on `ALOOKUP mods NONE` >> simp[main_module_def]) >>
  `src = NONE ==> !name. ~MEM (StructDecl name []) (main_module mods)` by
    (disch_then SUBST_ALL_TAC >>
     drule_all_then ACCEPT_TAC bodyCheckedLinkedSupportModsTheory.linked_main_structs_nonempty) >>
  Q.SUBGOAL_THEN `src = NONE \/ imported_stmts_refs_ok b` assume_tac
  >-
    (Cases_on `src` >> simp[] >>
     rename1 `ALOOKUP mods (SOME m) = SOME tops` >>
     `MEM (SOME m,tops) mods` by metis_tac[ALOOKUP_MEM] >>
     simp[] >> drule_all check_contract_subst_imported_function_refs_ok >> simp[]) >>
  `subst_consts_stmts_mods (consts_env_mods mods) b = b` by
    (simp[] >> irule subst_consts_stmts_mods_idempotent >>
     drule checked_consts_env_mods_closed >>
     strip_tac >> rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[]) >>
  `custom_errors_stmts_ok mods b` by
    (simp[] >> drule_all checked_linked_custom_errors_after_substitution >> simp[]) >>
  qpat_x_assum `b = subst_consts_stmts_mods _ _` kall_tac >>
  qpat_x_assum `IS_SOME (type_stmts _ _ _)` (strip_assume_tac o REWRITE_RULE [IS_SOME_EXISTS]) >>
  `supported_function_body (main_module mods) vis args b` suffices_by
    simp[supported_function_body_def] >>
  irule checked_linked_typed_body_supported_on_main >> simp[] >>
  rename1 `type_stmts env ret b = SOME out` >>
  qexistsl_tac [`addr`, `art`, `env`, `layouts`, `mode`, `mods`, `out`, `ret`, `src`] >>
  pure_asm_rewrite_tac[] >> simp[]
QED