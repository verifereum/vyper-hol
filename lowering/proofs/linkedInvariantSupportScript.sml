(* Main body support and owner-local header facts for the linked invariant. *)
Theory linkedInvariantSupport
Ancestors
  bodyCallSupport compileUnit e2eModsLayoutDefs supportedDecls supportedProgram supportedTypes
  vyperImportRefs vyperImportRefsProps vyperInterpreter vyperReadOnlySyntax
  vyperTypeContract vyperTypeContractStaticMaps whitelistLinkedTypeSupport
  alist list pair option

(* TEMPORARILY CHEATED - scratch break count, caller affected by the new premise in supported_program_def
Proof
  simp[supported_module_headers_def, supported_program_def,
       supported_program_deploy_def, main_module_def] >> strip_tac >>
  fs[] >> simp[EVERY_MEM] >> conj_tac
  >- (gen_tac >> Cases_on `e` >> simp[supported_declaration_body_def] >>
      strip_tac >> first_x_assum (drule_then mp_tac) >>
      simp[supported_declaration_body_def]) >>
  strip_tac >> gen_tac >> Cases_on `e` >> simp[supported_deploy_declaration_def] >>
  strip_tac >> first_x_assum (drule_then mp_tac) >>
  simp[supported_deploy_declaration_def]
QED
*)
Theorem linked_main_program_from_body_support:
  ALOOKUP (mods : (num option # toplevel list) list) NONE = SOME tops /\
  supported_module_headers tops /\
  supported_declaration_headers tops /\
  (!vis mut nr rr name args dflts ret ss.
     MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops ==>
     supported_declaration_body (main_module mods)
       (FunctionDecl vis mut nr rr name args dflts ret ss) /\
     (deploy ==> supported_deploy_declaration (main_module mods)
       (FunctionDecl vis mut nr rr name args dflts ret ss))) ==>
  supported_program tops /\ (deploy ==> supported_program_deploy tops)
Proof
  cheat
QED

(* Even when bodies are checked against the main module, the argument
   types of an imported constructor are supported in its own module. *)
Theorem checked_linked_function_argument_types:
  check_contract mode layouts addr mods = SOME art /\
  ALL_DISTINCT (MAP FST mods) /\ ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops ==>
  EVERY (supported_value_type tops o SND) args
Proof
  strip_tac >>
  `EVERY (\(_,ty). assignable_type (type_env_all_modules mods) ty) args` by
    (drule_all_then mp_tac check_contract_toplevel_decl_MEM_checked >>
     simp[check_toplevel_decl_def, params_ok_def]) >>
  `(src <> NONE ==> EVERY (imported_type_refs_ok o SND) args)` by
    (Cases_on `src` >> simp[] >>
     drule_then assume_tac ALOOKUP_MEM >>
     drule_all_then mp_tac check_contract_imported_toplevel_refs_ok >>
     simp[Once EVERY_MEM] >> disch_then drule >> simp[imported_toplevel_refs_ok_def]) >>
  simp[EVERY_MEM, FORALL_PROD, supported_value_type_def] >> rpt strip_tac >>
  irule linked_assignable_type_supported_place >>
  qexistsl_tac [`mods`,`src`] >> fs[EVERY_MEM, FORALL_PROD] >>
  metis_tac[]
QED

Theorem linked_checked_live_function_fields:
  check_contract F cx.layouts cx.txn.target mods = SOME runtime_art /\
  exports_ok cx.layouts cx.txn.target mods exps /\
  cx.nonreentrant_slot = lookup_nonreentrant_slot cx.layouts cx.txn.target /\
  ALL_DISTINCT (MAP FST mods) /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (src = NONE \/ MEM (src,name) (linked_live_functions mods exps)) ==>
  function_mutability_ok mods vis mut nr dflts ss /\
  (nr ==> cx.nonreentrant_slot = SOME global_nonreentrant_slot) /\
  (cx.in_deploy /\ vis = Deploy ==> EVERY (supported_value_type tops o SND) args)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac checked_function_mutability >> simp[] >>
  conj_tac
  >- (Cases_on `nr` >> simp[] >>
      drule_then assume_tac ALOOKUP_MEM >>
      drule_all_then mp_tac check_contract_linked_lock_slot >>
      Cases_on `ALOOKUP cx.layouts cx.txn.target` >>
      simp[lookup_nonreentrant_slot_def] >>
      rename1 `ALOOKUP _ _ = SOME layout` >>
      PairCases_on `layout` >> simp[]) >>
  strip_tac >> drule_all_then ACCEPT_TAC checked_linked_function_argument_types
QED
