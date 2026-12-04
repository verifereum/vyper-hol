Theory bodySelectedImportedCallKeys
Ancestors
  vyperImportRefs vyperImportRefsProps vyperTypeCallGraph vyperAST list pair alist
  whitelistLinkedBodyCallSites[qualified]

(* Read the imported-call guard on the exact call keys retained by the
   selected environment, i.e. after substitution and excluding defaults. *)
Theorem checked_imported_selected_call_keys:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods (SOME src) = SOME tops /\
  MEM (FunctionDecl vis mut nr raw name args dflts ret ss) tops ==>
  EVERY (imported_call_refs_ok o IntCall)
    (int_calls_stmts (subst_consts_stmts_mods (consts_env_mods mods) ss))
Proof
  strip_tac >>
  `MEM (SOME src,tops) mods` by drule_then ACCEPT_TAC ALOOKUP_MEM >>
  drule_all_then strip_assume_tac check_contract_subst_imported_function_refs_ok >>
  (* The canonical guard is loaded through whitelistLinkedBodyCallSites. *)
  drule_then assume_tac
    (cj 2 (DB.fetch "linkedMainConstructorCalls" "imported_stmt_main_constructor_calls")) >>
  simp[EVERY_MEM, FORALL_PROD, imported_call_refs_ok_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[]
QED
