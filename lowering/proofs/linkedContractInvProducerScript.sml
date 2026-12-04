(* Discharge the linked contract invariant's support premises from checking. *)
Theory linkedContractInvProducer
Ancestors
  linkedCheckedContractInv linkedCheckedDeclarationNames
  whitelistLinkedConstProps whitelistLinkedHeaderProps whitelistLinkedBodyProps
  whitelistCheckerSelectorProps bodyCallSupport bodyInvSplit
  e2eModsDefs e2eDefs compileUnit compileEnv vyperContext
  alist list pair option

Theorem checked_linked_contract_inv:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  check_contract F cx.layouts cx.txn.target mods = SOME runtime_art /\
  exports_ok cx.layouts cx.txn.target mods exps /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  IS_SOME (ALOOKUP mods NONE) /\
  cx.layouts = am.layouts /\ cx.txn.target = tx.target /\
  cx.nonreentrant_slot = lookup_nonreentrant_slot cx.layouts cx.txn.target /\
  layouts_agree_mods mods exps am tx /\
  (if cx.in_deploy then
     lower_vyper_deploy_unit_mods mods exps rp rbc = SOME unit
   else lower_vyper_runtime_unit_mods mods exps rp = SOME unit) /\
  (cx.in_deploy ==>
     IS_SOME (FST (SND (SND (SND (classify_functions_unit mods exps)))))) /\
  (vis = Deploy <=> cx.in_deploy) ==>
  contract_inv mods exps unit.cu_context
    (build_compile_env_unit mods src vis mut name args ret ss T
       with ce_target := rp.rpol_target) cx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!src tops. ALOOKUP mods src = SOME tops ==>
     (src = NONE ==> layouts_agree tops am cx.txn)` by
    (rpt gen_tac >> disch_tac >> disch_then SUBST_ALL_TAC >>
     `MEM (NONE,tops) mods` by (irule ALOOKUP_MEM >> asm_rewrite_tac[]) >>
     qpat_assum `cx.txn.target = tx.target` (fn same_target =>
       simp_tac bool_ss [layouts_agree_def, same_target]) >>
     qpat_assum `layouts_agree_mods mods exps am tx`
       (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [layouts_agree_mods_def]) >>
     simp_tac bool_ss [LET_THM, ELIM_UNCURRY] >>
     disch_then (qspecl_then [`NONE`, `tops`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  `check_contract F am.layouts cx.txn.target mods = SOME runtime_art` by
    (qpat_assum `cx.layouts = am.layouts` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `!src tops. ALOOKUP mods src = SOME tops ==>
     supported_module_headers tops /\
     (src = NONE ==> supported_declaration_headers tops)` by
    (rpt gen_tac >> strip_tac >>
     `MEM (src,tops) mods` by (irule ALOOKUP_MEM >> asm_rewrite_tac[]) >>
     qpat_assum `!src tops. _ ==> (src = NONE ==> layouts_agree tops am cx.txn)`
       (drule_then assume_tac) >>
     drule_all_then assume_tac check_contract_module_selectors_distinct >>
     drule_all_then strip_assume_tac check_contract_supported_declaration_names_mods >>
     drule_all_then assume_tac check_contract_linked_supported_consts >>
     drule_all_then strip_assume_tac check_contract_linked_supported_declaration_headers >>
     simp[supported_module_headers_def]) >>
  `am.layouts = cx.layouts` by (sym_tac >> first_assum ACCEPT_TAC) >>
  `!owner tops v m lock raw fn_name formals defaults result code.
     ALOOKUP mods owner = SOME tops /\
     MEM (FunctionDecl v m lock raw fn_name formals defaults result code) tops /\
     (owner = NONE \/ context_function_live cx (owner,fn_name)) ==>
     supported_declaration_body (main_module mods)
       (FunctionDecl v m lock raw fn_name formals defaults result code) /\
     (cx.in_deploy ==> supported_deploy_declaration (main_module mods)
       (FunctionDecl v m lock raw fn_name formals defaults result code))` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!src tops. _ ==> (src = NONE ==> layouts_agree tops am cx.txn)`
       (drule_then assume_tac) >>
     drule_all_then ACCEPT_TAC check_contract_linked_supported_function_body) >>
  irule linked_checked_contract_inv >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `runtime_art` >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `art` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `rbc` >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  map_every qexists_tac [`am`, `tx`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
