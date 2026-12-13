(* The linked checker and entry layout supply the shared body invariant. *)
Theory linkedCheckedContractInv
Ancestors
  linkedCheckedBodyCalls linkedEntryStructAcyclic linkedStructFields linkedInvariantSupport
  entryModuleLocations e2eModsDefs bodyInvSplit bodyCallSupport supportedProgram
  supportedDecls vyperReadOnlySyntax vyperTypeCallGraphSoundness
  vyperTypeContractContext vyperTypeContract vyperContext vyperInterpreter
  compileUnit compileEnv e2eDefs whitelistCheckerGate alist list pair option

Theorem linked_checked_contract_inv:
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
  (!src tops. ALOOKUP mods src = SOME tops ==>
     supported_module_headers tops /\
     (src = NONE ==> supported_declaration_headers tops)) /\
  (!src tops vis mut nr rr name args dflts ret ss.
     ALOOKUP mods src = SOME tops /\
     MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
     (src = NONE \/ context_function_live cx (src,name)) ==>
     supported_declaration_body (main_module mods)
       (FunctionDecl vis mut nr rr name args dflts ret ss) /\
     (cx.in_deploy ==> supported_deploy_declaration (main_module mods)
       (FunctionDecl vis mut nr rr name args dflts ret ss))) /\
  (vis = Deploy <=> cx.in_deploy) ==>
  contract_inv mods exps unit.cu_context
    (build_compile_env_unit mods src vis mut name args ret ss T
       with ce_target := rp.rpol_target) cx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac check_contract_linked_body_calls_resolved >>
  `check_linked_state_ownership cx.layouts cx.txn.target mods
     (linked_live_functions mods exps)` by
    (rewrite_tac[GSYM linked_state_ownership_ok_def] >>
     drule_all check_contract_linked_state_ownership_ok >> simp[]) >>
  `contract_namespaces_ok cx.in_deploy mods` by
    (qpat_assum `check_contract cx.in_deploy _ _ _ = _`
       (ACCEPT_TAC o MATCH_MP check_contract_namespaces_ok)) >>
  `ALL_DISTINCT (MAP FST mods) /\
   ALL_DISTINCT (contract_keys toplevel_vtype_keys_toplevel mods)` by
    fs[contract_namespaces_ok_def] >>
  `sfields_tenv_consistent (make_struct_fields_map_mods mods) (type_env_all_modules mods)` by
    (drule_then ACCEPT_TAC make_struct_fields_map_mods_consistent) >>
  `acyclic_struct_metadata (make_struct_fields_map_mods mods)` by
    (drule_all_then ACCEPT_TAC checked_struct_metadata_acyclic_mods) >>
  qabbrev_tac `ce = build_compile_env_unit mods src vis mut name args ret ss T
    with ce_target := rp.rpol_target` >>
  `immutable_section_layout_mods mods ce` by
    (irule unit_module_locations_immutable_layout >>
     simp[Abbr `ce`, build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
     qexistsl_tac [`am`,`exps`,`tx`] >> simp[]) >>
  simp[contract_inv_def, Abbr `ce`, cenv_module_pins_mods_def,
       build_compile_env_unit_def, pairTheory.ELIM_UNCURRY,
       GSYM contract_keys_def, get_tenv_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `ALOOKUP mods owner = SOME tops` >>
      drule_then assume_tac ALOOKUP_MEM >>
      drule_all_then assume_tac vyperTypeContractTheory.contract_keys_module_distinct >>
      qpat_assum `!s ts. _ ==> supported_module_headers _ /\ _`
        (qspecl_then [`owner`,`tops`] mp_tac) >>
      simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
      simp[] >> strip_tac >> gvs[] >>
      `layouts_agree tops am tx` by
        (qpat_assum `layouts_agree_mods mods exps am tx`
           (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [layouts_agree_mods_def]) >>
         simp_tac bool_ss [LET_THM, ELIM_UNCURRY] >>
         disch_then (qspecl_then [`NONE:num option`, `tops`] mp_tac) >>
         asm_simp_tac bool_ss [layouts_agree_def, LET_THM, ELIM_UNCURRY]) >>
      `EVERY (supported_pure_expr tops) (public_constant_getter_bases tops)` by
        drule_all_then ACCEPT_TAC check_contract_linked_supported_getter_bases >>
      irule linked_main_program_from_body_support >> simp[] >>
      qexists_tac `mods` >> simp[] >>
      qpat_assum `!s ts v m nr rr nm formals defaults rt code.
          _ ==> supported_declaration_body _ _ /\ _`
        (qspecl_then [`NONE`,`tops`] mp_tac) >> simp[]) >>
  conj_tac
  >- (qexistsl_tac [`rp`,`unit`] >> Cases_on `cx.in_deploy` >> fs[] >>
      qexists_tac `rbc` >> simp[]) >>
  reverse conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then mp_tac linked_checked_live_function_fields >> simp[]
QED
