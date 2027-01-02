Theory whitelistLinkedBodyCalls
Ancestors
  alist list pair pred_set finite_map supportedDecls supportedProgram vyperInterpreter compileUnit
  vyperTypeContract vyperTypeContractContext vyperTypeContractStaticMaps
  vyperTypeCallGraph constSubstMods whitelistCheckerFnSigs
  whitelistLinkedBodyEnv whitelistLinkedBodyCallSites linkedMainConstructorCalls

Theorem checked_signature_decl[local]:
  check_contract mode layouts addr mods = SOME art /\
  FLOOKUP art.cta_fn_sigs (src,callee) = SOME sg ==>
  ?tops vis mut nr rr args dflts ss.
    ALOOKUP mods src = SOME tops /\
    MEM (FunctionDecl vis mut nr rr callee args dflts sg.ret_ty ss) tops /\
    lookup_callable_function mode callee tops =
      SOME (mut,nr,args,dflts,sg.ret_ty,ss)
Proof
  strip_tac >> drule check_contract_artifact_fields >> strip_tac >>
  gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >> metis_tac[]
QED

Theorem checked_signature_return[local]:
  check_contract mode layouts addr mods = SOME art /\
  FLOOKUP art.cta_fn_sigs k = SOME sg ==>
  sg.ret_ty = NoneT \/ assignable_type (type_env_all_modules mods) sg.ret_ty
Proof
  PairCases_on `k` >> strip_tac >>
  drule_all checked_signature_decl >> strip_tac >>
  qpat_x_assum `MEM (FunctionDecl _ _ _ _ _ _ _ _ _) _` kall_tac >>
  Cases_on `mode` >> gvs[]
  >- (drule vyperTypeContractStaticMapsTheory.lookup_callable_function_T_SOME_cases >>
      strip_tac >> gvs[] >>
      drule_all check_contract_toplevel_decl_MEM_checked >> simp[check_toplevel_decl_def]) >>
  drule vyperTypeContractStaticMapsTheory.lookup_callable_function_F_SOME_MEM >> strip_tac >>
  drule_all check_contract_toplevel_decl_MEM_checked >> simp[check_toplevel_decl_def]
QED

Theorem checked_main_call_return[local]:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods NONE = SOME tops /\
  FLOOKUP art.cta_fn_sigs (NONE,callee) = SOME sg /\
  IS_SOME (supported_function_decl tops (NONE,callee) Internal) ==>
  ?mut nr rr args dflts ss.
    supported_function_decl tops (NONE,callee) Internal =
      SOME (mut,nr,rr,args,dflts,sg.ret_ty,ss)
Proof
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  PairCases_on `x` >> drule supportedProgramTheory.supported_internal_lookup >> strip_tac >>
  drule_all checked_signature_decl >> strip_tac >>
  gvs[lookup_callable_function_def] >> metis_tac[]
QED

(* Runtime keeps the full signature map. Deploy drops only the unqualified
   constructor: checked deploy bodies cannot call it, and constant
   substitution preserves the statement call list. *)
Theorem linked_checked_body_calls:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (mode ==> vis = Deploy) /\
  check_function_body layouts addr mods art src vis mut nr args dflts ret ss ==>
  ?fs.
    (~mode ==> fs = (function_entry_env art mods src vis args).fn_sigs) /\
    linked_body_calls_env (main_module mods) src
      ((function_entry_env art mods src vis args) with fn_sigs := fs) /\
    IS_SOME (type_stmts ((function_entry_env art mods src vis args) with fn_sigs := fs)
      ret ss) /\
    IS_SOME (type_stmts ((function_entry_env art mods src vis args) with fn_sigs := fs)
      ret (subst_consts_stmts_mods (consts_env_mods mods) ss))
Proof
  strip_tac >>
  qabbrev_tac `env = function_entry_env art mods src vis args` >>
  qabbrev_tac `ss' = subst_consts_stmts_mods (consts_env_mods mods) ss` >>
  qabbrev_tac `ks = (if mode then UNIV DELETE (NONE,"__init__") else UNIV)
                       : (num option # string -> bool)` >>
  `ALOOKUP mods NONE = SOME (main_module mods)` by
    (drule vyperImportRefsPropsTheory.check_contract_main_module_present >>
     Cases_on `ALOOKUP mods NONE` >> simp[main_module_def]) >>
  `env.fn_sigs = art.cta_fn_sigs /\ env.type_defs = type_env_all_modules mods` by
    simp[Abbr `env`, function_entry_env_def, FOLDL_extend_local_args_static,
         artifact_env_def] >>
  `IS_SOME (type_stmts env ret ss) /\ IS_SOME (type_stmts env ret ss')` by
    fs[check_function_body_def, Abbr `env`, Abbr `ss'`] >>
  qexists_tac `DRESTRICT env.fn_sigs ks` >>
  conj_tac >- simp[Abbr `ks`, DRESTRICT_UNIV] >>
  conj_tac
  >- (simp[linked_body_calls_env_def, FLOOKUP_DRESTRICT_SOME] >>
      conj_tac >- metis_tac[checked_signature_return] >>
      rpt gen_tac >> strip_tac >> PairCases_on `k` >> gvs[Abbr `ks`] >>
      rename1 `FLOOKUP art.cta_fn_sigs (NONE,callee) = SOME _` >>
      `(mode ==> callee <> "__init__")` by (Cases_on `mode` >> gvs[]) >>
      drule_all checked_main_signature_internal >>
      disch_tac >> drule_all checked_main_call_return >> simp[]) >>
  `set (int_calls_stmts ss) SUBSET ks` by
    (Cases_on `mode` >> gvs[Abbr `ks`, SUBSET_DELETE] >>
     drule_all checked_function_no_main_constructor_call >>
     simp[function_int_calls_def] >> metis_tac[]) >>
  `set (int_calls_stmts ss') SUBSET ks` by
    (drule checked_subst_mods_int_calls >> simp[Abbr `ss'`]) >>
  qpat_assum `set (int_calls_stmts ss) SUBSET ks`
    (mp_tac o MATCH_MP (cj 2 type_stmt_fn_sigs_restrict)) >>
  qpat_assum `set (int_calls_stmts ss') SUBSET ks`
    (mp_tac o MATCH_MP (cj 2 type_stmt_fn_sigs_restrict)) >>
  simp[optionTheory.IS_SOME_MAP]
QED
