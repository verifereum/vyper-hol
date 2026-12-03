(* Classification of the compiled row for a checked imported constructor. *)
Theory bodyIntCallImportedAllocSelection
Ancestors
  compileUnit compileVyper constSubstMods vyperTypeContract
  vyperTypeContractStaticMaps venomFnInstsProofs[qualified]
  vyperAST list alist pair words

Triviality deploy_decl_name:
  check_contract mode layouts (addr:160 word) mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops ==>
  name = "__init__"
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all check_contract_toplevel_decl_MEM_checked >>
  simp[check_toplevel_decl_def, function_header_ok_def]
QED

Triviality deploy_decl_unique:
  check_contract mode layouts (addr:160 word) mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops /\
  MEM (FunctionDecl Deploy m n r f a d t b) tops ==>
  FunctionDecl Deploy m n r f a d t b = FunctionDecl Deploy mut nr raw name args ds ret ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `name = "__init__" /\ f = "__init__"` by
    (conj_tac >> irule deploy_decl_name >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
  irule (INST_TYPE [alpha |-> ``:toplevel``, beta |-> ``:num option # string``]
    venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
  qexistsl [`self_member_keys_toplevel src`,`tops`,`(src,"__init__")`] >>
  simp[self_member_keys_toplevel_def] >>
  irule vyperTypeContractTheory.contract_keys_module_distinct >> qexists `mods` >>
  simp[ALOOKUP_MEM] >>
  drule check_contract_runtime_namespaces >> simp[contract_namespaces_ok_def]
QED

Triviality ctor_fold_present:
  !tops. MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops /\
    (!m n r f a d t b. MEM (FunctionDecl Deploy m n r f a d t b) tops ==>
      FunctionDecl Deploy m n r f a d t b = FunctionDecl Deploy mut nr raw name args ds ret ss) ==>
    SND (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) =
    SOME (mut,nr,raw,name,args,ds,ret,ss)
Proof
  Induct >- simp[] >>
  gen_tac >> simp_tac std_ss [MEM] >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  Cases_on `FOLDR classify_function ([],[],NONE,NONE) tops` >> PairCases_on `r` >>
  `MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops ==> r2 = SOME (mut,nr,raw,name,args,ds,ret,ss)` by
    (disch_tac >> qpat_assum `_ ==> SND (SND (SND _)) = _` mp_tac >>
     simp_tac std_ss [pairTheory.SND] >> disch_then irule >> metis_tac[]) >>
  qpat_assum `FOLDR classify_function ([],[],NONE,NONE) tops = _` (fn tail =>
    Cases_on `h` >> simp_tac std_ss [FOLDR, tail, classify_function_def, SND]) >>
  TRY (qpat_assum `FunctionDecl Deploy _ _ _ _ _ _ _ _ = _ \/ _` mp_tac >>
       simp_tac std_ss [toplevel_distinct, DISJ_IMP_THM] >>
       disch_then (fn th => first_assum (ACCEPT_TAC o C MATCH_MP th)) >> NO_TAC) >>
  qmatch_asmsub_rename_tac `FunctionDecl Deploy mut nr raw name args ds ret ss = FunctionDecl vis m' n' r' fn' as' ds' rt' ss'` >>
  Cases_on `vis` >>
  simp_tac std_ss [TypeBase.case_def_of ``:function_visibility``, SND, COND_RAND, COND_RATOR] >>
  qpat_assum `FunctionDecl Deploy _ _ _ _ _ _ _ _ = _ \/ _` (fn hyp =>
    qpat_assum `!m n r f a d t b. _` mp_tac >> mp_tac hyp) >>
  simp_tac std_ss [toplevel_11, function_visibility_distinct, optionTheory.SOME_11, PAIR_EQ] >>
  metis_tac[]
QED

Triviality imported_ctor_member:
  !mods src tops f.
    ALOOKUP mods src = SOME tops /\ src <> NONE /\
    SND (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) = SOME f ==>
    MEM (src,f) (imported_ctors mods)
Proof
  Induct >- simp[imported_ctors_def] >>
  PairCases >> rpt gen_tac >>
  simp[alistTheory.ALOOKUP_def, imported_ctors_def] >>
  rpt (pairarg_tac >> simp[]) >>
  IF_CASES_TAC >> simp[] >> strip_tac >>
  Cases_on `src` >> gvs[] >> metis_tac[]
QED

Theorem checked_imported_ctor_classified:
  check_contract mode layouts (addr:160 word) mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ src <> NONE /\
  MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops ==>
  MEM (src,subst_consts_fn_mods (consts_env_mods mods) (mut,nr,raw,name,args,ds,ret,ss))
    (SND (SND (SND (SND (classify_functions_unit mods exps)))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!m n r f a d t b. MEM (FunctionDecl Deploy m n r f a d t b) tops ==>
     FunctionDecl Deploy m n r f a d t b = FunctionDecl Deploy mut nr raw name args ds ret ss` by
    (rpt gen_tac >> disch_tac >> drule_all_then ACCEPT_TAC deploy_decl_unique) >>
  drule_all_then assume_tac ctor_fold_present >>
  drule_all_then assume_tac imported_ctor_member >>
  simp[classify_functions_unit_def] >> rpt (pairarg_tac >> simp[]) >>
  simp[MEM_MAP] >> goal_assum (drule_at Any) >> simp[]
QED
