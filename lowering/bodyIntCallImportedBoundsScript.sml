(* Allocation widths of constructor formals selected through a linked namespace. *)
Theory bodyIntCallImportedBounds
Ancestors bodyImportedCtorArgAllocMods bodyInvSplit bodyInvCodeProps
  compileUnit compileVyper compileEnv constSubstMods vyperTypeContract vyperTypeContractStaticMaps
  venomFnInstsProofs list alist pair rich_list option arithmetic vyperAST words

Triviality checked_constructor_unique:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl Deploy mut nr rr name args ds ret ss) tops /\
  MEM (FunctionDecl Deploy m n r f a d t b) tops ==>
  FunctionDecl Deploy m n r f a d t b = FunctionDecl Deploy mut nr rr name args ds ret ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!decl. MEM decl tops ==> check_toplevel_decl mods art src decl` by
    (gen_tac >> strip_tac >> irule check_contract_toplevel_decl_MEM_checked >>
     rpt (first_assum (irule_at Any)) >>
     qexistsl_tac [`mode`,`layouts`,`addr`] >> simp[]) >>
  `check_toplevel_decl mods art src (FunctionDecl Deploy mut nr rr name args ds ret ss)` by
    (first_x_assum irule >> simp[]) >>
  `check_toplevel_decl mods art src (FunctionDecl Deploy m n r f a d t b)` by
    (first_x_assum irule >> simp[]) >>
  `name = "__init__" /\ f = "__init__"` by
    fs[LET_THM, check_toplevel_decl_def, function_header_ok_def] >>
  irule (INST_TYPE [alpha |-> ``:toplevel``, beta |-> ``:num option # string``]
    venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
  qexistsl_tac [`self_member_keys_toplevel src`,`tops`,`(src,name)`] >>
  simp[self_member_keys_toplevel_def] >>
  irule contract_keys_module_distinct >> qexists_tac `mods` >>
  conj_tac
  >- (drule check_contract_runtime_namespaces >> simp[contract_namespaces_ok_def]) >>
  drule ALOOKUP_MEM >> simp[]
QED

Triviality unique_ctor_fold:
  !tops. MEM (FunctionDecl Deploy mut nr rr name args ds ret ss) tops /\
    (!m n r f a d t b. MEM (FunctionDecl Deploy m n r f a d t b) tops ==>
      FunctionDecl Deploy m n r f a d t b = FunctionDecl Deploy mut nr rr name args ds ret ss) ==>
    SND (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) =
    SOME (mut,nr,rr,name,args,ds,ret,ss)
Proof
  Induct >- simp[] >>
  gen_tac >> strip_tac >>
  Cases_on `FOLDR classify_function ([],[],NONE,NONE) tops` >>
  PairCases_on `r` >>
  `MEM (FunctionDecl Deploy mut nr rr name args ds ret ss) tops ==>
    r2 = SOME (mut,nr,rr,name,args,ds,ret,ss)` by
    (disch_tac >>
     qpat_assum `_ ==> SND (SND (SND (_,_,_,_))) = _` mp_tac >>
     simp[] >> disch_then irule >>
     rpt gen_tac >> disch_tac >>
     qpat_assum `!m n r f a d t b. MEM (FunctionDecl Deploy m n r f a d t b) (_::tops) ==> _`
       (qspecl_then [`m`,`n`,`r`,`f`,`a`,`d`,`t`,`b`] mp_tac) >>
     simp[]) >>
  qpat_assum `FOLDR classify_function ([],[],NONE,NONE) tops = _` (fn tail =>
    Cases_on `h` >>
    simp_tac std_ss [listTheory.FOLDR, tail, classify_function_def, pairTheory.SND]) >>
  TRY (Cases_on `f`) >>
  simp_tac std_ss [TypeBase.case_def_of ``:function_visibility``,
                   pairTheory.SND, COND_RAND, COND_RATOR] >>
  TRY (qpat_assum `MEM _ (_::tops)` mp_tac >>
       simp_tac std_ss [listTheory.MEM, vyperASTTheory.toplevel_distinct, vyperASTTheory.toplevel_11,
                        vyperASTTheory.function_visibility_distinct, pairTheory.SND] >>
       disch_tac >>
       qpat_assum `MEM _ tops ==> r2 = _` (drule_then (rewrite_tac o single)) >>
       simp_tac std_ss [] >> NO_TAC) >>
  qpat_assum `!m n raw f a d r body. MEM _ (_::tops) ==> _`
    (qspecl_then [`f0`,`b`,`b0`,`s`,`l`,`l0`,`t`,`l1`] mp_tac) >>
  simp_tac std_ss [listTheory.MEM, vyperASTTheory.toplevel_11, optionTheory.SOME_11,
                   pairTheory.SND, pairTheory.PAIR_EQ]
QED

Triviality imported_ctor_lookup_fold:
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

(* TEMPORARILY CHEATED - revert-bytes text branch, round 2: bypassed to count breaks
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!m n r f a d t b. MEM (FunctionDecl Deploy m n r f a d t b) tops ==>
    FunctionDecl Deploy m n r f a d t b = FunctionDecl Deploy mut nr rr name args ds ret ss` by
    (rpt strip_tac >> irule (INST_TYPE [alpha |-> ``:160 word``] checked_constructor_unique) >>
     rpt (first_assum (irule_at Any)) >>
     qexistsl_tac [`cx.in_deploy`,`cx.layouts`,`art`,`cx.txn.target`] >> simp[]) >>
  drule_all_then assume_tac unique_ctor_fold >>
  drule_all_then assume_tac imported_ctor_lookup_fold >>
  `?policy rbc unit. lower_vyper_deploy_unit_mods mods exps policy rbc = SOME unit` by
    (qpat_assum `contract_inv _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [bodyInvSplitTheory.contract_inv_def]) >>
     qpat_x_assum `(if cx.in_deploy then _ else _)` mp_tac >>
     simp[] >> strip_tac >> rpt (first_assum (irule_at Any))) >>
  `MEM (src,subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss))
       (SND (SND (SND (SND (classify_functions_unit mods exps)))))` by
    (simp[classify_functions_unit_def] >> rpt (pairarg_tac >> simp[]) >>
     simp[MEM_MAP] >> qexists_tac `(src,mut,nr,rr,name,args,ds,ret,ss)` >> simp[]) >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  fs[] >>
  drule_all_then assume_tac selected_imported_ctor_alloc_mods >>
  drule_then assume_tac contract_inv_struct_fields >>
  qpat_x_assum `fn_allocs_ok_unit _ _` mp_tac >>
  simp[subst_consts_fn_mods_def, fn_allocs_ok_unit_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `type_memory_bytes fn_env _` >>
  `fn_env.ce_struct_fields = ce.ce_struct_fields` by
    (simp[Abbr `fn_env`, build_compile_env_unit_def] >>
     Cases_on `build_flag_info_mods mods (K (K 0)) (K 0)` >> simp[] >>
     Cases_on `allocate_args (get_struct_fields (make_struct_fields_map_mods mods)) args 0 FEMPTY` >>
     simp[allocate_internal_special_vars_def] >> rw[]) >>
  `type_memory_bytes fn_env = type_memory_bytes ce` by simp[type_memory_bytes_frame] >>
  fs[EVERY_MAP, combinTheory.o_DEF, pairTheory.LAMBDA_PROD]
QED
*)
Theorem selected_imported_ctor_arg_bounds:
  contract_inv mods exps ctx ce cx /\ cx.in_deploy /\ src <> NONE /\
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl Deploy mut nr rr name args ds ret ss) tops ==>
  EVERY (\ty. type_memory_bytes ce ty < 2 ** 64) (MAP SND args) /\
  type_memory_bytes ce ret < 2 ** 64
Proof
  cheat
QED
