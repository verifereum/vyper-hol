(* Classification of the compiled row for a checked imported constructor. *)
Theory bodyIntCallImportedAllocSelection
Ancestors
  compileUnit compileVyper constSubstMods vyperTypeContract
  vyperTypeContractStaticMaps venomFnInstsProofs[qualified]
  vyperAST list alist pair words

Theorem checked_imported_ctor_classified_layout:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ src <> NONE /\
  MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops ==>
  MEM (src,subst_consts_fn_mods (consts_env_mods mods) (mut,nr,raw,name,args,ds,ret,ss))
    (SND (SND (SND (SND (classify_functions_unit mods exps)))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `ctor_of = (\d. case d of
    FunctionDecl Deploy m n r f a ds t b => SOME (m,n,r,f,a,ds,t,b)
  | _ => NONE)` >>
  (* The fourth slot records the first Deploy declaration. *)
  `!ts. SND (SND (SND (FOLDR classify_function ([],[],NONE,NONE) ts))) =
        case FILTER (\d. IS_SOME (ctor_of d)) ts of
          [] => NONE | d::_ => ctor_of d` by
    (Induct >- simp[] >>
     Cases_on `FOLDR classify_function ([],[],NONE,NONE) ts` >>
     PairCases_on `r` >> gvs[] >>
     Cases_on `h` >> simp[Abbr `ctor_of`, classify_function_def, optionTheory.IS_SOME_DEF] >>
     qmatch_goalsub_rename_tac `case vis of External => _ | Internal => _ | Deploy => _` >>
     Cases_on `vis` >> simp[optionTheory.IS_SOME_DEF, COND_RAND]) >>
  `?d rest. FILTER (\d. IS_SOME (ctor_of d)) tops = d::rest` by
    (Cases_on `FILTER (\d. IS_SOME (ctor_of d)) tops` >> simp[] >>
     fs[FILTER_EQ_NIL, EVERY_MEM] >>
     first_x_assum drule >> simp[Abbr `ctor_of`]) >>
  `MEM d tops /\ IS_SOME (ctor_of d)` by
    (`MEM d (FILTER (\d. IS_SOME (ctor_of d)) tops)` by simp[] >>
     pop_assum (mp_tac o SIMP_RULE std_ss [MEM_FILTER]) >> simp[]) >>
  `?m n r f a df t b. d = FunctionDecl Deploy m n r f a df t b` by
    (qpat_x_assum `IS_SOME (ctor_of d)` mp_tac >>
     Cases_on `d` >> simp[Abbr `ctor_of`, optionTheory.IS_SOME_DEF] >>
     qmatch_goalsub_rename_tac `case vis of External => _ | Internal => _ | Deploy => _` >>
     Cases_on `vis` >> simp[optionTheory.IS_SOME_DEF]) >>
  `!tl. MEM tl tops ==> check_toplevel_decl mods art src tl` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC check_contract_toplevel_decl_MEM_checked) >>
  qpat_x_assum `d = FunctionDecl Deploy m n r f a df t b` SUBST_ALL_TAC >>
  `name = "__init__" /\ f = "__init__"` by
    (qpat_x_assum `!tl. MEM tl tops ==> _` (fn checked =>
       map_every (fn decl => qspec_then decl mp_tac checked)
         [`FunctionDecl Deploy mut nr raw name args ds ret ss`,
          `FunctionDecl Deploy m n r f a df t b`]) >>
     simp[check_toplevel_decl_def, function_header_ok_def]) >>
  `FunctionDecl Deploy m n r f a df t b = FunctionDecl Deploy mut nr raw name args ds ret ss` by
    (irule (INST_TYPE [beta |-> ``:num option # string``]
       venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
     qexistsl [`self_member_keys_toplevel src`,`tops`,`(src,"__init__")`] >>
     simp[self_member_keys_toplevel_def] >>
     irule vyperTypeContractTheory.contract_keys_module_distinct >>
     qexists `mods` >> simp[ALOOKUP_MEM] >>
     drule check_contract_runtime_namespaces >> simp[contract_namespaces_ok_def]) >>
  qpat_x_assum `!ts. SND (SND (SND (FOLDR _ _ ts))) = _`
    (qspec_then `tops` mp_tac) >> simp[] >> disch_tac >>
  qabbrev_tac `rows = (\(s:num option,ts). case (s,SND (SND (SND
      (FOLDR classify_function ([],[],NONE,NONE) ts)))) of
      (SOME _,SOME row_fn) => [(s,row_fn)] | _ => [])` >>
  `!ms. imported_ctors ms = FLAT (MAP rows ms)` by
    (Induct >- simp[imported_ctors_def] >> PairCases >>
     simp[Abbr `rows`, imported_ctors_def] >> pairarg_tac >> simp[]) >>
  simp[classify_functions_unit_def] >> pairarg_tac >> simp[MEM_MAP] >>
  qexists `(src,mut,nr,raw,name,args,ds,ret,ss)` >> simp[MEM_FLAT, MEM_MAP] >>
  qexists `rows (src,tops)` >> conj_tac >- (qexists `(src,tops)` >> simp[ALOOKUP_MEM]) >>
  simp[Abbr `rows`] >> Cases_on `src` >> gvs[Abbr `ctor_of`]
QED

Theorem checked_imported_ctor_classified:
  check_contract mode layouts (addr:160 word) mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ src <> NONE /\
  MEM (FunctionDecl Deploy mut nr raw name args ds ret ss) tops ==>
  MEM (src,subst_consts_fn_mods (consts_env_mods mods) (mut,nr,raw,name,args,ds,ret,ss))
    (SND (SND (SND (SND (classify_functions_unit mods exps)))))
Proof
  MATCH_ACCEPT_TAC checked_imported_ctor_classified_layout
QED
