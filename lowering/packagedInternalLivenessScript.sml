Theory packagedInternalLiveness
Ancestors
  compileUnit compileVyper compileEnv createSourceOrderProps
  vyperTypeSystem vyperTypeContract vyperTypeCallGraph
  vyperTypeCallGraphSoundness vyperTypeContractContext vyperTypeContractStaticMaps
  vyperTypeContractSoundness whitelistCheckerDecls linkedBodyLoopCalls linkedNsidProps
  loweringShapeProps ctorDeployDefs defaultDispatchModsGetter vyperReadOnlySyntax
  runtimeFallbackSourceAlignment[qualified] constSubstMods constSubst
  constSubstStmts[qualified] vyperAST alist finite_map list pred_set

Theorem src_calls_expr_int_calls[local]:
  (!e g. MEM g (src_calls_expr e) ==>
    MEM g (MAP nsid_to_string (int_calls_expr e))) /\
  (!t g. MEM g (src_calls_target t) ==>
    MEM g (MAP nsid_to_string (int_calls_target t))) /\
  (!es g. MEM g (FLAT (src_calls_each es)) ==>
    MEM g (MAP nsid_to_string (int_calls_exprs es))) /\
  (!fs g. MEM g (src_calls_named fs) ==>
    MEM g (MAP nsid_to_string (int_calls_named_exprs fs)))
Proof
  ho_match_mp_tac src_calls_expr_ind >>
  simp[src_calls_expr_def, int_calls_expr_def, MAP_APPEND, MEM_APPEND] >>
  rpt strip_tac >> gvs[] >>
  fs[MEM_FLAT] >> metis_tac[MEM_create_source_order]
QED

Theorem src_calls_atarget_int_calls[local]:
  (!t g. MEM g (src_calls_atarget t) ==>
    MEM g (MAP nsid_to_string (int_calls_atarget t))) /\
  (!ts g. MEM g (src_calls_atargets ts) ==>
    MEM g (MAP nsid_to_string (int_calls_atargets ts)))
Proof
  ho_match_mp_tac src_calls_atarget_ind >>
  simp[src_calls_atarget_def, int_calls_atarget_def, MAP_APPEND, MEM_APPEND] >>
  metis_tac[cj 2 src_calls_expr_int_calls]
QED

Theorem src_calls_stmt_int_calls[local]:
  (!s g. MEM g (src_calls_stmt s) ==>
    MEM g (MAP nsid_to_string (int_calls_stmt s))) /\
  (!ss g. MEM g (src_calls_stmts ss) ==>
    MEM g (MAP nsid_to_string (int_calls_stmts ss)))
Proof
  ho_match_mp_tac src_calls_stmt_ind >>
  simp[src_calls_stmt_def, int_calls_stmt_def, MAP_APPEND, MEM_APPEND,
       int_calls_expr_def] >>
  rpt strip_tac >> gvs[] >>
  TRY (Cases_on `iter`) >> TRY (Cases_on `reason`) >>
  gvs[src_calls_iterator_def, int_calls_iterator_def,
      src_calls_assert_reason_def, int_calls_assert_reason_def,
      src_calls_raise_reason_def, int_calls_raise_reason_def,
      MAP_APPEND, MEM_APPEND] >>
  metis_tac[src_calls_expr_int_calls, src_calls_atarget_int_calls]
QED

Theorem src_calls_fn_int_calls:
  MEM g (src_calls_fn (mut,nr,rr,name,args,dflts,ret,ss)) ==>
  MEM g (MAP nsid_to_string (function_int_calls dflts ss))
Proof
  simp[src_calls_fn_def, function_int_calls_def, MAP_APPEND, MEM_APPEND] >>
  metis_tac[cj 3 src_calls_expr_int_calls, cj 2 src_calls_stmt_int_calls]
QED

Theorem linked_root_live[local]:
  MEM k (linked_main_roots mods ++ linked_export_roots exps) ==>
  MEM k (linked_live_functions mods exps)
Proof
  PURE_REWRITE_TAC[linked_live_functions_def, linked_live_functions_from_def,
                   LET_THM] >> BETA_TAC >>
  metis_tac[cj 1 call_closure_from_roots]
QED

Theorem linked_edge_live[local]:
  MEM k (linked_live_functions mods exps) /\
  MEM (k,j) (contract_call_edges mods) ==>
  MEM j (linked_live_functions mods exps)
Proof
  PURE_REWRITE_TAC[linked_live_functions_def, linked_live_functions_from_def,
                   LET_THM, GSYM call_edge_rel_def] >> BETA_TAC >>
  metis_tac[cj 2 call_closure_from_roots]
QED

Theorem checked_decl_dot_free[local]:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops ==>
  ~MEM #"." name
Proof
  strip_tac >> drule check_contract_artifact_fields >> strip_tac >>
  drule_then assume_tac ALOOKUP_MEM >>
  fs[contract_namespaces_ok_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  qpat_assum `!a b. MEM (a,b) mods ==> !tl. MEM tl b ==> _`
     (drule_then (drule_then mp_tac)) >> simp[]
QED

Theorem checked_signature_properties[local]:
  check_contract mode layouts addr mods = SOME art /\
  k IN FDOM art.cta_fn_sigs ==>
  function_live layouts addr mods (live_functions layouts addr mods) k /\
  ~MEM #"." (SND k)
Proof
  PairCases_on `k` >> strip_tac >>
  `?sig. FLOOKUP art.cta_fn_sigs (k0,k1) = SOME sig` by simp[FLOOKUP_DEF] >>
  pop_assum strip_assume_tac >>
  drule check_contract_artifact_fields >> strip_tac >>
  gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >>
  strip_tac >> metis_tac[checked_decl_dot_free]
QED

Theorem checked_function_pair_calls[local]:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
  check_function_body_in_mode mode vis /\
  MEM (src,name) (linked_live_functions mods exps) ==>
  EVERY (\k. MEM k (linked_live_functions mods exps) /\ k IN FDOM art.cta_fn_sigs)
    (function_int_calls dflts ss)
Proof
  strip_tac >>
  `check_function_body layouts addr mods art src vis mut nr args dflts ret ss` by
    drule_all_then ACCEPT_TAC check_contract_function_body_MEM >>
  qpat_x_assum `check_function_body _ _ _ _ _ _ _ _ _ _ _ _`
     (strip_assume_tac o SIMP_RULE (srw_ss()) [check_function_body_def, LET_THM, optionTheory.IS_SOME_EXISTS]) >>
  qpat_assum `well_typed_exprs _ dflts`
    (mp_tac o MATCH_MP (cj 4 well_typed_int_calls_fn_sigs)) >>
  qpat_assum `type_stmts _ _ ss = SOME _`
    (mp_tac o MATCH_MP (cj 2 type_stmt_int_calls_fn_sigs)) >>
  simp[defaults_env_def, function_entry_env_fn_sigs] >>
  rpt strip_tac >>
  `EVERY (\k. k IN FDOM art.cta_fn_sigs) (function_int_calls dflts ss)` by
    simp[function_int_calls_def, EVERY_APPEND] >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  `MEM (src,tops) mods` by metis_tac[ALOOKUP_MEM] >>
  irule linked_edge_live >>
  qexists_tac `(src,name)` >>
  simp[] >> drule_all_then ACCEPT_TAC contract_call_edges_function
QED

Theorem subst_fn_int_calls[local]:
  check_contract mode layouts addr mods = SOME art /\
  MEM g (src_calls_fn (subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,rr,name,args,dflts,ret,ss))) ==>
  MEM g (MAP nsid_to_string (function_int_calls dflts ss))
Proof
  strip_tac >>
  drule checked_subst_consts_int_calls_mods >> strip_tac >>
  `!es. int_calls_exprs (subst_consts_exprs_mods (consts_env_mods mods) es) =
        int_calls_exprs es` by
    (Induct >> simp[subst_consts_expr_mods_def,int_calls_expr_def]) >>
  fs[subst_consts_fn_mods_def] >>
  drule src_calls_fn_int_calls >>
  simp[function_int_calls_def]
QED

Theorem checked_decl_source_calls[local]:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
  check_function_body_in_mode mode vis /\
  MEM (src,name) (linked_live_functions mods exps) ==>
  EVERY (\g. ?k. g = nsid_to_string k /\
         MEM k (linked_live_functions mods exps) /\ k IN FDOM art.cta_fn_sigs)
    (src_calls_fn (mut,nr,rr,name,args,dflts,ret,ss)) /\
  EVERY (\g. ?k. g = nsid_to_string k /\
         MEM k (linked_live_functions mods exps) /\ k IN FDOM art.cta_fn_sigs)
    (src_calls_fn (subst_consts_fn_mods (consts_env_mods mods)
         (mut,nr,rr,name,args,dflts,ret,ss)))
Proof
  strip_tac >> drule_all checked_function_pair_calls >> strip_tac >>
  simp[EVERY_MEM] >> fs[EVERY_MEM] >>
  rpt strip_tac
  >- (drule src_calls_fn_int_calls >> rw[MEM_MAP] >> metis_tac[]) >>
  drule_all subst_fn_int_calls >> rw[MEM_MAP] >> metis_tac[]
QED

Theorem reach_internals_unit_every[local]:
  EVERY P seen /\ EVERY P gs /\
  (!g. P g ==> EVERY P (internal_callees_unit ints g)) ==>
  EVERY P (reach_internals_unit ints fuel seen gs)
Proof
  qid_spec_tac `gs` >> qid_spec_tac `seen` >> Induct_on `fuel` >>
  simp[reach_internals_unit_def] >>
  Induct_on `gs` >> simp[] >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >>
  simp[] >> Cases_on `MEM h seen` >> simp[] >>
  `EVERY P (reach_internals_unit ints fuel seen (internal_callees_unit ints h))` by
    (first_x_assum irule >> simp[]) >>
  rw[] >> simp[EVERY_SNOC]
QED

Theorem raw_pool_origin[local]:
  !mods mode src f.
    (MEM (src,f) (unit_internal_fns mods) \/
     mode /\ MEM (src,f) (imported_ctors mods)) ==>
    ?tops vis mut nr rr name args dflts ret ss.
      MEM (src,tops) mods /\ vis <> External /\ check_function_body_in_mode mode vis /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
      f = (mut,nr,rr,name,args,dflts,ret,ss)
Proof
  Induct >- simp[unit_internal_fns_def,imported_ctors_def] >>
  qx_gen_tac `md` >> PairCases_on `md` >>
  simp[unit_internal_fns_def, imported_ctors_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  simp[MEM_APPEND,MEM_MAP] >> rpt gen_tac >> strip_tac
  >- (PairCases_on `f` >> gvs[] >>
      qexistsl_tac [`md1`,`Internal`] >>
      simp[check_function_body_in_mode_def] >>
      qspecl_then [`md1`,`f0`,`f1`,`f2`,`f3`,`f4`,`f5`,`f6`,`f7`]
        mp_tac classify_fold_internal >> simp[])
  >- metis_tac[]
  >- (Cases_on `md0` >> Cases_on `ctor` >> gvs[] >>
      PairCases_on `f` >> gvs[] >>
      qexistsl_tac [`md1`,`Deploy`] >>
      simp[check_function_body_in_mode_def] >>
      qspecl_then [`md1`,`f0`,`f1`,`f2`,`f3`,`f4`,`f5`,`f6`,`f7`]
        mp_tac classify_fold_ctor_mem >> simp[])
  >> metis_tac[]
QED

Theorem classified_pool_origin:
  check_contract mode layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  (MEM (src,f) ints \/ mode /\ MEM (src,f) ctors) ==>
  ?tops vis mut nr rr name args dflts ret ss.
    ALOOKUP mods src = SOME tops /\ vis <> External /\ check_function_body_in_mode mode vis /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
    f = subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,rr,name,args,dflts,ret,ss)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST mods)` by
    (drule check_contract_artifact_fields >> simp[contract_namespaces_ok_def]) >>
  qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
  simp[classify_functions_unit_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  gvs[MEM_MAP,pairTheory.EXISTS_PROD]
  >- (qmatch_asmsub_abbrev_tac `MEM (src,raw) (unit_internal_fns mods)` >>
      qspecl_then [`mods`,`mode`,`src`,`raw`] mp_tac raw_pool_origin >>
      simp[] >> strip_tac >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM])
  >> qmatch_asmsub_abbrev_tac `MEM (src,raw) (imported_ctors mods)` >>
  qspecl_then [`mods`,`T`,`src`,`raw`] mp_tac raw_pool_origin >>
  simp[] >> strip_tac >> metis_tac[ALOOKUP_ALL_DISTINCT_MEM]
QED

Theorem checked_pool_key_calls[local]:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ check_function_body_in_mode mode vis /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,dflts,ret,ss) /\
  nsid_to_string (src,fn_decl_name f) = nsid_to_string k /\
  MEM k (linked_live_functions mods exps) /\ k IN FDOM art.cta_fn_sigs ==>
  (src,fn_decl_name f) = k /\
  EVERY (\g. ?j. g = nsid_to_string j /\ MEM j (linked_live_functions mods exps) /\
                 j IN FDOM art.cta_fn_sigs) (src_calls_fn f)
Proof
  strip_tac >>
  drule_all checked_signature_properties >> strip_tac >>
  `~MEM #"." name` by drule_all_then ACCEPT_TAC checked_decl_dot_free >>
  gvs[fn_decl_name_def,subst_consts_fn_mods_def] >>
  `(src,name) = k` by (irule nsid_to_string_dot_free_injective >> simp[]) >>
  gvs[] >>
  drule_all checked_decl_source_calls >>
  simp[subst_consts_fn_mods_def]
QED

Theorem packaged_order_live[local]:
  check_contract mode layouts addr mods = SOME art /\
  (!src f. MEM (src,f) pool ==>
    ?tops vis mut nr rr name args dflts ret ss.
      ALOOKUP mods src = SOME tops /\ check_function_body_in_mode mode vis /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
      f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,dflts,ret,ss)) /\
  EVERY (\g. ?k. g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
                   k IN FDOM art.cta_fn_sigs) gs /\
  MEM (src,f) (order_internals_unit (reach_internals_unit pool fuel [] gs) pool) ==>
  MEM (src,fn_decl_name f) (linked_live_functions mods exps)
Proof
  strip_tac >>
  qabbrev_tac `P = \g. ?k. g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
                        k IN FDOM art.cta_fn_sigs` >>
  `!g. P g ==> EVERY P (internal_callees_unit pool g)` by
    (rpt strip_tac >> qpat_x_assum `P g` mp_tac >>
     simp[Abbr `P`,internal_callees_unit_def,EVERY_MEM,MEM_FLAT,MEM_MAP,MEM_FILTER,
          pairTheory.EXISTS_PROD,PULL_EXISTS] >>
     rpt strip_tac >>
     qpat_assum `!src f. MEM (src,f) pool ==> _` (drule_then strip_assume_tac) >>
     drule_all checked_pool_key_calls >> simp[EVERY_MEM] >> strip_tac >>
     gvs[] >> first_x_assum (drule_then strip_assume_tac) >> metis_tac[pairTheory.PAIR]) >>
  `EVERY P (reach_internals_unit pool fuel [] gs)` by
    (irule reach_internals_unit_every >> simp[]) >>
  qpat_x_assum `MEM _ (order_internals_unit _ _)` mp_tac >>
  simp[order_internals_unit_def,MEM_FLAT,MEM_MAP,MEM_FILTER,pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> gvs[EVERY_MEM,MEM_FILTER] >>
  qpat_assum `!src f. MEM (src,f) pool ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `!e. MEM e (reach_internals_unit _ _ _ _) ==> P e`
    (drule_then mp_tac) >>
  unabbrev_all_tac >> BETA_TAC >> strip_tac >>
  drule_all checked_pool_key_calls >> metis_tac[]
QED

Theorem main_decl_linked_live[local]:
  ALOOKUP mods NONE = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
  (vis = External \/ vis = Deploy) ==>
  MEM (NONE,name) (linked_live_functions mods exps)
Proof
  strip_tac >> irule linked_root_live >> simp[MEM_APPEND] >> disj1_tac >>
  simp[linked_main_roots_def,contract_keys_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  gvs[]
  >- (disj1_tac >> qexists_tac `FunctionDecl External mut nr rr name args ds ret ss` >>
      simp[external_name_keys_toplevel_def]) >>
  disj2_tac >> qexists_tac `FunctionDecl Deploy mut nr rr name args ds ret ss` >> simp[]
QED

Theorem main_external_source_calls[local]:
  check_contract mode layouts addr mods = SOME art ==>
  EVERY (\g. ?k. g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
                   k IN FDOM art.cta_fn_sigs)
    (FLAT (MAP external_calls (main_module mods)))
Proof
  strip_tac >> Cases_on `ALOOKUP mods NONE` >> simp[main_module_def] >>
  rename1 `ALOOKUP mods NONE = SOME tops` >>
  simp[EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  rpt strip_tac >> Cases_on `y` >> gvs[external_calls_def] >>
  rename1 `MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops` >>
  Cases_on `vis` >> gvs[external_calls_def] >>
  `MEM (NONE,name) (linked_live_functions mods exps)` by
    (irule main_decl_linked_live >> metis_tac[]) >>
  `function_live layouts addr mods (live_functions layouts addr mods) (NONE,name)` by
    (drule_all check_contract_main_module_allocated >> strip_tac >>
     metis_tac[module_allocated_function_live]) >>
  `check_function_body_in_mode mode External` by simp[check_function_body_in_mode_def] >>
  drule_all checked_decl_source_calls >> simp[EVERY_MEM] >> metis_tac[]
QED

Theorem checked_getter_source_calls_empty[local]:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\ MEM tl tops /\
  public_getter_src src tl = SOME f ==>
  src_calls_fn f = []
Proof
  PairCases_on `f` >> strip_tac >>
  fs[tagged_getter_source_tuple] >>
  drule_then assume_tac external_getter_defaults >>
  `!vis e g id ty slot. tl = VariableDecl vis (Constant e (SOME g)) id ty slot ==>
      int_calls_expr g = []` by
    (drule_all check_contract_toplevel_decl_MEM_checked >>
     rpt strip_tac >> gvs[check_toplevel_decl_def] >>
     metis_tac[cj 1 constSubstStmtsTheory.constant_expr_no_internal_calls]) >>
  drule_all selected_public_getter_body_int_calls_empty >> strip_tac >>
  Cases_on `src_calls_fn (f0,f1,F,f3,f4,f5,f6,f7)` >> gvs[] >>
  `MEM h (src_calls_fn (f0,f1,F,f3,f4,[],f6,f7))` by simp[] >>
  drule src_calls_fn_int_calls >> simp[function_int_calls_def,int_calls_expr_def]
QED

Theorem exported_fn_origin[local]:
  MEM (s,(mut,nr,rr,name,args,ds,ret,ss)) (exported_fn src tops key) ==>
  s = src /\ name = key /\
  (MEM (FunctionDecl External mut nr rr name args ds ret ss) tops \/
   ?tl. MEM tl tops /\ public_getter_src src tl = SOME (mut,nr,rr,name,args,ds,ret,ss))
Proof
  simp[exported_fn_def] >> pairarg_tac >> gvs[] >>
  Cases_on `FILTER (\f. fn_decl_name f = key) exts` >> gvs[]
  >- (Cases_on `FILTER (\g. fn_decl_name g = key)
         (FLAT (MAP (\t. case public_getter_src src t of NONE => [] | SOME g => [g]) tops))` >>
      gvs[] >> strip_tac >> gvs[] >>
      qpat_assum `FILTER _ _ = _ :: _`
        (mp_tac o Q.AP_TERM `MEM (mut,nr,rr,name,args,ds,ret,ss)`) >>
      simp[MEM_FILTER,fn_decl_name_def,MEM_FLAT,MEM_MAP,AllCaseEqs()] >>
      strip_tac >> gvs[] >> metis_tac[]) >>
  strip_tac >> gvs[] >>
  qpat_assum `FILTER _ _ = _ :: _`
    (mp_tac o Q.AP_TERM `MEM (mut,nr,rr,name,args,ds,ret,ss)`) >>
  simp[MEM_FILTER,fn_decl_name_def] >> strip_tac >> gvs[] >>
  disj1_tac >>
  qspec_then `tops` mp_tac classify_fold_external_source >> simp[] >> metis_tac[]
QED

Theorem exported_runtime_origin[local]:
  !exports s mut nr rr name args ds ret ss.
    MEM (s,(mut,nr,rr,name,args,ds,ret,ss)) (exported_runtime_fns mods exports) ==>
    ?n tops. s = SOME n /\ MEM (name,n) exports /\
      ALOOKUP mods (SOME n) = SOME tops /\
      (MEM (FunctionDecl External mut nr rr name args ds ret ss) tops \/
       ?tl. MEM tl tops /\ public_getter_src s tl = SOME (mut,nr,rr,name,args,ds,ret,ss))
Proof
  Induct >> simp[exported_runtime_fns_def] >>
  qx_gen_tac `exp` >> PairCases_on `exp` >>
  simp[exported_runtime_fns_def,MEM_APPEND] >> rpt gen_tac >>
  Cases_on `ALOOKUP mods (SOME exp1)` >> gvs[]
  >- metis_tac[] >>
  IF_CASES_TAC >> gvs[]
  >- (qabbrev_tac `acc = FOLDR classify_function ([],[],NONE,NONE) x` >>
      PairCases_on `acc` >> Cases_on `acc2` >>
      gvs[GSYM markerTheory.Abbrev_def]
      >- metis_tac[] >>
      rpt strip_tac
      >- (gvs[] >>
          `name = "__default__"` by
            (`FST (SND (SND (classify_functions x))) =
               SOME (mut,nr,rr,name,args,subst_consts_exprs (module_consts_env x []) ds,
                     ret,subst_consts_stmts (module_consts_env x []) ss)` by
             simp[classify_functions_def, subst_consts_fn_def] >>
             drule_then ACCEPT_TAC runtimeFallbackSourceAlignmentTheory.classified_fallback_name) >>
          simp[] >>
          disj1_tac >> qspec_then `x` mp_tac classify_fold_fallback_mem >> simp[] >> metis_tac[]) >>
      metis_tac[]) >>
  rpt strip_tac
  >- (drule exported_fn_origin >> strip_tac >> gvs[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem exported_runtime_source_calls[local]:
  check_contract mode layouts addr mods = SOME art /\ exports_ok layouts addr mods exps ==>
  EVERY (\g. ?k. g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
                   k IN FDOM art.cta_fn_sigs)
    (FLAT (MAP (\(src,f). src_calls_fn f) (exported_runtime_fns mods exps)))
Proof
  strip_tac >>
  simp[EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS,pairTheory.EXISTS_PROD] >>
  rpt strip_tac >>
  drule exported_runtime_origin >> strip_tac >> gvs[]
  >- (rename1 `MEM (FunctionDecl External mut nr rr name args ds ret ss) tops` >>
      `MEM (SOME n,name) (linked_live_functions mods exps)` by
        (irule linked_root_live >> simp[linked_export_roots_def,MEM_MAP] >>
         disj2_tac >> qexists_tac `(name,n)` >> simp[]) >>
      `function_live layouts addr mods (live_functions layouts addr mods) (SOME n,name)` by
        drule_all_then ACCEPT_TAC linked_live_functions_function_live >>
      `check_function_body_in_mode mode External` by simp[check_function_body_in_mode_def] >>
      drule_all checked_decl_source_calls >> simp[EVERY_MEM] >> strip_tac >>
      first_x_assum (drule_then strip_assume_tac) >> metis_tac[pairTheory.PAIR]) >>
  drule_all checked_getter_source_calls_empty >> strip_tac >> gvs[]
QED

Theorem packaged_runtime_internal_live:
  check_contract mode layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src,f)
    (order_internals_unit
       (runtime_internal_order_unit (exported_runtime_fns mods exps)
          (main_module mods) ints) ints) ==>
  MEM (src, fn_decl_name f) (linked_live_functions mods exps)
Proof
  strip_tac >>
  `!s g. MEM (s,g) ints ==>
     ?tops vis mut nr rr name args ds ret ss.
       ALOOKUP mods s = SOME tops /\ check_function_body_in_mode mode vis /\
       MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
       g = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`src` |-> `s`, `f` |-> `g`] classified_pool_origin) >>
     simp[] >> metis_tac[]) >>
  drule_all exported_runtime_source_calls >> strip_tac >>
  drule main_external_source_calls >> disch_then (qspec_then `exps` assume_tac) >>
  fs[runtime_internal_order_unit_def] >>
  irule packaged_order_live >>
  qexistsl_tac [`addr`,`art`,`LENGTH ints`,
    `FLAT (MAP (\(src,f). src_calls_fn f) (exported_runtime_fns mods exps)) ++
      FLAT (MAP external_calls (main_module mods))`,`layouts`,`mode`,`ints`] >>
  simp[EVERY_APPEND]
QED

Theorem main_ctor_source_calls[local]:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) ==>
  EVERY (\g. ?k. g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
                   k IN FDOM art.cta_fn_sigs)
    (case cf of NONE => [] | SOME f => src_calls_fn f)
Proof
  strip_tac >>
  qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
  simp[classify_functions_unit_def] >> rpt (pairarg_tac >> gvs[]) >>
  Cases_on `ctor` >> gvs[] >> strip_tac >> gvs[] >>
  Cases_on `ALOOKUP mods NONE` >> gvs[main_module_def] >>
  rename1 `ALOOKUP mods NONE = SOME tops` >>
  rename1 `FOLDR classify_function _ tops = (_,_,_,SOME raw)` >>
  PairCases_on `raw` >>
  `MEM (FunctionDecl Deploy raw0 raw1 raw2 raw3 raw4 raw5 raw6 raw7) tops` by
    (qspecl_then [`tops`,`raw0`,`raw1`,`raw2`,`raw3`,`raw4`,`raw5`,`raw6`,`raw7`]
       mp_tac classify_fold_ctor_mem >> simp[]) >>
  `MEM (NONE,raw3) (linked_live_functions mods exps)` by
    (irule main_decl_linked_live >> metis_tac[]) >>
  `function_live layouts addr mods (live_functions layouts addr mods) (NONE,raw3)` by
    (drule_all check_contract_main_module_allocated >> strip_tac >>
     metis_tac[module_allocated_function_live]) >>
  `check_function_body_in_mode T Deploy` by simp[check_function_body_in_mode_def] >>
  drule_all checked_decl_source_calls >> simp[]
QED

Theorem packaged_deploy_internal_live:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src,f)
    (order_internals_unit (deploy_internal_order_unit cf (ints ++ ctors))
       (ints ++ ctors)) ==>
  MEM (src, fn_decl_name f) (linked_live_functions mods exps)
Proof
  strip_tac >>
  `!s g. MEM (s,g) (ints ++ ctors) ==>
     ?tops vis mut nr rr name args ds ret ss.
       ALOOKUP mods s = SOME tops /\ check_function_body_in_mode T vis /\
       MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
       g = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`mode` |-> `T`, `src` |-> `s`, `f` |-> `g`] classified_pool_origin) >>
     fs[MEM_APPEND] >> metis_tac[]) >>
  drule_all main_ctor_source_calls >> strip_tac >>
  fs[deploy_internal_order_unit_def] >>
  irule packaged_order_live >>
  qexistsl_tac [`addr`,`art`,`LENGTH (ints ++ ctors)`,
    `case cf of NONE => [] | SOME f => src_calls_fn f`,`layouts`,`T`,`ints ++ ctors`] >>
  simp[] >> first_assum ACCEPT_TAC
QED
