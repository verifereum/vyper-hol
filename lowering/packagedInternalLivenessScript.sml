Theory packagedInternalLiveness
Ancestors
  compileUnit compileVyper compileEnv createSourceOrderProps
  vyperTypeSystem vyperTypeContract vyperTypeCallGraph vyperTypeArgFits[qualified]
  vyperTypeCallGraphSoundness vyperTypeContractContext vyperTypeContractStaticMaps
  vyperTypeContractSoundness whitelistCheckerDecls linkedBodyLoopCalls linkedNsidProps
  loweringShapeProps ctorDeployDefs defaultDispatchModsGetter vyperReadOnlySyntax
  runtimeFallbackSourceAlignment[qualified] constSubstMods constSubst
  constSubstStmts[qualified] vyperAST alist finite_map list pred_set relation
  bodyFullShadowInternalRun bodyIntCallImportedAllocSelection
  vyperCompiler intCallLookup internalBlockPackagingProps bodyFullShadowInternalCode venomInst
  defaultDispatchModsFallback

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

Theorem create_source_order_mem[local]:
  MEM x xs ==> MEM x (create_source_order kws xs)
Proof
  `!xs i n. i < LENGTH xs /\ ~MEM (n + i) kws ==>
     MEM (EL i xs) (create_positional kws n xs)` by
    (Induct >> simp[] >> gen_tac >> Cases >> simp[create_positional_def] >>
     rpt strip_tac >> disj2_tac >> first_x_assum irule >>
     `n' + 1 + n = n' + SUC n` by DECIDE_TAC >> simp[]) >>
  simp[Once MEM_EL] >> disch_then (qx_choose_then `i` strip_assume_tac) >>
  simp[create_source_order_def, MEM_MAP, MEM_FILTER] >>
  Cases_on `MEM i kws` >- (disj2_tac >> qexists_tac `i` >> simp[]) >>
  disj1_tac >> first_x_assum (qspecl_then [`xs`,`i`,`0`] mp_tac) >> simp[]
QED

Theorem well_typed_src_calls[local]:
  (!env e. well_typed_expr env e ==>
     EVERY (\c. MEM (nsid_to_string c) (src_calls_expr e)) (int_calls_expr e)) /\
  (!env e. IS_SOME (type_place_expr env e) ==>
     EVERY (\c. MEM (nsid_to_string c) (src_calls_expr e)) (int_calls_expr e)) /\
  (!env t. IS_SOME (type_place_target env t) ==>
     EVERY (\c. MEM (nsid_to_string c) (src_calls_target t)) (int_calls_target t)) /\
  (!env es. well_typed_exprs env es ==>
     EVERY (\c. MEM (nsid_to_string c) (FLAT (src_calls_each es))) (int_calls_exprs es)) /\
  (!env opt. well_typed_opt env opt ==>
     EVERY (\c. MEM (nsid_to_string c) (case opt of NONE => [] | SOME e => src_calls_expr e))
       (int_calls_opt opt)) /\
  (!env fs. well_typed_named_exprs env fs ==>
     EVERY (\c. MEM (nsid_to_string c) (src_calls_named fs)) (int_calls_named_exprs fs))
Proof
  ho_match_mp_tac well_typed_expr_ind >> rpt conj_tac >> rpt gen_tac >>
  TRY strip_tac >>
  simp[well_typed_expr_def, src_calls_expr_def, int_calls_expr_def,
       EVERY_MEM, MEM_APPEND, optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >>
  rpt strip_tac >> gvs[well_typed_expr_def, EVERY_MEM, MEM_FLAT] >>
  metis_tac[create_source_order_mem]
QED

Theorem atarget_src_calls[local]:
  (!t env ty. well_typed_atarget env t ty ==>
     EVERY (\c. MEM (nsid_to_string c) (src_calls_atarget t)) (int_calls_atarget t)) /\
  (!ts env tys. LIST_REL (\t ty. well_typed_atarget env t ty) ts tys ==>
     EVERY (\c. MEM (nsid_to_string c) (src_calls_atargets ts)) (int_calls_atargets ts))
Proof
  ho_match_mp_tac src_calls_atarget_ind >>
  simp[well_typed_atarget_def, well_typed_target_def, src_calls_atarget_def,
       int_calls_atarget_def, EVERY_MEM, MEM_APPEND, optionTheory.IS_SOME_EXISTS] >>
  rpt strip_tac >> gvs[]
  >- (mp_tac (Q.SPECL [`env`,`tgt`] (cj 3 well_typed_src_calls)) >> simp[EVERY_MEM]) >>
  metis_tac[]
QED

Theorem type_stmt_src_calls[local]:
  (!env ret s env'. type_stmt env ret s = SOME env' ==>
    EVERY (\c. MEM (nsid_to_string c) (src_calls_stmt s)) (int_calls_stmt s)) /\
  (!env ret ss env'. type_stmts env ret ss = SOME env' ==>
    EVERY (\c. MEM (nsid_to_string c) (src_calls_stmts ss)) (int_calls_stmts ss))
Proof
  ho_match_mp_tac type_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  TRY strip_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs[type_stmt_def, AllCaseEqs(), int_calls_stmt_def, src_calls_stmt_def,
      optionTheory.IS_SOME_EXISTS, well_typed_custom_error_def,
      vyperTypeArgFitsTheory.atarget_accepts_iff,
      int_calls_assert_reason_def, int_calls_raise_reason_def,
      src_calls_assert_reason_def, src_calls_raise_reason_def,
      int_calls_expr_def, well_typed_target_def, EVERY_MEM, MEM_APPEND] >>
  TRY (Cases_on `it`) >> TRY (Cases_on `reason`) >>
  gvs[well_typed_iterator_def, int_calls_iterator_def, src_calls_iterator_def,
      EVERY_MEM, MEM_APPEND, well_typed_custom_error_def,
      int_calls_assert_reason_def, int_calls_raise_reason_def,
      src_calls_assert_reason_def, src_calls_raise_reason_def] >>
  imp_res_tac (cj 1 well_typed_src_calls) >>
  imp_res_tac (cj 4 well_typed_src_calls) >>
  imp_res_tac (cj 1 atarget_src_calls) >>
  imp_res_tac (REWRITE_RULE [optionTheory.IS_SOME_EXISTS] (cj 3 well_typed_src_calls)) >>
  fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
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

Theorem checked_subst_defaults_int_calls[local]:
  check_contract mode layouts addr mods = SOME art ==>
  !ds. int_calls_exprs (subst_consts_exprs_mods (consts_env_mods mods) ds) =
       int_calls_exprs ds
Proof
  strip_tac >> drule checked_subst_consts_int_calls_mods >> strip_tac >>
  Induct >> simp[subst_consts_expr_mods_def, int_calls_expr_def]
QED

Theorem subst_fn_int_calls[local]:
  check_contract mode layouts addr mods = SOME art /\
  MEM g (src_calls_fn (subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,rr,name,args,dflts,ret,ss))) ==>
  MEM g (MAP nsid_to_string (function_int_calls dflts ss))
Proof
  strip_tac >>
  drule checked_subst_consts_int_calls_mods >> strip_tac >>
  drule checked_subst_defaults_int_calls >> strip_tac >>
  fs[subst_consts_fn_mods_def] >>
  drule src_calls_fn_int_calls >>
  simp[function_int_calls_def]
QED

Theorem checked_decl_callee_coverage:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,name) /\
  check_function_body_in_mode mode vis /\
  ds' = subst_consts_exprs_mods (consts_env_mods mods) ds /\
  ss' = subst_consts_stmts_mods (consts_env_mods mods) ss /\
  MEM k (function_int_calls ds' ss') ==>
  k IN FDOM art.cta_fn_sigs /\
  MEM k (function_int_calls ds ss) /\
  MEM (nsid_to_string k) (src_calls_fn (mut,nr,rr,name,args,ds,ret,ss)) /\
  MEM (nsid_to_string k) (src_calls_fn (mut,nr,rr,name,args,ds',ret,ss'))
Proof
  strip_tac >> drule_all check_contract_function_body_MEM >>
  simp[check_function_body_def, LET_THM, optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  drule checked_subst_consts_int_calls_mods >> strip_tac >>
  drule checked_subst_defaults_int_calls >> strip_tac >>
  fs[function_int_calls_def, MEM_APPEND, src_calls_fn_def] >>
  imp_res_tac (cj 4 well_typed_int_calls_fn_sigs) >>
  imp_res_tac (cj 2 type_stmt_int_calls_fn_sigs) >>
  imp_res_tac (cj 4 well_typed_src_calls) >>
  imp_res_tac (cj 2 type_stmt_src_calls) >>
  fs[EVERY_MEM, defaults_env_def, function_entry_env_fn_sigs] >> metis_tac[]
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

Theorem reach_internals_unit_extends[local]:
  !fuel seen gs. set seen SUBSET set (reach_internals_unit ints fuel seen gs)
Proof
  Induct >> simp[reach_internals_unit_def] >>
  Induct_on `gs` >> simp[] >> rpt gen_tac >>
  Cases_on `MEM h seen` >> simp[] >>
  qabbrev_tac `child = reach_internals_unit ints fuel seen (internal_callees_unit ints h)` >>
  `set seen SUBSET set child` by simp[Abbr `child`] >>
  Cases_on `MEM h child` >> simp[] >>
  irule SUBSET_TRANS
  >- (qexists_tac `set child` >> simp[]) >>
  qexists_tac `set (SNOC h child)` >>
  simp[] >> irule SUBSET_TRANS >> qexists_tac `set child` >>
  simp[LIST_TO_SET_SNOC, SUBSET_DEF]
QED

Theorem reach_internals_unit_closed[local]:
  !fuel seen gs avail.
    FINITE avail /\ CARD avail <= fuel /\
    set gs INTER dom SUBSET avail /\ avail SUBSET good /\
    (!x y. x IN avail /\ y IN dom /\
           MEM y (internal_callees_unit ints x) ==> y IN avail) /\
    (!x. x NOTIN dom ==> internal_callees_unit ints x = []) /\
    irreflexive (TC (\x y. x IN good /\ y IN dom /\
                          MEM y (internal_callees_unit ints x))) /\
    (!x y. MEM x seen /\ y IN dom /\ MEM y (internal_callees_unit ints x)
           ==> MEM y seen) ==>
    set gs INTER dom SUBSET set (reach_internals_unit ints fuel seen gs) /\
    (!x y. MEM x (reach_internals_unit ints fuel seen gs) /\ y IN dom /\
           MEM y (internal_callees_unit ints x) ==>
           MEM y (reach_internals_unit ints fuel seen gs))
Proof
  Induct
  >- (rpt gen_tac >> simp[reach_internals_unit_def] >> strip_tac >>
      `avail = {}` by
        (qpat_assum `FINITE avail` (fn th =>
           qpat_assum `CARD avail = 0` (ACCEPT_TAC o EQ_MP (MATCH_MP CARD_EQ_0 th)))) >>
      gvs[SUBSET_EMPTY] >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [reach_internals_unit_def] >> Induct_on `gs`
  >- (PURE_REWRITE_TAC [FOLDL, LIST_TO_SET, INTER_EMPTY, EMPTY_SUBSET] >>
      rpt strip_tac >> simp[] >> first_x_assum drule_all >> simp[]) >>
  PURE_REWRITE_TAC [FOLDL, LET_THM, LIST_TO_SET] >> BETA_TAC >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `child = internal_callees_unit ints h` >>
  qabbrev_tac `tail = \s. FOLDL (\seen g.
      if MEM g seen then seen else
      let seen' = reach_internals_unit ints fuel seen (internal_callees_unit ints g) in
      if MEM g seen' then seen' else SNOC g seen') s gs` >>
  `set gs INTER dom SUBSET avail` by fs[SUBSET_DEF] >>
  `!s. set s SUBSET set (tail s)` by
    (qx_gen_tac `s` >>
     qspecl_then [`SUC fuel`,`s`,`gs`] mp_tac reach_internals_unit_extends >>
     simp[reach_internals_unit_def, Abbr `tail`]) >>
  Cases_on `MEM h seen`
  >- (ASM_REWRITE_TAC[] >>
      `MEM h (tail seen)` by fs[SUBSET_DEF] >>
      qpat_assum `!s a. FINITE a /\ _ ==> _`
        (qspecl_then [`seen`,`avail`] mp_tac) >>
      fs[SUBSET_DEF] >> metis_tac[]) >>
  ASM_REWRITE_TAC[] >>
  qabbrev_tac `sub = {y | y IN avail /\
    TC (\x y. x IN good /\ y IN dom /\ MEM y (internal_callees_unit ints x)) h y}` >>
  `FINITE sub` by (irule SUBSET_FINITE >> qexists_tac `avail` >> simp[Abbr `sub`, SUBSET_DEF]) >>
  `sub SUBSET good` by fs[Abbr `sub`, SUBSET_DEF] >>
  `h IN dom ==> h IN avail /\ h IN good` by fs[SUBSET_DEF] >>
  `set child INTER dom SUBSET sub` by
    (simp[SUBSET_DEF, Abbr `sub`, Abbr `child`] >> rpt gen_tac >>
     strip_tac >> conj_tac
     >- (qpat_assum `!x y. x IN avail /\ _ ==> _` irule >> simp[] >>
         qexists_tac `h` >> simp[] >>
         `h IN dom` by
           (CCONTR_TAC >> qpat_assum `!x. x NOTIN dom ==> _`
              (drule_then (fn th => fs[th]))) >>
         qpat_assum `(h INSERT set gs) INTER dom SUBSET avail`
           (mp_tac o Q.SPEC `h` o REWRITE_RULE [SUBSET_DEF]) >> simp[]) >>
     irule TC_SUBSET >> simp[] >>
     CCONTR_TAC >> `h NOTIN dom` by metis_tac[] >>
     qpat_assum `!x. x NOTIN dom ==> _` (drule_then (fn th => fs[th]))) >>
  `CARD sub <= fuel` by
    (Cases_on `h IN dom`
     >- (`sub PSUBSET avail` by
           (simp[PSUBSET_MEMBER, Abbr `sub`, SUBSET_DEF] >>
            qexists_tac `h` >> fs[SUBSET_DEF, irreflexive_def]) >>
         drule_all_then mp_tac CARD_PSUBSET >> simp[]) >>
     `internal_callees_unit ints h = []` by metis_tac[] >>
     `sub = {}` suffices_by simp[] >>
     simp[Abbr `sub`, EXTENSION, Once TC_CASES1]) >>
  `!x y. x IN sub /\ y IN dom /\ MEM y (internal_callees_unit ints x) ==> y IN sub` by
    (simp[Abbr `sub`] >> rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `!x y. x IN avail /\ _ ==> _`
           (qspecl_then [`x`,`y`] mp_tac) >> simp[]) >>
     irule (CONJUNCT2 (SPEC_ALL TC_RULES)) >> qexists_tac `x` >>
     simp[] >> irule TC_SUBSET >> fs[SUBSET_DEF]) >>
  qpat_x_assum `!seen gs avail. FINITE avail /\ CARD avail <= fuel /\ _ ==> _`
    (qspecl_then [`seen`,`child`,`sub`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `after = reach_internals_unit ints fuel seen child` >>
  qabbrev_tac `next = if MEM h after then after else SNOC h after` >>
  `MEM h next /\ set after SUBSET set next` by
    (unabbrev_all_tac >> rw[SUBSET_DEF]) >>
  `set child INTER dom SUBSET set next` by metis_tac[SUBSET_TRANS] >>
  `!x y. MEM x next /\ y IN dom /\ MEM y (internal_callees_unit ints x) ==> MEM y next` by
    (rpt gen_tac >> strip_tac >>
     `MEM x after \/ x = h` by (Cases_on `MEM h after` >> gvs[Abbr `next`]) >>
     fs[SUBSET_DEF, Abbr `child`] >> metis_tac[]) >>
  qpat_x_assum `!seen avail. FINITE avail /\ _ ==> _`
    (qspecl_then [`next`,`avail`] mp_tac) >>
  `MEM h (tail next)` by fs[SUBSET_DEF] >>
  fs[SUBSET_DEF, markerTheory.Abbrev_def] >> metis_tac[]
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

val pool_origin = ``
  !src f. MEM (src,f) pool ==>
    ?tops vis mut nr rr name args ds ret ss.
      ALOOKUP mods src = SOME tops /\ check_function_body_in_mode mode vis /\
      MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
      f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss)``

val live_key = ``\g k.
  g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
  k IN FDOM art.cta_fn_sigs``

Theorem checked_pool_edge[local]:
  check_contract mode layouts addr mods = SOME art /\ ^pool_origin /\
  ^live_key g k /\ MEM h (internal_callees_unit pool g) ==>
  ?j. ^live_key h j /\ call_edge_rel (contract_call_edges mods) k j
Proof
  simp[internal_callees_unit_def, MEM_FLAT, MEM_MAP, MEM_FILTER,
       pairTheory.EXISTS_PROD, PULL_EXISTS] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac `MEM (src,f) pool` >>
  qpat_assum `!s f. MEM (s,f) pool ==> _` (drule_then strip_assume_tac) >>
  qpat_assum `g = nsid_to_string k` SUBST_ALL_TAC >>
  drule_all checked_pool_key_calls >> strip_tac >>
  qpat_x_assum `f = subst_consts_fn_mods _ _` SUBST_ALL_TAC >>
  drule_all subst_fn_int_calls >> simp[MEM_MAP] >>
  disch_then (qx_choose_then `call` strip_assume_tac) >>
  imp_res_tac checked_signature_properties >>
  gvs[subst_consts_fn_mods_def, fn_decl_name_def] >>
  drule_all checked_function_pair_calls >> strip_tac >>
  qpat_assum `EVERY _ (function_int_calls _ _)`
    (mp_tac o Q.SPEC `call` o REWRITE_RULE [EVERY_MEM]) >> simp[] >> strip_tac >>
  PairCases_on `call` >> qexistsl_tac [`call0`,`call1`] >>
  simp[call_edge_rel_def] >>
  drule ALOOKUP_MEM >> strip_tac >> drule_all_then ACCEPT_TAC contract_call_edges_function
QED

val pool_labels = ``set (MAP (\(s,f). nsid_to_string (s,fn_decl_name f)) pool)``
val reached_labels = ``reach_internals_unit pool (LENGTH pool) [] gs``

Theorem checked_reach_internals_unit_closed:
  check_contract mode layouts addr mods = SOME art /\ ^pool_origin /\
  EVERY (\g. ?k. ^live_key g k) gs ==>
  set gs INTER ^pool_labels SUBSET set ^reached_labels /\
  (!g h. MEM g ^reached_labels /\ h IN ^pool_labels /\
         MEM h (internal_callees_unit pool g) ==> MEM h ^reached_labels)
Proof
  strip_tac >> qabbrev_tac `dom = ^pool_labels` >>
  qabbrev_tac `good = {g | ?k. ^live_key g k}` >>
  qabbrev_tac `R = \g h. g IN good /\ h IN dom /\ MEM h (internal_callees_unit pool g)` >>
  `!g h. R g h ==> ?k j. ^live_key g k /\ ^live_key h j /\
                            call_edge_rel (contract_call_edges mods) k j` by
    (simp[Abbr `R`, Abbr `good`] >> rpt strip_tac >> qexists_tac `k` >>
     drule_all (SIMP_RULE bool_ss [] checked_pool_edge) >> simp[]) >>
  `!g k j. ^live_key g k /\ ^live_key g j ==> k = j` by
    (BETA_TAC >> rpt strip_tac >> irule nsid_to_string_dot_free_injective >>
     imp_res_tac checked_signature_properties >> gvs[]) >>
  `!g h. TC R g h ==> ?k j. ^live_key g k /\ ^live_key h j /\
                                 TC (call_edge_rel (contract_call_edges mods)) k j` by
    (ho_match_mp_tac TC_INDUCT >> fs[] >> conj_tac
     >- (rpt strip_tac >> qpat_assum `!g h. R g h ==> _` (drule_then strip_assume_tac) >>
         qexistsl_tac [`k`,`j`] >> simp[] >> irule TC_SUBSET >> simp[]) >>
     rpt gen_tac >> disch_then (CONJUNCTS_THEN2
       (qx_choosel_then [`first`,`left`] strip_assume_tac)
       (qx_choosel_then [`right`,`last`] strip_assume_tac)) >>
     `left = right` by metis_tac[] >>
     qexistsl_tac [`first`,`last`] >> simp[] >>
     irule (CONJUNCT2 (SPEC_ALL TC_RULES)) >> qexists_tac `left` >> gvs[]) >>
  `irreflexive (TC R)` by
    (drule check_contract_call_graph_acyclic >>
     simp[contract_call_graph_acyclic_correct, irreflexive_def] >> metis_tac[]) >>
  `FINITE dom /\ CARD dom <= LENGTH pool` by
    (mp_tac (Q.ISPEC `MAP (\(s,f). nsid_to_string (s,fn_decl_name f)) pool`
       (GEN_ALL CARD_LIST_TO_SET)) >> simp[Abbr `dom`]) >>
  irule reach_internals_unit_closed >>
  simp[] >> conj_tac
  >- (rpt strip_tac >>
      `FILTER (\(s,f). nsid_to_string (s,fn_decl_name f) = x) pool = []` by
        (fs[Abbr `dom`, FILTER_EQ_NIL, EVERY_MEM, MEM_MAP] >>
         rpt strip_tac >> rename1 `MEM item pool` >> Cases_on `item` >> gvs[] >>
         metis_tac[]) >>
      simp[internal_callees_unit_def]) >>
  qexistsl_tac [`dom INTER good`,`good`] >>
  fs[Abbr `R`, FINITE_INTER] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!g h. g IN good /\ h IN dom /\ _ ==> _`
        (qspecl_then [`x`,`y`] mp_tac) >>
      simp[Abbr `good`] >> metis_tac[]) >>
  conj_tac >- (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `CARD dom` >>
              simp[CARD_SUBSET]) >>
  fs[SUBSET_DEF, EVERY_MEM, Abbr `good`]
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

Theorem classify_fold_external_name[local]:
  !tops f. MEM f (FST (FOLDR classify_function ([],[],NONE,NONE) tops)) ==>
    fn_decl_name f <> "__default__"
Proof
  Induct >> simp[] >> gen_tac >> simp[Once FOLDR] >>
  qmatch_goalsub_abbrev_tac `classify_function h acc` >>
  PairCases_on `acc` >> fs[] >> Cases_on `h` >>
  simp[classify_function_def] >> rpt CASE_TAC >>
  rpt strip_tac >> gvs[fn_decl_name_def] >> metis_tac[]
QED

Theorem exported_fn_origin[local]:
  MEM (s,(mut,nr,rr,name,args,ds,ret,ss)) (exported_fn src tops key) ==>
  s = src /\ name = key /\
  (name <> "__default__" /\ MEM (FunctionDecl External mut nr rr name args ds ret ss) tops \/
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
  conj_tac
  >- (qspecl_then [`tops`,`(mut,nr,rr,key,args,ds,ret,ss)`] mp_tac
        classify_fold_external_name >> simp[fn_decl_name_def]) >>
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

Theorem classified_main_ctor_origin:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,SOME f,ctors) ==>
  ?tops mut nr rr args ds ret ss.
    ALOOKUP mods NONE = SOME tops /\
    MEM (FunctionDecl Deploy mut nr rr "__init__" args ds ret ss) tops /\
    f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,"__init__",args,ds,ret,ss) /\
    function_live layouts addr mods (live_functions layouts addr mods) (NONE,"__init__") /\
    MEM (NONE,"__init__") (linked_live_functions mods exps)
Proof
  strip_tac >> qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
  simp[classify_functions_unit_def] >> rpt (pairarg_tac >> gvs[]) >>
  Cases_on `ctor` >> gvs[] >> strip_tac >> gvs[] >>
  Cases_on `ALOOKUP mods NONE` >> gvs[main_module_def] >>
  rename1 `ALOOKUP mods NONE = SOME tops` >>
  rename1 `FOLDR classify_function _ tops = (_,_,_,SOME raw)` >> PairCases_on `raw` >>
  `MEM (FunctionDecl Deploy raw0 raw1 raw2 raw3 raw4 raw5 raw6 raw7) tops` by
    (qspecl_then [`tops`,`raw0`,`raw1`,`raw2`,`raw3`,`raw4`,`raw5`,`raw6`,`raw7`]
       mp_tac classify_fold_ctor_mem >> simp[]) >>
  `raw3 = "__init__"` by
    (drule_all check_contract_toplevel_decl_MEM_checked >>
     simp[check_toplevel_decl_def, function_header_ok_def]) >>
  drule_all check_contract_main_module_allocated >> strip_tac >>
  gvs[] >> metis_tac[main_decl_linked_live, module_allocated_function_live]
QED

Theorem main_ctor_source_calls[local]:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) ==>
  EVERY (\g. ?k. g = nsid_to_string k /\ MEM k (linked_live_functions mods exps) /\
                   k IN FDOM art.cta_fn_sigs)
    (case cf of NONE => [] | SOME f => src_calls_fn f)
Proof
  Cases_on `cf` >> simp[] >> strip_tac >>
  drule_all classified_main_ctor_origin >> strip_tac >>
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

val unit_pool = ``if mode then
  (ints : (num option # function_mutability # bool # bool # string #
           (string # type) list # expr list # type # stmt list) list) ++ ctors else ints``
val constructor = ``cf : (function_mutability # bool # bool # string #
                           (string # type) list # expr list # type # stmt list) option``
val unit_roots = ``if mode then (case ^constructor of NONE => [] | SOME f => src_calls_fn f)
  else FLAT (MAP (\(src,f). src_calls_fn f) (exported_runtime_fns mods exps)) ++
       FLAT (MAP external_calls (main_module mods))``
val unit_order = ``if mode then deploy_internal_order_unit ^constructor (ints ++ ctors)
  else runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) ints``
val unit_labels = ``set (MAP (\(s,f). nsid_to_string (s,fn_decl_name f)) ^unit_pool)``

Theorem checked_unit_internal_order_closed:
  check_contract mode layouts addr mods = SOME art /\ exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) ==>
  set ^unit_roots INTER ^unit_labels SUBSET set ^unit_order /\
  (!g h. MEM g ^unit_order /\ h IN ^unit_labels /\
         MEM h (internal_callees_unit ^unit_pool g) ==> MEM h ^unit_order)
Proof
  strip_tac >>
  `!s f. MEM (s,f) ^unit_pool ==>
     ?tops vis mut nr rr name args ds ret ss.
       ALOOKUP mods s = SOME tops /\ check_function_body_in_mode mode vis /\
       MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
       f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss)` by
    (rpt strip_tac >> mp_tac (Q.INST [`src` |-> `s`] classified_pool_origin) >>
     Cases_on `mode` >> fs[MEM_APPEND] >> metis_tac[]) >>
  `EVERY (\g. ?k. ^live_key g k) ^unit_roots` by
    (Cases_on `mode` >> simp[EVERY_APPEND]
     >- (drule_all main_ctor_source_calls >> simp[]) >>
     drule_all exported_runtime_source_calls >> strip_tac >>
     drule main_external_source_calls >> disch_then (qspec_then `exps` mp_tac) >> simp[]) >>
  drule_all_then strip_assume_tac checked_reach_internals_unit_closed >>
  Cases_on `mode` >> fs[runtime_internal_order_unit_def, deploy_internal_order_unit_def] >>
  first_assum ACCEPT_TAC
QED

Theorem packaged_deploy_internal_ancestry:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,SOME ctor,ctors) /\
  MEM (src,f) (order_internals_unit
     (deploy_internal_order_unit (SOME ctor) (ints ++ ctors)) (ints ++ ctors)) ==>
  TC (call_edge_rel (contract_call_edges mods)) (NONE,"__init__") (src,fn_decl_name f)
Proof
  strip_tac >> fs[order_internals_unit_mem] >>
  qabbrev_tac `pool = ints ++ ctors` >>
  `^(subst [``mode:bool`` |-> ``T``] pool_origin)` by
    (qx_genl_tac [`s`,`g`] >> strip_tac >>
     mp_tac (Q.INST [`mode` |-> `T`, `src` |-> `s`, `f` |-> `g`, `cf` |-> `SOME ctor`]
       classified_pool_origin) >>
     fs[Abbr `pool`, MEM_APPEND] >> metis_tac[]) >>
  qabbrev_tac `edge = call_edge_rel (contract_call_edges mods)` >>
  qabbrev_tac `P = \g. ?k. ^live_key g k /\ TC edge (NONE,"__init__") k` >>
  `EVERY P (src_calls_fn ctor)` by
    (drule_all classified_main_ctor_origin >> strip_tac >>
     `check_function_body_in_mode T Deploy` by simp[check_function_body_in_mode_def] >>
     drule_all checked_function_pair_calls >> strip_tac >>
     simp[EVERY_MEM, Abbr `P`] >> rpt gen_tac >> strip_tac >>
     qpat_x_assum `ctor = subst_consts_fn_mods _ _` SUBST_ALL_TAC >>
     drule_all subst_fn_int_calls >> simp[MEM_MAP] >> strip_tac >>
     qexists_tac `y` >> BETA_TAC >> simp[] >>
     qpat_assum `EVERY _ (function_int_calls ds ss)`
       (mp_tac o Q.SPEC `y` o REWRITE_RULE [EVERY_MEM]) >> simp[] >> strip_tac >>
     simp[Abbr `edge`] >> irule TC_SUBSET >> PairCases_on `y` >> simp[call_edge_rel_def] >>
     drule_then assume_tac ALOOKUP_MEM >> drule_all_then ACCEPT_TAC contract_call_edges_function) >>
  `!g. P g ==> EVERY P (internal_callees_unit pool g)` by
    (simp[Abbr `P`, EVERY_MEM] >> rpt (gen_tac ORELSE strip_tac) >>
     drule_all (SIMP_RULE bool_ss [] checked_pool_edge) >> strip_tac >>
     qexists_tac `j` >> simp[] >>
     irule (CONJUNCT2 (SPEC_ALL TC_RULES)) >> qexists_tac `k` >>
     simp[Abbr `edge`] >> irule TC_SUBSET >> simp[]) >>
  `EVERY P (reach_internals_unit pool (LENGTH pool) [] (src_calls_fn ctor))` by
    (irule reach_internals_unit_every >> simp[]) >>
  fs[deploy_internal_order_unit_def, EVERY_MEM] >>
  qpat_assum `!g. MEM g (reach_internals_unit _ _ _ _) ==> P g`
    (drule_then strip_assume_tac) >> fs[Abbr `P`] >>
  `MEM (src,f) pool` by fs[Abbr `pool`] >>
  qpat_assum `!s f. MEM (s,f) pool ==> _` (drule_then strip_assume_tac) >>
  drule_all checked_pool_key_calls >> simp[Abbr `edge`]
QED

Theorem packaged_deploy_no_main_ctor_edge:
  check_contract T layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,SOME ctor,ctors) /\
  (MEM (src,f) (order_internals_unit
     (deploy_internal_order_unit (SOME ctor) (ints ++ ctors)) (ints ++ ctors)) \/
   src = NONE /\ f = ctor) ==>
  ~call_edge_rel (contract_call_edges mods) (src,fn_decl_name f) (NONE,"__init__")
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule checked_contract_call_graph_irreflexive >> simp[irreflexive_def] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `!k. ~TC _ k k` (mp_tac o Q.SPEC `(NONE,"__init__")`) >>
  simp[] >> qpat_x_assum `MEM (src,f) _ \/ _` strip_assume_tac
  >- (drule_all packaged_deploy_internal_ancestry >> strip_tac >>
      irule (CONJUNCT2 (SPEC_ALL TC_RULES)) >>
      qexists_tac `(src,fn_decl_name f)` >> simp[] >> irule TC_SUBSET >> simp[]) >>
  drule_all classified_main_ctor_origin >> strip_tac >>
  irule TC_SUBSET >> fs[fn_decl_name_def, subst_consts_fn_mods_def]
QED

Theorem checked_callee_classified:
  check_contract mode layouts addr mods = SOME art /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  FLOOKUP art.cta_fn_sigs (src,name) = SOME sig /\
  (mode ==> (src,name) <> (NONE,"__init__")) ==>
  ?mut nr rr args ds ret ss.
    MEM (src,subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss))
      ^unit_pool /\ sig.param_types = MAP SND args
Proof
  strip_tac >> drule check_contract_artifact_fields >> strip_tac >>
  qpat_x_assum `FLOOKUP art.cta_fn_sigs _ = SOME sig` mp_tac >>
  simp[FLOOKUP_DRESTRICT_SOME] >> strip_tac >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >> strip_tac >>
  rename1 `include_fn_sig mode vis` >> Cases_on `vis` >> gvs[include_fn_sig_def] >>
  qexistsl_tac [`fm`,`nr`,`raw`,`params`,`dflts`,`sig.ret_ty`,`body'`] >> simp[]
  >- (drule_all classified_unit_internal_member >>
      disch_then (qspec_then `exps` mp_tac) >> Cases_on `mode` >> simp[]) >>
  `name = "__init__"` by
    (drule_all check_contract_toplevel_decl_MEM_checked >>
     simp[check_toplevel_decl_def, function_header_ok_def]) >>
  `src <> NONE` by (strip_tac >> gvs[]) >>
  disj2_tac >> drule_all checked_imported_ctor_classified_layout >>
  disch_then (qspec_then `exps` mp_tac) >> simp[]
QED

Theorem lowered_ordered_internal_lookup:
  (if mode then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (src,(mut,nr,rr,name,args,ds,ret,ss)) (order_internals_unit ^unit_order ^unit_pool) ==>
  ?callee. venomInst$lookup_function
    (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name)) (MAP SND args) mode) unit.cu_context.ctx_functions = SOME callee
Proof
  strip_tac >>
  qabbrev_tac `fs = order_internals_unit ^unit_order ^unit_pool` >>
  qabbrev_tac `ips = MAP (set_internal_package_target rp.rpol_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) mode
     (if mode then imm_len_mods mods else 0)) fs` >>
  `?entry final raw data. extract_context_with_internals entry ips final = SOME (raw,data) /\
      raw.ctx_functions = unit.cu_context.ctx_functions /\ ALL_DISTINCT (ctx_fn_names raw)` by
    (Cases_on `mode` >> fs[Abbr `fs`] >>
     qpat_x_assum `Abbrev (ips = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def])
     >- (Cases_on `cf`
         >- (fs[order_internals_unit_mem, deploy_internal_order_unit_def] >>
             qpat_x_assum `MEM _ (reach_internals_unit _ _ [] [])` mp_tac >>
             Cases_on `LENGTH ctors + LENGTH ints` >> simp[reach_internals_unit_def]) >>
         drule_all deploy_unit_ordered_run >> strip_tac >>
         qexistsl_tac [`"__deploy"`,`final`,`raw`,`data`] >>
         fs[lowering_context_ok_def, ctx_fn_names_def]) >>
     drule_all runtime_unit_ordered_run >> strip_tac >>
     qexistsl_tac [`"__entry"`,`final`,`unit.cu_context`,`data`] >> fs[lowering_context_ok_def]) >>
  qabbrev_tac `lbl = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
     (nsid_to_string (src,name)) (MAP SND args) mode` >>
  `?hasbuf count. MEM (lbl,hasbuf,count) (internal_fn_descriptors ips)` by
    (simp[Abbr `ips`, internal_fn_descriptors_map, MEM_MAP, MAP_MAP_o] >>
     goal_assum (drule_at Any) >>
     simp[Abbr `lbl`, combinTheory.o_DEF, package_internal_fn_unit_def,
          set_internal_package_target_def, LET_THM]) >>
  drule_all packaged_ordered_internal_lookup >> strip_tac >>
  metis_tac[]
QED

Theorem checked_ordered_callee_lookup:
  check_contract mode layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  (if mode then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  FLOOKUP art.cta_fn_sigs (src,name) = SOME sig /\
  (mode ==> (src,name) <> (NONE,"__init__")) /\
  (MEM (nsid_to_string (src,name)) ^unit_roots \/
   ?g. MEM g ^unit_order /\
       MEM (nsid_to_string (src,name)) (internal_callees_unit ^unit_pool g)) ==>
  ?callee. venomInst$lookup_function
    (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name)) sig.param_types mode) unit.cu_context.ctx_functions = SOME callee
Proof
  strip_tac >> drule_all checked_callee_classified >> strip_tac >>
  qabbrev_tac `f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,ds,ret,ss)` >>
  `fn_decl_name f = name` by simp[Abbr `f`, fn_decl_name_def, subst_consts_fn_mods_def] >>
  `nsid_to_string (src,name) IN ^unit_labels` by
    (simp[MEM_MAP] >> goal_assum (drule_at Any) >> simp[]) >>
  drule_all checked_unit_internal_order_closed >> simp[SUBSET_DEF] >> strip_tac >>
  `MEM (nsid_to_string (src,name)) ^unit_order` by metis_tac[] >>
  `MEM (src,f) (order_internals_unit ^unit_order ^unit_pool)` by
    simp[order_internals_unit_mem] >>
  fs[Abbr `f`, subst_consts_fn_mods_def] >>
  drule_all_then ACCEPT_TAC lowered_ordered_internal_lookup
QED

val unit_bodies = ``
  order_internals_unit ^unit_order ^unit_pool ++
  if mode then (case ^constructor of NONE => [] | SOME f => [(NONE,f)])
  else exts ++ (case fb of NONE => [] | SOME p => [p])``

val body_layouts = ``layouts : ('a # ((num option # string) # num) list #
                                     ((num option # string) # num) list) list``
val checked_classification = ``
  check_contract mode ^body_layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)``

val getter_origin = ``
  ?tops decl getter.
    ALOOKUP mods src = SOME tops /\ module_allocated ^body_layouts addr src tops /\
    MEM decl tops /\ public_getter_src src decl = SOME getter /\
    f = subst_consts_fn_mods (consts_env_mods mods) getter``

val ordered_caller = ``MEM (src,f) (order_internals_unit ^unit_order ^unit_pool)``
val raw_fn = ``(mut: function_mutability,nr:bool,rr:bool,name:string,
                args:(string # type) list,ds:expr list,ret:type,ss:stmt list)``
val declared_origin = ``
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args ds ret ss) tops /\
  f = subst_consts_fn_mods (consts_env_mods mods) ^raw_fn /\
  function_live ^body_layouts addr mods (live_functions layouts addr mods) (src,name) /\
  check_function_body_in_mode mode vis``

Theorem exported_fns_member_source[local]:
  !exps src f. MEM (src,f) (exported_fns mods exps) ==>
    ?key n tops. src = SOME n /\ MEM (key,n) exps /\
      ALOOKUP mods (SOME n) = SOME tops /\ MEM (src,f) (exported_fn (SOME n) tops key)
Proof
  Induct >> simp[exported_fns_def] >> gen_tac >> PairCases_on `h` >>
  simp[exported_fns_def, MEM_APPEND] >> Cases_on `ALOOKUP mods (SOME h1)` >>
  simp[] >> rpt gen_tac >> PairCases_on `f` >> metis_tac[exported_fn_origin]
QED

Theorem exported_runtime_member[local]:
  !exps key n tops f.
    MEM (key,n) exps /\ ALOOKUP mods (SOME n) = SOME tops /\
    (if key = "__default__" then
       FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) tops))) = SOME f
     else MEM (SOME n,f) (exported_fn (SOME n) tops key)) ==>
    MEM (SOME n,f) (exported_runtime_fns mods exps)
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >>
  simp[exported_runtime_fns_def, MEM_APPEND] >> rpt strip_tac >>
  gvs[]
  >- (IF_CASES_TAC >> gvs[] >>
      Cases_on `FOLDR classify_function ([],[],NONE,NONE) tops` >> PairCases_on `r` >> gvs[]) >>
  metis_tac[]
QED

Theorem classified_runtime_raw_origin[local]:
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  (MEM (src,f) exts \/ fb = SOME (src,f)) ==>
  ?tops mut nr rr name args ds ret ss.
    ALOOKUP mods src = SOME tops /\
    f = subst_consts_fn_mods (consts_env_mods mods) ^raw_fn /\
    (src = NONE \/ ?n. src = SOME n /\ MEM (name,n) exps) /\
    ((?decl. MEM decl tops /\ public_getter_src src decl = SOME ^raw_fn) \/
     MEM (FunctionDecl External mut nr rr name args ds ret ss) tops /\
     (src = NONE \/ MEM (src,^raw_fn) (exported_runtime_fns mods exps)))
Proof
  strip_tac >> qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
  simp[classify_functions_unit_def] >> rpt (pairarg_tac >> gvs[]) >> strip_tac
  >- (qpat_x_assum `_ ++ _ = exts` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `MEM (src,f) _` mp_tac >>
      simp[MEM_APPEND, MEM_MAP, MAP_MAP_o, combinTheory.o_DEF, pairTheory.EXISTS_PROD] >>
      strip_tac >> gvs[]
      >- (drule exported_fns_member_source >> strip_tac >> gvs[] >>
          drule exported_fn_origin >> strip_tac >> gvs[]
          >- (rename1 `MEM (FunctionDecl External mu nr rr key args ds ret ss) tops` >>
              qspecl_then [`exps`,`key`,`n`,`tops`,`(mu,nr,rr,key,args,ds,ret,ss)`]
                mp_tac exported_runtime_member >> simp[] >> metis_tac[]) >>
          metis_tac[]) >>
      Cases_on `ALOOKUP mods NONE` >> gvs[main_module_def]
      >- (qspec_then `x` mp_tac classify_fold_external_source >> simp[] >> metis_tac[]) >>
      fs[MEM_public_getters] >> rename1 `public_getter decl = SOME _` >>
      `public_getter_src NONE decl = public_getter decl` by
        (Cases_on `decl` >> fs[public_getter_def, public_getter_src_def] >>
         Cases_on `v` >> fs[public_getter_def, public_getter_src_def]) >>
      metis_tac[]) >>
  qpat_x_assum `OPTION_MAP _ _ = fb` (SUBST_ALL_TAC o SYM) >>
  gvs[AllCaseEqs()]
  >- (Cases_on `z` >> gvs[] >> drule exported_fallback_slot >> strip_tac >> gvs[] >>
      `MEM (SOME n,r) (exported_runtime_fns mods exps)` by
        (irule exported_runtime_member >> qexistsl_tac [`"__default__"`,`tops`] >> simp[]) >>
      PairCases_on `r` >> drule exported_runtime_origin >> strip_tac >> gvs[] >>
      metis_tac[classify_fold_fallback_mem]) >>
  Cases_on `ALOOKUP mods NONE` >> gvs[main_module_def] >>
  PairCases_on `f'` >> qspec_then `x` mp_tac classify_fold_fallback_mem >> simp[] >> metis_tac[]
QED

(* A public getter's body is packaged in the runtime unit only. *)
Theorem checked_unit_body_origins_by_mode:
  ^checked_classification /\ MEM (src,f) ^unit_bodies ==>
  ~mode /\ ^getter_origin \/
  (?tops vis mut nr rr name args ds ret ss.
    ^declared_origin /\
    (^ordered_caller \/
     if mode then src = NONE /\ cf = SOME f
     else src = NONE /\ vis = External \/ MEM (src,^raw_fn) (exported_runtime_fns mods exps)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `MEM (src,f) (_ ++ _)` (strip_assume_tac o REWRITE_RULE [MEM_APPEND])
  >- (`MEM (src,fn_decl_name f) (linked_live_functions mods exps)` by
        (Cases_on `mode` >> fs[] >>
         metis_tac[packaged_deploy_internal_live, packaged_runtime_internal_live]) >>
      qsuff_tac `MEM (src,f) ints \/ mode /\ MEM (src,f) ctors`
      >- (disch_then assume_tac >> drule_all classified_pool_origin >> strip_tac >>
          `fn_decl_name f = name` by simp[fn_decl_name_def, subst_consts_fn_mods_def] >>
          fs[] >> drule_all linked_live_functions_function_live >> strip_tac >>
          FIRST [disj2_tac,ALL_TAC] >>
          qexistsl_tac [`vis`,`mut`,`nr`,`rr`,`name`,`args`,`dflts`,`ret`,`ss`] >>
          Cases_on `mode` >> fs[]) >>
      Cases_on `mode` >> fs[order_internals_unit_mem, MEM_APPEND]) >>
  Cases_on `mode` >> fs[]
  >- (Cases_on `cf` >> gvs[] >> drule_all classified_main_ctor_origin >>
      simp[check_function_body_in_mode_def] >> metis_tac[]) >>
  (qsuff_tac `MEM (src,f) exts \/ fb = SOME (src,f)`
   >- (disch_then assume_tac >> drule_all classified_runtime_raw_origin >> strip_tac >>
       `module_allocated layouts addr src tops` by
         (gvs[exports_ok_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
          metis_tac[check_contract_main_module_allocated, optionTheory.option_case_def]) >>
       gvs[] >>
       FIRST
         [qpat_assum `public_getter_src _ _ = SOME _` (K
            (disj1_tac >> qexistsl_tac [`decl`,`(mut,nr,rr,name,args,ds,ret,ss)`] >> fs[])),
          disj2_tac >>
          qexistsl_tac [`External`,`mut`,`nr`,`rr`,`name`,`args`,`ds`,`ret`,`ss`] >>
          fs[check_function_body_in_mode_def, function_live_def]]) >>
   Cases_on `fb` >> fs[])
QED

Theorem checked_unit_body_origins:
  ^checked_classification /\ MEM (src,f) ^unit_bodies ==>
  ^getter_origin \/
  (?tops vis mut nr rr name args ds ret ss.
    ^declared_origin /\
    (^ordered_caller \/
     if mode then src = NONE /\ cf = SOME f
     else src = NONE /\ vis = External \/ MEM (src,^raw_fn) (exported_runtime_fns mods exps)))
Proof
  disch_then (strip_assume_tac o MATCH_MP checked_unit_body_origins_by_mode) >>
  metis_tac[]
QED

val callee_route = ``
  MEM (nsid_to_string (callee_src,callee_name)) ^unit_roots \/
  ?g. MEM g ^unit_order /\
      MEM (nsid_to_string (callee_src,callee_name)) (internal_callees_unit ^unit_pool g)``

val body_call = ``
  f = (fmut:function_mutability,fnr:bool,frr:bool,fname:string,
       fargs:(string # type) list,fdflts:expr list,fret:type,fbody:stmt list) /\
  MEM (callee_src,callee_name) (function_int_calls fdflts fbody)``

Theorem checked_unit_body_callee_route:
  ^checked_classification /\ MEM (src,f) ^unit_bodies /\ ^body_call ==>
  (?sig. FLOOKUP art.cta_fn_sigs (callee_src,callee_name) = SOME sig) /\
  (mode ==> (callee_src,callee_name) <> (NONE,"__init__")) /\
  (^callee_route)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all checked_unit_body_origins >>
  disch_then (DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)))
  >- (rename1 `public_getter_src src decl = SOME raw_getter` >>
      PairCases_on `raw_getter` >> fs[tagged_getter_source_tuple, subst_consts_fn_mods_def] >>
      drule_then assume_tac external_getter_defaults >>
      `!vis e g id ty slot. decl = VariableDecl vis (Constant e (SOME g)) id ty slot ==>
          int_calls_expr g = []` by
        (drule_all check_contract_toplevel_decl_MEM_checked >>
         rpt strip_tac >> gvs[check_toplevel_decl_def] >>
         metis_tac[cj 1 constSubstStmtsTheory.constant_expr_no_internal_calls]) >>
      drule_all selected_public_getter_body_int_calls_empty >> strip_tac >>
      drule checked_subst_consts_int_calls_mods >> strip_tac >>
      gvs[subst_consts_expr_mods_def, function_int_calls_def, int_calls_expr_def]) >>
  qpat_assum `f = (fmut,fnr,frr,fname,fargs,fdflts,fret,fbody)` (fn eq =>
    qpat_assum `f = subst_consts_fn_mods _ _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [eq, subst_consts_fn_mods_def])) >>
  drule_all checked_decl_callee_coverage >> strip_tac >>
  `fn_decl_name f = name` by simp[fn_decl_name_def, subst_consts_fn_mods_def] >>
  `MEM (nsid_to_string (callee_src,callee_name)) (src_calls_fn f)` by
    (fs[subst_consts_fn_mods_def] >> metis_tac[]) >>
  conj_tac >- fs[FLOOKUP_DEF] >>
  conj_tac
  >- (strip_tac >> Cases_on `cf` >> fs[]
      >- (fs[order_internals_unit_mem, deploy_internal_order_unit_def] >>
          qpat_x_assum `MEM _ (reach_internals_unit _ _ [] [])` mp_tac >>
          Cases_on `LENGTH ctors + LENGTH ints` >> simp[reach_internals_unit_def]) >>
      `call_edge_rel (contract_call_edges mods) (src,name) (callee_src,callee_name)` by
        (pure_rewrite_tac[call_edge_rel_def] >> irule contract_call_edges_function >>
         metis_tac[ALOOKUP_MEM]) >>
      (qsuff_tac `MEM (src,f) (order_internals_unit
          (deploy_internal_order_unit (SOME x) (ints ++ ctors)) (ints ++ ctors)) \/
          src = NONE /\ f = x`
       >- (disch_then assume_tac >> drule_all packaged_deploy_no_main_ctor_edge >>
           metis_tac[]) >> metis_tac[])) >>
  qpat_x_assum `MEM (src,f) _ \/ _` strip_assume_tac
  >- (disj2_tac >> qexists_tac `nsid_to_string (src,fn_decl_name f)` >>
      fs[order_internals_unit_mem, internal_callees_unit_def, MEM_MAP, MEM_FLAT, MEM_FILTER] >>
      qexists_tac `src_calls_fn f` >>
      simp[] >> qexists_tac `(src,f)` >> fs[]) >>
  disj1_tac >> Cases_on `mode` >> gvs[] >>
  fs[MEM_APPEND, MEM_FLAT, MEM_MAP, main_module_def, PULL_EXISTS] >>
  FIRST
    [qpat_assum `MEM _ (exported_runtime_fns _ _)` (K
       (disj1_tac >> goal_assum (drule_at Any) >> simp[])),
     disj2_tac >> goal_assum (drule_at Any) >> simp[external_calls_def]]
QED

Theorem checked_lowered_unit_bodies_live:
  ^checked_classification /\ MEM (src,f) ^unit_bodies /\
  (if mode then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
  (^getter_origin \/ (?tops vis mut nr rr name args ds ret ss. ^declared_origin)) /\
  (!fmut fnr frr fname fargs fdflts fret fbody callee_src callee_name.
     ^body_call ==>
     ?sig callee.
       FLOOKUP art.cta_fn_sigs (callee_src,callee_name) = SOME sig /\
       venomInst$lookup_function
         (internal_fn_label
           (build_func_ids_mods 0 mods (nsid_to_string (callee_src,callee_name)))
           (nsid_to_string (callee_src,callee_name)) sig.param_types mode)
         unit.cu_context.ctx_functions = SOME callee)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- (drule_all checked_unit_body_origins >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  drule_all checked_unit_body_callee_route >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac (CONJUNCTS_THEN assume_tac)) >>
  drule_all checked_ordered_callee_lookup >> metis_tac[]
QED
