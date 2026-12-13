(* Transport one saved positional operand across a later argument suffix. *)
Theory bodyFullExtCallPosTransport
Ancestors
  bodyFullLogArgs logValueFramePtr exprSimMemDefs exprSimProps loweringPosts
  bodyPtrDefs venomMemDefs venomState loweringStateRelDefs ptrDiscipline
  compileEnv vyperState vyperInterpreter valueEncodingProofs exprLoweringProps
  stmtSimAssignStorageCopy accountsRelProps exprPtrUnwrapStorageFacts
  vyperStorageBackend sourceUnitExecution
  bodySim exprSimHypsDefs typedMemoryCopy vyperContext stateRelProj
  immutableRelation vyperTypeInvariants structFieldsProps
  ctorDeployDeadSectionRel ctorDeployDeadSectionFrame immSectionDead
  gasContext valueEncodingProps abiCanonicalHeadSize bodyFullOperandSnapshot
  bodyFullAbiEncodeBorrowed bodyFullMaterializedOperandEndpointProps context
  bodyInvCodeProps bodyFullShadowBodyInv immutableRegionFrameProps
  bodyInvSplit[qualified] vyperSubscriptOverlap vyperTypeCallGraph exprLowering
  vyperTypeContract vyperTypeSystem list relation pair finite_map vyperTypeCallGraphSoundness
  vyperStorageAccessFrame vyperTypeInitialState
  vyperTypeContractStaticMaps targetPureWalkCallees
  whitelistCheckerDecls[qualified] bodyCallSupport
  externalBodyFrame[qualified] supportedProgram[qualified] supportedNames[qualified]
  bodyIntCallSource[qualified] abiEncodeArgsScopes vyperReadOnlyEval[qualified]
  bodyCallLiveness alist vyperTypeContractContext vyperReadOnlySyntax
  immutableRegionTypingProps bodyPtrBopRepresentationFrame valueEncodingTyping[qualified]

Theorem nonmutating_expr_no_direct_state_write:
  (!c e key. ~expr_can_mutate c e ==>
     ~MEM (WriteAcc (StateRef key)) (accesses_expr e)) /\
  (!c es key. ~exprs_can_mutate c es ==>
     ~MEM (WriteAcc (StateRef key)) (accesses_exprs es)) /\
  (!c oe key. ~opt_expr_can_mutate c oe ==>
     ~MEM (WriteAcc (StateRef key)) (accesses_opt oe)) /\
  (!c kes key. ~named_exprs_can_mutate c kes ==>
     ~MEM (WriteAcc (StateRef key)) (accesses_named_exprs kes))
Proof
  ho_match_mp_tac expr_can_mutate_ind >>
  rw[expr_can_mutate_def,accesses_expr_def,listTheory.MEM_APPEND] >>
  simp[AllCaseEqs()]
QED

Theorem nonmutating_expr_read_only_calls:
  (!c e. ~expr_can_mutate c e ==>
     EVERY (\id. ~call_can_mutate c (IntCall F id)) (int_calls_expr e)) /\
  (!c es. ~exprs_can_mutate c es ==>
     EVERY (\id. ~call_can_mutate c (IntCall F id)) (int_calls_exprs es)) /\
  (!c oe. ~opt_expr_can_mutate c oe ==>
     EVERY (\id. ~call_can_mutate c (IntCall F id)) (int_calls_opt oe)) /\
  (!c kes. ~named_exprs_can_mutate c kes ==>
     EVERY (\id. ~call_can_mutate c (IntCall F id)) (int_calls_named_exprs kes))
Proof
  ho_match_mp_tac expr_can_mutate_ind >>
  rw[expr_can_mutate_def,int_calls_expr_def,listTheory.EVERY_APPEND] >>
  Cases_on `ct` >> simp[int_calls_expr_def,listTheory.EVERY_APPEND]
QED

Theorem view_expr_direct_accesses[local]:
  (!env e mods. well_typed_expr env e /\ expr_mutability_ok mods View e ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_expr e)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_expr e)) /\
  (!env e. !vt mods. type_place_expr env e = SOME vt /\ expr_mutability_ok mods View e ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_expr e)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_expr e)) /\
  (!env tgt. !vt mods. type_place_target env tgt = SOME vt /\ target_mutability_ok mods View tgt ==>
    (~toplevel_target tgt ==> !key. ~MEM (WriteAcc (StateRef key)) (accesses_target tgt)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_target tgt)) /\
  (!env es mods. well_typed_exprs env es /\ EVERY (expr_mutability_ok mods View) es ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_exprs es)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_exprs es)) /\
  (!env opt. well_typed_opt env opt ==> T) /\
  (!env kes mods. well_typed_named_exprs env kes /\
    EVERY (expr_mutability_ok mods View) (MAP SND kes) ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_named_exprs kes)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_named_exprs kes))
Proof
  ho_match_mp_tac well_typed_expr_ind >>
  rw[well_typed_expr_def, expr_mutability_ok_def, accesses_expr_def, int_calls_expr_def,
     toplevel_target_def, call_mutability_ok_def, EVERY_APPEND, MEM_APPEND, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem view_typed_atarget_direct_accesses[local]:
  !env tgt ty mods.
    well_typed_atarget env tgt ty /\ atarget_mutability_ok mods View tgt ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_atarget tgt)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_atarget tgt)
Proof
  recInduct well_typed_atarget_ind >> conj_tac
  >- (simp[well_typed_atarget_def, well_typed_target_def, atarget_mutability_ok_def,
           write_mutability_ok_def, call_mutability_ok_def, accesses_atarget_def,
           int_calls_atarget_def] >>
      metis_tac[cj 3 view_expr_direct_accesses]) >>
  simp[well_typed_atarget_def, atarget_mutability_ok_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `EVERY (\t. (!key. ~MEM (WriteAcc (StateRef key)) (accesses_atarget t)) /\
             EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_atarget t)) tgts` by
    (gvs[LIST_REL_EL_EQN, EVERY_EL, MEM_EL] >> rpt strip_tac >>
     metis_tac[]) >>
  `!ts. EVERY (\t. (!key. ~MEM (WriteAcc (StateRef key)) (accesses_atarget t)) /\
                    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_atarget t)) ts ==>
        (!key. ~MEM (WriteAcc (StateRef key)) (accesses_atargets ts)) /\
        EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_atargets ts)` suffices_by
    (disch_then drule >> simp[accesses_atarget_def, int_calls_atarget_def]) >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  Induct >> simp[accesses_atarget_def, int_calls_atarget_def, MEM_APPEND, EVERY_APPEND]
QED

Theorem view_atarget_direct_accesses[local]:
  atarget_accepts env tgt ty /\ atarget_mutability_ok mods View tgt ==>
  (!key. ~MEM (WriteAcc (StateRef key)) (accesses_atarget tgt)) /\
  EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_atarget tgt)
Proof
  Cases_on `tgt`
  >- (rename1 `BaseTarget bt` >>
      Cases_on `type_place_target env bt` >> simp[atarget_accepts_def] >>
      rename1 `type_place_target env bt = SOME vt` >> Cases_on `vt` >>
      rw[atarget_accepts_def, atarget_mutability_ok_def, write_mutability_ok_def,
         call_mutability_ok_def, accesses_atarget_def, int_calls_atarget_def] >>
      drule_all (cj 3 view_expr_direct_accesses) >> simp[]) >>
  simp[atarget_accepts_def] >> strip_tac >> drule_all_then ACCEPT_TAC view_typed_atarget_direct_accesses
QED

Theorem view_stmt_direct_accesses[local]:
  (!env ret st env' mods. type_stmt env ret st = SOME env' /\ stmts_mutability_ok mods View [st] ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_stmt st)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_stmt st)) /\
  (!env ret ss env' mods. type_stmts env ret ss = SOME env' /\ stmts_mutability_ok mods View ss ==>
    (!key. ~MEM (WriteAcc (StateRef key)) (accesses_stmts ss)) /\
    EVERY (\c. call_target_mutability_ok mods View (IntCall F c)) (int_calls_stmts ss))
Proof
  ho_match_mp_tac type_stmt_ind >>
  rw[type_stmt_def, stmt_mutability_ok_def, AllCaseEqs(), accesses_stmt_def, int_calls_stmt_def,
     accesses_expr_def, int_calls_expr_def, MEM_APPEND, EVERY_APPEND, optionTheory.IS_SOME_EXISTS,
     well_typed_target_def, write_mutability_ok_def, call_mutability_ok_def,
     accesses_assert_reason_def, accesses_raise_reason_def, int_calls_assert_reason_def,
     int_calls_raise_reason_def, assert_reason_mutability_ok_def, raise_reason_mutability_ok_def,
     well_typed_custom_error_def] >>
  TRY (qmatch_asmsub_rename_tac `well_typed_iterator _ _ it` >> Cases_on `it` >>
       gvs[well_typed_iterator_def, iterator_mutability_ok_def, accesses_iterator_def,
           int_calls_iterator_def, MEM_APPEND, EVERY_APPEND]) >>
  metis_tac[cj 1 view_expr_direct_accesses, cj 3 view_expr_direct_accesses,
            cj 4 view_expr_direct_accesses, view_atarget_direct_accesses]
QED

Theorem reached_functions_closed[local]:
  (!k. MEM k (int_calls_expr e) ==> P k) /\
  (!k k'. call_edge_rel (contract_call_edges mods) k k' /\ P k ==> P k') ==>
  !k. MEM k (reached_functions mods e) ==> P k
Proof
  strip_tac >>
  `!k k'. TC (call_edge_rel (contract_call_edges mods)) k k' ==>
          P k ==> P k'` by
    (ho_match_mp_tac TC_INDUCT >> metis_tac[]) >>
  simp[reached_functions_def, MEM_FLAT, MEM_MAP, PULL_EXISTS, contract_reachable_TC] >>
  metis_tac[]
QED

Theorem callable_typed_syntax[local]:
  functions_well_typed cx /\ env_context_consistent env cx /\
  get_module_code cx src = SOME ts /\ context_function_live cx (src,fn) /\
  lookup_callable_function cx.in_deploy fn ts = SOME (mut,nr,args,ds,rt,ss) ==>
  ?env_body after.
    env_body.fn_sigs = env.fn_sigs /\ type_stmts env_body rt ss = SOME after /\
    well_typed_exprs (defaults_env env_body) ds
Proof
  strip_tac >>
  qpat_x_assum `functions_well_typed cx` (mp_tac o REWRITE_RULE [functions_well_typed_def]) >>
  disch_then (qspecl_then [`env.fn_sigs`,`env.bare_globals`,`env.bare_global_assignable`,
                           `env.toplevel_vtypes`,`env.flag_members`] mp_tac) >>
  impl_tac
  >- (drule env_context_consistent_static_maps_function_side_condition >>
      strip_tac >> gvs[env_context_consistent_def] >>
      rw[] >> first_x_assum drule_all >> simp[]) >>
  disch_then (qspecl_then [`src`,`fn`,`ts`,`mut`,`nr`,`args`,`ds`,`rt`,`ss`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem find_function_decl[local]:
  !tops vis mut nr rr fn args ds rt ss.
    ALL_DISTINCT (supported_function_names tops) /\
    MEM (FunctionDecl vis mut nr rr fn args ds rt ss) tops ==>
    find_function fn tops = SOME (ds,ss)
Proof
  Induct_on `tops` >> simp[] >> Cases_on `h` >>
  simp[supportedNamesTheory.supported_function_names_def, find_function_def] >>
  metis_tac[externalBodyFrameTheory.supported_function_names_mem]
QED

Theorem call_edge_decl[local]:
  call_edge_rel (contract_call_edges mods) (src:num option,fn) callee ==>
  ?tops vis mut nr rr args ds rt ss.
    MEM (src,tops) mods /\
    MEM (FunctionDecl vis mut nr rr fn args ds rt ss) tops /\
    MEM callee (function_int_calls ds ss)
Proof
  simp[call_edge_rel_def, contract_call_edges_def, module_call_edges_def,
       MEM_FLAT, MEM_MAP, EXISTS_PROD, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM (tl:toplevel) tops` >>
  Cases_on `tl` >> gvs[toplevel_call_edges_def, MEM_MAP] >> metis_tac[]
QED

Theorem supported_internal_runtime_lookup[local]:
  IS_SOME (supported_function_decl tops (NONE,fn) Internal) ==>
  ?info. lookup_callable_function F fn tops = SOME info /\
         lookup_callable_function in_deploy fn tops = SOME info
Proof
  simp[optionTheory.IS_SOME_EXISTS] >>
  disch_then (qx_choose_then `decl` assume_tac) >> PairCases_on `decl` >>
  drule supportedProgramTheory.supported_internal_lookup >> strip_tac >>
  simp[lookup_callable_function_def]
QED

Theorem nonmutating_exprs_no_write_from_callees[local]:
  ~exprs_can_mutate cenv xs /\
  (!e k. MEM e xs /\ MEM k (reached_functions cenv.ce_modules e) ==>
     ~MEM (WriteAcc (StateRef key)) (function_accesses cenv.ce_modules k)) ==>
  ~MEM (WriteAcc (StateRef key)) (FLAT (MAP (expr_accesses cenv.ce_modules) xs))
Proof
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, expr_accesses_def, MEM_APPEND,
       exprs_can_mutate_exists, EXISTS_MEM] >>
  metis_tac[cj 1 nonmutating_expr_no_direct_state_write]
QED

Theorem typed_call_live[local]:
  env_context_consistent env cx /\ (src,fn) IN FDOM env.fn_sigs ==>
  context_function_live cx (src,fn) /\ IS_SOME (get_module_code cx src)
Proof
  strip_tac >>
  `?sg. FLOOKUP env.fn_sigs (src,fn) = SOME sg` by simp[finite_mapTheory.FLOOKUP_DEF] >>
  fs[env_context_consistent_def, fn_sigs_consistent_def, fn_sigs_live_def] >>
  metis_tac[optionTheory.IS_SOME_EXISTS]
QED

Theorem singleton_view_callee[local]:
  body_inv tops ctx cenv cx /\ env_context_consistent env cx /\
  functions_well_typed cx /\
  (NONE,fn) IN FDOM env.fn_sigs /\
  IS_SOME (supported_function_decl tops (NONE,fn) Internal) /\
  call_target_mutability_ok [(NONE,tops)] View (IntCall abstract (NONE,fn)) ==>
  (!key. ~MEM (WriteAcc (StateRef key))
               (function_accesses [(NONE:num option,tops)] (NONE,fn))) /\
  (!k. call_edge_rel (contract_call_edges [(NONE:num option,tops)]) (NONE,fn) k ==>
     FST k = NONE /\ k IN FDOM env.fn_sigs /\
     IS_SOME (supported_function_decl tops k Internal) /\
     call_target_mutability_ok [(NONE,tops)] View (IntCall F k))
Proof
  strip_tac >>
  drule supported_internal_runtime_lookup >> disch_then
    (qspec_then `cx.in_deploy` strip_assume_tac) >>
  PairCases_on `info` >>
  `supported_program tops /\ get_module_code cx NONE = SOME tops` by
    fs[body_inv_def] >>
  `context_function_live cx (NONE,fn)` by
    (drule_all typed_call_live >> simp[]) >>
  drule_all callable_typed_syntax >> strip_tac >>
  `EVERY (expr_mutability_ok [(NONE,tops)] View) info3 /\
   stmts_mutability_ok [(NONE,tops)] View info5 /\
   EVERY (\c. FST c = NONE ==> IS_SOME (supported_function_decl tops c Internal))
     (int_calls_exprs info3) /\
   EVERY (\c. FST c = NONE ==> IS_SOME (supported_function_decl tops c Internal))
     (int_calls_stmts info5)` by
    (irule target_walk_read_only_syntax >>
     conj_tac >- fs[body_inv_def] >> simp[] >>
     qexistsl [`info2`,`cx.in_deploy`,`info0`,`fn`,`info1`,`info4`] >>
     fs[call_target_mutability_ok_def, call_mutability_ok_def]) >>
  drule_all (cj 4 view_expr_direct_accesses) >> strip_tac >>
  drule_all (cj 2 view_stmt_direct_accesses) >> strip_tac >>
  `ALL_DISTINCT (supported_function_names tops)` by
    metis_tac[supportedProgramTheory.supported_program_names,
              supportedNamesTheory.supported_declaration_names_unique] >>
  drule_all bodyIntCallSourceTheory.supported_internal_callable >> strip_tac >>
  drule_all find_function_decl >> strip_tac >>
  conj_tac
  >- simp[function_accesses_def, callee_accesses_write, MEM_APPEND] >>
  gen_tac >> strip_tac >> drule call_edge_decl >> strip_tac >> gvs[] >>
  qpat_assum `MEM (FunctionDecl _ _ _ _ fn _ ds _ ss) tops`
    (mp_then (Pos last) mp_tac find_function_decl) >>
  simp[] >> strip_tac >> gvs[] >>
  `k IN FDOM env.fn_sigs` by
    (imp_res_tac (cj 4 whitelistCheckerDeclsTheory.well_typed_int_calls_fn_sigs) >>
     imp_res_tac (cj 2 whitelistCheckerDeclsTheory.type_stmt_int_calls_fn_sigs) >>
     fs[function_int_calls_def, MEM_APPEND, EVERY_MEM, defaults_env_def] >>
     metis_tac[]) >>
  `FST k = NONE` by
    (PairCases_on `k` >> drule_all typed_call_live >> strip_tac >>
     fs[body_inv_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  fs[function_int_calls_def, MEM_APPEND, EVERY_MEM] >> metis_tac[]
QED

Theorem nonmutating_exprs_ctor_frame:
  body_inv tops ctx cenv cx /\ expr_sim_inv cenv cx env es /\
  EVERY (\k. FST k = NONE /\ k IN FDOM env.fn_sigs /\
             IS_SOME (supported_function_decl tops k Internal)) (int_calls_exprs xs) /\
  ~exprs_can_mutate cenv xs ==>
  !key. ~MEM (WriteAcc (StateRef key)) (FLAT (MAP (expr_accesses cenv.ce_modules) xs))
Proof
  strip_tac >>
  `env_context_consistent env cx /\ functions_well_typed cx` by
    fs[expr_sim_inv_def, env_consistent_def] >>
  `cenv.ce_modules = [(NONE,tops)] /\
   cenv.ce_func_mutability = build_func_mutability tops /\
   cx_tops cx = tops /\ supported_program tops` by
    fs[body_inv_def, cenv_module_pins_def, cx_tops_module] >>
  gen_tac >> irule nonmutating_exprs_no_write_from_callees >> simp[] >>
  rpt strip_tac >>
  `!k. MEM k (reached_functions cenv.ce_modules e) ==>
    FST k = NONE /\ k IN FDOM env.fn_sigs /\
    IS_SOME (supported_function_decl tops k Internal) /\
    call_target_mutability_ok [(NONE,tops)] View (IntCall F k)` by
    (mp_tac (BETA_RULE (Q.INST
       [`mods` |-> `[(NONE,tops)]`, `e` |-> `e`,
        `P` |-> `\k. FST k = NONE /\ k IN FDOM env.fn_sigs /\
         IS_SOME (supported_function_decl tops k Internal) /\
         call_target_mutability_ok [(NONE,tops)] View (IntCall F k)`]
       (SPEC_ALL reached_functions_closed))) >>
     impl_tac >- (conj_tac
     >- (qx_gen_tac `first` >> strip_tac >>
         `MEM first (int_calls_exprs xs)` by
           (simp[vyperReadOnlyEvalTheory.int_calls_exprs_FLAT_MAP,
                 MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
         drule (cj 2 nonmutating_expr_read_only_calls) >> strip_tac >>
         fs[EVERY_MEM] >>
         `FST first = NONE /\ first IN FDOM env.fn_sigs /\
          IS_SOME (supported_function_decl tops first Internal) /\
          ~call_can_mutate cenv (IntCall F first)` by metis_tac[] >>
         PairCases_on `first` >> gvs[] >>
         mp_tac (Q.INST [`tops` |-> `cx_tops cx`,
           `fn` |-> `first1`, `in_deploy` |-> `cx.in_deploy`]
           (SPEC_ALL supported_internal_runtime_lookup)) >>
         impl_tac >- metis_tac[] >> strip_tac >>
         PairCases_on `info` >>
         `info0 = View \/ info0 = Pure` by metis_tac[target_walk_callee_mutability] >>
         simp[call_target_mutability_ok_def, call_mutability_ok_def]) >>
     qx_genl_tac [`caller`,`callee`] >> strip_tac >>
     PairCases_on `caller` >> gvs[] >>
     drule_all singleton_view_callee >>
     disch_then (qspec_then `callee` mp_tac o CONJUNCT2) >> simp[]) >>
     fs[]) >>
  qpat_x_assum `!c. MEM c (reached_functions _ _) ==> _`
    (qspec_then `k` mp_tac) >> impl_tac >- fs[] >> strip_tac >>
  PairCases_on `k` >> gvs[] >>
  drule_all singleton_view_callee >>
  disch_then (qspec_then `key` mp_tac o CONJUNCT1) >> fs[]
QED

Theorem linked_view_callee[local]:
  contract_inv mods exps ctx cenv cx /\
  check_contract F cx.layouts cx.txn.target mods = SOME art /\
  (src,fn) IN FDOM art.cta_fn_sigs /\
  call_target_mutability_ok mods View (IntCall abstract (src,fn)) ==>
  (!key. ~MEM (WriteAcc (StateRef key)) (function_accesses mods (src,fn))) /\
  (!k. call_edge_rel (contract_call_edges mods) (src,fn) k ==>
     k IN FDOM art.cta_fn_sigs /\ call_target_mutability_ok mods View (IntCall F k))
Proof
  strip_tac >>
  drule check_contract_artifact_fields >> strip_tac >>
  `?sg. FLOOKUP art.cta_fn_sigs (src,fn) = SOME sg` by simp[FLOOKUP_DEF] >>
  pop_assum strip_assume_tac >> gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_sound >> strip_tac >>
  rename1 `lookup_callable_function F fn ts = SOME (fm,nr,params,dflts,sg.ret_ty,callee_stmts)` >>
  drule lookup_callable_function_F_SOME_MEM >> strip_tac >>
  `check_function_body cx.layouts cx.txn.target mods art src Internal
    fm nr params dflts sg.ret_ty callee_stmts` by
    (irule check_contract_function_body_MEM >>
     simp[check_function_body_in_mode_def] >> metis_tac[]) >>
  `EVERY (expr_mutability_ok mods View) dflts /\ stmts_mutability_ok mods View callee_stmts` by
    (`fm = Pure \/ fm = View` by
       fs[call_target_mutability_ok_def, call_mutability_ok_def] >>
     metis_tac[checked_internal_read_only]) >>
  qpat_x_assum `check_function_body _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE (srw_ss())
      [check_function_body_def, LET_THM]) >>
  qpat_x_assum `IS_SOME (type_stmts _ _ callee_stmts)`
    (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  drule_all (cj 4 view_expr_direct_accesses) >> strip_tac >>
  drule_all (cj 2 view_stmt_direct_accesses) >> strip_tac >>
  `ALL_DISTINCT (supported_function_names ts)` by
    (qpat_x_assum `contract_inv _ _ _ _ _` mp_tac >>
     simp[bodyInvSplitTheory.contract_inv_def, supported_module_headers_def] >>
     metis_tac[supportedNamesTheory.supported_declaration_names_unique]) >>
  drule_all find_function_decl >> strip_tac >>
  conj_tac >- simp[function_accesses_def, callee_accesses_write, MEM_APPEND] >>
  gen_tac >> strip_tac >> drule call_edge_decl >> strip_tac >>
  `ALL_DISTINCT (MAP FST mods)` by fs[contract_namespaces_ok_def] >>
  `ALOOKUP mods src = SOME tops` by (irule ALOOKUP_ALL_DISTINCT_MEM >> simp[]) >>
  `tops = ts` by fs[] >>
  qpat_x_assum `tops = ts` SUBST_ALL_TAC >>
  qpat_assum `MEM (FunctionDecl _ _ _ _ fn _ ds _ ss) ts`
    (mp_then (Pos last) mp_tac find_function_decl) >>
  simp[] >> strip_tac >> gvs[] >>
  qpat_assum `well_typed_exprs _ dflts`
    (mp_tac o MATCH_MP (cj 4 whitelistCheckerDeclsTheory.well_typed_int_calls_fn_sigs)) >>
  qpat_assum `type_stmts _ _ callee_stmts = SOME _`
    (mp_tac o MATCH_MP (cj 2 whitelistCheckerDeclsTheory.type_stmt_int_calls_fn_sigs)) >>
  simp[defaults_env_def, whitelistCheckerDeclsTheory.function_entry_env_fn_sigs] >>
  fs[function_int_calls_def, MEM_APPEND, EVERY_MEM] >> metis_tac[]
QED

Theorem nonmutating_exprs_ctor_frame_mods:
  contract_inv mods exps ctx cenv cx /\
  body_const_cells_agree mods cx env es /\
  EVERY (\k. source_body_call_supported cx k /\ context_function_live cx k) (int_calls_exprs xs) /\
  ~exprs_can_mutate cenv xs ==>
  !key. ~MEM (WriteAcc (StateRef key)) (FLAT (MAP (expr_accesses cenv.ce_modules) xs))
Proof
  strip_tac >>
  drule body_const_cells_agree_runtime_check >> simp[optionTheory.IS_SOME_EXISTS] >>
  disch_then (qx_choose_then `art` assume_tac) >>
  `ALOOKUP cx.sources cx.txn.target = SOME mods` by fs[bodyInvSplitTheory.contract_inv_def] >>
  gen_tac >> irule nonmutating_exprs_no_write_from_callees >>
  drule_then assume_tac contract_inv_cenv_modules >> simp[] >>
  rpt strip_tac >>
  `!k. MEM k (reached_functions mods e) ==>
    k IN FDOM art.cta_fn_sigs /\ call_target_mutability_ok mods View (IntCall F k)` by
    (mp_tac (BETA_RULE (Q.INST
       [`mods` |-> `mods`, `e` |-> `e`,
        `P` |-> `\k. k IN FDOM art.cta_fn_sigs /\ call_target_mutability_ok mods View (IntCall F k)`]
       (SPEC_ALL reached_functions_closed))) >>
     impl_tac >- (conj_tac
     >- (qx_gen_tac `first` >> strip_tac >>
         `MEM first (int_calls_exprs xs)` by
           (simp[vyperReadOnlyEvalTheory.int_calls_exprs_FLAT_MAP,
                 MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
         drule (cj 2 nonmutating_expr_read_only_calls) >> strip_tac >>
         fs[EVERY_MEM] >>
         `source_body_call_supported cx first /\ context_function_live cx first /\
          ~call_can_mutate cenv (IntCall F first)` by metis_tac[] >>
         PairCases_on `first` >>
         `?ts mut nr args dflts ret ss.
           ALOOKUP mods first0 = SOME ts /\
           lookup_callable_function F first1 ts = SOME (mut,nr,args,dflts,ret,ss) /\
           (mut = View \/ mut = Pure)` by
           (drule_all target_walk_callee_lookup_mods >> metis_tac[]) >>
         (conj_tac
          >- (drule check_contract_artifact_fields >> strip_tac >>
              drule_all build_contract_type_artifact_fn_sigs_complete >> strip_tac >>
              qpat_assum `context_function_live cx (first0,first1)`
                (mp_tac o REWRITE_RULE [context_function_live_def]) >>
              qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME mods`
                (fn eq => PURE_REWRITE_TAC [eq, optionTheory.option_case_def]) >>
              qpat_assum `art.cta_fn_sigs = _`
                (fn eq => PURE_REWRITE_TAC [eq, FDOM_DRESTRICT]) >>
              simp_tac std_ss [pred_setTheory.IN_INTER, pred_setTheory.IN_APP] >>
              fs[FLOOKUP_DEF, pred_setTheory.IN_APP]) >>
          simp[call_target_mutability_ok_def, call_mutability_ok_def])) >>
     qx_genl_tac [`caller`,`callee`] >> strip_tac >>
     PairCases_on `caller` >> gvs[] >>
     drule_all linked_view_callee >>
     disch_then (qspec_then `callee` mp_tac o CONJUNCT2) >> simp[]) >>
     simp[]) >>
  qpat_x_assum `!c. MEM c (reached_functions _ _) ==> _`
    (qspec_then `k` mp_tac) >> impl_tac >- fs[] >> strip_tac >>
  PairCases_on `k` >> gvs[] >>
  drule_all linked_view_callee >>
  disch_then (qspec_then `key` mp_tac o CONJUNCT1) >> fs[]
QED

Theorem ctor_immutable_kept_remove_nonwrites:
  ctor_immutable_kept lo acc cenv cx s tn t tt /\
  (!k off. FLOOKUP cenv.ce_module_vars k = SOME (ImmutableLoc off) ==>
    ~MEM (WriteAcc (StateRef k)) acc) ==>
  ctor_immutable_kept lo [] cenv cx s tn t tt
Proof
  simp[ctor_immutable_kept_def] >> metis_tac[]
QED

Theorem extcall_saved_physical_store_bound:
  read_result cx raw ee = (INL v,ee) /\
  (!tv. evaluate_type (get_tenv cx) ty = SOME tv ==> val_wf tv v) /\
  (~is_word_type ty ==> ~is_word_type ann) /\
  vv_store_bound cx ann ty ee raw sv s ==>
  vv_store_bound cx ty ty ee raw sv s
Proof
  pure_rewrite_tac [vv_store_bound_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (qx_genl_tac [`vt`,`op`,`v'`,`tvt`,`w`] >> strip_tac >>
      `v' = v` by
        (qpat_assum `read_result cx raw ee = (INL v,ee)`
           (fn th => qpat_assum `read_result cx raw ee = (INL v',ee)`
             (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
      gvs[] >>
      `val_store_size tvt v <= type_memory_size tvt` by
        metis_tac[exprSimPropsTheory.val_store_size_le] >>
      `type_memory_size tvt = 0 \/
       w2n w + type_memory_size tvt <= s.vs_alloca_next` by
        metis_tac[arithmeticTheory.ADD_COMM] >>
      decide_tac) >>
  metis_tac[]
QED

Theorem saved_footprint_pure_frame[local]:
  expr_val_at cenv cx ty sa sm mid v op t /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ ~is_word_type ty /\
  eval_operand op t = SOME w /\ pure_frame cenv func mid sm t u /\
  (!aid row. FLOOKUP t.vs_allocas aid = SOME row ==>
             FLOOKUP u.vs_allocas aid = SOME row) /\ alloca_inv u ==>
  mem_bytes_at (w2n w) (val_footprint tv v) u.vs_memory =
  mem_bytes_at (w2n w) (val_footprint tv v) t.vs_memory
Proof
  strip_tac >>
  qpat_assum `expr_val_at _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_val_at_def]) >>
  disch_then (qspec_then `tv` mp_tac) >> simp[] >> strip_tac
  >- (`FLOOKUP u.vs_allocas aid = SOME (b,sz)` by metis_tac[] >>
      `mem_bytes_at b sz u.vs_memory = mem_bytes_at b sz t.vs_memory` by
        (fs[pure_frame_def] >>
         qpat_assum `!off len. _ ==> mem_bytes_at off len _ = _` irule >>
         rpt strip_tac >>
         `aid <> inst.inst_id` by decide_tac >>
         fs[alloca_inv_def, allocas_non_overlapping_def,
            loweringStateRelDefsTheory.regions_disjoint_def] >> metis_tac[]) >>
      metis_tac[mem_bytes_at_agree_window])
  >- (`mem_bytes_at b sz u.vs_memory = mem_bytes_at b sz t.vs_memory` by
        (fs[pure_frame_def] >> metis_tac[]) >>
      metis_tac[mem_bytes_at_agree_window]) >>
  simp[valueEncodingDefsTheory.mem_bytes_at_def]
QED

Theorem saved_expr_val_at_frame[local]:
  expr_val_at cenv cx ty sa sm mid v op t /\
  eval_operand op u = eval_operand op t /\ sm.cs_next_id <= sb.cs_next_id /\
  (!aid row. FLOOKUP t.vs_allocas aid = SOME row ==>
             FLOOKUP u.vs_allocas aid = SOME row) /\
  (!n b sz. local_region cenv mid.scopes t n b sz <=>
            local_region cenv ee.scopes u n b sz) ==>
  expr_val_at cenv cx ty sa sb ee v op u
Proof
  simp[expr_val_at_def] >> strip_tac >> rpt strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac >>
  qexists_tac `w` >> simp[]
  >- (`aid < sb.cs_next_id` by decide_tac >>
      disj1_tac >> qexistsl_tac [`aid`,`b`,`sz`] >> simp[] >>
      first_assum ACCEPT_TAC) >>
  disj2_tac >> disj1_tac >> qexistsl_tac [`n`,`b`,`sz`] >> simp[]
QED

Theorem extcall_request_saved_stack_endpoint:
  (?raw. read_result cx raw mid = (INL v,mid) /\
    vv_holds cenv cx (lowered_value_type cenv e) raw (StackValue tag op) mid t /\
    vv_at cenv cx (lowered_value_type cenv e) sa sm mid raw (StackValue tag op) t /\
    ptr_vv_ok cx (lowered_value_type cenv e) raw (StackValue tag op) mid G1 tn1 t /\
    vv_store_bound cx bound_ty (lowered_value_type cenv e) mid raw (StackValue tag op) t) /\
  (~is_word_type (lowered_value_type cenv e) ==> ptr_buf_ok cenv e op G1 t) /\
  ci_mono sm sb /\
  (!x. op = Var x ==> not_fresh_at sm x) /\
  (is_word_type (lowered_value_type cenv e) \/ pure_frame cenv func mid sm t u \/
   (?env (H0:(bool # bytes32 # type_value) list # num list) (H1:(bool # bytes32 # type_value) list # num list) ctx.
      expr_sim_inv_mods mods cenv cx env mid /\
      stmt_state_rel H0 ctx func cenv cx mid t /\
      stmt_state_rel H1 ctx func cenv cx ee u /\ ee.scopes = mid.scopes /\
      local_ptrs_reserved cenv sm /\ wb_frame cenv mid ee sm t u)) /\
  ghost_kept_at lo cenv mid sm G1 tn1 t G2 tn2 /\
  (!x w. not_fresh_at sm x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  (!aid row. FLOOKUP t.vs_allocas aid = SOME row ==> FLOOKUP u.vs_allocas aid = SOME row) /\
  alloca_inv u /\ t.vs_alloca_next <= u.vs_alloca_next /\
  u.vs_labels = t.vs_labels /\
  (!n b sz. local_region cenv mid.scopes t n b sz <=> local_region cenv ee.scopes u n b sz) ==>
  (?raw. read_result cx raw ee = (INL v,ee) /\
    vv_holds cenv cx (lowered_value_type cenv e) raw (StackValue tag op) ee u /\
    vv_at cenv cx (lowered_value_type cenv e) sa sb ee raw (StackValue tag op) u /\
    ptr_vv_ok cx (lowered_value_type cenv e) raw (StackValue tag op) ee G2 tn2 u /\
    vv_store_bound cx bound_ty (lowered_value_type cenv e) ee raw (StackValue tag op) u) /\
  (~is_word_type (lowered_value_type cenv e) ==> ptr_buf_ok cenv e op G2 u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `expr_val_rel cx (lowered_value_type cenv e) v op t /\
   expr_val_at cenv cx (lowered_value_type cenv e) sa sm mid v op t /\
   ptr_val_ok cx (lowered_value_type cenv e) v op G1 tn1 t` by
    gvs[vv_holds_def, vv_at_def, ptr_vv_ok_def] >>
  `?w. eval_operand op t = SOME w` by gvs[expr_val_rel_def] >>
  `eval_operand op u = SOME w` by
    (Cases_on `op` >> gvs[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  `eval_operand op u = eval_operand op t` by simp[] >>
  `!tv. ~is_word_type (lowered_value_type cenv e) /\
     evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv ==>
     val_wf tv v /\
     mem_bytes_at (w2n w) (val_footprint tv v) u.vs_memory =
       mem_bytes_at (w2n w) (val_footprint tv v) t.vs_memory /\
     (!i. w2n w <= i /\ i < w2n w + val_footprint tv v /\ i IN tn2.t_mem ==>
       i IN tn1.t_mem)` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `is_word_type _ \/ _` mp_tac >>
     simp[] >> disch_then strip_assume_tac
     >- (conj_tac >- (fs[expr_val_at_def] >> metis_tac[]) >>
         conj_tac >- (drule_all saved_footprint_pure_frame >> simp[]) >>
         rpt strip_tac >> drule_all pure_argument_taint_kept >> simp[]) >>
     drule_all
       (SIMP_RULE (srw_ss()) [] (Q.INST [`sb` |-> `st`]
          abi_encode_borrowed_footprint_frame)) >> simp[]) >>
  `(!x. op = Var x ==> FLOOKUP G2 x = FLOOKUP G1 x) /\
   op_taint tn2 op = op_taint tn1 op` by
    (gvs[ghost_kept_at_def] >> Cases_on `op` >>
     gvs[op_taint_def] >> metis_tac[]) >>
  reverse conj_tac
  >- (strip_tac >> irule ptr_buf_ok_frame >> qexistsl_tac [`G1`,`t`] >> simp[]) >>
  qexists_tac `Value v` >>
  simp[vv_holds_def, vv_at_def, ptr_vv_ok_def, read_result_def, return_def] >>
  conj_tac
  >- (Cases_on `is_word_type (lowered_value_type cenv e)`
      >- gvs[expr_val_rel_def] >>
      Cases_on `evaluate_type (get_tenv cx) (lowered_value_type cenv e)`
      >- simp[expr_val_rel_def] >>
      irule expr_val_rel_footprint_agree >>
      simp[] >> qexists_tac `t` >> simp[]) >>
  conj_tac
  >- (irule saved_expr_val_at_frame >> qexistsl_tac [`mid`,`sm`,`t`] >>
      gvs[ci_mono_def]) >>
  conj_tac
  >- (irule ptr_val_ok_footprint_frame >>
      qexistsl_tac [`G1`,`t`,`tn1`] >> simp[]) >>
  gvs[vv_store_bound_def, read_result_def, return_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem extcall_request_saved_memory_endpoint:
  p.ptr_location = LocMemory /\ ~is_word_type (lowered_value_type cenv e) /\
  (?raw. read_result cx raw mid = (INL v,mid) /\
    vv_holds cenv cx (lowered_value_type cenv e) raw
      (LocatedValue (lowered_value_type cenv e) p) mid t /\
    vv_at cenv cx (lowered_value_type cenv e) sa sm mid raw
      (LocatedValue (lowered_value_type cenv e) p) t /\
    ptr_vv_ok cx (lowered_value_type cenv e) raw
      (LocatedValue (lowered_value_type cenv e) p) mid G1 tn1 t /\
    vv_store_bound cx bound_ty (lowered_value_type cenv e) mid raw
      (LocatedValue (lowered_value_type cenv e) p) t) /\
  ptr_buf_ok cenv e p.ptr_operand G1 t /\ ci_mono sm sb /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (pure_frame cenv func mid sm t u \/
   (?env (H0:(bool # bytes32 # type_value) list # num list) (H1:(bool # bytes32 # type_value) list # num list) ctx.
      expr_sim_inv_mods mods cenv cx env mid /\
      stmt_state_rel H0 ctx func cenv cx mid t /\
      stmt_state_rel H1 ctx func cenv cx ee u /\ ee.scopes = mid.scopes /\
      local_ptrs_reserved cenv sm /\ wb_frame cenv mid ee sm t u)) /\
  ghost_kept_at lo cenv mid sm G1 tn1 t G2 tn2 /\
  (!x w. not_fresh_at sm x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  (!aid row. FLOOKUP t.vs_allocas aid = SOME row ==> FLOOKUP u.vs_allocas aid = SOME row) /\
  alloca_inv u /\ t.vs_alloca_next <= u.vs_alloca_next /\
  u.vs_labels = t.vs_labels /\
  (!n b sz. local_region cenv mid.scopes t n b sz <=> local_region cenv ee.scopes u n b sz) ==>
  (?raw. read_result cx raw ee = (INL v,ee) /\
    vv_holds cenv cx (lowered_value_type cenv e) raw
      (LocatedValue (lowered_value_type cenv e) p) ee u /\
    vv_at cenv cx (lowered_value_type cenv e) sa sb ee raw
      (LocatedValue (lowered_value_type cenv e) p) u /\
    ptr_vv_ok cx (lowered_value_type cenv e) raw
      (LocatedValue (lowered_value_type cenv e) p) ee G2 tn2 u /\
    vv_store_bound cx bound_ty (lowered_value_type cenv e) ee raw
      (LocatedValue (lowered_value_type cenv e) p) u) /\
  ptr_buf_ok cenv e p.ptr_operand G2 u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?raw. read_result cx raw mid = (INL v,mid) /\ _`
    (qx_choose_then `raw` strip_assume_tac) >>
  `expr_val_at cenv cx (lowered_value_type cenv e) sa sm mid v p.ptr_operand t` by
    (drule_all vv_at_memory_val_at >> simp[]) >>
  `?w. eval_operand p.ptr_operand t = SOME w /\
       !tv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv ==>
            val_in_memory tv v (w2n w) t.vs_memory` by gvs[vv_holds_def] >>
  `eval_operand p.ptr_operand u = SOME w` by
    (Cases_on `p.ptr_operand` >> gvs[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  `eval_operand p.ptr_operand u = eval_operand p.ptr_operand t` by simp[] >>
  `(!x. p.ptr_operand = Var x ==> FLOOKUP G2 x = FLOOKUP G1 x) /\
   op_taint tn2 p.ptr_operand = op_taint tn1 p.ptr_operand` by
    (gvs[ghost_kept_at_def] >> Cases_on `p.ptr_operand` >>
     gvs[op_taint_def] >> metis_tac[]) >>
  `!tv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv ==>
     val_wf tv v /\
     mem_bytes_at (w2n w) (val_footprint tv v) u.vs_memory =
       mem_bytes_at (w2n w) (val_footprint tv v) t.vs_memory /\
     (!i. w2n w <= i /\ i < w2n w + val_footprint tv v /\ i IN tn2.t_mem ==>
       i IN tn1.t_mem)` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `_ \/ (?env H0 H1 ctx. _)` strip_assume_tac
     >- (conj_tac >- (fs[expr_val_at_def] >> metis_tac[]) >>
         conj_tac >- (drule_all saved_footprint_pure_frame >> simp[]) >>
         rpt strip_tac >> drule_all pure_argument_taint_kept >> simp[]) >>
     drule_all
       (SIMP_RULE (srw_ss()) [] (Q.INST [`sb` |-> `st`]
          abi_encode_borrowed_footprint_frame)) >> simp[]) >>
  `ptr_val_ok cx (lowered_value_type cenv e) v p.ptr_operand G1 tn1 t` by
    (qpat_assum `ptr_vv_ok _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [ptr_vv_ok_def]) >>
     simp[ptr_val_ok_def]) >>
  `ptr_val_ok cx (lowered_value_type cenv e) v p.ptr_operand G2 tn2 u` by
    (irule ptr_val_ok_footprint_frame >>
     qexistsl_tac [`G1`,`t`,`tn1`] >> simp[]) >>
  reverse conj_tac
  >- (irule ptr_buf_ok_frame >> qexistsl_tac [`G1`,`t`] >> simp[]) >>
  `expr_val_at cenv cx (lowered_value_type cenv e) sa sb ee v p.ptr_operand u` by
    (irule saved_expr_val_at_frame >> qexistsl_tac [`mid`,`sm`,`t`] >>
     gvs[ci_mono_def]) >>
  qexists_tac `Value v` >> simp[read_result_def, return_def] >> rpt conj_tac
  >- (simp[vv_holds_def, read_result_def, return_def] >> rpt strip_tac >>
      irule val_in_memory_footprint_agree >>
      simp[] >> qexists_tac `t.vs_memory` >> simp[])
  >- (simp[vv_at_def, read_result_def, return_def, local_place_at_def] >>
      rpt strip_tac >>
      qpat_assum `expr_val_at _ _ _ _ sb ee _ _ u`
        (mp_tac o REWRITE_RULE [expr_val_at_def]) >>
      disch_then (qspec_then `tvt` mp_tac) >> simp[])
  >- (qpat_assum `ptr_val_ok _ _ _ _ G1 tn1 t`
        (assume_tac o CONJUNCT1 o REWRITE_RULE [ptr_val_ok_def]) >>
      qpat_assum `ptr_val_ok _ _ _ _ G2 tn2 u`
        (strip_assume_tac o REWRITE_RULE [ptr_val_ok_def]) >>
      simp[ptr_vv_ok_def, read_result_def, return_def]) >>
  gvs[vv_store_bound_def, read_result_def, return_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem extcall_request_materialized_endpoint:
  compile_snapshot_vv cenv T input a = (saved,ss) /\
  vv_type input = lowered_value_type cenv e /\
  ~is_word_type (lowered_value_type cenv e) /\ vv_operand saved = Var x /\
  evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv /\
  val_wf tv v /\ val_footprint tv v <= sz /\
  ptr_val_ok cx (lowered_value_type cenv e) v (Var x) G1 tn1 t /\
  val_in_memory tv v (w2n w) t.vs_memory /\ ptr_buf_ok cenv e (Var x) G1 t /\
  lookup_var x t = SOME w /\ not_fresh_at cut x /\
  FLOOKUP t.vs_allocas aid = SOME (w2n w,sz) /\
  si.cs_next_id <= aid /\ aid < ss.cs_next_id /\ aid < cut.cs_next_id /\
  type_memory_size tv <= sz /\
  w2n w + sz <= t.vs_alloca_next /\ t.vs_alloca_next <= u.vs_alloca_next /\
  (!n b len. local_region cenv mid.scopes t n b len ==>
    w2n w + sz <= b \/ b + len <= w2n w) /\
  (!n b len. local_region cenv ee.scopes u n b len ==>
    local_region cenv mid.scopes t n b len) /\
  wb_frame cenv mid ee cut t u /\ ghost_kept_at lo cenv mid cut G1 tn1 t G2 tn2 ==>
  read_result cx (Value v) ee = (INL v,ee) /\
  vv_holds cenv cx (lowered_value_type cenv e) (Value v) saved ee u /\
  vv_at cenv cx (lowered_value_type cenv e) si ss ee (Value v) saved u /\
  ptr_vv_ok cx (lowered_value_type cenv e) (Value v) saved ee G2 tn2 u /\
  vv_store_bound cx (lowered_value_type cenv e) (lowered_value_type cenv e)
    ee (Value v) saved u /\
  ptr_buf_ok cenv e (Var x) G2 u
Proof
  strip_tac >> drule_all materialized_operand_endpoint >> simp[]
QED

(* Slot agreement uses the new state's storage relation, not equality of
   the two Venom backends on dead bytes. *)
Theorem saved_slot_range_frame[local]:
  storage_range_agree st rt w tv /\ storage_read_live H tr st w tv /\
  storage_agree (storage_dead H tr st) st rt' ==>
  storage_range_agree st rt' w tv
Proof
  strip_tac >> irule storage_range_agree_of_live >>
  conj_tac >- fs[storage_range_agree_def] >>
  qexistsl_tac [`H`,`tr`] >> simp[]
QED

Theorem saved_slot_taint_dead[local]:
  ghost_inv_at D lo d cenv cx ee G tn u /\ dead_lo_ok H D lo cenv cx /\
  (k,b) IN (if tr then tn.t_trans else tn.t_stor) ==>
  storage_dead H tr (if tr then contract_transient u else contract_storage u)
    (w2n k) b
Proof
  Cases_on `tr` >>
  gvs[ghost_inv_at_def, stor_taint_ok_at_def, dead_lo_ok_def, cx_dead_def,
      pred_setTheory.SUBSET_DEF, contract_storage_def, contract_transient_def,
      vfmStateTheory.lookup_account_def] >>
  rpt strip_tac >> first_x_assum drule >>
  Cases_on `u.vs_call_ctx.cc_address = cx.txn.target` >> simp[]
QED

Theorem saved_slot_read_dead[local]:
  storage_agree (storage_dead H tr st) st rt /\
  storage_range_agree st rt w tv /\ storage_read_live H tr st w tv /\
  storage_dead H tr rt (w2n k) b /\
  w2n w <= w2n k /\ w2n k < w2n w + type_slot_size tv ==>
  dead_bytes rt (w2n w) tv (w2n k) b
Proof
  strip_tac >> drule storage_agree_storage_dead >> strip_tac >>
  drule storage_range_agree_dead_bytes >> strip_tac >>
  fs[storage_read_live_def] >> metis_tac[]
QED

Theorem extcall_request_saved_slot_endpoint:
  p.ptr_location = slot_loc tr /\
  (?raw. read_result cx raw mid = (INL v,mid) /\
    vv_holds cenv cx ty raw (LocatedValue ty p) mid t /\
    ptr_vv_ok cx ty raw (LocatedValue ty p) mid G1 tn1 t) /\
  vv_storage_live H cx (LocatedValue ty p) mid t /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  ghost_kept_at lo cenv mid sm G1 tn1 t G2 tn2 /\
  (!x w. not_fresh_at sm x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  u.vs_labels = t.vs_labels /\ get_storage cx ee tr = get_storage cx mid tr /\
  stmt_state_rel H ctx func cenv cx ee u /\
  ghost_inv_at D lo d cenv cx ee G2 tn2 u /\ dead_lo_ok H D lo cenv cx ==>
  (?raw. read_result cx raw ee = (INL v,ee) /\
    vv_holds cenv cx ty raw (LocatedValue ty p) ee u /\
    vv_at cenv cx ty sa sb ee raw (LocatedValue ty p) u /\
    ptr_vv_ok cx ty raw (LocatedValue ty p) ee G2 tn2 u /\
    vv_store_bound cx ann ty ee raw (LocatedValue ty p) u) /\
  vv_storage_live H cx (LocatedValue ty p) ee u
Proof
  strip_tac >>
  `?w. eval_operand p.ptr_operand t = SOME w /\ storage_holds cx tr ty raw w mid t` by
    (Cases_on `tr` >> gvs[vv_holds_def, slot_loc_def]) >>
  `eval_operand p.ptr_operand u = SOME w` by
    (Cases_on `p.ptr_operand` >> gvs[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  `op_taint tn2 p.ptr_operand = {}` by
    (gvs[ghost_kept_at_def, ptr_vv_ok_def] >> Cases_on `p.ptr_operand` >>
     gvs[op_taint_def] >> metis_tac[]) >>
  `!tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
     storage_read_live H tr (get_storage cx ee tr) w tv` by
    (Cases_on `tr` >> gvs[vv_storage_live_def, slot_loc_def]) >>
  `storage_agree (storage_dead H tr (get_storage cx ee tr)) (get_storage cx ee tr)
     (if tr then contract_transient u else contract_storage u)` by
    metis_tac[storage_copy_initial_agree] >>
  `?tv. evaluate_type (get_tenv cx) ty = SOME tv /\
    read_storage_slot cx tr w tv ee = (INL v,ee) /\
    slots_in_range (get_storage cx ee tr) (w2n w) tv /\
    storage_range_agree (get_storage cx ee tr)
      (if tr then contract_transient u else contract_storage u) w tv` by
    (gvs[storage_holds_def] >>
     conj_tac >- gvs[read_storage_slot_eq, AllCaseEqs()] >>
     irule saved_slot_range_frame >> metis_tac[]) >>
  reverse conj_tac >- (Cases_on `tr` >> gvs[slot_loc_def]) >>
  qexists_tac `Value v` >>
  `storage_holds cx tr ty (Value v) w ee u` by
    (simp[storage_holds_def, read_result_def, return_def] >> metis_tac[]) >>
  `!k b. w2n w <= w2n k /\ w2n k < w2n w + type_slot_size tv /\
     (k,b) IN (if tr then tn2.t_trans else tn2.t_stor) ==>
     dead_bytes (if tr then contract_transient u else contract_storage u)
       (w2n w) tv (w2n k) b` by
    (rpt strip_tac >>
     drule_all saved_slot_taint_dead >> strip_tac >>
     irule saved_slot_read_dead >> simp[] >>
     qexistsl_tac [`H`,`get_storage cx ee tr`,`tr`] >> simp[]) >>
  Cases_on `tr` >>
  gvs[slot_loc_def, vv_holds_def, vv_at_def, vv_store_bound_def, ptr_vv_ok_def,
      read_result_def, return_def, contract_storage_def, contract_transient_def,
      vfmStateTheory.lookup_account_def]
QED

Theorem extcall_saved_ctor_kept_read:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  cenv.ce_is_ctor /\ dead_lo_ok (H:(bool # 256 word # type_value) list # num list) D lo cenv cx /\
  p.ptr_location = LocCode /\ eval_operand p.ptr_operand s = SOME w /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  read_result cx raw es = (INL v,es) /\
  vv_holds cenv cx ty raw (LocatedValue ty p) es s /\
  ctor_immutable_kept lo [] cenv cx s tn t tt /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory tv v (w2n w) mem) ==>
  w2n w + type_memory_size tv <= lo /\
  (!mem. mem_agree_outside tt.t_mem t.vs_memory mem ==> val_in_memory tv v (w2n w) mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `immutable_holds cenv cx ty raw w es s` by gvs[vv_holds_def] >>
  qpat_x_assum `immutable_holds _ _ _ _ _ _ _`
    (qx_choosel_then [`src`,`id`,`off`,`itv`,`iv`,`k`,`rt`,`rv`]
       (MAP_EVERY assume_tac o CONJUNCTS) o REWRITE_RULE [immutable_holds_def]) >>
  `rt = tv /\ rv = v` by fs[] >>
  qpat_x_assum `rt = tv` SUBST_ALL_TAC >>
  qpat_x_assum `rv = v` SUBST_ALL_TAC >>
  `k + type_memory_size tv <= type_memory_size itv` by metis_tac[sub_layout_def] >>
  `w2n w = off + k` by
    (qpat_assum `w = n2w _` (fn th => PURE_REWRITE_TAC [th, wordsTheory.w2n_n2w]) >>
     irule arithmeticTheory.LESS_MOD >> decide_tac) >>
  `dead_lo_ok_mods H D lo cenv cx` by fs[dead_lo_ok_mods_def, dead_lo_ok_def] >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >- gvs[] >>
  qpat_assum `ALOOKUP es.immutables cx.txn.target = SOME _`
    (fn eq => qpat_x_assum `FLOOKUP (case ALOOKUP _ _ of _ => _ | _ => _) _ = _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq])) >>
  drule_all immutable_region_value_layout_mods >> strip_tac >>
  drule_all immutable_region_mods_type >> strip_tac >>
  `cenv.ce_module_var_type (src,id) = SOME ty' /\
   evaluate_type (get_tenv cx) ty' = SOME itv` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `ctor_immutable_kept lo [] cenv cx s tn t tt`
    (mp_tac o Q.SPECL [`src`,`id`,`off`,`ty'`,`itv`] o REWRITE_RULE [ctor_immutable_kept_def]) >>
  impl_tac >- simp[] >> strip_tac >>
  conj_tac >- decide_tac >>
  match_mp_tac (Q.SPECL [`tv`,`v`,`w2n w`,`tn.t_mem`,`tt.t_mem`,`s.vs_memory`,`t.vs_memory`]
    bop_robust_representation_frame) >>
  `val_wf tv v` by metis_tac[valueEncodingTypingTheory.value_has_type_val_wf] >>
  `val_footprint tv v <= type_memory_size tv` by simp[exprSimPropsTheory.val_footprint_le] >>
  simp[] >> sym_tac >>
  qpat_assum `mem_bytes_at off (type_memory_size itv) t.vs_memory = _`
    (mp_tac o Q.SPECL [`k + off`,`val_footprint tv v`] o cj 1 o
     MATCH_MP (SPEC_ALL mem_bytes_at_agree_window)) >>
  impl_tac >- decide_tac >> disch_then ACCEPT_TAC
QED

(* Code pointers keep their source witness; this step does not claim that
   the constructor's memory taint is unchanged. *)
Theorem extcall_request_saved_code_endpoint:
  p.ptr_location = LocCode /\
  (?raw. read_result cx raw mid = (INL v,mid) /\
    vv_holds cenv cx ty raw (LocatedValue ty p) mid t /\
    ptr_vv_ok cx ty raw (LocatedValue ty p) mid G1 tn1 t) /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  ghost_kept_at lo cenv mid sm G1 tn1 t G2 tn2 /\
  (!x w. not_fresh_at sm x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  u.vs_labels = t.vs_labels /\ ee.immutables = mid.immutables /\
  (!w rt. cenv.ce_is_ctor /\ eval_operand p.ptr_operand t = SOME w /\
    evaluate_type (get_tenv cx) ty = SOME rt /\
    ~(?raw. read_result cx raw mid = (INL v,mid) /\
       immutable_holds (cenv with ce_is_ctor := F) cx ty raw w mid t) ==>
    ?base.
      (case cenv.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op u) =
        SOME base /\
      val_in_memory rt v (w2n (base + w)) u.vs_memory) ==>
  (?raw. read_result cx raw ee = (INL v,ee) /\
    vv_holds cenv cx ty raw (LocatedValue ty p) ee u /\
    vv_at cenv cx ty sa sb ee raw (LocatedValue ty p) u /\
    ptr_vv_ok cx ty raw (LocatedValue ty p) ee G2 tn2 u /\
    vv_store_bound cx ann ty ee raw (LocatedValue ty p) u) /\
  vv_storage_live H cx (LocatedValue ty p) ee u /\
  eval_operand p.ptr_operand u = eval_operand p.ptr_operand t
Proof
  strip_tac >>
  `?w. eval_operand p.ptr_operand t = SOME w /\ immutable_holds cenv cx ty raw w mid t` by
    gvs[vv_holds_def] >>
  `eval_operand p.ptr_operand u = SOME w` by
    (Cases_on `p.ptr_operand` >> gvs[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  `op_taint tn2 p.ptr_operand = {} /\ op_prov G2 p.ptr_operand = NONE` by
    (gvs[ghost_kept_at_def, ptr_vv_ok_def] >> Cases_on `p.ptr_operand` >>
     gvs[op_taint_def, op_prov_def] >> metis_tac[]) >>
  `immutable_holds cenv cx ty (Value v) w ee u` by
    (Cases_on `?r. read_result cx r mid = (INL v,mid) /\
      immutable_holds (cenv with ce_is_ctor := F) cx ty r w mid t`
     >- (pop_assum (qx_choose_then `r` strip_assume_tac) >>
         qpat_x_assum `immutable_holds (cenv with ce_is_ctor := F) _ _ _ _ _ _`
           (qx_choosel_then [`src`,`name`,`off`,`itv`,`iv`,`k`,`rt`,`v'`]
              (MAP_EVERY assume_tac o CONJUNCTS) o
            SIMP_RULE (srw_ss()) [immutable_holds_def]) >>
         simp[immutable_holds_def, read_result_def, return_def] >>
         qexistsl_tac [`src`,`name`,`off`,`itv`,`iv`,`k`] >> gvs[]) >>
     qpat_x_assum `immutable_holds cenv cx ty raw w mid t`
       (qx_choosel_then [`src`,`name`,`off`,`itv`,`iv`,`k`,`rt`,`v'`]
          (MAP_EVERY assume_tac o CONJUNCTS) o REWRITE_RULE [immutable_holds_def]) >>
     `v' = v` by fs[] >> pop_assum SUBST_ALL_TAC >>
     `sub_layout itv iv k rt v \/
       cenv.ce_is_ctor /\ k + type_memory_size rt <= type_memory_size itv /\
       (?base.
          (case cenv.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op u) = SOME base /\
          val_in_memory rt v (w2n (base + w)) u.vs_memory)` by
       (qpat_x_assum `sub_layout itv iv k rt v \/ _`
          (DISJ_CASES_THEN assume_tac) >> simp[] >>
        qpat_assum `!w rt. cenv.ce_is_ctor /\ _ ==> _`
          (qspecl_then [`w`,`rt`] mp_tac) >> gvs[]) >>
     simp[immutable_holds_def, read_result_def, return_def] >>
     qexistsl_tac [`src`,`name`,`off`,`itv`,`iv`,`k`] >> gvs[]) >>
  simp[] >> qexists_tac `Value v` >>
  simp[read_result_def, return_def, vv_holds_def, vv_at_def,
       vv_store_bound_def, ptr_vv_ok_def]
QED

(* Apply this at the same endpoint as extcall_request_saved_code_endpoint.
   The robust read is reconstructed from that state's own immutables and ghost. *)
Theorem extcall_request_saved_ctor_read_mods:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env entry /\
  cenv.ce_is_ctor /\ p.ptr_location = LocCode /\ dead_lo_ok_mods H D lo cenv cx /\
  ee.immutables = entry.immutables /\ stmt_state_rel H ctx func cenv cx ee u /\
  ghost_inv_at_mods D lo d cenv cx ee G tn u /\
  (?raw. read_result cx raw ee = (INL v,ee) /\
     vv_holds cenv cx ty raw (LocatedValue ty p) ee u) /\
  (!rt w. evaluate_type (get_tenv cx) ty = SOME rt /\
    eval_operand p.ptr_operand u = SOME w /\
    ~(?raw. read_result cx raw ee = (INL v,ee) /\
      immutable_holds (cenv with ce_is_ctor := F) cx ty raw w ee u) ==>
    w2n w + type_memory_size rt <= lo /\
    (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
      val_in_memory rt v (w2n w) mem)) ==>
  !rt w. evaluate_type (get_tenv cx) ty = SOME rt /\
         eval_operand p.ptr_operand u = SOME w ==>
    w2n w + type_memory_size rt <= lo /\
    (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
           val_in_memory rt v (w2n w) mem)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  reverse (Cases_on `?r. read_result cx r ee = (INL v,ee) /\
    immutable_holds (cenv with ce_is_ctor := F) cx ty r w ee u`)
  >- (qpat_assum `!rt w. evaluate_type _ _ = SOME _ /\ _ ==> _`
        (qspecl_then [`rt`,`w`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[arithmeticTheory.ADD_COMM]) >>
  pop_assum (qx_choose_then `r` strip_assume_tac) >>
  qpat_x_assum `immutable_holds (cenv with ce_is_ctor := F) cx ty r w ee u`
    (mp_tac o SIMP_RULE (srw_ss()) [immutable_holds_def]) >>
  disch_then (qx_choosel_then [`src`,`name`,`off`,`itv`,`iv`,`k`,`tvt`,`v'`]
    (map_every assume_tac o CONJUNCTS)) >>
  `tvt = rt /\ v' = v` by fs[] >>
  pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  `immutables_rel cenv cx.txn.target src T ee u` by
    (qpat_assum `cenv.ce_is_ctor` (fn ctor =>
       qpat_assum `stmt_state_rel H ctx func cenv cx ee u`
         (strip_assume_tac o PURE_REWRITE_RULE [state_rel_def, EQT_INTRO ctor] o
          MATCH_MP stmt_state_rel_state_rel)) >>
     Cases_on `src = cenv.ce_module`
     >- (qpat_assum `src = cenv.ce_module` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     Cases_on `ALOOKUP cenv.ce_modules src` >> gvs[] >>
     first_x_assum (qspecl_then [`src`,`x`] mp_tac) >> simp[]) >>
  Cases_on `ALOOKUP entry.immutables cx.txn.target` >> gvs[] >>
  rename1 `ALOOKUP entry.immutables cx.txn.target = SOME imms` >>
  drule_all immutable_region_value_layout_mods >> strip_tac >>
  qpat_x_assum `immutables_rel _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [immutables_rel_def, LET_THM]) >>
  CONV_TAC (LAND_CONV BETA_CONV) >>
  disch_then (mp_tac o Q.SPECL [`name`,`itv`,`iv`,`off`]) >>
  simp[] >> strip_tac >>
  `!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
      val_in_memory itv iv off mem` by
    (gen_tac >> strip_tac >>
     irule immutableRegionFramePropsTheory.immutable_region_mem_frame_mods >>
     qpat_assum `immutable_region_mods mods _ name off (type_memory_size itv)` (irule_at Any) >>
     qpat_assum `ghost_inv_at_mods D lo d cenv cx ee G tn u` (irule_at Any) >>
     qpat_assum `expr_sim_inv_mods mods cenv cx env entry` (irule_at Any) >>
     qpat_assum `FLOOKUP env.bare_globals (_,name) = SOME ty'` (irule_at Any) >>
     asm_rewrite_tac[] >> qexistsl_tac [`exps`,`ctx`] >> asm_rewrite_tac[]) >>
  qpat_x_assum `sub_layout _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [sub_layout_def]) >>
  `off + k < dimword (:256)` by decide_tac >>
  simp[arithmeticTheory.LESS_MOD] >>
  rpt strip_tac >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem extcall_request_saved_ctor_read:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ expr_sim_inv_mods mods cenv cx env entry /\
  cenv.ce_is_ctor /\ p.ptr_location = LocCode /\ dead_lo_ok H D lo cenv cx /\
  ee.immutables = entry.immutables /\ stmt_state_rel H ctx func cenv cx ee u /\
  ghost_inv_at D lo d cenv cx ee G tn u /\
  (?raw. read_result cx raw ee = (INL v,ee) /\
     vv_holds cenv cx ty raw (LocatedValue ty p) ee u) /\
  (!rt w. evaluate_type (get_tenv cx) ty = SOME rt /\
    eval_operand p.ptr_operand u = SOME w /\
    ~(?raw. read_result cx raw ee = (INL v,ee) /\
      immutable_holds (cenv with ce_is_ctor := F) cx ty raw w ee u) ==>
    w2n w + type_memory_size rt <= lo /\
    (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
      val_in_memory rt v (w2n w) mem)) ==>
  !rt w. evaluate_type (get_tenv cx) ty = SOME rt /\
         eval_operand p.ptr_operand u = SOME w ==>
    w2n w + type_memory_size rt <= lo /\
    (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
           val_in_memory rt v (w2n w) mem)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `dead_lo_ok_mods H D lo cenv cx` by
    fs[dead_lo_ok_mods_def, dead_lo_ok_def] >>
  `ghost_inv_at_mods D lo d cenv cx ee G tn u` by
    (pure_rewrite_tac[ghost_inv_at_mods_def, GSYM ghost_inv_at_def] >>
     first_assum ACCEPT_TAC) >>
  mp_tac extcall_request_saved_ctor_read_mods >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
