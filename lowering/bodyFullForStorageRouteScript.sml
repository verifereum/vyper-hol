(* A literal storage name uses the same loop as a captured storage place. *)
Theory bodyFullForStorageRoute
Ancestors
  compileUnit
  vyperSubscriptOverlap[qualified]
  bodyFullForHeldArrayCapture[qualified] bodyFullForArrayPreparedCut forStorageLiteralPre forStorageLiteralCapture
  forStorageGuardAgreement
  forCapturedStorageContinue[qualified,ignore_grammar]
  bodyFullForExprCut bodySimFull bodySim bodyMemoryDefs loweringStateRelDefs
  vyperInterpreter vyperState vyperStorageFootprint vyperTypeValues vyperAST
  exprLowering supportedStmts venomInst finite_map list arithmetic
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]

Theorem compile_for_storage_array_frag_full:
  !cx id typ sty bd src name n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    (!c0 e0 sa0 s0 c1 e1 s1 sa1 c2 e2 s2.
       alloca_frame c0 e0 sa0 s0 c1 e1 s1 /\
       alloca_frame c1 e1 sa1 s1 c2 e2 s2 /\
       sa0.cs_next_id <= sa1.cs_next_id /\
       (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
         FLOOKUP s1.vs_allocas aid = SOME b) ==>
       alloca_frame c0 e0 sa0 s0 c2 e2 s2) /\
    (!c0 e0 sa0 s0 c1 e1 s1 sa1 tn0 tn1 tn2.
       alloca_frame c0 e0 sa0 s0 c1 e1 s1 /\
       sa0.cs_next_id <= sa1.cs_next_id /\
       (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
         FLOOKUP s1.vs_allocas aid = SOME b) /\
       (!aid off sz i.
          FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
          aid < sa0.cs_next_id /\
          (!name b sz'. local_region c0 e0.scopes s0 name b sz' ==>
            off+sz <= b \/ b+sz' <= off) /\
          off<=i /\ i<off+sz /\ i IN tn1.t_mem ==> i IN tn0.t_mem) /\
       (!aid off sz i.
          FLOOKUP s1.vs_allocas aid = SOME (off,sz) /\
          aid < sa1.cs_next_id /\
          (!name b sz'. local_region c1 e1.scopes s1 name b sz' ==>
            off+sz <= b \/ b+sz' <= off) /\
          off<=i /\ i<off+sz /\ i IN tn2.t_mem ==> i IN tn1.t_mem) ==>
       !aid off sz i.
          FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
          aid < sa0.cs_next_id /\
          (!name b sz'. local_region c0 e0.scopes s0 name b sz' ==>
            off+sz <= b \/ b+sz' <= off) /\
          off<=i /\ i<off+sz /\ i IN tn2.t_mem ==> i IN tn0.t_mem) /\
    (!H cc ee res r sc g.
       halt_exit H cc ee res r ==>
       halt_exit H cc (ee with <|scopes := sc; gas_obs := g|>) res r) /\
    (?ts tr slot.
       ALOOKUP mods src = SOME ts /\
       find_var_decl_by_name name ts = SOME (StorageVarDecl tr (ArrayT sty bd),name) /\
       lookup_var_slot_from_layout cx tr src name = SOME slot) /\
    (!tenv s'' tyv t s'3' lsrc vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
         (INL tyv,t) /\
       eval_iterator cx (Array (TopLevelName (ArrayT sty bd) (src,name))) s'3' =
         (INL (lsrc,vs),t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
         (INL x,t'') ==>
       body_for_full_ok_mods F mods exps cx tyv id body vs) /\
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
         (INL tyv,t) ==>
       body_iterator_full_ok_mods mods exps cx (Array (TopLevelName (ArrayT sty bd) (src,name)))) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt (main_module mods) bindings
      (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty
      (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body) = SOME env' /\
    stmt_exprs_ok cenv
      (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body) /\
    vyperTypeContract$stmt_loop_calls_ok mods (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    call_evaluation_safe cx (int_calls_stmt
      (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body)) /\
    frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body]) (stmt_env cenv lctx ret_ty
        (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt
        (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body)))
      (eval_stmt cx
        (For id typ (Array (TopLevelName (ArrayT sty bd) (src,name))) n body)) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  qpat_x_assum `cenv.ce_modules = mods` (SUBST_ALL_TAC o SYM) >>
  `~supported_expr_exists (unallocated_bare_global_root cenv env)
      (TopLevelName (ArrayT sty bd) (src,name))` by
    fs[supportedStmtTraverseTheory.supported_stmt_expr_exists_def,
       supportedStmtTraverseTheory.supported_iterator_exists_def] >>
  drule_all_then assume_tac for_storage_literal_expr_pre_mods >>
  irule for_array_prepared_expr_cut_frag_full >>
  qexistsl [`env`,`env'`,`exps`,`cenv.ce_modules`,`tops`] >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`sha`,`shb`,`s0`,`G0`,`tn0`,`vv`,
    `se`,`she`,`src_elem`,`bound`,`tyv`,`marks`,`rv`,`em`,`G`,`tn`,`u`] >>
  strip_tac >>
  `src_elem = sty /\ bound = bd` by fs[expr_type_def] >>
  pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  `?stv. evaluate_type (get_tenv cx) sty = SOME stv` by
    (irule bodyFullForHeldArrayCaptureTheory.for_held_array_source_type >>
     qexistsl [`bd`,`cenv`,`TopLevelName (ArrayT sty bd) (src,name)`,`em with gas_obs := []`,`env`,
               `es`,`cenv.ce_modules`,`gas_explicit marks s0.vs_gas_readings`,`rv`] >>
     conj_tac >-
       (qpat_assum `!tail. eval_expr cx _ _ = _`
          (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL] o Q.SPEC `[]`)) >>
     simp[expr_type_def]) >>
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
    fs[storage_trace_domain_def] >>
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  drule_at_then (Pat `valid_horizon _ _ _ _`) drule_all for_storage_literal_capture_mods >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `rv = PlaceR _` SUBST_ALL_TAC >>
  `bound_length bd <= n` by simp[] >>
  `expr_type (TopLevelName (ArrayT sty bd) (src,name)) = ArrayT sty bd` by
    simp[expr_type_def] >>
  drule_then (fn guard =>
    qpat_assum `!vs. _ ==> body_for_full_ok_mods F _ _ _ _ _ _ _ /\ _`
      (assume_tac o REWRITE_RULE [guard]) >>
    rewrite_tac[guard]) for_storage_guard_agrees >>
  irule (PURE_REWRITE_RULE [IMP_CLAUSES]
    (Q.INST [`c` |-> `cenv`, `mods` |-> `cenv.ce_modules`,
             `e` |-> `TopLevelName (ArrayT sty bd) (src,name)`,
             `sty` |-> `sty`, `stv` |-> `stv`,
             `loop_body` |-> `body'`, `keep_ctor` |-> `T`]
      forCapturedStorageContinueTheory.for_captured_storage_continue_full_mods_kept)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexists_tac `gas_explicit marks s0.vs_gas_readings` >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qexistsl [`se`,`vv`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     disj1_tac >> qexists_tac `n2w slot` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `bindings` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qexists_tac `exps` >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!vs. _ ==> body_for_full_ok_mods F _ _ _ _ _ _ _ /\ _`
       (qspecl_then [`vs`] mp_tac) >> simp[]) >>
  conj_tac >- (qexists_tac `tops` >> first_assum ACCEPT_TAC) >>
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
  qexistsl [`env`,`env'`,`ret_ty`,`sha`,`shadow_func`,`shb`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
