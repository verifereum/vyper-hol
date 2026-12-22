(* Source composition for the non-slot Array branch of For. *)
Theory bodyFullForArrayBranch
Ancestors
  compileUnit
  bodyActiveStmtCallsMods[qualified]
  bodyFullForArrayComposeMods bodyAugGuardedPrefixMods gasOutcomeFullBindMods
  bodyCreateOperandReplay[qualified] exprSimMemorySource[qualified]
  bodyInvCodeProps bodyInvExecutionProps bodyCallSupport[qualified,ignore_grammar]
  bodyTypedTargetScope[qualified,ignore_grammar]
  bodyFullShadowBodyInv constSubst bodyStorageMetadata vyperSubscriptOverlap
  bodyFullForArrayRound gasOutcomeFull gasOutcomeFullCompose gasExemptCert
  gasContext gasSummary stmtSimForRounds stmtSimDefs exprSimDefs bodyPtrDefs
  haltExitProj vyperInterpreter vyperState vyperAST vyperValue
  vyperValueOperation vyperTyping vyperStorageTrace vyperStorageFootprint
  fragGasMode context venomExecSemantics list arithmetic
  bodySimFull bodyFullForFacts bodySim stmtLowering compileEnv emitHelper
  gasShadow supportedStmts exprSimHyps bodyExprPreFacts bodyFullForArray
  bodyFullShared gasOutcomeFullGuarded vyperEvalExprPreservesScopesDom
  bodyFullIfExpReach contextRawReachable bodyFullForArrayPreparedCut
  supportedExprTraverse[qualified,ignore_grammar]
  vyperTypeContract[qualified,ignore_grammar]
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] bodyFullForIteratorRoot[qualified]
  bodyFullForNonslotIteratorSource bodyFullForNonslotReachedRead
  bodyFullForNonslotReachedLength forCapturedArraySnapshotAssemble
  bodyFullForExprCut exprSimSubscriptArrayOrigin[qualified] bodySimModsProps[qualified]

Theorem nonslot_iterator_bare_immutable_mods:
  contract_inv mods exps ctx c cx /\
  expr_sim_inv_mods mods c cx env es /\
  well_typed_iterator env typ (Array e) /\
  supported_iterator tops typ (Array e) n /\
  expr_type e = ArrayT sty bd /\
  ~supported_expr_exists (const_name_root_mods mods) e /\
  ~supported_expr_exists (unallocated_bare_global_root c env) e /\
  ~(?sty bd src name ts tr slot.
    e = TopLevelName (ArrayT sty bd) (src,name) /\
    ALOOKUP mods src = SOME ts /\
    find_var_decl_by_name name ts = SOME (StorageVarDecl tr (ArrayT sty bd),name) /\
    lookup_var_slot_from_layout cx tr src name = SOME slot) ==>
  !src name. e = TopLevelName (expr_type e) (src,name) ==>
    ?ts. ALOOKUP mods src = SOME ts /\
      IS_SOME (supported_immutable_type ts (NONE,name))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `e = TopLevelName (ArrayT sty bd) (src,name)` by metis_tac[] >>
  `well_typed_expr env e` by fs[vyperTypeSystemTheory.well_typed_iterator_def] >>
  `loop_iterator_place e = SOME (TopLevelNameTarget (src,name)) /\
   target_root (TopLevelNameTarget (src,name)) = TopLevelNameTarget (src,name)` by
    simp[vyperTypeContractTheory.loop_iterator_place_def, targetPlaceSimTheory.target_root_def] >>
  drule_all_then strip_assume_tac bodyFullForIteratorRootTheory.supported_nested_iterator_root_kind
  >- (`ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) ts))` by
        metis_tac[moduleVariableKeyPropsTheory.contract_inv_unqualified_variable_keys] >>
      `?vis ty a. MEM (VariableDecl vis Immutable name ty a) ts` by
        metis_tac[vyperTypeContractContextTheory.is_immutable_decl_MEM_Immutable_exists] >>
      drule_all_then assume_tac supportedNameRootTheory.supported_variable_decl_distinct_mem >>
      `supported_module_headers ts` by
        metis_tac[bodyInvSplitTheory.contract_inv_def] >>
      `supported_value_type ts ty` by
        (fs[bodyCallSupportTheory.supported_module_headers_def, EVERY_MEM] >>
         first_x_assum (drule_then mp_tac) >>
         simp[bodyCallSupportTheory.supported_module_declaration_header_def,
              supportedDeclsTheory.supported_declaration_header_def]) >>
      qexists_tac `ts` >> simp[supportedDeclsTheory.supported_immutable_type_def]) >>
  `env_context_consistent env cx /\ env_immutables_consistent env cx es` by
    fs[exprSimHypsDefsTheory.expr_sim_inv_mods_def, vyperTypeInvariantsTheory.env_consistent_def] >>
  `FLOOKUP env.toplevel_vtypes (src,name) = SOME (Type (ArrayT sty bd))` by
    (qpat_assum `e = TopLevelName (ArrayT sty bd) (src,name)` SUBST_ALL_TAC >>
     fs[vyperTypeSystemTheory.well_typed_expr_def] >>
     metis_tac[vyperTypeInvariantsTheory.env_context_consistent_bare_global_find_NONE]) >>
  `get_module_code cx src = SOME ts` by
    metis_tac[contract_inv_module_codes] >>
  gvs[vyperTypeInvariantsTheory.env_immutables_consistent_def] >> metis_tac[]
QED

Theorem compile_for_nonslot_array_frag_full:
  !cx id typ e n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    ~(?sty bd src name ts tr slot.
        e = TopLevelName (ArrayT sty bd) (src,name) /\
        ALOOKUP mods src = SOME ts /\
        find_var_decl_by_name name ts = SOME (StorageVarDecl tr (ArrayT sty bd),name) /\
        lookup_var_slot_from_layout cx tr src name = SOME slot) /\
    (!tenv s'' tyv t s'3' src vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) /\ eval_iterator cx (Array e) s'3' = (INL (src,vs),t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
       (INL x,t'') ==>
       body_for_full_ok_mods F mods exps cx tyv id body vs) /\
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) ==>
       body_iterator_full_ok_mods mods exps cx (Array e)) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\ supported_stmt (main_module mods) bindings (For id typ (Array e) n body) /\
    (!target. supported_stmt_expr_exists
       (expr_abi_decode_target_root target) (For id typ (Array e) n body) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (For id typ (Array e) n body) = SOME env' /\
    ~supported_expr_exists (const_name_root_mods mods) e /\
    stmt_exprs_ok cenv (For id typ (Array e) n body) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (For id typ (Array e) n body) /\
    (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
                (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n body)) /\
           IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
           IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
    (~(?ty nid. e = TopLevelName ty nid) ==>
     !tgt nid. loop_iterator_place e = SOME tgt ==> target_root tgt <> TopLevelNameTarget nid) /\
    stmt_loop_calls_ok mods (For id typ (Array e) n body) /\
    call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n body)) /\
    frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [For id typ (Array e) n body]) (stmt_env cenv lctx ret_ty (For id typ (Array e) n body))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n body)))
      (eval_stmt cx (For id typ (Array e) n body)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (drule_all_then ACCEPT_TAC nonslot_iterator_expr_pre_main_mods) >>
  irule for_array_prepared_expr_cut_frag_full >>
  qexistsl [`env`,`env'`,`exps`,`mods`,`tops`] >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`sha`,`shb`,`s0`,`G0`,`tn0`,`vv`,`se`,
    `she`,`sty`,`bd`,`tyv`,`marks`,`rv`,`em`,`Gu`,`tu`,`u`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then (assume_tac o cj 3) type_stmt_for_projection >>
  drule_then assume_tac supported_stmt_for_projection >>
  `~supported_expr_exists (unallocated_bare_global_root cenv env) e` by
    fs[supportedStmtTraverseTheory.supported_stmt_expr_exists_def,
       supportedStmtTraverseTheory.supported_iterator_exists_def] >>
  mp_tac (Q.INST [`c` |-> `cenv`, `tops` |-> `main_module mods`, `sty` |-> `sty`]
    nonslot_iterator_bare_immutable_mods) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_tac >>
  drule_all for_nonslot_array_layout_full >>
  disch_then (qx_choosel_then [`vvL`,`seL`,`sheL`,`loc`,`len_op`,`saL`]
    strip_assume_tac) >>
  (* Expose the expression and length slices, keeping the complete layout
     as the round contract's premise. *)
  qhdtm_assum `for_nonslot_layout`
    (map_every assume_tac o List.take o (fn th => (CONJUNCTS th,11)) o
      REWRITE_RULE [for_nonslot_layout_def]) >>
  `vvL = vv /\ seL = se /\ sheL = she` by gvs[] >>
  qpat_x_assum `vvL = vv` SUBST_ALL_TAC >>
  qpat_x_assum `seL = se` SUBST_ALL_TAC >>
  qpat_x_assum `sheL = she` SUBST_ALL_TAC >>
  suspend "read"
QED

Resume compile_for_nonslot_array_frag_full[read]:
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ H _ _ _ _ _`
    (qspec_then `storage_trace_horizon em.storage_trace` (drule_then assume_tac)) >>
  `~u.vs_halted /\ em.gas_obs = []` by fs[for_array_expr_endpoint_def] >>
  `em with gas_obs := [] = em` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  mp_tac (Q.INST [`c` |-> `cenv`, `G` |-> `Gu`, `tn` |-> `tu`,
      `obs` |-> `gas_explicit marks s0.vs_gas_readings`] nonslot_reached_array_read) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`stv`,`av`,`xs`] (map_every assume_tac o CONJUNCTS)) >>
  `storage_dynarray_source rv = NONE` by (irule for_array_nonslot_source >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `vs = MAP Value xs` >>
  `array_iterator_results cx (expr_type e) rv em = (INL vs,em)` by
    (drule_all_then mp_tac (cj 2 for_array_replay_empty) >> simp[Abbr `vs`]) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    simp[Abbr `vs`,compatible_bound_def,check_def,FUN_EQ_THM,vyperStateTheory.assert_def,
         return_def] >>
  `body_for_full_ok_mods F mods exps cx tyv id body' vs /\
   gas_admissible (eval_for cx tyv id body' NONE vs) (stmt_res_ok lctx) em` by
    (qpat_assum `!vs. _ ==> body_for_full_ok_mods F _ _ _ _ _ _ _ /\ _`
       (qspec_then `vs` mp_tac) >>
     impl_tac >-
       (conj_tac >- (simp[NoAsms,Abbr `vs`] >> first_assum ACCEPT_TAC) >>
        qpat_assum `check _ _ = return ()` SUBST1_TAC >> simp[return_def]) >>
     simp[]) >>
  suspend "length"
QED

Resume compile_for_nonslot_array_frag_full[length]:
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  mp_tac (Q.INST [`c` |-> `cenv`, `G` |-> `Gu`, `tn` |-> `tu`,
      `obs` |-> `gas_explicit marks s0.vs_gas_readings`,
      `typ` |-> `sty`, `tyv` |-> `stv`,
      `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] nonslot_length_frame_kept) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`tL`,`GL`,`tnL`] (map_every assume_tac o CONJUNCTS)) >>
  `ghost_sites_placed ctx GL tL` by
    (qpat_assum `ghost_sites_placed ctx Gu u ==> _` (drule_then ACCEPT_TAC)) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC body_inv_no_phi_mods) >>
  `!fn inst t. frag_reachable ctx func tL fn inst t ==> dalloca_fmp_headroom inst t` by
    (qpat_assum `!D. gas_origin_ptr_path F _ (u,Gu,tu) [] (OK tL,GL,tnL)`
       (qspec_then `DF (storage_trace_horizon em.storage_trace)` assume_tac) >>
     rpt strip_tac >> drule_all_then ACCEPT_TAC gas_origin_ptr_path_dalloca_fmp_headroom) >>
  qpat_assum `read_result cx rv em = (INL (ArrayV av),em)` (fn eq =>
    qpat_assum `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v.
        _ /\ !rt w. (_ /\ eval_operand _ tL = SOME w) ==> _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq])) >>
  `vs = MAP Value xs` by simp[Abbr `vs`] >>
  Q.SUBGOAL_THEN `?obs. !tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
       (INL rv,em with gas_obs := tail)` ASSUME_TAC
  >- (qexists `gas_explicit marks s0.vs_gas_readings` >> first_assum ACCEPT_TAC) >>
  suspend "rounds"
QED

Resume compile_for_nonslot_array_frag_full[rounds]:
  rename1 `for_nonslot_layout _ _ _ _ _ (saBod,_,_,_,_,_,_,_,_) _` >>
  `!v. rv = Value v ==> vv_location vv <> SOME LocCode` by
    (`!obj idx. copies_subscript_base cenv obj idx = subscript_reads_base cx obj idx` by
       (rpt gen_tac >> drule_all_then MATCH_ACCEPT_TAC bodySimModsPropsTheory.body_inv_copies_subscript_base_mods) >>
     drule_then assume_tac exprSimSubscriptArrayOriginTheory.write_free_code_expr_not_value >>
     qpat_assum `well_typed_iterator env typ (Array e)`
       (assume_tac o cj 4 o REWRITE_RULE [vyperTypeSystemTheory.well_typed_iterator_def]) >>
     gen_tac >> disch_tac >>
     qpat_assum `!e ty sa s v t. _ ==> eval_expr _ _ _ <> _`
       (qspecl_then [`e`,`expr_type e`,`sa`,
          `es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ em.gas_obs`,`v`,`em`] mp_tac) >>
     qpat_assum `!tail. eval_expr cx e _ = _` (qspec_then `em.gas_obs` assume_tac) >>
     simp[]) >>
  `!v. rv = Value v /\ ~is_word_type (post_value_type cenv e) /\
    ~is_bytestring_type (post_value_type cenv e) ==>
    (vv_own cenv cx (post_value_type cenv e) sa se em rv vv tL \/
     expr_writes_ok (λ_. F) e /\
     vv_widened_local cenv cx e (post_value_type cenv e) em v vv tL) /\
    (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!v. rv = Value v /\ _ ==> (_ \/ _) /\ _`
       (drule_all_then (map_every assume_tac o CONJUNCTS)) >>
     conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
     qpat_assum `!ty p. vv = LocatedValue ty p ==> _` (drule_then mp_tac) >>
     qpat_assum `!v. rv = Value v ==> vv_location vv <> SOME LocCode`
       (drule_then mp_tac) >>
     qpat_assum `vv = LocatedValue _ p` (fn th => simp[NoAsms,th,vv_location_def])) >>
  mp_tac (Q.INST [`c` |-> `cenv`, `fty` |-> `typ`, `sty` |-> `sty`,
      `loop_body` |-> `body'`, `sa0` |-> `sa`, `shadow_sa0` |-> `sha`,
      `sbExpr` |-> `se`, `shadow_sbExpr` |-> `she`, `sa` |-> `saBod`,
      `es0` |-> `es`, `dtv` |-> `tyv`, `stv` |-> `stv`,
      `u` |-> `tL`, `Gu` |-> `GL`, `tu` |-> `tnL`]
    (SPEC_ALL for_nonslot_array_round_contracts_kept)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`sR`,`GR`,`tnR`,`Inv`,`Done`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "assemble"
QED

Resume compile_for_nonslot_array_frag_full[assemble]:
  `mods = cenv.ce_modules` by
    (sym_tac >> drule_then ACCEPT_TAC bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  `ctor_immutable_kept lo (expr_accesses mods e) cenv cx s0 tn0 u tu` by
    (qpat_assum `!H. valid_horizon cx st0 H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon em.storage_trace` (drule_then mp_tac)) >>
     simp[NoAsms,for_array_expr_endpoint_def] >>
     qpat_assum `mods = cenv.ce_modules` (pure_rewrite_tac o single) >> simp[NoAsms]) >>
  `!end_state end_taint.
     ctor_immutable_kept lo (stmts_accesses mods body') cenv cx tL tnL end_state end_taint ==>
     ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [For id typ (Array e) n body'])
       cenv cx s0 tn0 end_state end_taint` by
    (rpt strip_tac >>
     qpat_assum `mods = cenv.ce_modules` (pure_rewrite_tac o single o SYM) >>
     drule_all for_nonslot_array_loop_kept >>
     disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  `!H. valid_horizon cx st0 H em.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (u,Gu,tu) [] (OK tL,GL,tnL)` by
    (rpt strip_tac >> first_assum MATCH_ACCEPT_TAC) >>
  `!H ee G1 tn1 t. Done H ee G1 tn1 t ==>
    for_array_loop_post (DF,lo,d,ctx,func) cenv cx lctx (es,sa,s0,G0,tn0) sb
      H (INL ()) ee G1 tn1 t /\ ghost_sites_placed ctx G1 t /\
    ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [For id typ (Array e) n body'])
      cenv cx s0 tn0 t tn1` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!H ee G1 tn1 t. Done H ee G1 tn1 t ==> _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     conj_tac
     >- (rewrite_tac[for_array_loop_post_def] >> BETA_TAC >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     first_assum (drule_then ACCEPT_TAC)) >>
  qpat_assum `storage_dynarray_source rv = NONE` (fn th => simp[NoAsms,th]) >>
  irule for_array_snapshot_outcome_from_rounds_kept >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Done`,`GR`,`GL`,`Inv`,`sR`,`tL`,`tnR`,`tnL`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (fn pre =>
        qpat_assum `!a rs src z J tz. _ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _`
          (fn round => assume_tac (MATCH_MP round pre))) >>
      irule gas_outcome_full_mods_post_mono >> pop_assum (irule_at Any) >>
      simp[NoAsms,for_array_loop_exit_def,exprSimDefsTheory.halt_exit_def] >>
      map_every qx_gen_tac [`Hout`,`res_out`,`es_out`,`gt_out`,`r_out`] >>
      strip_tac >> qexists `ex` >> asm_rewrite_tac[] >>
      map_every qx_gen_tac [`iret`,`end_state`] >> disch_tac >>
      qpat_assum `!t tt. ctor_immutable_kept lo (stmts_accesses mods body') cenv cx tL tnL t tt ==> _` irule >>
      qpat_assum `!ir t. r_out = IntRet ir t ==> ctor_immutable_kept _ _ _ _ _ _ t _`
        (drule_then ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise compile_for_nonslot_array_frag_full
