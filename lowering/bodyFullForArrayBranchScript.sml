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
  bodyFullForExprCut

Theorem nonslot_iterator_expr_pre:
  (contract_inv mods exps ctx c cx /\
     module_body_inv mods c.ce_module tops c cx) /\ supported_iterator tops typ (Array e) n /\
  expr_type e = ArrayT typ bd /\ well_typed_iterator env typ (Array e) /\
  expr_sim_inv_mods mods c cx env es /\ stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root c env)
    (For id typ (Array e) n loop_body) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) ==>
  expr_body_pre_mods mods c cx env e es
Proof
  strip_tac >> drule_all_then ACCEPT_TAC nonslot_iterator_expr_pre_with_support
QED

Theorem nonslot_iterator_bare_immutable_mods:
  contract_inv mods exps ctx c cx /\
  expr_sim_inv_mods mods c cx env es /\
  well_typed_iterator env typ (Array e) /\
  supported_iterator tops typ (Array e) n /\
  expr_type e = ArrayT typ bd /\
  ~supported_expr_exists (const_name_root_mods mods) e /\
  ~supported_expr_exists (unallocated_bare_global_root c env) e /\
  ~(?bd src name ts tr slot.
    e = TopLevelName (ArrayT typ bd) (src,name) /\
    ALOOKUP mods src = SOME ts /\
    find_var_decl_by_name name ts = SOME (StorageVarDecl tr (ArrayT typ bd),name) /\
    lookup_var_slot_from_layout cx tr src name = SOME slot) ==>
  !src name. e = TopLevelName (expr_type e) (src,name) ==>
    ?ts. ALOOKUP mods src = SOME ts /\
      IS_SOME (supported_immutable_type ts (NONE,name))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `e = TopLevelName (ArrayT typ bd) (src,name)` by metis_tac[] >>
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
  `FLOOKUP env.toplevel_vtypes (src,name) = SOME (Type (ArrayT typ bd))` by
    (qpat_assum `e = TopLevelName (ArrayT typ bd) (src,name)` SUBST_ALL_TAC >>
     fs[vyperTypeSystemTheory.well_typed_expr_def] >>
     metis_tac[vyperTypeInvariantsTheory.env_context_consistent_bare_global_find_NONE]) >>
  `get_module_code cx src = SOME ts` by
    metis_tac[contract_inv_module_codes] >>
  gvs[vyperTypeInvariantsTheory.env_immutables_consistent_def] >> metis_tac[]
QED

Theorem compile_for_nonslot_array_frag_full:
  !cx id typ e n body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    ~(?bd src name ts tr slot.
        e = TopLevelName (ArrayT typ bd) (src,name) /\
        ALOOKUP mods src = SOME ts /\
        find_var_decl_by_name name ts = SOME (StorageVarDecl tr (ArrayT typ bd),name) /\
        lookup_var_slot_from_layout cx tr src name = SOME slot) /\
    (!tenv s'' tyv t s'3' vs t' s'4' x t''.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' =
       (INL tyv,t) /\ eval_iterator cx (Array e) s'3' = (INL vs,t') /\
       check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' =
       (INL x,t'') ==>
       body_for_full_ok_mods mods exps cx tyv id body vs) /\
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
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (For id typ (Array e) n body))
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
    `she`,`bd`,`tyv`,`marks`,`rv`,`em`,`Gu`,`tu`,`u`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then (assume_tac o cj 3) type_stmt_for_projection >>
  drule_then assume_tac supported_stmt_for_projection >>
  `~supported_expr_exists (unallocated_bare_global_root cenv env) e` by
    fs[supportedStmtTraverseTheory.supported_stmt_expr_exists_def,
       supportedStmtTraverseTheory.supported_iterator_exists_def] >>
  mp_tac (Q.INST [`c` |-> `cenv`, `tops` |-> `main_module mods`]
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
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`av`,`xs`] (map_every assume_tac o CONJUNCTS))) >>
  qabbrev_tac `vs = MAP Value xs` >>
  `array_iterator_results cx (expr_type e) rv em = (INL vs,em)` by
    (qpat_assum `em with gas_obs := [] = em` (fn eq =>
       qpat_assum `!tail. array_iterator_results _ _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o REWRITE_RULE [eq])))) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    simp[Abbr `vs`,compatible_bound_def,check_def,FUN_EQ_THM,vyperStateTheory.assert_def,
         return_def] >>
  `body_for_full_ok_mods mods exps cx tyv id body' vs /\
   gas_admissible (eval_for cx tyv id body' vs) (stmt_res_ok lctx) em` by
    (qpat_assum `!vs. _ ==> body_for_full_ok_mods _ _ _ _ _ _ _ /\ _`
       (qspec_then `vs` mp_tac) >> simp[return_def]) >>
  suspend "length"
QED

Resume compile_for_nonslot_array_frag_full[length]:
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  mp_tac (Q.INST [`c` |-> `cenv`, `G` |-> `Gu`, `tn` |-> `tu`,
      `obs` |-> `gas_explicit marks s0.vs_gas_readings`] nonslot_reached_length_frame) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`tL`,`GL`,`tnL`] (map_every assume_tac o CONJUNCTS)) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC body_inv_no_phi_mods) >>
  `!fn inst t. frag_reachable ctx func tL fn inst t ==> dalloca_fmp_headroom inst t` by
    (qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tu) [] (OK tL,GL,tnL)`
       (qspec_then `DF (storage_trace_horizon em.storage_trace)` assume_tac) >>
     rpt strip_tac >> drule_all_then ACCEPT_TAC gas_origin_ptr_path_dalloca_fmp_headroom) >>
  qpat_assum `read_result cx rv em = _` (fn eq =>
    qpat_assum `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v. _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq])) >>
  `vs = MAP Value xs` by simp[Abbr `vs`] >>
  Q.SUBGOAL_THEN `?obs. !tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
       (INL rv,em with gas_obs := tail)` ASSUME_TAC
  >- (qexists `gas_explicit marks s0.vs_gas_readings` >> first_assum ACCEPT_TAC) >>
  suspend "rounds"
QED

Resume compile_for_nonslot_array_frag_full[rounds]:
  rename1 `for_nonslot_layout _ _ _ _ _ (saBod,_,_,_,_,_,_,_,_) _` >>
  mp_tac (Q.INST [`c` |-> `cenv`, `fty` |-> `typ`, `sty` |-> `typ`,
      `loop_body` |-> `body'`, `sa0` |-> `sa`, `shadow_sa0` |-> `sha`,
      `sbExpr` |-> `se`, `shadow_sbExpr` |-> `she`, `sa` |-> `saBod`,
      `es0` |-> `es`, `dtv` |-> `tyv`, `stv` |-> `tyv`,
      `u` |-> `tL`, `Gu` |-> `GL`, `tu` |-> `tnL`]
    (SPEC_ALL for_nonslot_array_round_contracts)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`sR`,`GR`,`tnR`,`Inv`,`Done`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "assemble"
QED

Resume compile_for_nonslot_array_frag_full[assemble]:
  `!H. valid_horizon cx st0 H em.storage_trace ==>
    gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (u,Gu,tu) [] (OK tL,GL,tnL)` by
    (rpt strip_tac >> first_assum MATCH_ACCEPT_TAC) >>
  `!H ee G1 tn1 t. Done H ee G1 tn1 t ==>
    for_array_loop_post (DF,lo,d,ctx,func) cenv cx lctx (es,sa,s0,G0,tn0) sb
      H (INL ()) ee G1 tn1 t` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!H ee G1 tn1 t. Done H ee G1 tn1 t ==> _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     rewrite_tac[for_array_loop_post_def] >> BETA_TAC >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule for_array_snapshot_outcome_from_rounds >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Done`,`GR`,`GL`,`Inv`,`sR`,`tL`,`tnR`,`tnL`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (fn pre =>
        qpat_assum `!a rs src z J tz. _ ==> gas_outcome_full_mods _ _ _ _ _ _ _ _`
          (fn round => assume_tac (MATCH_MP round pre))) >>
      irule gas_outcome_full_mods_post_mono >> pop_assum (irule_at Any) >>
      (* Unfold the polymorphic halt predicate at INR on both sides. *)
      simp[NoAsms,for_array_loop_exit_def,halt_exit_def]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise compile_for_nonslot_array_frag_full
(* Bind the two array-loop implementations at the same expression cut. *)
Theorem for_array_expr_cut_frag_full:
  !cx id typ e n loop_body DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
  (!tenv s'' tyv t s'3' vs t' s'4' x t''.
     tenv = get_tenv cx /\
     lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' = (INL tyv,t) /\
     eval_iterator cx (Array e) s'3' = (INL vs,t') /\
     check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" s'4' = (INL x,t'') ==>
     body_for_full_ok_mods mods exps cx tyv id loop_body vs) /\
  (!tenv s'' tyv t.
     tenv = get_tenv cx /\
     lift_option_type (evaluate_type tenv typ) "For evaluate_type" s'' = (INL tyv,t) ==>
     body_iterator_full_ok_mods mods exps cx (Array e)) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt tops bindings (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  ~supported_expr_exists (const_name_root_mods mods) e /\
  stmt_exprs_ok cenv (For id typ (Array e) n loop_body) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (For id typ (Array e) n loop_body) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ cenv ret_ty /\
  ~(?ty nid. e = TopLevelName ty nid) /\
  (!st0 sa sb sha shb s0 G0 tn0 vv se she bd tyv marks rv em G tn u.
     compile_stmt cenv lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
     compile_stmt (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
       sha = ((),shb) /\
     compile_expr cenv (expr_type e) e sa = (vv,se) /\
     compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) sha = (vv,she) /\
     gas_shadow_state sa sha /\ gas_shadow_state se she /\ gas_shadow_state sb shb /\
     gas_shadow_context ctx shadow_ctx /\ gas_shadow_function func shadow_func /\
     ctx_inst_ids_distinct ctx /\ fn_inst_ids_distinct func /\
     MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
     fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
     fn_has_code sa se func /\ fn_has_code sha she shadow_func /\
     ci_mono sa se /\ ci_mono se sb /\
     cenv.ce_alloca_locals /\ local_ptrs_reserved cenv sa /\ ~block_is_terminated sa /\
     ret_pc_ok cenv sa s0 /\ return_buf_frame d cenv sa s0 /\ return_buf_sep d cenv es s0 /\
     expr_type e = ArrayT typ bd /\ bound_length bd = n /\
     evaluate_type (get_tenv cx) typ = SOME tyv /\
     expr_body_pre_mods mods cenv cx env e es /\
     (!tail. eval_expr cx e (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
                             (INL rv,em with gas_obs := tail)) /\
     storage_trace_domain cx st0 em.storage_trace /\
     (!H. valid_horizon cx st0 H em.storage_trace ==>
        for_array_expr_endpoint (DF,lo,d,ctx,func) cenv cx e (es,sa,s0,G0,tn0)
          (vv,se) H rv em G tn u) /\
     (!H. valid_horizon cx st0 H em.storage_trace ==>
        gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (s0,G0,tn0) marks (OK u,G,tn)) /\
     (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
     (!H. dead_lo_ok H (DF H) lo cenv cx) /\
     (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
     return_buf_frame d cenv se u /\ return_buf_sep d cenv em u /\
     alloca_frame cenv es sa s0 cenv em u /\
     gas_admissible
       (bind (array_iterator_results cx (expr_type e) rv)
         (\vs. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long")
                          (eval_for cx tyv id loop_body vs))) (stmt_res_ok lctx) em /\
     (!vs. (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
                     (INL vs,em with gas_obs := tail)) /\
            check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
            body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
            gas_admissible (eval_for cx tyv id loop_body vs) (stmt_res_ok lctx) em) ==>
     gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       cenv.ce_modules cx st0
       (bind (array_iterator_results cx (expr_type e) rv)
         (\vs. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long")
                          (eval_for cx tyv id loop_body vs)))
       (em,u,G,tn) (for_array_loop_post (DF,lo,d,ctx,func) cenv cx lctx (es,sa,s0,G0,tn0) sb)
       (for_array_loop_exit ctx cx RetQ)) ==>
  stmt_frag_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx lctx RetQ cenv
    (stmt_env cenv lctx ret_ty (For id typ (Array e) n loop_body))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body)))
    (eval_stmt cx (For id typ (Array e) n loop_body)) es
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (For id typ (Array e) n loop_body))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (drule_then strip_assume_tac type_stmt_for_projection >>
     drule_then strip_assume_tac supported_stmt_for_projection >>
     `?bd. expr_type e = ArrayT typ bd` by
       (drule_then strip_assume_tac vyperTypeSystemTheory.type_stmt_for_array_bound >>
        simp[]) >>
     irule nonslot_iterator_expr_pre >>
     conj_tac >- (qexistsl [`ctx`,`exps`] >> first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`bd`,`id`,`loop_body`,`n`,`tops`,`typ`] >> simp[]) >>
  irule for_array_prepared_expr_cut_frag_full >>
  qexistsl [`env`,`env'`,`exps`,`mods`,`tops`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
