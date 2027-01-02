(* Correctness of Append lowering for top-level storage and transient arrays. *)
Theory bodyAppendStorageReceiver
Ancestors
  valueInfMemory[qualified]
  bodyFullShadowBodyInv bodyFullMemoryStore bodyFullMemorySameTypeStore
  bodySimStmtFacts[qualified,ignore_grammar]
  bodyInvCodeProps[qualified,ignore_grammar] exprBodyPreProps[qualified,ignore_grammar]
  bodyTypedTargetScope[qualified,ignore_grammar]
  exprBodyPreCallSafetyProps[qualified,ignore_grammar]
  bodyFullStructLitPhysical immutableDeployAssignRanges
  placeMemoryTypeInterfaces bodyCopyReadPhysicalTypeMods[qualified]
  exprValAtBytestringRetag[qualified]
  bodyFullStoreSlotsPath bodyFullStoreSlotsStatic staticWriteExit augAssignFullStore
  bodyFullSubscriptArrayCodeOps[qualified]
  memoryPlaceStorePost stmtSimAugAssignPlaceMemory stmtSimAugAssignPlaceStorage[qualified]
  stateRelProj bodyFullAppendLocalFrames bodyFullAppendNestedFrames
  assignPlaceMemoryCopyPost[qualified] assignEmptyEntryTyping[qualified,ignore_grammar]
  bodyFullMemoryFrames bodyFullMemoryCopy typedCopyOriginPtrBase
  robustCopyTransportPtr typedMemoryCopy loweringStateRelDefs
  bodyPtrMakeArrayCopyStateFrame bodyMemAggregatePath
  stmtSimAppendStorageCompose stmtSimAppendResolved bodyFullMemoryStage bodyFullPathHistory
  bodyFullTarget targetRecheckLocal bodyAppendResolvedPre gasOutcomeFullCompose stmtLoweringMono
  loweringPosts supportedTypes exprSimSource gasShadowCompileStmtHelpers
  exprLoweringProps bodyGhostSiteFragment ctorCallFreeRules
  ctorCallFreeValues[qualified] ctorCallFreeStmtAssign[qualified] ctorCallFreeStmtStorage[qualified]
  bodyFullAppendResolved placeStore bodyPtrDefs valueEncodingDefs
  bodyFullAllocaFresh[qualified] bodyFullOfVV[qualified] bodyFullUnwrap[qualified] exprVvLinkedProjection[qualified]
  bodyFullAssignImmutableFrontier[qualified] exprSimVVFrame[qualified]
  exprOperandRefs[qualified]
  assignTuplePtrStoreWord rawCallBufferPtr vyperPlaceWriteSoundness vyperTyping
  tuplePlaceSourceHead exprSimPrecompiles stmtSimForArrayFrame vyperScopePreservation
  appendStorageStageTransportPtr appendStorageStaticPtr fragGasCopyLoop instSeqPtrLo appendResolvedStorageRel
  fragGasCopySeqLiftProps
  vyperFiniteStoragePreservation assignTuplePtrLoadStep targetSubscriptStorage appendStorageGhostPtr
  bodyFullPreds bodyFullSimProjection bodySimFull gasShadow bodySim exprSimHypsDefs supportedStmts
  compileEnv exprLowering stmtLowering vyperTypeSystem vyperContext
  vyperInterpreter vyperState vyperValue vyperAST list finite_map
  targetPlaceSimCases vyperExprNoControl vyperTypeCallGraph
  vyperTypeCallStackSoundness bodyFullShared vyperStorageTrace vyperStorageFootprint
  vyperEvalExprPreservesScopesDom immutableDeployPhysicalSource
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified] bodyAppendLocalCopySource
  bodyFullBopOperandEntry[qualified] gasOutcomeFullZeroPrefixMods[qualified]
  gasOutcomeFullBindMods[qualified] gasExemptCertMods[qualified]
  gasOutcomeFullReferenceMods vyperSubscriptOverlap
  gasOriginPtrLabels[qualified]
  gasOutcomeInitialDomainMods[qualified] exprSimAbiDecodeCompose[qualified]
  bodyAppendStorageLinkedSource bodyAppendMainSource bodyFullTargetDefs[qualified] internalReturnMemoryMem[qualified] bodyAppendToplevelWordEntry[qualified] bodySliceCodeSourceMods[qualified]
  bodyFullExtendBounds[qualified,ignore_grammar] exprSimCopy[qualified,ignore_grammar] bodyMemoryDefs[qualified,ignore_grammar]
  gasShadowState[qualified,ignore_grammar] fragExec[qualified,ignore_grammar] fragGasOriginPtr[qualified,ignore_grammar]
  venomState[qualified,ignore_grammar] venomMemDefs[qualified,ignore_grammar] ptrDiscipline[qualified,ignore_grammar]
  context[qualified,ignore_grammar] freshWrites[qualified,ignore_grammar] bodyFullTargetRoots[qualified,ignore_grammar]
  targetPlaceSimCasesBase[qualified,ignore_grammar] augAssignLinkedLoadResources[qualified,ignore_grammar] targetSubscriptMemory[qualified,ignore_grammar]
  exprSimProps[qualified,ignore_grammar] vyperBareGlobalName[qualified,ignore_grammar] vyperStoragePlaceProvenance[qualified,ignore_grammar]
  vyperTypeEnv[qualified,ignore_grammar] vyperTypeInvariants[qualified,ignore_grammar] vyperPlaceResultTyping[qualified,ignore_grammar]
  vyperPlaceStatePreservation[qualified,ignore_grammar] vyperValueOperation[qualified,ignore_grammar] vyperArray[qualified,ignore_grammar]
  valueEncoding[qualified,ignore_grammar] valueEncodingProps[qualified,ignore_grammar] bodyPtrBopInMemoryContents[qualified,ignore_grammar]
  pair[qualified,ignore_grammar] words[qualified,ignore_grammar] arithmetic[qualified,ignore_grammar]
  bodyFullExtendImmutableReference[qualified] tupleImmutableCursorSource[qualified,ignore_grammar]
  bodyFullSubscriptLiveImmSelect[qualified,ignore_grammar]
  bodyFullSubscriptCurrentRow[qualified,ignore_grammar]
  bodyAppendReceiverFrames[qualified] bodyAppendSlotTail[qualified]
  bodyAppendStageRead[qualified] bodyAppendStageReplay[qualified]
Libs bodyAppendProofLib[qualified]

val _ = Parse.hide "body";

Theorem eval_append_toplevel_no_recheck[local]:
  eval_stmt cx (Append (TopLevelNameTarget nid) e) =
    bind (eval_target_place cx (TopLevelNameTarget nid)) (\p.
      bind (eval_expr cx e) (\raw. bind (read_result cx raw) (append_place cx p)))
Proof
  PairCases_on `nid` >>
  `recheck_target_indices cx [] = return ()` by
    simp[FUN_EQ_THM, recheck_target_indices_def] >>
  simp[FUN_EQ_THM, eval_target_place_eq, cj 2 eval_base_place_eqs,
       Once evaluate_def, bind_def, ignore_bind_def, return_def] >>
  gen_tac >> simp[Once evaluate_def, bind_def, ignore_bind_def,
                  recheck_target_indices_def, return_def, pairTheory.UNCURRY_VAR] >>
  rpt CASE_TAC >> gvs[bind_def, return_def, recheck_target_indices_def]
QED

Theorem body_append_storage_word_frag_full:
  !cx nid e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv
    env env' ret_ty lctx RetQ es elem cap.
  (!s p t. eval_target_place cx (TopLevelNameTarget nid) s = (INL p,t) ==>
     body_expr_full_ok_mods mods exps cx e) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Append (TopLevelNameTarget nid) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append (TopLevelNameTarget nid) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Append (TopLevelNameTarget nid) e) = SOME env' /\
  type_place_target env (TopLevelNameTarget nid) = SOME (Type (ArrayT elem (Dynamic cap))) /\
  is_word_type elem /\
  stmt_exprs_ok cenv (Append (TopLevelNameTarget nid) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (TopLevelNameTarget nid) e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (Append (TopLevelNameTarget nid) e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (Append (TopLevelNameTarget nid) e)) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Append (TopLevelNameTarget nid) e]) (stmt_env cenv lctx ret_ty (Append (TopLevelNameTarget nid) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Append (TopLevelNameTarget nid) e)))
    (eval_stmt cx (Append (TopLevelNameTarget nid) e)) es
Proof
  rpt gen_tac >> strip_tac >> PairCases_on `nid` >>
  drule_all_then (qx_choosel_then [`ts`,`tr`,`rslot`,`tv`] strip_assume_tac)
    bodyAppendToplevelWordEntryTheory.append_toplevel_word_layout_mods >>
  `body_expr_full_ok_mods mods exps cx e` by
    (first_x_assum irule >> first_assum (irule_at Any)) >>
  `type_widens_to env.type_defs (expr_type e) elem` by fs[Once type_stmt_def] >>
  `expr_type e = elem` by metis_tac[compileEnvTheory.type_widens_to_word] >>
  `cenv.ce_modules = mods` by metis_tac[bodyInvCodePropsTheory.contract_inv_cenv_modules] >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (assume_tac o cj 1) stmtSimAppendResolvedTheory.append_resolved_target_prefix >>
  irule gasOutcomeInitialDomainModsTheory.gas_outcome_full_mods_initial_domain >>
  conj_tac >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  simp[] >> strip_tac >>
  irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pos hd) bodyAppendReceiverFramesTheory.append_local_copy_return_sep >>
  qexistsl_tac [`sb`,`sa`,`lctx`,`d`,`cenv`,
    `\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
       (!ir u. r = IntRet ir u ==>
          ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append (TopLevelNameTarget (nid0,nid1)) e])
            cenv cx s0 tn0 u (SND gt)) /\
       halt_exit H cx ee res r /\ (ctx_has_dalloca ctx ==>
       !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==> allocas_below_fmp s)`] >>
  qexists_tac `\H res ee G tn t. ?cf.
    ~t.vs_halted /\
    (res = INL () ==> ~block_is_terminated sb /\ cf = cenv) /\
    cenv_top_ext cenv cf ee.scopes /\ stmt_state_rel H ctx func cf cx ee t /\
    storage_well_formed_on cx ee (FST H) /\ return_buf_frame d cf sb t /\
    alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    ghost_sites_placed ctx G t /\
    s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cf cx ee G tn t /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP t.vs_allocas aid = SOME b) /\
    (!x. not_fresh_at sa x ==> FLOOKUP G x = FLOOKUP G0 x /\
      op_taint tn (Var x) = op_taint tn0 (Var x)) /\
    alloca_frame cenv es sa s0 cf ee t /\
    (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
      (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
        off + sz <= b \/ b + sz' <= off) /\
      off <= i /\ i < off + sz /\ i IN tn.t_mem ==> i IN tn0.t_mem) /\
    ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append (TopLevelNameTarget (nid0,nid1)) e])
      cenv cx s0 tn0 t tn` >>
  simp[] >>
  reverse conj_tac >- (rpt strip_tac >> gvs[] >> qexists_tac `cenv` >> simp[]) >>
  suspend "place_mods"
QED

Resume body_append_storage_word_frag_full[place_mods]:
  qabbrev_tac `place = StoragePlace tr (n2w rslot) (ArrayTV tv (Dynamic cap))` >>
  qabbrev_tac `root = StorageRoot tr rslot (ArrayTV tv (Dynamic cap))` >>
  qabbrev_tac `observed = es with storage_trace := es.storage_trace ++ [root]` >>
  `!tail. eval_target_place cx (TopLevelNameTarget (nid0,nid1))
      (es with gas_obs := tail) = (INL place, observed with gas_obs := tail)` by
    simp[Abbr `observed`, Abbr `place`, Abbr `root`,
         vyperStateTheory.evaluation_state_fupdfupds_comp] >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0 (eval_target_place cx (TopLevelNameTarget (nid0,nid1)))
      (es,s0,G0,tn0)
      (\H res ee G tn u. res = INL place /\ ee = observed with gas_obs := [] /\
        G = G0 /\ tn = tn0 /\ u = s0) (\H res ee gt r. F)` by
    (irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >> simp[] >>
     qexistsl_tac [`G0`, `observed`, `INL place`, `s0`, `tn0`] >>
     simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules]) >>
  pure_once_rewrite_tac[eval_append_toplevel_no_recheck] >>
  pure_rewrite_tac[GSYM bind_assoc] >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
    vyperStorageTraceTheory.evaluate_storage_trace_frame,
    vyperStorageTraceTheory.storage_trace_frame_read_result,
    vyperStorageTraceTheory.storage_trace_frame_append_place] >>
  conj_tac >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_place >>
    goal_assum (drule_at Any) >> fs[]) >>
  conj_tac >- metis_tac[gasExemptCertModsTheory.gas_exempt_cert_mods_error_place] >>
  conj_tac >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` mp_tac >>
  disch_then (fn th =>
    irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
    irule_at (Pos hd) th) >>
  qexists_tac `\H res ee G tn u. res = INL place /\ ee = observed with gas_obs := [] /\
        G = G0 /\ tn = tn0 /\ u = s0` >> simp[] >>
  suspend "root_mods"
QED

Resume body_append_storage_word_frag_full[root_mods]:
  rpt strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
  disj1_tac >> qexists_tac `place` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> res = INL place /\ _` kall_tac >>
  qpat_x_assum `res = INL place` SUBST_ALL_TAC >>
  qpat_x_assum `t = s0` SUBST_ALL_TAC >>
  qpat_x_assum `G1 = G0` SUBST_ALL_TAC >>
  qpat_x_assum `tn1 = tn0` SUBST_ALL_TAC >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid s0 /\
     storage_well_formed_on cx mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx mid G0 tn0 s0` by
    (qx_gen_tac `H` >> disch_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       (irule gasOutcomeFullTheory.valid_horizon_append >> qexists_tac `[root]` >>
        gvs[Abbr `observed`]) >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     conj_tac >- simp[stmt_state_rel_start_gas_obs, Abbr `observed`] >>
     conj_tac
     >- (`mid.accounts = es.accounts /\ mid.tStorage = es.tStorage` by simp[Abbr `observed`] >>
         metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends]) >>
     `mid.scopes = es.scopes` by simp[Abbr `observed`] >>
     pure_rewrite_tac[ghost_inv_at_def] >>
     qpat_assum `mid.scopes = es.scopes` SUBST1_TAC >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0`
       (ACCEPT_TAC o REWRITE_RULE [ghost_inv_at_def])) >>
  `storage_vars_rel cenv cx /\ transient_vars_rel cenv cx` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     drule_then ACCEPT_TAC stateRelProjTheory.stmt_state_rel_vars_rels) >>
  drule_all_then assume_tac bodyAppendStorageFactsTheory.append_storage_compiler_location >>
  `body_const_cells_agree mods cx env mid` by
    (`mid.immutables = es.immutables` by simp[Abbr `observed`] >>
     metis_tac[body_const_cells_agree_immutables]) >>
  `expr_body_pre_mods mods cenv cx env e mid` by
    (`expr_sim_inv_mods mods cenv cx env mid` by simp[Abbr `observed`] >>
     irule append_main_rhs_pre >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
     qpat_assum `supported_stmt _ _ _` (irule_at Any) >> simp[]) >>
  suspend "rhs_code_mods"
QED

Resume body_append_storage_word_frag_full[rhs_code_mods]:
  qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC >>
  qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (assume_tac o SRULE [gasShadowTheory.gas_shadow_stmt_def,
       gasShadowTheory.gas_shadow_expr_def]) >>
  `type_memory_bytes cenv elem = 32` by
    metis_tac[entryDecodeStaticPropsTheory.word_type_dec_sizes] >>
  `?vop raw_shadow sm shadow_sm.
     lower_value compile_expr cenv elem e sa = (vop,sm) /\
     lower_value compile_expr (gas_shadow_env T cenv) elem (gas_shadow_expr e) shadow_sa =
       (raw_shadow,shadow_sm) /\
     compile_dynarray_append cenv (Lit (n2w rslot)) vop 1 1 elem
       (lowered_value_type cenv e) cap T (if tr then LocTransient else LocStorage) sm = ((),sb) /\
     ci_mono sm sb /\ ci_mono shadow_sm shadow_sb` by
    (every_drule stmtSimAppendStorageComposeTheory.append_storage_word_code_parts >>
     simp[] >>
     ntac 2 (disch_then (qspecl_then [`tr`,`n2w rslot`] mp_tac) >>
       (impl_tac >- simp[]) >> strip_tac) >>
     rename [`lower_value _ _ _ e sa = (vop,sm)`,
             `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (raw_shadow,shadow_sm)`] >>
     qexistsl_tac [`vop`,`raw_shadow`,`sm`,`shadow_sm`] >> simp[] >>
     metis_tac[ci_mono_compile_dynarray_append,pairTheory.SND]) >>
  `raw_shadow = vop /\ gas_shadow_state sm shadow_sm` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `raw_shadow = vop` SUBST_ALL_TAC >>
  `ci_mono sa sm /\ ci_mono shadow_sa shadow_sm` by
    metis_tac[ci_mono_lower_value_compile_expr,pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa shadow_sm shadow_func` by
    (fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x)` by
    fs[loweringPostsTheory.ret_pc_ok_def] >>
  suspend "rhs_sim_mods"
QED

Resume body_append_storage_word_frag_full[rhs_sim_mods]:
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid` by
    drule_then ACCEPT_TAC bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx elem e mid` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`elem`,`mid`] mp_tac) >>
     simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`vop`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_append_place] >>
  conj_tac >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
    goal_assum (drule_at Any) >> gvs[]) >>
  conj_tac >- metis_tac[gasExemptCertModsTheory.gas_exempt_cert_mods_error_value] >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
    vyperStorageTraceTheory.evaluate_storage_trace_frame,
    vyperStorageTraceTheory.storage_trace_frame_read_result] >>
  qpat_assum `cenv.ce_modules = mods` (fn eq =>
    qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (mp_tac o PURE_REWRITE_RULE [eq])) >>
  disch_then (fn th =>
    irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
    irule_at (Pos hd) th) >>
  qexists_tac `\H res ee G tn t. Q1 H res ee G tn t /\ ~t.vs_halted` >>
  conj_tac >- simp[] >>
  conj_tac >- suspend "rhs_exit_mods" >>
  simp_tac (srw_ss()) [Abbr `Q1`] >> suspend "suffix_mods"
QED

Resume body_append_storage_word_frag_full[rhs_exit_mods]:
  simp[Abbr `R1`] >> rpt gen_tac >>
  rpt (pop_assum kall_tac) >>
  Cases_on `res` >> Cases_on `r` >> simp[exprSimDefsTheory.expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  simp[exprSimDefsTheory.expr_exit_def, stmt_exit_ptr_def, exprSimDefsTheory.halt_exit_def] >>
  all_tac >~ [`Error err`]
  >- (Cases_on `err` >> simp[stmt_exit_ptr_def, exprSimDefsTheory.expr_exit_def,
                              exprSimDefsTheory.halt_exit_def]) >>
  simp[]
QED

Resume body_append_storage_word_frag_full[suffix_mods]:
  rpt strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid'.storage_trace) mid'.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
    (qspec_then `storage_trace_horizon mid'.storage_trace` (drule_then strip_assume_tac)) >>
  disj1_tac >> qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `res = INL v` SUBST_ALL_TAC >>
  rename1 `!tail. bind (eval_expr cx e) (read_result cx)
      (mid with gas_obs := gas_explicit rhsmarks s0.vs_gas_readings ++ tail) =
      (INL v,mid' with gas_obs := tail)` >>
  qabbrev_tac `obs = gas_explicit rhsmarks s0.vs_gas_readings ++ mid'.gas_obs` >>
  `bind (eval_expr cx e) (read_result cx) (mid with gas_obs := obs) = (INL v,mid')` by
    (qpat_assum `!tail. bind _ _ _ = _` (qspec_then `mid'.gas_obs` mp_tac) >>
     simp[Abbr `obs`]) >>
  drule_all_then strip_assume_tac bodySliceCodeSourceModsTheory.slice_read_success_mods >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
       expr_post H ctx func cenv cx e mid sa sm s0 mid' v vop t /\
       ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> gvs[]) >>
  `mid.storage_trace = es.storage_trace ++ [root]` by simp[Abbr `observed`] >>
  `?xs. mid'.storage_trace = mid.storage_trace ++ xs` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) (mid with gas_obs := obs) = _` mp_tac >>
     disch_then (assume_tac) >>
     drule_at Any vyperStorageTraceTheory.storage_trace_frame_prefix >>
     simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
      stmt_state_rel H ctx func cenv cx mid' t /\
      storage_well_formed_on cx mid' (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t /\
      storage_place_observed H (StoragePlace tr (n2w rslot) (ArrayTV tv (Dynamic cap)))` by
    suspend "horizon_mods" >>
  `gas_admissible (append_place cx place v) (stmt_res_ok lctx) mid'` by
    suspend "admissible_mods" >>
  suspend "word_mods"
QED

Resume body_append_storage_word_frag_full[horizon_mods]:
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  qpat_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[vyperStoragePlaceObservedTheory.storage_place_observed_def] >>
  qexistsl_tac [`n2w rslot`,`ArrayTV tv (Dynamic cap)`,`[]`,`0`] >>
  simp[vyperStoragePlaceRegionTheory.storage_subregion_def,wordsTheory.WORD_ADD_0] >>
  irule vyperFiniteStoragePreservationTheory.storage_observations_ok_root >>
  qexistsl_tac [`cx`,`mid'.storage_trace`] >>
  simp[Abbr `root`,listTheory.MEM_APPEND] >>
  gvs[vyperStorageFootprintTheory.valid_horizon_def]
QED
Resume body_append_storage_word_frag_full[admissible_mods]:
  qpat_assum `gas_admissible (eval_stmt _ _) _ es`
    (mp_tac o REWRITE_RULE [eval_append_toplevel_no_recheck]) >>
  qpat_assum `!tail. eval_target_place _ _ (es with gas_obs := tail) = _` mp_tac >>
  qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _` mp_tac >>
  qpat_assum `mid = observed with gas_obs := []` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
  qpat_x_assum `gas_admissible _ _ _` mp_tac >>
  simp[gasContextTheory.gas_admissible_def] >> strip_tac >>
  qx_gen_tac `gs` >> rpt gen_tac >> disch_tac >>
  qpat_assum `!gs res ee. _ ==> stmt_res_ok lctx res`
    (qspec_then `gas_explicit rhsmarks s0.vs_gas_readings ++ gs` mp_tac) >>
  simp[GSYM bind_assoc, Once bind_def, vyperStateTheory.evaluation_state_fupdfupds_comp] >>
  simp[Once bind_def, SF ETA_ss] >>
  qpat_x_assum `mid = observed with gas_obs := []` SUBST_ALL_TAC >>
  fs[vyperStateTheory.evaluation_state_fupdfupds_comp] >>
  qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
    (qspec_then `gs` (fn replay => simp[replay]))
QED
Resume body_append_storage_word_frag_full[word_mods]:
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_sim_inv_mods mods cenv cx env es`
       (mp_tac o MATCH_MP exprBodyPrePropsTheory.expr_sim_inv_mods_env) >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `value_has_type tv v` by
    (qpat_assum `value_runtime_typed env (expr_type e) v`
       (strip_assume_tac o REWRITE_RULE [vyperTypeExprSoundnessTheory.value_runtime_typed_def]) >>
     qpat_assum `evaluate_type env.type_defs (expr_type e) = SOME _` mp_tac >>
     qpat_assum `expr_type e = elem` (fn ty =>
       qpat_assum `env.type_defs = get_tenv cx` (fn tenv =>
         qpat_assum `evaluate_type (get_tenv cx) elem = SOME tv` (fn ev =>
           rewrite_tac [ty,tenv,ev,optionTheory.SOME_11]))) >>
     strip_tac >> gvs[]) >>
  `type_slot_size tv = 1` by
    (irule exprSimUnwrapTheory.word_type_slot_size >>
     qexistsl_tac [`elem`,`get_tenv cx`] >> simp[]) >>
  `cap < dimword (:256)` by
    (qpat_assum `type_slot_size (ArrayTV tv (Dynamic cap)) < _` mp_tac >>
     qpat_assum `type_slot_size tv = 1` (fn th =>
       rewrite_tac[vyperValueTheory.type_slot_size_def,th,arithmeticTheory.MULT_RIGHT_1]) >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  `is_word_type (expr_type e)` by simp[] >>
  `evaluate_type (get_tenv cx) (expr_type e) = SOME tv` by simp[] >>
  `eval_operand vop t = SOME (typed_val_to_w256 tv v)` by
    (drule_all exprSimPrecompilesTheory.expr_post_typed_stack_operand >> simp[]) >>
  `op_taint tn1 vop = {}` by
    (qpat_assum `ptr_val_ok cx _ v vop G1 tn1 t`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def])) >>
  `!x. vop = Var x ==> not_fresh_at sm x` by
    (drule_all bodySliceCodeSourceModsTheory.slice_lower_word_shape_mods >> simp[]) >>
  suspend "word_frame_mods"
QED
Resume body_append_storage_word_frag_full[word_frame_mods]:
  `mid.scopes = es.scopes` by simp[Abbr `observed`] >>
  `alloca_frame cenv es sa s0 cenv mid' t` by
    (`alloca_frame cenv mid sa s0 cenv mid' t` by
       (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.expr_post_alloca_frame) >>
        conj_tac >- (first_assum (ACCEPT_TAC o SYM)) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`storage_trace_horizon mid'.storage_trace`,`ctx`,`cx`,`e`,`func`,`vop`,`sm`,`v`] >>
        reverse conj_tac >- first_assum ACCEPT_TAC >>
        qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
          (qspec_then `storage_trace_horizon mid'.storage_trace` mp_tac) >>
        (impl_tac >- (irule gasOutcomeFullTheory.valid_horizon_append >>
         rename1 `mid'.storage_trace = mid.storage_trace ++ suffix` >>
         qexists_tac `suffix` >>
         qpat_assum `mid'.storage_trace = _` (fn th => pure_rewrite_tac [GSYM th]) >>
         first_assum ACCEPT_TAC)) >> simp[]) >>
     qpat_assum `alloca_frame cenv mid sa s0 cenv mid' t` mp_tac >>
     qpat_assum `mid.scopes = es.scopes` (fn th =>
       rewrite_tac[stmtSimDefsTheory.alloca_frame_def,th])) >>
  qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
  qpat_assum `ci_mono sa sm`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ci_mono_def]) >>
  `return_buf_frame d cenv sm t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[]) >>
  qpat_assum `ghost_kept_at lo cenv mid sa G0 tn0 s0 G1 tn1`
    (fn th => qpat_assum `mid.scopes = es.scopes` (fn s_eq =>
      map_every assume_tac (CONJUNCTS (REWRITE_RULE [ghost_kept_at_def,s_eq] th)))) >>
  suspend "word_landing_mods"
QED
Resume body_append_storage_word_frag_full[word_landing_mods]:
  qunabbrev_tac `place` >>
  qpat_assum `cenv.ce_modules = mods` (SUBST1_TAC o SYM) >>
  irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`) bodyAppendReceiverFramesTheory.append_nested_storage_cont_framed >>
  qpat_assum `compile_dynarray_append cenv (Lit _) vop 1 1 _ _ _ _ _ sm = _`
    (irule_at Any) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  simp[venomStateTheory.eval_operand_def] >>
  qexistsl_tac [`tops`,`tn0`,`sa`,`s0`,`mods`,`lctx`,`exps`,`env`,`d`,`RetQ`,`G0`] >>
  simp[Once ptrDisciplineTheory.op_taint_def] >>
  rpt gen_tac >> disch_then (qx_choose_then `cf` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `cf` >> simp[] >>
  conj_tac >- (drule bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >> simp[]) >>
  conj_tac >- (irule stmtSimDefsTheory.alloca_frame_trans >>
    goal_assum (drule_at Any) >> simp[]) >>
  conj_tac >-
    (rpt strip_tac >>
     qpat_assum `!aid off sz i. _ /\ _ /\ _ /\ _ /\ _ /\ i IN tn1.t_mem ==> _` irule >>
     conj_tac >- (qexistsl_tac [`aid`,`off`,`sz`] >> simp[] >> first_assum ACCEPT_TAC) >>
     fs[pred_setTheory.SUBSET_DEF]) >>
  irule ctor_immutable_kept_accesses_mono >>
  qexists_tac `expr_accesses cenv.ce_modules e ++ []` >>
  conj_tac >-
    (qpat_assum `cenv.ce_modules = mods` (PURE_REWRITE_TAC o single) >>
     POP_ASSUM_LIST kall_tac >>
     simp[stmts_accesses_def,expr_accesses_def,reached_functions_def,
          accesses_stmt_def,int_calls_stmt_def,MEM_FLAT,MEM_MAP,MEM_APPEND] >>
     metis_tac[]) >>
  irule ctor_immutable_kept_append >> qexistsl_tac [`t`,`tn1`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
Finalise body_append_storage_word_frag_full

Theorem append_storage_replay_suffix_mono[local]:
  compile_alloc_buffer n sm = (tmp,sc) /\ unwrap_value cenv vv sc = (arg,su) /\
  compile_store_memory cenv arg tmp.buf_operand elem sty su = ((),sd) /\
  compile_dynarray_append cenv bop tmp.buf_operand 1 stride elem elem cap F loc sd = ((),sf) ==>
  ci_mono sm sf
Proof
  strip_tac >>
  `ci_mono sm sc /\ ci_mono sc su /\ ci_mono su sd /\ ci_mono sd sf` by
    metis_tac[ci_mono_compile_alloc_buffer,ci_mono_unwrap_value,
      ci_mono_compile_store_memory,ci_mono_compile_dynarray_append,pairTheory.SND] >>
  irule ci_mono_trans >> qexists_tac `sc` >> simp[] >>
  irule ci_mono_trans >> qexists_tac `su` >> simp[] >>
  irule ci_mono_trans >> qexists_tac `sd` >> simp[]
QED

Theorem body_append_storage_aggregate_frag_full:
  !cx nid e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv
    env env' ret_ty lctx RetQ es elem cap.
  (!s p t. eval_target_place cx (TopLevelNameTarget nid) s = (INL p,t) ==>
     body_expr_full_ok_mods mods exps cx e) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Append (TopLevelNameTarget nid) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append (TopLevelNameTarget nid) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Append (TopLevelNameTarget nid) e) = SOME env' /\
  type_place_target env (TopLevelNameTarget nid) = SOME (Type (ArrayT elem (Dynamic cap))) /\
  ~is_word_type elem /\
  stmt_exprs_ok cenv (Append (TopLevelNameTarget nid) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (TopLevelNameTarget nid) e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (Append (TopLevelNameTarget nid) e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (Append (TopLevelNameTarget nid) e)) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Append (TopLevelNameTarget nid) e]) (stmt_env cenv lctx ret_ty (Append (TopLevelNameTarget nid) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Append (TopLevelNameTarget nid) e)))
    (eval_stmt cx (Append (TopLevelNameTarget nid) e)) es
Proof
  rpt gen_tac >> strip_tac >>
  PairCases_on `nid` >>
  drule_all_then (qx_choosel_then [`target_tops`,`tr`,`rslot`,`tv`] strip_assume_tac)
    append_linked_storage_target >>
  drule_all_then strip_assume_tac append_linked_storage_geometry >>
  drule_all_then strip_assume_tac bodyAppendStorageFactsTheory.append_storage_target_eval >>
  qpat_assum `!st. eval_target_place cx (TopLevelNameTarget (nid0,nid1)) st = _`
    (qspec_then `es` assume_tac) >>
  `body_expr_full_ok_mods mods exps cx e` by metis_tac[] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule append_main_rhs_pre >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
     qpat_assum `supported_stmt _ _ _` (irule_at Any) >> simp[]) >>
  `type_widens_to env.type_defs (expr_type e) elem` by
    (drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >> gvs[]) >>
  `cenv.ce_modules = mods` by metis_tac[bodyInvCodePropsTheory.contract_inv_cenv_modules] >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists_tac `[(NONE,cx_tops cx)]` >>
  rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  suspend "compose"
QED

Resume body_append_storage_aggregate_frag_full[compose]:
  `cenv' = cenv` by
    (drule_all_then (assume_tac o cj 1) stmtSimAppendResolvedTheory.append_resolved_target_prefix >> simp[]) >>
  irule (BETA_RULE (Q.INST [`post` |->
    `\t tn. ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append (TopLevelNameTarget (nid0,nid1)) e])
       cenv cx s0 tn0 t tn`] bodyAppendReceiverFramesTheory.append_return_buf_sep)) >> asm_simp_tac bool_ss [] >>
  irule gas_outcome_full_initial_domain >>
  conj_tac >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `eval_target_place cx _ es = (INL place, observed)` >>
  `!tail. eval_target_place cx (TopLevelNameTarget (nid0,nid1))
      (es with gas_obs := tail) = (INL place, observed with gas_obs := tail)` by
    simp[Abbr `observed`, Abbr `place`, vyperStateTheory.evaluation_state_fupdfupds_comp] >>
  `gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (cx_tops cx) cx st0 (eval_target_place cx (TopLevelNameTarget (nid0,nid1)))
      (es,s0,G0,tn0)
      (\H res ee G tn u. res = INL place /\ ee = observed with gas_obs := [] /\
        G = G0 /\ tn = tn0 /\ u = s0) (\H res ee gt r. F)` by
    (irule gas_outcome_full_pure >> simp[] >>
     qexistsl_tac [`G0`, `observed`, `INL place`, `s0`, `tn0`] >>
     simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules]) >>
  pure_once_rewrite_tac[eval_append_toplevel_no_recheck] >>
  pure_rewrite_tac[GSYM bind_assoc] >>
  irule gas_outcome_full_bind_all >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
    vyperStorageTraceTheory.evaluate_storage_trace_frame,
    vyperStorageTraceTheory.storage_trace_frame_read_result,
    vyperStorageTraceTheory.storage_trace_frame_append_place] >>
  conj_tac >- (rpt strip_tac >> irule gasExemptCertTheory.gas_exempt_cert_bind_place >>
    goal_assum (drule_at Any) >> fs[]) >>
  conj_tac >- metis_tac[gasExemptCertTheory.gas_exempt_cert_error_place] >>
  conj_tac >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  qpat_x_assum `gas_outcome_full F _ _ _ _ _ _ _ _` mp_tac >>
  disch_then (fn th =>
    irule_at (Pos last) gasOutcomeFullComposeTheory.gas_outcome_full_post_source >>
    irule_at (Pos hd) th) >>
  qexists_tac `\H res ee G tn u. res = INL place /\ ee = observed with gas_obs := [] /\
        G = G0 /\ tn = tn0 /\ u = s0` >> simp[] >>
  suspend "after_root"
QED

Resume body_append_storage_aggregate_frag_full[after_root]:
  rpt strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  disj1_tac >> qexists_tac `place` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `!tail. INL place = res /\ _` kall_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> res = INL place /\ _` kall_tac >>
  qpat_x_assum `res = INL place` kall_tac >>
  qpat_x_assum `t = s0` SUBST_ALL_TAC >>
  qpat_x_assum `G1 = G0` SUBST_ALL_TAC >>
  qpat_x_assum `tn1 = tn0` SUBST_ALL_TAC >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid s0 /\
     storage_well_formed_on cx mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx mid G0 tn0 s0` by
    (gen_tac >> disch_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       (irule gasOutcomeFullTheory.valid_horizon_append >>
        qexists_tac `[StorageRoot tr rslot (ArrayTV tv (Dynamic cap))]` >>
        qpat_assum `mid = observed with gas_obs := []` (fn eq =>
          qpat_assum `valid_horizon cx st0 H mid.storage_trace`
            (mp_tac o REWRITE_RULE [eq])) >> simp[Abbr `observed`]) >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     `mid.accounts = es.accounts /\ mid.tStorage = es.tStorage` by
       simp[Abbr `observed`] >>
     conj_tac >- simp[stmt_state_rel_start_gas_obs, Abbr `observed`] >>
     conj_tac >- metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends] >>
     `mid.scopes = es.scopes` by simp[Abbr `observed`] >>
     pure_rewrite_tac[ghost_inv_at_def] >>
     qpat_assum `mid.scopes = es.scopes` SUBST1_TAC >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0`
       (ACCEPT_TAC o REWRITE_RULE [ghost_inv_at_def])) >>
  `storage_vars_rel cenv cx /\ transient_vars_rel cenv cx` by
    metis_tac[stateRelProjTheory.stmt_state_rel_vars_rels] >>
  drule_all_then assume_tac bodyAppendStorageFactsTheory.append_storage_compiler_location >>
  `body_const_cells_agree mods cx env mid` by
    (`mid.immutables = es.immutables` by simp[Abbr `observed`] >>
     metis_tac[body_const_cells_agree_immutables]) >>
  `expr_body_pre_mods mods cenv cx env e mid` by
    (qpat_assum `expr_body_pre_mods mods cenv cx env e es`
       (mp_tac o REWRITE_RULE [exprSimHypsDefsTheory.expr_body_pre_mods_def]) >>
     simp[Abbr `observed`,exprSimHypsDefsTheory.expr_body_pre_mods_def]) >>
  suspend "rhs_code"
QED

Resume body_append_storage_aggregate_frag_full[rhs_code]:
  qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC >>
  qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (assume_tac o SRULE [gasShadowTheory.gas_shadow_stmt_def,
       gasShadowTheory.gas_shadow_expr_def]) >>
  `?vop raw_shadow sm shadow_sm vv sv tmp sc arg su sd.
     lower_value compile_expr cenv elem e sa = (vop,sm) /\
     lower_value compile_expr (gas_shadow_env T cenv) elem (gas_shadow_expr e) shadow_sa = (raw_shadow,shadow_sm) /\
     compile_expr cenv elem e sa = (vv,sv) /\ unwrap_value cenv vv sv = (vop,sm) /\
     compile_alloc_buffer (type_memory_size tv) sm = (tmp,sc) /\
     unwrap_value cenv vv sc = (arg,su) /\
     compile_store_memory cenv arg tmp.buf_operand elem (lowered_value_type cenv e) su = ((),sd) /\
     compile_dynarray_append cenv (Lit (n2w rslot)) tmp.buf_operand 1
       ((type_memory_size tv + 31) DIV 32) elem elem cap F
       (if tr then LocTransient else LocStorage) sd = ((),sb) /\
     ci_mono sm sb /\ ci_mono shadow_sm shadow_sb` by
    (every_drule stmtSimAppendStorageComposeTheory.append_storage_copy_code_parts >>
     simp[] >>
     ntac 2 (disch_then (qspecl_then [`tr`,`n2w rslot`] mp_tac) >>
       (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac) >>
     rename [`lower_value _ _ _ e sa = (vop,sm)`,
             `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (raw_shadow,shadow_sm)`,
             `compile_expr cenv elem e sa = (vv,sv)`,
             `compile_alloc_buffer _ sm = (tmp,sc)`,
             `unwrap_value cenv vv sc = (arg,su)`,
             `compile_store_memory _ arg _ _ _ su = ((),sd)`] >>
     qexistsl_tac [`vop`,`raw_shadow`,`sm`,`shadow_sm`,`vv`,`sv`,`tmp`,`sc`,`arg`,`su`,`sd`] >> simp[] >>
     conj_tac
     >- (irule append_storage_replay_suffix_mono >>
         qpat_assum `compile_alloc_buffer _ sm = _` (irule_at Any) >>
         qpat_assum `compile_dynarray_append cenv _ _ _ _ _ _ _ _ _ _ = ((),sb)` (irule_at Any) >>
         qpat_assum `unwrap_value cenv _ sc = _` (irule_at Any) >>
         qexists_tac `lowered_value_type cenv e` >> first_assum ACCEPT_TAC) >>
     irule append_storage_replay_suffix_mono >>
     qpat_assum `compile_alloc_buffer _ shadow_sm = _` (irule_at Any) >>
     qpat_assum `compile_dynarray_append cenv _ _ _ _ _ _ _ _ _ _ = ((),shadow_sb)` (irule_at Any) >>
     qpat_assum `unwrap_value cenv _ sc'' = _` (irule_at Any) >>
     qexists_tac `lowered_value_type cenv e` >> first_assum ACCEPT_TAC) >>
  `raw_shadow = vop /\ gas_shadow_state sm shadow_sm` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `raw_shadow = vop` SUBST_ALL_TAC >>
  `ci_mono sa sm /\ ci_mono shadow_sa shadow_sm` by
    metis_tac[ci_mono_lower_value_compile_expr,pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa shadow_sm shadow_func` by
    (fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sa x)` by fs[loweringPostsTheory.ret_pc_ok_def] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid` by
    drule_then ACCEPT_TAC bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
  bodyAppendProofLib.append_rhs_run_tac `sa` `shadow_sa` `s0` `G0` `tn0` >>
  suspend "rhs_bind"
QED

Resume body_append_storage_aggregate_frag_full[rhs_bind]:
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules) >>
  disch_then (qspec_then `[(NONE,cx_tops cx)]` mp_tac) >>
  rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full F _ _ _ _ _ _ Q1 R1` >>
  irule gas_outcome_full_bind_all >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_append_place] >>
  conj_tac >- (rpt strip_tac >> irule gasExemptCertTheory.gas_exempt_cert_bind_value >>
    goal_assum (drule_at Any) >> gvs[]) >>
  conj_tac >- metis_tac[gasExemptCertTheory.gas_exempt_cert_error_value] >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
    vyperStorageTraceTheory.evaluate_storage_trace_frame,
    vyperStorageTraceTheory.storage_trace_frame_read_result] >>
  qpat_x_assum `gas_outcome_full F _ _ _ _ _ _ _ _` mp_tac >>
  disch_then (fn th =>
    irule_at (Pos last) gasOutcomeFullComposeTheory.gas_outcome_full_post_source >>
    irule_at (Pos hd) th) >>
  qexists_tac `\H res ee G tn t. Q1 H res ee G tn t /\ ~t.vs_halted` >>
  conj_tac >- simp[] >>
  conj_tac >- suspend "rhs_exit" >>
  simp_tac (srw_ss()) [Abbr `Q1`] >> suspend "suffix"
QED

Resume body_append_storage_aggregate_frag_full[rhs_exit]:
  simp[Abbr `R1`] >> rpt gen_tac >>
  rpt (pop_assum kall_tac) >>
  Cases_on `res` >> Cases_on `r` >> simp[exprSimDefsTheory.expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  simp[exprSimDefsTheory.expr_exit_def, stmt_exit_ptr_def, exprSimDefsTheory.halt_exit_def] >>
  all_tac >~ [`Error err`]
  >- (Cases_on `err` >> simp[stmt_exit_ptr_def, exprSimDefsTheory.expr_exit_def,
                              exprSimDefsTheory.halt_exit_def]) >>
  simp[]
QED

Resume body_append_storage_aggregate_frag_full[suffix]:
  rpt strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon mid'.storage_trace` >>
  `valid_horizon cx st0 H0 mid'.storage_trace` by
    fs[Abbr `H0`,vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
    (qspec_then `H0` (drule_then (CONJUNCTS_THEN2
      (qx_choose_then `v` (map_every assume_tac o CONJUNCTS)) assume_tac))) >>
  disj1_tac >> qexists_tac `v` >> conj_tac >- first_assum ACCEPT_TAC >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
       expr_post H ctx func cenv cx e mid sa sm s0 mid' v vop t /\
       ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> gvs[]) >>
  qabbrev_tac `gas_in = mid with gas_obs := gas_explicit marks s0.vs_gas_readings ++ mid'.gas_obs` >>
  `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,mid')` by
    (qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
       (qspec_then `mid'.gas_obs` mp_tac) >> simp[Abbr `gas_in`]) >>
  `expr_body_pre_mods mods cenv cx env e gas_in` by
    simp[Abbr `gas_in`,exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_post H0 ctx func cenv cx e gas_in sa sm s0 mid' v vop t` by
    simp[Abbr `gas_in`,exprSimExtract32PostTheory.extract32_expr_post_start_gas_obs] >>
  `?xs. mid'.storage_trace = mid.storage_trace ++ xs` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = _` mp_tac >>
     qpat_x_assum `Abbrev (gas_in = _)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[markerTheory.Abbrev_def] >>
     rpt strip_tac >>
     drule_at Any vyperStorageTraceTheory.storage_trace_frame_prefix >>
     simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
       MEM (tr,n2w rslot,ArrayTV tv (Dynamic cap)) (FST H)` by
    (rpt gen_tac >> disch_tac >>
     irule vyperFiniteStoragePreservationTheory.storage_observations_ok_root >>
     qpat_x_assum `valid_horizon cx st0 H mid'.storage_trace` mp_tac >>
     simp[vyperStorageFootprintTheory.valid_horizon_def,Abbr `observed`,listTheory.MEM_APPEND] >>
     strip_tac >>
     qexistsl_tac [`cx`,`(es.storage_trace ++ [StorageRoot tr rslot (ArrayTV tv (Dynamic cap))]) ++ xs`] >>
     simp[listTheory.MEM_APPEND]) >>
  `mid.scopes = es.scopes` by simp[Abbr `observed`] >>
  suspend "suffix_input"
QED

Resume body_append_storage_aggregate_frag_full[suffix_input]:
  `0 < type_memory_size tv` by simp[valueEncodingPropsTheory.type_memory_size_slots] >>
  `valid_horizon cx st0 H0 mid.storage_trace` by
    (irule gasOutcomeFullTheory.valid_horizon_append >> qexists_tac `xs` >> metis_tac[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `H0` (drule_then strip_assume_tac)) >>
  `MAP FDOM mid'.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = _`
       (mp_tac o MATCH_MP (REWRITE_RULE [ETA_AX]
         exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom)) >>
     simp[Abbr `gas_in`]) >>
  `alloca_frame cenv es sa s0 cenv mid' t` by
    (`alloca_frame cenv mid sa s0 cenv mid' t` by
       (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.expr_post_alloca_frame) >>
        conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`H0`,`ctx`,`cx`,`e`,`func`,`vop`,`sm`,`v`] >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `alloca_frame cenv mid sa s0 cenv mid' t` mp_tac >>
     qpat_assum `mid.scopes = es.scopes` (fn th =>
       rewrite_tac[stmtSimDefsTheory.alloca_frame_def,th])) >>
  qpat_assum `expr_post H0 _ _ _ _ _ mid sa _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
  qpat_assum `ci_mono sa sm`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ci_mono_def]) >>
  `return_buf_frame d cenv sm t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[]) >>
  qpat_assum `ghost_kept_at lo cenv mid sa G0 tn0 s0 G1 tn1`
    (fn th => qpat_assum `mid.scopes = es.scopes` (fn s_eq =>
       map_every assume_tac (CONJUNCTS (REWRITE_RULE [ghost_kept_at_def,s_eq] th)))) >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid' t /\
       storage_well_formed_on cx mid' (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t /\
       storage_place_observed H (StoragePlace tr (n2w rslot) (ArrayTV tv (Dynamic cap)))` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     qpat_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
     qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> MEM _ (FST H)`
       (qspec_then `H` (drule_then assume_tac)) >>
     simp[vyperStoragePlaceObservedTheory.storage_place_observed_def] >>
     qexistsl_tac [`n2w rslot`,`ArrayTV tv (Dynamic cap)`,`[]`,`0`] >>
     simp[vyperStoragePlaceRegionTheory.storage_subregion_def,wordsTheory.WORD_ADD_0]) >>
  simp[Abbr `place`] >>
  suspend "suffix_compile"
QED

Resume body_append_storage_aggregate_frag_full[suffix_compile]:
  `(type_memory_size tv + 31) DIV 32 = type_slot_size tv` by
    simp[valueEncodingPropsTheory.type_memory_size_slots,arithmeticTheory.ADD_DIV_RWT] >>
  `well_formed_type_value tv` by
    (qpat_assum `evaluate_type (get_tenv cx) elem = SOME tv`
       (ACCEPT_TAC o MATCH_MP vyperTypeValuesTheory.evaluate_type_well_formed_type_value)) >>
  drule bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >> strip_tac >>
  drule internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >> strip_tac >>
  `local_ptrs_reserved cenv sm` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
     qexists_tac `sa` >> simp[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[] >> goal_assum (drule_at Any)) >>
  `type_memory_bytes cenv elem < 2 ** 64` by
    (qpat_assum `cenv.ce_hashmap_info _ = NONE` (fn no_map =>
       qpat_assum `cenv.ce_module_var_type _ = SOME (ArrayT elem _)` (fn ty =>
         qpat_assum `~is_word_type elem` (fn nonword =>
           qpat_assum `stmt_exprs_ok cenv (Append (TopLevelNameTarget _) e)`
             (strip_assume_tac o SRULE [stmt_exprs_ok_def,
               allocLimitsTheory.alloc_limits_stmt_def,
               allocLimitsTheory.target_place_type_def,no_map,ty,nonword])))) >>
     simp[]) >>
  `type_memory_size tv + 64 < dimword (:256)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `type_memory_bytes cenv elem < 2 ** 64`
         (mp_tac o PURE_REWRITE_RULE [size])) >>
     simp[NoAsms,wordsTheory.dimword_def] >> decide_tac) >>
  `ci_mono sa rhs_cut /\ ci_mono rhs_cut sm /\ ci_mono sd sb` by
    metis_tac[cj 1 ci_mono_compile_expr_sa,pairTheory.SND,ci_mono_unwrap_value,
      ci_mono_compile_dynarray_append] >>
  `ci_mono sm sd` by
    (`ci_mono sm sc /\ ci_mono sc su /\ ci_mono su sd` by
       metis_tac[ci_mono_compile_alloc_buffer,ci_mono_unwrap_value,
                  ci_mono_compile_store_memory,pairTheory.SND] >>
     metis_tac[ci_mono_trans]) >>
  `fn_has_code sm sd func` by
    (`cs_extends sm sd /\ cs_extends sd sb` by fs[ci_mono_def] >>
     metis_tac[fragExecTheory.fn_has_code_split]) >>
  suspend "replay_inputs"
QED

Resume body_append_storage_aggregate_frag_full[replay_inputs]:
  `~is_word_type (expr_type e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  `~is_word_type (post_value_type cenv e)` by
    (drule_all (SRULE [SF ETA_ss] bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_mods) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
       type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
       type_memory_size rt < 2**64` by
    (rpt strip_tac >> qpat_assum `!tvt. _ /\ ~is_word_type (post_value_type cenv e) ==> _`
       (qspec_then `rt` mp_tac) >> simp[]) >>
  qpat_assum `~is_word_type (post_value_type cenv e) ==> ?raw. _`
    (drule_then (qx_choose_then `raw` (map_every assume_tac o CONJUNCTS))) >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
       vv_post H ctx func cenv cx e gas_in sa rhs_cut s0 mid' raw rhs_vv t /\
       ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t` by suspend "replay_horizon" >>
  `MAP FDOM gas_in.scopes = MAP FDOM mid'.scopes` by simp[Abbr `gas_in`] >>
  suspend "replay"
QED

Resume body_append_storage_aggregate_frag_full[replay_horizon]:
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
    (qspec_then `H` (drule_then (CONJUNCTS_THEN2
      (qx_choose_then `v'` (map_every assume_tac o CONJUNCTS)) assume_tac))) >>
  conj_tac >-
    (simp[Abbr `gas_in`,exprSimPropsTheory.vv_post_initial_gas, IgnAsm `mid = _`] >>
     qpat_assum `~is_word_type (post_value_type cenv e) ==> ?raw. _`
       (drule_then (qx_choose_then `raw'` (map_every assume_tac o CONJUNCTS))) >>
     match_mp_tac (Q.INST [`H0` |-> `H0`, `tv'` |-> `raw'`]
       (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
         exprSimVVFrameTheory.vv_post_change_horizon)) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `res = INL v` (fn th => fs[th])
QED

Resume body_append_storage_aggregate_frag_full[replay]:
  `?staged stage_root baseN Gs ts.
    (!H. valid_horizon cx st0 H mid'.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (t,G1,tn1) [] (OK staged,Gs,ts)) /\
    (!H. valid_horizon cx st0 H mid'.storage_trace ==>
      stmt_state_rel H ctx func cenv cx mid' staged /\ storage_well_formed_on cx mid' (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx mid' Gs ts staged) /\
    ~staged.vs_halted /\ staged.vs_current_bb = sd.cs_current_bb /\
    staged.vs_inst_idx = LENGTH sd.cs_current_insts /\
    tmp.buf_operand = Var stage_root /\ not_fresh_at sd stage_root /\
    lookup_var stage_root staged = SOME (n2w baseN) /\
    ptr_covers Gs ts stage_root staged (type_memory_size tv) /\ op_taint ts tmp.buf_operand = {} /\
    FLOOKUP staged.vs_allocas sm.cs_next_id = SOME (baseN,type_memory_size tv) /\ lo <= baseN /\
    baseN + type_memory_size tv < dimword (:256) /\
    baseN + type_memory_size tv <= staged.vs_alloca_next /\
    (!name a len. local_region cenv mid'.scopes staged name a len ==>
      regions_disjoint baseN (type_memory_size tv) a len) /\
    (!mem. mem_agree_outside ts.t_mem staged.vs_memory mem ==> val_in_memory tv v baseN mem) /\
    value_has_type tv v /\ val_wf tv v /\ allocas_from lo staged /\ lo <= staged.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp staged) /\
    (!aid ent. FLOOKUP t.vs_allocas aid = SOME ent ==> FLOOKUP staged.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sm x ==> not_fresh_at sd x /\ lookup_var x staged = lookup_var x t /\
      FLOOKUP Gs x = FLOOKUP G1 x /\ op_taint ts (Var x) = op_taint tn1 (Var x)) /\
    t.vs_alloca_next <= staged.vs_alloca_next /\ alloca_history func staged /\
    alloca_frame cenv mid' sm t cenv mid' staged /\ ghost_kept_at lo cenv mid' sm G1 tn1 t Gs ts /\
    ctor_immutable_kept lo [] cenv cx t tn1 staged ts /\
    ci_mono sm sd /\ EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sd) /\
    ghost_sites_placed ctx Gs staged /\
    (return_buf_frame d cenv sm t ==> return_buf_frame d cenv sd staged) /\
    (ret_pc_ok cenv sm t ==> ret_pc_ok cenv sd staged)` by
    (irule bodyAppendStageReplayTheory.append_aggregate_stage_replay_ready >>
     qpat_assum `compile_alloc_buffer _ sm = (tmp,sc)` (irule_at Any) >>
     qpat_assum `compile_store_memory _ arg _ _ _ su = ((),sd)` (irule_at Any) >>
     qpat_assum `unwrap_value cenv rhs_vv sc = (arg,su)` (irule_at Any) >>
     qpat_assum `compile_expr cenv elem e sa = (rhs_vv,rhs_cut)` (irule_at Any) >>
     qpat_assum `read_result cx raw mid' = (INL v,mid')` (irule_at Any) >>
     qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,mid')` (irule_at Any) >>
     suspend "replay_premises") >>
  suspend "suffix_cont"
QED

Resume body_append_storage_aggregate_frag_full[replay_premises]:
  qexistsl_tac [`sm`,`s0`,`vop`,`mods`,`exps`,`env`] >>
  simp[SF CONJ_ss, IgnAsm `mid = _`, IgnAsm `mid'.storage_trace = _`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  drule_all (SRULE [SF ETA_ss] bodyAppendStageReadTheory.append_aggregate_input) >>
  disch_then (qx_choosel_then [`stv`,`src`,`sw`] strip_assume_tac) >>
  qexistsl_tac [`stv`,`src`,`sw`,`sa`] >> simp[] >>
  qpat_assum `expr_val_at _ _ (lowered_value_type _ _) _ _ _ _ vop _`
    (mp_tac o REWRITE_RULE []) >> simp[]
  >> (metisTools.METIS_TAC [])
QED

Resume body_append_storage_aggregate_frag_full[suffix_cont]:
  `value_no_inf tv v` by
    (`val_in_memory tv v baseN staged.vs_memory` by
       (first_assum irule >> simp[mem_agree_outside_def]) >>
     drule_all_then ACCEPT_TAC valueInfMemoryTheory.evaluated_typed_memory_no_inf) >>
  `?writes. encode_value tv v = SOME writes` by
    (rewrite_tac[GSYM optionTheory.IS_SOME_EXISTS] >>
     irule (cj 1 vyperTypingTheory.value_has_type_equiv) >> simp[]) >>
  irule gasOutcomeFullTheory.gas_outcome_full_post_mono >>
  qspec_then
    `\m. !aid off sz i. FLOOKUP t.vs_allocas aid = SOME (off,sz) /\
       aid < sm.cs_next_id /\
       (!n b len. local_region cenv mid'.scopes t n b len ==>
         off + sz <= b \/ b + len <= off) /\
       off <= i /\ i < off + sz /\ i IN m ==> i IN tn1.t_mem`
    (irule_at (Pat `gas_outcome_full F _ _ _ _ _ _ _ _`) o BETA_RULE)
    bodyAppendSlotTailTheory.append_storage_aggregate_cont_with_mem_frame >>
  qpat_assum `contract_inv _ _ ctx cenv cx` (irule_at Any) >>
  qpat_assum `(type_memory_size tv + 31) DIV 32 = type_slot_size tv` (fn stride =>
    qpat_assum `compile_dynarray_append cenv (Lit _) _ 1 _ elem elem _ F _ sd = ((),sb)`
      (irule_at Any o PURE_REWRITE_RULE [stride])) >>
  qpat_assum `encode_value tv v = SOME writes` (irule_at Any) >>
  qexistsl_tac [`ts`,`tn1`,`t`,`staged`,`sm`,`sm`,`stage_root`,`mid'`,
                `lctx`,`d`,`cenv`,`baseN`,`RetQ`,`Gs`] >>
  BETA_TAC >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  suspend "slot_tail_inputs"
QED

Resume body_append_storage_aggregate_frag_full[slot_tail_inputs]:
  conj_tac >- simp[venomStateTheory.eval_operand_def] >>
  conj_tac >- simp[ptrDisciplineTheory.op_taint_def] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H mid'.storage_trace ==>
        stmt_state_rel H ctx func cenv cx mid' staged /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> simp[]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `ghost_kept_at lo cenv mid' sm G1 tn1 t Gs ts`
       (ACCEPT_TAC o cj 2 o REWRITE_RULE [ghost_kept_at_def])) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "suffix_post_start" >>
  rpt strip_tac >> metis_tac[]
QED

Resume body_append_storage_aggregate_frag_full[suffix_post_start]:
  rpt gen_tac >> disch_then (qx_choose_then `cenvf` strip_assume_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
    (qpat_assum `stmt_state_rel H ctx func cenvf cx ee t'`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `s0.vs_alloca_next <= t'.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= t.vs_alloca_next` mp_tac >>
     qpat_assum `t.vs_alloca_next <= t'.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  qexists_tac `cenvf` >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  suspend "suffix_post"
QED

Resume body_append_storage_aggregate_frag_full[suffix_post]:
  `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  conj_tac >-
    (map_every qx_gen_tac [`x`,`w`] >> strip_tac >>
     qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> _`
       (qspecl_then [`x`,`w`] mp_tac) >>
     qpat_assum `!x. not_fresh_at sm x ==> lookup_var x t' = _ /\ _`
       (qspec_then `x` mp_tac) >> simp[]) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _`
       (drule_then assume_tac) >>
     qpat_assum `!aid b. FLOOKUP t.vs_allocas aid = SOME b ==> FLOOKUP t'.vs_allocas aid = SOME b`
       (drule_then ACCEPT_TAC)) >>
  conj_tac >-
    (qx_gen_tac `x` >> strip_tac >>
     `not_fresh_at sm x` by simp[] >>
     qpat_assum `not_fresh_at sa x` (fn fresh =>
       qpat_assum `!x. not_fresh_at sa x ==> FLOOKUP G1 x = _ /\ _`
         (qspec_then `x` (strip_assume_tac o C MP fresh))) >>
     qpat_assum `not_fresh_at sm x` (fn fresh =>
       qpat_assum `!x. not_fresh_at sm x ==> lookup_var x t' = _ /\ _`
         (qspec_then `x` (strip_assume_tac o C MP fresh))) >> simp[]) >>
  conj_tac >-
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     goal_assum (drule_at Any) >> simp[]) >>
  conj_tac >- suspend "suffix_post_taint" >>
  irule ctor_immutable_kept_accesses_mono >>
  qexists_tac `expr_accesses cenv.ce_modules e ++ []` >>
  conj_tac >-
    (qpat_assum `cenv.ce_modules = mods` (PURE_REWRITE_TAC o single) >>
     POP_ASSUM_LIST kall_tac >>
     simp[stmts_accesses_def,expr_accesses_def,reached_functions_def,
          accesses_stmt_def,int_calls_stmt_def,MEM_FLAT,MEM_MAP,MEM_APPEND] >>
     metis_tac[]) >>
  irule ctor_immutable_kept_append >> qexistsl_tac [`t`,`tn1`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume body_append_storage_aggregate_frag_full[suffix_post_taint]:
  map_every qx_gen_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
  `aid < sm.cs_next_id` by
    (irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `sa.cs_next_id` >> simp[]) >>
  `FLOOKUP t.vs_allocas aid = SOME (off,sz)` by
    (qpat_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _`
       (qspecl_then [`aid`,`(off,sz)`] mp_tac) >> simp[]) >>
  `!n b len. local_region cenv mid'.scopes t n b len ==>
       off + sz <= b \/ b + len <= off` by
    (rpt gen_tac >> disch_tac >>
     `local_region cenv es.scopes s0 n b len` suffices_by metis_tac[] >>
     irule exprSimPropsTheory.local_region_frame >>
     conj_tac >-
       (qexists_tac `func` >>
        qpat_assum `stmt_state_rel H0 ctx func cenv cx mid s0`
          (mp_tac o cj 1 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >>
        simp[]) >>
     qexistsl_tac [`sa`,`mid'.scopes`,`t`] >> simp[]) >>
  `i IN tn1.t_mem` by
    (qpat_assum `!aid off sz i. FLOOKUP t.vs_allocas aid = SOME (off,sz) /\ _ ==> _`
       (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >>
     simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ _ ==> _`
    (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >>
  simp[] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Finalise body_append_storage_aggregate_frag_full
