(* Local-name aggregate Append, from target selection to the statement exit. *)
Theory bodyAppendLocalReceiver
Ancestors
  bodyAppendReceiverFrames bodyAppendStageReplay bodyAppendStageRead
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
  gasOutcomeFullBindMods[qualified] gasExemptCertMods[qualified] bodyAugGuardedPrefixMods[qualified]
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

Libs bodyAppendProofLib

val _ = Parse.hide "body";

Theorem append_vv_post_start_gas_obs[local]:
  vv_post H ctx func cenv cx e (es with gas_obs := gs) sa sv s0 ee r vv t =
  vv_post H ctx func cenv cx e es sa sv s0 ee r vv t
Proof
  simp[vv_post_def,locals_kept_def,pure_frame_def]
QED

Theorem body_append_local_nonword_frag_full:
  !cx id e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv
    env env' ret_ty lctx RetQ es elem cap.
  (!s p t. eval_target_place cx (NameTarget id) s = (INL p,t) ==>
     body_expr_full_ok_mods mods exps cx e) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Append (NameTarget id) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append (NameTarget id) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Append (NameTarget id) e) = SOME env' /\
  type_place_target env (NameTarget id) = SOME (Type (ArrayT elem (Dynamic cap))) /\
  ~is_word_type elem /\ stmt_exprs_ok cenv (Append (NameTarget id) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (NameTarget id) e) /\
  call_evaluation_safe cx (int_calls_stmt (Append (NameTarget id) e)) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Append (NameTarget id) e]) (stmt_env cenv lctx ret_ty (Append (NameTarget id) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Append (NameTarget id) e)))
    (eval_stmt cx (Append (NameTarget id) e)) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_all append_local_copy_pre_mods >> strip_tac >>
  drule_all targetPlaceSimTheory.expr_sim_inv_local_mods >> strip_tac >>
  `!tail. eval_target_place cx (NameTarget id) (es with gas_obs := tail) =
    (INL (MemoryPlace id []),es with gas_obs := tail)` by
    (gen_tac >> irule exprSimPopTheory.eval_target_place_name >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx e` by metis_tac[] >>
  `cenv.ce_var_type id = SOME (ArrayT elem (Dynamic cap))` by fs[expr_sim_inv_mods_def] >>
  `cenv.ce_modules = mods` by metis_tac[bodyInvCodePropsTheory.contract_inv_cenv_modules] >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `compile_get_target_ptr compile_expr cenv (NameTarget id) sa =
    ((Var p,SOME LocMemory,SOME (ValPT (ArrayT elem (Dynamic cap)))),sa) /\
   compile_get_target_ptr compile_expr (gas_shadow_env T cenv) (NameTarget id) shadow_sa =
    ((Var p,SOME LocMemory,SOME (ValPT (ArrayT elem (Dynamic cap)))),shadow_sa)` by
    simp[compile_get_target_ptr_def, compile_target_reference_def,
         comp_bind_def, comp_return_def] >>
  qpat_assum `stmt_env _ _ _ (Append _ e) sa = _`
    (mp_then (Pos hd) mp_tac named_append_copy_code_parts) >>
  simp[] >> strip_tac >> gvs[] >>
  irule gasOutcomeInitialDomainModsTheory.gas_outcome_full_mods_initial_domain >>
  conj_tac >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  simp[] >> strip_tac >>
  irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pos hd) append_local_copy_return_sep >>
  qexistsl_tac [`sb`,`sa`,`lctx`,`d`,`cenv`,
    `\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
       (!ir u. r = IntRet ir u ==>
         ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append (NameTarget id) e])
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
    ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append (NameTarget id) e])
      cenv cx s0 tn0 t tn` >>
  simp[] >>
  reverse conj_tac >-
    (rpt gen_tac >> strip_tac >> qexists_tac `cenv` >> simp[]) >>
  suspend "place"
QED

Resume body_append_local_nonword_frag_full[place]:
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_target_place cx (NameTarget id))
      (es,s0,G0,tn0)
      (\H res ee G tn u. res = INL (MemoryPlace id []) /\ ee = es with gas_obs := [] /\
        G = G0 /\ tn = tn0 /\ u = s0) (\H res ee gt r. F)` by
    (irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >> simp[] >>
     qexistsl_tac [`G0`,`es`,`INL (MemoryPlace id [])`,`s0`,`tn0`] >>
     simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules]) >>
  pure_once_rewrite_tac[stmtSimAppendResolvedTheory.eval_append_name_no_recheck] >>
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
  qexists_tac `\H res ee G tn u. res = INL (MemoryPlace id []) /\ ee = es with gas_obs := [] /\
        G = G0 /\ tn = tn0 /\ u = s0` >> simp[] >>
  suspend "rhs_setup"
QED

Resume body_append_local_nonword_frag_full[rhs_setup]:
  rpt strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  disj1_tac >> qexists_tac `MemoryPlace id []` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `!tail. INL (MemoryPlace id []) = res /\ _` kall_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
     res = INL (MemoryPlace id []) /\ _` kall_tac >>
  qpat_x_assum `res = INL (MemoryPlace id [])` kall_tac >>
  qpat_x_assum `t = s0` SUBST_ALL_TAC >>
  qpat_x_assum `G1 = G0` SUBST_ALL_TAC >>
  qpat_x_assum `tn1 = tn0` SUBST_ALL_TAC >>
  qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) shadow_sa = _`
    (mp_tac o SRULE [gasShadowTheory.gas_shadow_stmt_def, gasShadowTheory.gas_shadow_expr_def]) >>
  strip_tac >>
  qpat_assum `stmt_env _ _ _ (Append (NameTarget _) (gas_shadow_expr _)) shadow_sa = _`
    (mp_then (Pos hd) mp_tac named_append_copy_code_parts) >>
  simp[IgnAsm `mid = es with gas_obs := []`] >> strip_tac >>
  rename1 `lower_value compile_expr cenv elem e sa = (vop,sm)` >>
  rename1 `lower_value compile_expr _ elem (gas_shadow_expr e) shadow_sa = (vop',shadow_sm)` >>
  `vop' = vop /\ gas_shadow_state sm shadow_sm` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `vop' = vop` SUBST_ALL_TAC >>
  `ci_mono sm sb /\ ci_mono shadow_sm shadow_sb` by
    metis_tac[ci_mono_compile_dynarray_append,ci_mono_compile_alloc_buffer,
      ci_mono_unwrap_value,ci_mono_compile_store_memory,
      exprLoweringPropsTheory.ci_mono_trans,pairTheory.SND] >>
  `ci_mono sa sm /\ ci_mono shadow_sa shadow_sm` by
    metis_tac[ci_mono_lower_value_compile_expr,pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa shadow_sm shadow_func` by
    (fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  `(!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x)` by
    fs[loweringPostsTheory.ret_pc_ok_def] >>
  `body_const_cells_agree cenv.ce_modules cx env mid` by
    simp[body_const_cells_agree_state_updates] >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e mid` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid s0 /\ storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid G0 tn0 s0` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       (qpat_assum `mid = es with gas_obs := []` (fn mid_eq =>
         qpat_assum `valid_horizon cx st0 H mid.storage_trace`
           (ACCEPT_TAC o SRULE [mid_eq]))) >>
     qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==>
        stmt_state_rel H ctx func cenv cx es s0 /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     `!b. get_storage cx (es with gas_obs := []) b = get_storage cx es b` by
       (Cases >> simp[vyperStorageBackendTheory.get_storage_def]) >>
     qpat_assum `mid = es with gas_obs := []` SUBST1_TAC >>
     conj_tac >- simp[stmt_state_rel_start_gas_obs] >>
     conj_tac >- fs[vyperStorageFootprintTheory.storage_well_formed_on_def] >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0` mp_tac >>
     simp_tac (srw_ss()) [ghost_inv_at_def] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  bodyAppendProofLib.append_rhs_run_tac `sa` `shadow_sa` `s0` `G0` `tn0` >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_append_place] >>
  conj_tac >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
    goal_assum (drule_at Any) >> gvs[]) >>
  conj_tac >- metis_tac[gasExemptCertModsTheory.gas_exempt_cert_mods_error_value] >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
    vyperStorageTraceTheory.evaluate_storage_trace_frame,
    vyperStorageTraceTheory.storage_trace_frame_read_result] >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` mp_tac >>
  disch_then (fn th =>
    irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
    irule_at (Pos hd) th) >>
  qexists_tac `\H res ee G tn t. Q1 H res ee G tn t /\ ~t.vs_halted` >>
  conj_tac >- simp[] >>
  conj_tac >- suspend "rhs_exit" >>
  simp_tac (srw_ss()) [Abbr `Q1`] >> suspend "rhs_success"
QED

Resume body_append_local_nonword_frag_full[rhs_exit]:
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

Resume body_append_local_nonword_frag_full[rhs_success]:
  rpt strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid'.storage_trace) mid'.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid'.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  disj1_tac >> qexists_tac `v` >> simp[] >>
  qabbrev_tac `gas_in = mid with gas_obs :=
     gas_explicit marks s0.vs_gas_readings ++ mid'.gas_obs` >>
  `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,mid')` by
    (qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
       (qspec_then `mid'.gas_obs` mp_tac) >> simp[Abbr `gas_in`]) >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e gas_in` by
    simp[Abbr `gas_in`,exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env mid'` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  `expr_post (storage_trace_horizon mid'.storage_trace) ctx func cenv cx e
    gas_in sa sm s0 mid' v vop t` by
    (qpat_assum `expr_post _ _ _ _ _ _ mid _ _ _ mid' _ _ _` mp_tac >>
     simp[Abbr `gas_in`,exprSimExtract32PostTheory.extract32_expr_post_start_gas_obs]) >>
  `gas_admissible (append_place cx (MemoryPlace id []) v) (stmt_res_ok lctx) mid'` by
    suspend "admissible" >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid' t /\ storage_well_formed_on cx mid' (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     qpat_assum `expr_post H _ _ _ _ _ mid _ _ _ mid' _ _ _`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `target_mutable env (NameTarget id)` by
    (qpat_x_assum `type_stmt _ _ (Append _ _) = _` mp_tac >>
     simp[Once vyperTypeSystemTheory.type_stmt_def, AllCaseEqs()]) >>
  qpat_assum `!H. dead_lo_ok H (DF H) lo cenv cx`
    (qspec_then `storage_trace_horizon mid'.storage_trace` assume_tac) >>
  qpat_assum `!H. valid_horizon cx st0 H mid'.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid' t /\ _`
    (qspec_then `storage_trace_horizon mid'.storage_trace` (drule_then strip_assume_tac)) >>
  drule_all_then strip_assume_tac append_memory_local_inputs >>
  suspend "stage_setup"
QED

Resume body_append_local_nonword_frag_full[admissible]:
  qpat_assum `gas_admissible (eval_stmt _ _) _ es`
    (mp_tac o REWRITE_RULE [stmtSimAppendResolvedTheory.eval_append_name_no_recheck]) >>
  qpat_assum `!tail. eval_target_place _ _ (es with gas_obs := tail) = _` mp_tac >>
  qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _` mp_tac >>
  qpat_assum `res = INL v` mp_tac >>
  qpat_assum `mid = es with gas_obs := []` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
  qpat_x_assum `gas_admissible _ _ _` mp_tac >>
  simp[gasContextTheory.gas_admissible_def] >> strip_tac >>
  qx_gen_tac `gs` >> rpt gen_tac >> disch_tac >>
  qpat_assum `mid = es with gas_obs := []` (fn mid_eq =>
    qpat_assum `res = INL v` (fn res_eq =>
      qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
        (qspec_then `gs` (assume_tac o SRULE [mid_eq,res_eq])))) >>
  qpat_assum `!gs res ee. _ ==> stmt_res_ok lctx res`
    (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
  simp[GSYM bind_assoc, Once bind_def] >> simp[Once bind_def, SF ETA_ss] >>
  disch_then (qspecl_then [`res'`,`ee`] mp_tac) >> simp[]
QED

Resume body_append_local_nonword_frag_full[stage_setup]:
  drule_all_then strip_assume_tac append_local_copy_element_bound >>
  `type_memory_size tv + 64 < dimword (:256)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `type_memory_bytes cenv elem < 2**64`
         (mp_tac o PURE_REWRITE_RULE [size])) >>
     simp_tac (srw_ss()) [wordsTheory.dimword_def] >> decide_tac) >>
  `t.vs_alloca_next < dimword (:256)` by
    (qpat_assum `stmt_state_rel (storage_trace_horizon _) ctx func cenv cx mid' t`
       (ACCEPT_TAC o MATCH_MP exprLoweringPropsTheory.alloca_room_next_lt o
        MATCH_MP stateRelProjTheory.stmt_state_rel_alloca_room)) >>
  `cap < dimword (:256)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME entry.type`
       mp_tac >>
     qpat_assum `evaluate_type (get_tenv cx) elem = SOME tv` (fn th =>
       simp_tac (srw_ss()) [Once evaluate_type_def, th, AllCaseEqs(), LET_THM]) >>
     strip_tac >>
     irule abiDecoderRecursiveArrayTheory.abi_decoder_array_capacity_arithmetic >>
     qexists_tac `type_slot_size tv` >> fs[type_slot_size_def]) >>
  `ci_mono sm sd /\ ci_mono sd sb /\ ci_mono sa rhs_cut /\ ci_mono rhs_cut sm` by
    metis_tac[ci_mono_compile_alloc_buffer,ci_mono_unwrap_value,
      ci_mono_compile_store_memory,ci_mono_compile_dynarray_append,
      cj 1 compile_expr_ci_mono,pairTheory.SND,ci_mono_trans] >>
  `fn_has_code sm sd func /\ fn_has_code sd sb func` by
    (fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  `return_buf_frame d cenv sm t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> fs[expr_post_def,ci_mono_def]) >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >>
  qpat_assum `expr_sim_inv_mods _ cenv cx env mid'`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  `compile_alloc_buffer (type_memory_size tv) sm = (tmp,sc) /\
   compile_dynarray_append cenv (Var p) tmp.buf_operand 32 (type_memory_size tv)
    elem elem cap F LocMemory sd = ((),sb)` by
    fs[word_scale_def,elem_size_in_location_def,is_slot_addressed_def] >>
  suspend "replay_inputs"
QED

Resume body_append_local_nonword_frag_full[replay_inputs]:
  `~is_word_type (expr_type e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  `~is_word_type (post_value_type cenv e)` by
    (drule_all (SRULE [SF ETA_ss] bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_mods) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `MAP FDOM mid.scopes = MAP FDOM mid'.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,mid')`
       (mp_tac o MATCH_MP stmtSimDefsTheory.eval_read_preserves_scopes_dom) >>
     simp[Abbr `gas_in`]) >>
  suspend "saved_value"
QED

Resume body_append_local_nonword_frag_full[saved_value]:
  qpat_assum `~is_word_type _ ==> ?r. read_result cx r mid' = _ /\ _`
    (drule_then (qx_choose_then `rhs_result` (map_every assume_tac o CONJUNCTS))) >>
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
    vv_post H ctx func cenv cx e gas_in sa rhs_cut s0 mid' rhs_result rhs_vv t /\
    ghost_inv_at (DF H) lo d cenv cx mid' G1 tn1 t` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     qpat_assum `~is_word_type _ ==> ?r. _ /\ vv_post H _ _ _ _ _ _ _ _ _ _ _ _ t /\ _`
       (drule_then (qx_choose_then `other_result` (map_every assume_tac o CONJUNCTS))) >>
     conj_tac >- (simp_tac (srw_ss()) [Abbr `gas_in`,append_vv_post_start_gas_obs] >>
       match_mp_tac (Q.INST [`H0` |-> `storage_trace_horizon mid'.storage_trace`,
         `tv'` |-> `other_result`]
         (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
           exprSimVVFrameTheory.vv_post_change_horizon)) >>
       conj_tac >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  `(!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
          type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
          type_memory_size rt < 2**64)` by metis_tac[] >>
  `MAP FDOM gas_in.scopes = MAP FDOM mid'.scopes` by
    (simp_tac (srw_ss()) [Abbr `gas_in`] >> first_assum ACCEPT_TAC) >>
  suspend "identity_input"
QED

Resume body_append_local_nonword_frag_full[identity_input]:
  `(vv_location rhs_vv = NONE \/ vv_location rhs_vv = SOME LocMemory) ==>
    ?src_tv xs sw start.
      vop = Var xs /\
      type_widens_to (get_tenv cx) (lowered_value_type cenv e) elem /\
      evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME src_tv /\
      ~is_word_type (lowered_value_type cenv e) /\
      type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size src_tv /\
      0 < type_memory_size src_tv /\
      value_has_type src_tv v /\ value_has_type tv v /\ val_wf src_tv v /\ val_wf tv v /\
      expr_val_at cenv cx (lowered_value_type cenv e) start sm mid' v (Var xs) t /\
      not_fresh_at sm xs /\ lookup_var xs t = SOME sw /\ ptr_covers G1 tn1 xs t (type_memory_size src_tv) /\
      w2n sw + val_store_size src_tv v < dimword (:256) /\
      w2n sw + val_store_size src_tv v <= t.vs_alloca_next /\
      (!mem. mem_agree_outside tn1.t_mem t.vs_memory mem ==> val_in_memory src_tv v (w2n sw) mem)` by
    (strip_tac >>
     drule_all_then (qx_choosel_then [`stv`,`src`,`sw`] (map_every assume_tac o CONJUNCTS))
       append_aggregate_input >>
     qpat_x_assum `vop = Var src` SUBST_ALL_TAC >>
     qexistsl_tac [`stv`,`src`,`sw`,`sa`] >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  qpat_assum `compile_expr cenv elem e sa = _`
    (mp_then (Pos hd) mp_tac append_aggregate_stage_replay_ready) >>
  disch_then (fn th => qpat_assum `compile_alloc_buffer (type_memory_size tv) sm = _`
    (mp_then (Pat `compile_alloc_buffer _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `compile_store_memory cenv arg _ _ _ su = _`
    (mp_then (Pat `compile_store_memory _ _ _ _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `!H. valid_horizon cx st0 H mid'.storage_trace ==>
      vv_post _ _ _ _ _ _ gas_in _ _ _ _ _ _ t /\ _`
    (mp_then Any mp_tac th)) >>
  disch_then (fn th => qpat_assum `expr_body_pre_mods _ cenv cx env e gas_in`
    (mp_then (Pat `expr_body_pre_mods _ _ _ _ _ _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `read_result cx rhs_result mid' = (INL v,mid')`
    (mp_then (Pat `read_result _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `evaluate_type (get_tenv cx) elem = SOME tv`
    (mp_then (Pat `evaluate_type _ _ = SOME _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `unwrap_value cenv rhs_vv rhs_cut = _`
    (mp_then (Pat `unwrap_value _ _ rhs_cut = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `contract_inv _ exps ctx cenv cx`
    (mp_then (Pat `contract_inv _ _ _ _ _`) mp_tac th)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC))) >>
  disch_then (qx_choosel_then [`staged`,`root`,`b`,`Gs`,`ts`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `tmp.buf_operand = Var root` SUBST_ALL_TAC >>
  suspend "staged_suffix"
QED

Resume body_append_local_nonword_frag_full[staged_suffix]:
  `ci_mono sa sd` by metis_tac[ci_mono_trans] >>
  `local_ptrs_reserved cenv sd` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
     qexists_tac `sa` >> fs[ci_mono_def]) >>
  `not_fresh_at sd p` by
    (qpat_assum `local_ptrs_reserved cenv sd` (mp_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
     qpat_assum `FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x)` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `return_buf_frame d cenv sd staged` by res_tac >>
  irule bodyAugGuardedPrefixModsTheory.augassign_zero_prefix_guarded_mods >>
  simp[vyperStorageTraceTheory.storage_trace_frame_append_place] >>
  qexistsl_tac [`Gs`,`staged`,`ts`] >> conj_tac >- first_assum ACCEPT_TAC >>
  `stmt_state_rel (storage_trace_horizon mid'.storage_trace) ctx func cenv cx mid' staged /\
   ghost_inv_at (DF (storage_trace_horizon mid'.storage_trace)) lo d cenv cx mid' Gs ts staged` by
    (qpat_assum `!H. valid_horizon cx st0 H mid'.storage_trace ==>
          stmt_state_rel _ _ _ _ _ _ staged /\ _`
       (qspec_then `storage_trace_horizon mid'.storage_trace` (drule_then strip_assume_tac)) >> simp[]) >>
  drule_all_then (qx_choosel_then [`staged_entry`,`staged_bp`,`staged_tv`,`staged_vs`] strip_assume_tac)
    (Q.INST [`s` |-> `staged`] append_memory_local_inputs) >>
  `staged_tv = tv` by fs[] >>
  qpat_x_assum `staged_tv = tv` SUBST_ALL_TAC >>
  `w2n ((n2w b):bytes32) = b` by simp[] >>
  `w2n ((n2w b):bytes32) + val_store_size tv v <= staged.vs_alloca_next` by
    (qpat_assum `val_wf tv v` (mp_tac o MATCH_MP exprSimPropsTheory.val_store_size_le) >>
     qpat_assum `b + type_memory_size tv <= staged.vs_alloca_next` mp_tac >>
     qpat_assum `w2n ((n2w b):bytes32) = b` SUBST1_TAC >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  suspend "staged_inputs"
QED

Resume body_append_local_nonword_frag_full[staged_inputs]:
  `!t0. cenv.ce_var_type id = SOME t0 ==> evaluate_type (get_tenv cx) t0 = SOME staged_entry.type` by
    (gen_tac >>
     qpat_assum `cenv.ce_var_type id = SOME (ArrayT elem (Dynamic cap))`
       (fn th => REWRITE_TAC [th, optionTheory.SOME_11]) >>
     disch_then (SUBST1_TAC o SYM) >>
     qpat_assum `staged_entry.type = ArrayTV tv (Dynamic cap)` SUBST1_TAC >>
     qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME entry.type`
       (strip_assume_tac o MATCH_MP vyperTypeValuesTheory.evaluate_type_ArrayT_cases) >>
     gvs[]) >>
  `!mem. mem_agree_outside ts.t_mem staged.vs_memory mem ==>
    val_in_memory tv v (w2n ((n2w b):bytes32)) mem /\
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV staged_vs)) (w2n staged_bp) mem` by
    (qx_gen_tac `mem` >> strip_tac >>
     qpat_assum `w2n ((n2w b):bytes32) = b` SUBST1_TAC >>
     conj_tac
     >- (qpat_assum `!mem. mem_agree_outside ts.t_mem staged.vs_memory mem ==>
            val_in_memory tv v b mem` (qspec_then `mem` (drule_then ACCEPT_TAC))) >>
     qpat_assum `!mem. mem_agree_outside ts.t_mem staged.vs_memory mem ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV staged_vs)) _ mem`
       (qspec_then `mem` (drule_then ACCEPT_TAC))) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`) append_memory_copy_cont_full >>
  qpat_assum `compile_dynarray_append cenv (Var p) (Var root) _ _ _ _ _ F LocMemory sd = _`
    (irule_at Any) >>
  simp[] >> suspend "staged_post"
QED

Resume body_append_local_nonword_frag_full[staged_post]:
  `gas_in.storage_trace = es.storage_trace /\ gas_in.scopes = es.scopes` by
    (qpat_assum `mid = es with gas_obs := []` (fn mid_eq =>
      simp_tac (srw_ss()) [Abbr `gas_in`,mid_eq])) >>
  `?obs. mid'.storage_trace = es.storage_trace ++ obs` by
    (`storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
       simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
         vyperStorageTraceTheory.evaluate_storage_trace_frame,
         vyperStorageTraceTheory.storage_trace_frame_read_result] >>
     qpat_assum `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` (fn frame =>
       qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,mid')`
         (strip_assume_tac o MATCH_MP vyperStorageTraceTheory.storage_trace_frame_prefix o CONJ frame)) >>
     qexists_tac `observations` >> fs[]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid'.storage_trace) es.storage_trace` by
    (irule gasOutcomeFullTheory.valid_horizon_append >>
     qexists_tac `obs` >>
     qpat_assum `mid'.storage_trace = es.storage_trace ++ obs` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `stmt_state_rel (storage_trace_horizon mid'.storage_trace) ctx func cenv cx gas_in s0` by
    (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\ _`
       (qspec_then `storage_trace_horizon mid'.storage_trace` (drule_then strip_assume_tac)) >>
     qpat_assum `stmt_state_rel (storage_trace_horizon _) ctx func cenv cx es s0` mp_tac >>
     qpat_assum `mid = es with gas_obs := []` (fn mid_eq =>
       simp_tac (srw_ss()) [Abbr `gas_in`,mid_eq,stmt_state_rel_start_gas_obs])) >>
  `alloca_frame cenv es sa s0 cenv mid' t` by
    (`alloca_frame cenv gas_in sa s0 cenv mid' t` by
       (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.expr_post_alloca_frame) >>
        qpat_assum `expr_post (storage_trace_horizon _) ctx func cenv cx e gas_in sa sm s0 mid' _ _ t`
          (irule_at Any) >> simp[]) >>
     qpat_assum `gas_in.scopes = es.scopes` (fn scope_eq =>
       qpat_assum `alloca_frame cenv gas_in sa s0 cenv mid' t`
         (mp_tac o PURE_REWRITE_RULE [stmtSimDefsTheory.alloca_frame_def,scope_eq])) >>
     REWRITE_TAC [stmtSimDefsTheory.alloca_frame_def]) >>
  qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ gas_in sa sm s0 mid' _ _ t`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
  qpat_assum `mid = es with gas_obs := []` (fn mid_eq =>
    qpat_assum `ghost_kept_at lo cenv mid sa G0 tn0 s0 G1 tn1`
      (map_every assume_tac o CONJUNCTS o SRULE [ghost_kept_at_def,mid_eq])) >>
  qpat_assum `ghost_kept_at lo cenv mid' sm G1 tn1 t Gs ts`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ghost_kept_at_def]) >>
  qexistsl_tac [`tops`,`cenv.ce_modules`,`lctx`,`exps`,`env`,`d`,`RetQ`] >>
  simp[] >>
  qx_genl_tac [`H`,`ans`,`ee`,`Gf`,`tf`,`fin_state`] >>
  disch_then (qx_choose_then `cenvf` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >> suspend "staged_frame"
QED

Resume body_append_local_nonword_frag_full[staged_frame]:
  `sa.cs_next_id <= sm.cs_next_id /\ sa.cs_next_id <= sd.cs_next_id` by
    (fs[ci_mono_def] >> decide_tac) >>
  `alloca_frame cenv es sa s0 cenv mid' staged` by
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qpat_assum `alloca_frame cenv mid' sm t cenv mid' staged` (irule_at Any) >>
     simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==> FLOOKUP staged.vs_allocas aid = SOME a` by
    (rpt strip_tac >>
     qpat_assum `!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==> FLOOKUP t.vs_allocas aid = SOME a`
       (qspecl_then [`aid`,`a`] (drule_then assume_tac)) >>
     qpat_assum `!aid a. FLOOKUP t.vs_allocas aid = SOME a ==> FLOOKUP staged.vs_allocas aid = SOME a`
       (qspecl_then [`aid`,`a`] (drule_then ACCEPT_TAC))) >>
  `!x. not_fresh_at sa x ==> lookup_var x fin_state = lookup_var x t /\
    FLOOKUP Gf x = FLOOKUP G1 x /\ op_taint tf (Var x) = op_taint tn1 (Var x)` by
    (qx_gen_tac `x` >> strip_tac >>
     `not_fresh_at sm x` by
       (irule exprOperandVarTheory.compiler_ci_mono_not_fresh >> qexists_tac `sa` >> simp[]) >>
     qpat_assum `!x. not_fresh_at sm x ==> not_fresh_at sd x /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >>
     qpat_assum `!x. not_fresh_at sd x ==> lookup_var x fin_state = _ /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >> simp[]) >>
  conj_tac >-
    (qx_genl_tac [`x`,`w`] >> strip_tac >>
     qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x t = SOME w`
       (qspecl_then [`x`,`w`] mp_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x fin_state = _ /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >> simp[]) >>
  qexists_tac `cenvf` >> simp[] >>
  conj_tac >-
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qpat_assum `alloca_frame cenv mid' sd staged cenvf ee fin_state` (irule_at Any) >>
     simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append (NameTarget id) e])
       cenv cx s0 tn0 fin_state tf` by
    (match_mp_tac (Q.INST [`as1` |-> `expr_accesses cenv.ce_modules e ++ []`]
       ctor_immutable_kept_accesses_mono) >>
     reverse conj_tac >-
       simp[stmts_accesses_def,expr_accesses_def,reached_functions_def,
         accesses_stmt_def,accesses_expr_def,int_calls_stmt_def,int_calls_expr_def,MEM_APPEND] >>
     irule ctor_immutable_kept_append >> qexistsl_tac [`t`,`tn1`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule (SIMP_RULE (srw_ss()) [] (Q.INST [`as1` |-> `[]`,`as2` |-> `[]`]
       ctor_immutable_kept_append)) >>
     qexistsl_tac [`staged`,`ts`] >> simp[]) >>
  simp[] >> suspend "staged_taint"
QED

Resume body_append_local_nonword_frag_full[staged_taint]:
  qx_genl_tac [`aid`,`off`,`sz0`,`i`] >> strip_tac >>
  `aid < sm.cs_next_id /\ aid < sd.cs_next_id` by
    (conj_tac >> irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
     qexists_tac `sa.cs_next_id` >> simp[]) >>
  `FLOOKUP t.vs_allocas aid = SOME (off,sz0)` by
    (qpat_assum `!aid a. FLOOKUP s0.vs_allocas aid = SOME a ==> FLOOKUP t.vs_allocas aid = SOME a`
       (qspecl_then [`aid`,`(off,sz0)`] (drule_then ACCEPT_TAC))) >>
  `FLOOKUP staged.vs_allocas aid = SOME (off,sz0)` by
    (qpat_assum `!aid a. FLOOKUP t.vs_allocas aid = SOME a ==> FLOOKUP staged.vs_allocas aid = SOME a`
       (qspecl_then [`aid`,`(off,sz0)`] (drule_then ACCEPT_TAC))) >>
  `!n b sz'. local_region cenv mid'.scopes staged n b sz' ==> off + sz0 <= b \/ b + sz' <= off` by
    (qpat_assum `alloca_frame cenv es sa s0 cenv mid' staged`
       (qspecl_then [`aid`,`off`,`sz0`] mp_tac o REWRITE_RULE [stmtSimDefsTheory.alloca_frame_def]) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `!n b sz'. local_region cenv mid'.scopes t n b sz' ==> off + sz0 <= b \/ b + sz' <= off` by
    (qpat_assum `alloca_frame cenv es sa s0 cenv mid' t`
       (qspecl_then [`aid`,`off`,`sz0`] mp_tac o REWRITE_RULE [stmtSimDefsTheory.alloca_frame_def]) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `i IN ts.t_mem` by
    (qpat_assum `!aid off sz i. FLOOKUP staged.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN ts.t_mem`
       (qspecl_then [`aid`,`off`,`sz0`,`i`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  `i IN tn1.t_mem` by
    (qpat_assum `!aid off sz i. FLOOKUP t.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN tn1.t_mem`
       (qspecl_then [`aid`,`off`,`sz0`,`i`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN tn0.t_mem`
    (qspecl_then [`aid`,`off`,`sz0`,`i`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]
QED
Finalise body_append_local_nonword_frag_full
