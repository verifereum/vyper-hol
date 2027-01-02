(* Shared receiver continuations and entry-relative frames for Append. *)
Theory bodyAppendReceiverFrames
Ancestors
  valueInfMemory[qualified] memoryValueFrame[qualified]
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

  bodyAppendSlotTail

Libs bodyAppendProofLib

val _ = Parse.hide "body";
val append_no_param = bodyAppendProofLib.append_no_param;

Theorem append_nested_storage_success_path:
  compile_dynarray_append cenv bop vop 1 1 elem src_ty cap T
    (if tr then LocTransient else LocStorage) sm = ((),sb) /\
  eval_operand bop t = SOME slot /\ eval_operand vop t = SOME w /\
  (!x. bop = Var x \/ vop = Var x ==> not_fresh_at sm x) /\
  cap < dimword (:256) /\ op_taint tn bop = {} /\ op_taint tn vop = {} /\
  key_taint (if tr then tn.t_trans else tn.t_stor) slot = {} /\
  allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ ~t.vs_halted /\
  fn_has_code sm sb func /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  len = w2n (if tr then tload slot t else sload slot t) /\ len < cap /\
  ~t.vs_call_ctx.cc_static ==>
  ?u Gf tf.
    gas_path_ptr F D lo ctx func PG G tn t 0 Gf tf
      (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts)) /\
    state_frame u = state_frame
      (if tr then tstore slot (n2w (len+1)) (tstore (slot+n2w (1+len)) w t)
       else sstore slot (n2w (len+1)) (sstore (slot+n2w (1+len)) w t)) /\
    tf.t_mem = tn.t_mem /\ tf.t_imm = tn.t_imm /\
    (if tr then
       tf.t_trans = key_update (key_update tn.t_trans (slot+n2w (1+len)) {}) slot {} /\
       tf.t_stor = tn.t_stor
     else
       tf.t_stor = key_update (key_update tn.t_stor (slot+n2w (1+len)) {}) slot {} /\
       tf.t_trans = tn.t_trans) /\
    (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x)) /\
    (!x. not_fresh_at sm x ==> lookup_var x u = lookup_var x t) /\
    run_inst_seq (emitted_insts sm sb) t = OK u /\
    run_inst_seq_mem_ok (emitted_insts sm sb) t /\
    inst_seq_ptr F D lo ctx func PG G tn (emitted_insts sm sb) t Gf tf /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
               i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS)
      (emitted_insts sm sb) /\
    inst_extends sm sb /\ sb.cs_current_bb = sm.cs_current_bb
Proof
  strip_tac >>
  drule_all stmtAppendStoragePathPtrTheory.append_storage_word_suffix_code >>
  strip_tac >>
  qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o REWRITE_RULE [stmtSimAppendStorageTheory.compile_dynarray_append_word_parts]) >>
  strip_tac >>
  `(!x. bop = Var x ==> not_fresh_at sm x) /\
   w2n (if tr then tload slot t else sload slot t) < cap` by metis_tac[] >>
  drule_all appendStorageStageTransportPtrTheory.append_storage_guard_actual >>
  disch_then (qspecl_then [`func`, `PG`, `G`, `D`] strip_assume_tac) >>
  suspend "suffix"
QED

Resume append_nested_storage_success_path[suffix]:
  `sm.cs_next_var <= s3.cs_next_var /\
   (!x. lop = Var x ==> not_fresh_at s3 x)` by
    (qpat_assum `emit_op (if tr then TLOAD else SLOAD) _ _ = _` mp_tac >>
     qpat_assum `emit_op LT _ _ = _` mp_tac >>
     qpat_assum `emit_void ASSERT _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     imp_res_tac emitHelperPropsTheory.emitted_insts_emit_op >>
     imp_res_tac emitHelperPropsTheory.emitted_insts_emit_void >>
     gvs[loweringStateRelDefsTheory.not_fresh_at_def] >> simp[]) >>
  `!x. bop = Var x \/ lop = Var x \/ vop = Var x ==> not_fresh_at s3 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `eval_operand bop t' = SOME slot /\ eval_operand vop t' = SOME w /\
   op_taint tn' bop = {} /\ op_taint tn' vop = {}` by
    (Cases_on `bop` >> Cases_on `vop` >>
     gvs[venomStateTheory.eval_operand_def, ptrDisciplineTheory.op_taint_def]) >>
  `~t'.vs_call_ctx.cc_static` by
    (qpat_assum `state_frame t' = state_frame t` mp_tac >>
     qpat_assum `~t.vs_call_ctx.cc_static` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[stateFrameTheory.state_frame_def, venomStateTheory.venom_state_component_equality] >>
     metis_tac[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
    (`!u. allocas_below_fmp (state_frame u) <=> allocas_below_fmp u` by
       simp[stateFrameTheory.state_frame_def, ptrDisciplineTheory.allocas_below_fmp_def] >>
     metis_tac[]) >>
  drule_all appendStorageStageTransportPtrTheory.append_storage_suffix_actual >>
  disch_then (qspecl_then [`func`, `PG`, `G'`, `D`] strip_assume_tac) >>
  suspend "compose"
QED

Resume append_nested_storage_success_path[compose]:
  imp_res_tac emitHelperPropsTheory.inst_extends_emit_op >>
  imp_res_tac emitHelperPropsTheory.inst_extends_emit_void >>
  `inst_extends sm s3 /\ inst_extends s3 sb` by
    metis_tac[emitHelperPropsTheory.inst_extends_trans] >>
  `emitted_insts sm sb = emitted_insts sm s3 ++ emitted_insts s3 sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >>
     fs[emitHelperPropsTheory.inst_extends_def]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sm s3)` by
    fs[EVERY_MEM] >>
  `run_inst_seq (emitted_insts sm sb) t = OK t''` by
    (irule emitHelperPropsTheory.run_inst_seq_compose_ok >>
     qexistsl_tac [`t'`, `s3`] >> simp[]) >>
  drule_all emittedSeqComposePtrTheory.emitted_inst_seq_ptr_uniform_compose >>
  strip_tac >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sm sb) t G9 tn9` by
    (first_x_assum (qspec_then `t.vs_inst_idx` mp_tac) >> simp[]) >>
  suspend "lift"
QED

Resume append_nested_storage_success_path[lift]:
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> ALLOCA)
      (emitted_insts sm sb)` by
    (qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >> strip_tac >>
     drule bodyMemAppendFactsTheory.append_storage_word_suffix_footprint_mem >>
     simp[EVERY_MEM] >> strip_tac >> gen_tac >> disch_tac >>
     first_x_assum drule >> strip_tac >> gvs[]) >>
  `inst_seq_ptr F D lo ctx func PG G tn (emitted_insts sm sb) t G9 tn9` by
    (irule fragGasCopySeqLiftPropsTheory.inst_seq_ptr_lower_bound_transport >>
     simp[] >> qexists_tac `0` >> simp[] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
      (emitted_insts sm sb)` by
    (qpat_assum `EVERY (\i. _ /\ _ /\ _ /\ _) (emitted_insts sm sb)` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all fragGasSeqPtrTheory.run_inst_seq_gas_path_ptr >> strip_tac >>
  `LENGTH (FILTER (\i. i.inst_opcode = GAS) (emitted_insts sm sb)) = 0` by
    (simp[LENGTH_NIL, FILTER_EQ_NIL] >> fs[EVERY_MEM]) >>
  qexistsl_tac [`t''`, `G9`, `tn9`] >>
  conj_tac
  >- (qpat_x_assum `gas_path_ptr F _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[arithmeticTheory.ADD_COMM]) >>
  suspend "post"
QED

Resume append_nested_storage_success_path[post]:
  conj_tac
  >- (qpat_assum `state_frame t'' = _` mp_tac >>
      qpat_assum `state_frame t' = state_frame t` mp_tac >>
      qpat_assum `len = _` mp_tac >>
      rpt (pop_assum kall_tac) >> Cases_on `tr` >>
      pure_rewrite_tac[boolTheory.COND_CLAUSES] >>
      disch_then SUBST1_TAC >>
      rewrite_tac[GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
      rpt strip_tac >>
      fs[stateFrameTheory.state_frame_def, venomStateTheory.tstore_def,
         venomStateTheory.sstore_def, wordsTheory.WORD_ADD_ASSOC]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  conj_tac
  >- (qpat_assum `if tr then _ else _` mp_tac >>
      qpat_assum `tn'.t_stor = tn.t_stor` mp_tac >>
      qpat_assum `tn'.t_trans = tn.t_trans` mp_tac >>
      qpat_assum `len = _` mp_tac >>
      rpt (pop_assum kall_tac) >> Cases_on `tr` >>
      pure_rewrite_tac[boolTheory.COND_CLAUSES] >>
      disch_then SUBST1_TAC >>
      rewrite_tac[GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
      simp[wordsTheory.WORD_ADD_ASSOC]) >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at s3 x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
      metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at s3 x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
      simp[venomStateTheory.lookup_var_def] >>
      metis_tac[venomStateTheory.lookup_var_def]) >>
  `run_inst_seq_mem_ok (emitted_insts sm sb) t` by
    (irule bodyMemAppendFactsTheory.append_storage_word_suffix_mem_ok >>
     goal_assum (drule_at Any)) >>
  `inst_extends sm sb` by metis_tac[emitHelperPropsTheory.inst_extends_trans] >>
  `sb.cs_current_bb = sm.cs_current_bb` by
    (qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >> strip_tac >>
     drule bodyMemAppendFactsTheory.append_storage_word_suffix_footprint_mem >>
     simp[exprLoweringPropsTheory.same_blocks_def]) >>
  simp[] >> fs[EVERY_MEM] >> metis_tac[]
QED

Finalise append_nested_storage_success_path

Theorem append_nested_storage_abort_path:
  compile_dynarray_append cenv bop vop 1 1 elem src_ty cap T
    (if tr then LocTransient else LocStorage) sm = ((),sb) /\
  eval_operand bop t = SOME slot /\ eval_operand vop t = SOME w /\
  (!x. bop = Var x \/ vop = Var x ==> not_fresh_at sm x) /\
  cap < dimword (:256) /\ op_taint tn bop = {} /\ op_taint tn vop = {} /\
  key_taint (if tr then tn.t_trans else tn.t_stor) slot = {} /\
  allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ ~t.vs_halted /\
  fn_has_code sm sb func /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  len = w2n (if tr then tload slot t else sload slot t) /\ ~(len < cap) ==>
  ?u Gf tf.
    gas_path_ptr F D lo ctx func PG G tn t 0 Gf tf (Abort Revert_abort u) /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x)) /\
    ?r j. u = r with vs_inst_idx := j /\
      run_inst_seq (emitted_insts sm sb) t = Abort Revert_abort r /\
      run_inst_seq_mem_ok (emitted_insts sm sb) t /\
      (!D. inst_seq_ptr F D lo ctx func PG G tn (emitted_insts sm sb) t Gf tf) /\
      EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
                 i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS)
        (emitted_insts sm sb) /\
      inst_extends sm sb /\ sb.cs_current_bb = sm.cs_current_bb
Proof
  strip_tac >>
  drule_all stmtAppendStoragePathPtrTheory.append_storage_word_suffix_code >> strip_tac >>
  qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o REWRITE_RULE [stmtSimAppendStorageTheory.compile_dynarray_append_word_parts]) >>
  strip_tac >>
  `(!x. bop = Var x ==> not_fresh_at sm x) /\
   ~(w2n (if tr then tload slot t else sload slot t) < cap)` by metis_tac[] >>
  drule_all appendStorageStageTransportPtrTheory.append_storage_guard_abort_actual >>
  disch_then (qspecl_then [`func`, `PG`, `G`,
    `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`]
    strip_assume_tac) >>
  imp_res_tac emitHelperPropsTheory.inst_extends_emit_op >>
  imp_res_tac emitHelperPropsTheory.inst_extends_emit_void >>
  `inst_extends sm s3 /\ inst_extends s3 sb` by
    metis_tac[emitHelperPropsTheory.inst_extends_trans] >>
  `emitted_insts sm sb = emitted_insts sm s3 ++ emitted_insts s3 sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >>
     fs[emitHelperPropsTheory.inst_extends_def]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sm s3)` by
    fs[EVERY_MEM] >>
  `run_inst_seq (emitted_insts sm sb) t = Abort Revert_abort t'` by
    simp[exprLoweringPropsTheory.run_inst_seq_append_err] >>
  drule_all emittedSeqComposePtrTheory.emitted_inst_seq_ptr_uniform_abort_extend >>
  strip_tac >>
  `inst_seq_ptr F
      <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>
      0 ctx func PG G tn (emitted_insts sm sb) t G' tn'` by
    (first_x_assum (qspec_then `t.vs_inst_idx` mp_tac) >> simp[]) >>
  suspend "lift"
QED

Resume append_nested_storage_abort_path[lift]:
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> ALLOCA)
      (emitted_insts sm sb)` by
    (qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >> strip_tac >>
     drule bodyMemAppendFactsTheory.append_storage_word_suffix_footprint_mem >>
     simp[EVERY_MEM] >> strip_tac >> gen_tac >> disch_tac >>
     first_x_assum drule >> strip_tac >> gvs[]) >>
  `!D. inst_seq_ptr F D lo ctx func PG G tn (emitted_insts sm sb) t G' tn'` by
    (gen_tac >>
     irule fragGasCopySeqLiftPropsTheory.inst_seq_ptr_lower_bound_transport >>
     simp[] >> qexists_tac `0` >> simp[] >>
     irule instSeqPtrLoTheory.inst_seq_ptr_zero_to_lo >>
     simp[ptrDisciplineTheory.allocas_from_def] >> qexists_tac
       `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
     simp[] >> metis_tac[]) >>
  `inst_seq_ptr F D lo ctx func PG G tn (emitted_insts sm sb) t G' tn'` by simp[] >>
  `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
      ~is_terminator i.inst_opcode) (emitted_insts sm sb)` by
    (qpat_assum `EVERY (\i. _ /\ _ /\ _ /\ _) (emitted_insts sm sb)` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all stmtAppendStoragePathPtrTheory.run_inst_seq_abort_zero_path_ptr >> strip_tac >>
  qexistsl_tac [`t' with vs_inst_idx := j`, `G'`, `tn'`] >>
  simp[] >> qexists_tac `j` >> simp[] >>
  `run_inst_seq_mem_ok (emitted_insts sm sb) t` by
    (irule bodyMemAppendFactsTheory.append_storage_word_suffix_mem_ok >>
     goal_assum (drule_at Any)) >>
  `inst_extends sm sb` by metis_tac[emitHelperPropsTheory.inst_extends_trans] >>
  `sb.cs_current_bb = sm.cs_current_bb` by
    (qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >> strip_tac >>
     drule bodyMemAppendFactsTheory.append_storage_word_suffix_footprint_mem >>
     simp[exprLoweringPropsTheory.same_blocks_def]) >>
  simp[] >> fs[EVERY_MEM] >> metis_tac[]
QED

Finalise append_nested_storage_abort_path

Theorem append_nested_storage_endpoint_full:
  stmt_state_rel H ctx func cenv cx mid t /\
  storage_well_formed_on cx mid (FST H) /\
  ghost_inv_at D lo d cenv cx mid G tn t /\
  dead_lo_ok H D lo cenv cx /\
  return_buf_frame d cenv sm t /\
  regions_consistent (FST H) /\
  MEM (tr,rootk,root) (FST H) /\
  storage_subregion root path delta (ArrayTV tv (Dynamic cap)) /\
  w2n slot = w2n rootk + delta /\
  w2n rootk + type_slot_size root <= dimword (:256) /\
  type_slot_size tv = 1 /\ len < cap /\
  well_formed_type_value (ArrayTV tv (Dynamic cap)) /\
  value_has_type tv v /\
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v mid = (INL (),ee) /\
  ee = set_storage cx mid tr
    (update_storage slot (n2w (len+1))
      (update_storage (slot+n2w (1+len)) w (get_storage cx mid tr))) /\
  state_frame u = state_frame
    (if tr then tstore slot (n2w (len+1))
       (tstore (slot+n2w (1+len)) w t)
     else sstore slot (n2w (len+1))
       (sstore (slot+n2w (1+len)) w t)) /\
  tf.t_mem = tn.t_mem /\ tf.t_imm = tn.t_imm /\
  (if tr then
     tf.t_trans = key_update (key_update tn.t_trans (slot+n2w (1+len)) {}) slot {} /\
     tf.t_stor = tn.t_stor
   else
     tf.t_stor = key_update (key_update tn.t_stor (slot+n2w (1+len)) {}) slot {} /\
     tf.t_trans = tn.t_trans) /\
  (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x)) /\
  (!x. not_fresh_at sm x ==> lookup_var x u = lookup_var x t) /\
  local_ptrs_reserved cenv sm /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
  (!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sm x) /\
  (!x. not_fresh_at sm x ==> not_fresh_at sb x) /\
  z = (u with vs_inst_idx := LENGTH sb.cs_current_insts) ==>
  stmt_state_rel H ctx func cenv cx ee z /\
  storage_well_formed_on cx ee (FST H) /\
  ghost_inv_at D lo d cenv cx ee Gf tf z /\
  return_buf_frame d cenv sb z /\
  z.vs_alloca_next = t.vs_alloca_next /\
  z.vs_allocas = t.vs_allocas /\
  (!x. not_fresh_at sm x ==> lookup_var x z = lookup_var x t)
Proof
  strip_tac >>
  conj_tac >- suspend "state_rel" >>
  conj_tac >- (irule vyperFiniteStoragePreservationTheory.append_subregion_preserves_storage_well_formed_on >>
    goal_assum (drule_at Any) >> metis_tac[]) >>
  conj_tac >- suspend "ghost" >>
  suspend "frames"
QED

Resume append_nested_storage_endpoint_full[state_rel]:
  drule_all appendResolvedStorageRelTheory.stmt_state_rel_append_resolved_storage_updates >>
  disch_then (qspec_then `w` mp_tac) >>
  strip_tac >>
  irule assignTuplePtrLoadStepTheory.stmt_state_rel_old_vars_frame_ptr >>
  goal_assum (drule_at Any) >>
  qexists_tac `if tr then tstore slot (n2w (len+1))
       (tstore (slot+n2w (1+len)) w t)
     else sstore slot (n2w (len+1))
       (sstore (slot+n2w (1+len)) w t)` >>
  conj_tac >- (Cases_on `tr` >>
    simp[venomStateTheory.lookup_var_def, venomStateTheory.tstore_def,
         venomStateTheory.sstore_def] >>
    metis_tac[venomStateTheory.lookup_var_def]) >>
  reverse conj_tac >- asm_rewrite_tac[] >>
  suspend "state_frame"
QED

Resume append_nested_storage_endpoint_full[state_frame]:
  gvs[]
QED

Resume append_nested_storage_endpoint_full[ghost]:
  Cases_on `tr` >>
  (gvs[stateFrameTheory.state_frame_def, venomStateTheory.tstore_def,
       venomStateTheory.sstore_def] >>
   `!p sz. not_fresh_at sm p /\ ptr_covers G tn p t sz ==>
       ptr_covers Gf tf p (u with vs_inst_idx := LENGTH sb.cs_current_insts) sz` by
     (rw[bodyPtrDefsTheory.ptr_covers_def] >>
      gvs[venomStateTheory.lookup_var_def] >> metis_tac[]) >>
   gvs[bodyPtrDefsTheory.ghost_inv_at_def,
       vyperStorageBackendTheory.set_storage_def] >>
   conj_tac
   >- (rpt gen_tac >> strip_tac >>
       rename1 `lookup_scopes name mid.scopes = SOME entry` >>
       `not_fresh_at sm p` by
         metis_tac[loweringStateRelDefsTheory.local_ptrs_reserved_def] >>
       gvs[venomStateTheory.lookup_var_def] >> metis_tac[]) >>
   conj_tac
   >- (Cases_on `d` >> gvs[bodyPtrDefsTheory.return_buf_ptr_def] >>
       rename1 `return_buf_ptr (SOME rb)` >> PairCases_on `rb` >>
       gvs[bodyPtrDefsTheory.return_buf_ptr_def,
           venomStateTheory.lookup_var_def] >> metis_tac[])) >>
  rpt conj_tac >>
  gvs[ptrDisciplineTheory.allocas_from_def] >>
  suspend "storage_taint"
QED

Resume append_nested_storage_endpoint_full[storage_taint]:
  markerLib.RESUME_TAC >>
  gvs[bodyPtrDefsTheory.stor_taint_ok_at_def,
      bodyPtrDefsTheory.dead_lo_ok_def, sourceUnitExecutionTheory.cx_dead_def] >>
  Cases_on `t.vs_call_ctx.cc_address = cx.txn.target` >>
  gvs[vfmStateTheory.lookup_account_def, combinTheory.APPLY_UPDATE_THM,
      ptrDisciplineTheory.key_update_def, pred_setTheory.SUBSET_DEF,
      pred_setTheory.IN_DIFF] >>
  rpt strip_tac >> gvs[] >>
  irule (SRULE [arithmeticTheory.ADD_COMM]
    appendResolvedStorageRelTheory.append_resolved_storage_dead_mono) >>
  conj_tac >- metis_tac[] >>
  metis_tac[pairTheory.PAIR_EQ]
QED

Resume append_nested_storage_endpoint_full[frames]:
  Cases_on `tr` >>
  gvs[stateFrameTheory.state_frame_def, venomStateTheory.tstore_def,
      venomStateTheory.sstore_def] >>
  (simp[venomStateTheory.lookup_var_def] >>
   conj_tac
   >- (Cases_on `d` >> gvs[loweringPostsTheory.return_buf_frame_def] >>
       rename1 `return_buf_frame (SOME rb)` >> PairCases_on `rb` >>
       gvs[loweringPostsTheory.return_buf_frame_def] >>
       gvs[venomStateTheory.lookup_var_def]) >>
   gvs[venomStateTheory.lookup_var_def])
QED

Finalise append_nested_storage_endpoint_full

Theorem append_nested_storage_cont_framed:
 !DF lo d ctx shadow_ctx PG func cx st0 lctx RetQ cenv env sa sm sb s0 G0 tn0
   mid t G tn tr slot tv v bop vop w elem src_ty cap.
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  MEM func ctx.ctx_functions /\ ghost_sites_placed ctx G t /\
  gas_admissible (append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v)
    (stmt_res_ok lctx) mid /\
  expr_sim_inv_mods mods cenv cx env mid /\ is_word_type elem /\
  evaluate_type (get_tenv cx) elem = SOME tv /\
  value_has_type tv v /\
  compile_dynarray_append cenv bop vop 1 1 elem src_ty cap T
    (if tr then LocTransient else LocStorage) sm = ((),sb) /\
  (!x. bop = Var x \/ vop = Var x ==> not_fresh_at sm x) /\
  eval_operand bop t = SOME slot /\ eval_operand vop t = SOME w /\
  w = typed_val_to_w256 tv v /\
  op_taint tn bop = {} /\ op_taint tn vop = {} /\ cap < dimword (:256) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid t /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid G tn t /\
    storage_place_observed H (StoragePlace tr slot (ArrayTV tv (Dynamic cap)))) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  fn_inst_ids_distinct func /\ fn_has_code sm sb func /\
  cs_extends sa sm /\ sa.cs_next_var <= sm.cs_next_var /\
  local_ptrs_reserved cenv sa /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sm t /\ alloca_history func t /\
  s0.vs_alloca_next <= t.vs_alloca_next /\ ~t.vs_halted /\
  t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x t = SOME w) /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP t.vs_allocas aid = SOME b) /\
  (!x. not_fresh_at sa x ==> FLOOKUP G x = FLOOKUP G0 x /\
    op_taint tn (Var x) = op_taint tn0 (Var x)) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0
    (append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v) (mid,t,G,tn)
    (\H res ee Gf tf u. ?cenv''.
      stmt_lands lctx sb res u /\ ~u.vs_halted /\
      (res = INL () ==> ~block_is_terminated sb /\ cenv'' = cenv) /\
      cenv_top_ext cenv cenv'' ee.scopes /\
      stmt_state_rel H ctx func cenv'' cx ee u /\
      storage_well_formed_on cx ee (FST H) /\
      return_buf_frame d cenv'' sb u /\ alloca_history func u /\
      ghost_sites_placed ctx Gf u /\ s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv'' cx ee Gf tf u /\
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x u = SOME w) /\
      (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
      (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G0 x /\
         op_taint tf (Var x) = op_taint tn0 (Var x)) /\
      alloca_frame cenv mid sm t cenv'' ee u /\ tf.t_mem SUBSET tn.t_mem /\
      ctor_immutable_kept lo [] cenv cx t tn u tf)
    (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      (!ir u. r <> IntRet ir u) /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==>
        allocas_below_fmp s))
Proof
  rpt gen_tac >> strip_tac >>
  `!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sm x` by
    (metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_imm_base,
               freshWritesTheory.not_fresh_at_mono]) >>
  suspend "classify"
QED

Resume append_nested_storage_cont_framed[classify]:
  `ptrDiscipline$ctx_has_dalloca ctx ==>
    !pre i post u. emitted_insts sm sb = pre ++ i::post /\
      run_inst_seq pre t = OK u ==> unitTransformDefs$dalloca_no_wrap i u /\
      (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u)` by
    (drule_then (mp_tac o CONJUNCT2 o CONJUNCT2)
       bodyMemAppendFactsTheory.append_storage_word_suffix_footprint_mem >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     `i.inst_opcode <> DALLOCA` suffices_by simp[] >>
     qpat_x_assum `EVERY _ _` mp_tac >>
     qpat_x_assum `emitted_insts sm sb = _` (fn th => pure_rewrite_tac[th]) >>
     simp[EVERY_APPEND] >> rpt strip_tac >> fs[]) >>
  `type_slot_size tv = 1` by metis_tac[exprSimUnwrapTheory.word_type_slot_size] >>
  `encode_value tv v = SOME [(0,typed_val_to_w256 tv v)]` by
    metis_tac[stmtSimAssignStorageFactsTheory.encode_value_word_typed] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
  strip_tac >>
  `t.vs_call_ctx.cc_static = cx.txn.is_static` by
    (drule stmt_state_rel_state_rel >>
     disch_then (mp_tac o MATCH_MP state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  `!raw. storage_read_live (storage_trace_horizon mid.storage_trace) tr raw slot
      (ArrayTV tv (Dynamic cap))` by
    (gen_tac >> irule accountsRelPropsTheory.storage_place_observed_read_live >>
     simp[vyperValueTheory.type_slot_size_def]) >>
  `w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256)` by
    (fs[vyperStoragePlaceObservedTheory.storage_place_observed_def] >>
     `regions_consistent (FST (storage_trace_horizon mid.storage_trace))` by
       (fs[vyperStorageFootprintTheory.storage_trace_domain_def,
           vyperStorageFootprintTheory.valid_horizon_def]) >>
     drule_then assume_tac vyperStoragePlaceRegionTheory.storage_subregion_bounds >>
     `w2n root + type_slot_size tv' <= dimword (:256)` by
       metis_tac[vyperStorageFootprintTheory.regions_consistent_def] >>
     `w2n root + delta < dimword (:256)` by
       (fs[vyperValueTheory.type_slot_size_def] >> decide_tac) >>
     `delta < dimword (:256)` by decide_tac >>
     simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w] >> decide_tac) >>
  `(if tr then tload slot t else sload slot t) =
      lookup_storage slot (get_storage cx mid tr)` by
    (irule (INST_TYPE [alpha |-> ``:256``]
       (cj 2 targetSubscriptStorageTheory.target_storage_array_len_ok)) >>
     conj_tac >- (qexists_tac `bop` >> simp[]) >>
     qexistsl_tac [`storage_trace_horizon mid.storage_trace`, `cenv`, `ctx`, `func`,
                   `cap`, `tv`] >> simp[]) >>
  `key_taint (if tr then tn.t_trans else tn.t_stor) slot = {}` by
    (irule (INST_TYPE [alpha |-> ``:256``]
       appendStorageGhostPtrTheory.storage_dead_key_taint_empty) >>
     qexistsl_tac [`storage_trace_horizon mid.storage_trace`,
       `if tr then contract_transient t else contract_storage t`, `tr`,
       `ArrayTV tv (Dynamic cap)`] >>
     simp[vyperValueTheory.type_slot_size_def] >>
     qpat_assum `!H. dead_lo_ok H _ _ _ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` assume_tac) >>
     Cases_on `t.vs_call_ctx.cc_address = cx.txn.target` >>
     Cases_on `tr` >>
     fs[bodyPtrDefsTheory.ghost_inv_at_def, bodyPtrDefsTheory.stor_taint_ok_at_def,
        bodyPtrDefsTheory.dead_lo_ok_def,
        sourceUnitExecutionTheory.cx_dead_def, venomStateTheory.contract_storage_def,
        venomStateTheory.contract_transient_def, vfmStateTheory.lookup_account_def]) >>
  Cases_on `w2n (lookup_storage slot (get_storage cx mid tr)) < cap`
  >- suspend "success"
  >> suspend "capacity"
QED

Resume append_nested_storage_cont_framed[success]:
  Cases_on `cx.txn.is_static` >- suspend "static" >>
  `~t.vs_call_ctx.cc_static` by simp[] >>
  qabbrev_tac `len = w2n (lookup_storage slot (get_storage cx mid tr))` >>
  `append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v mid =
   (INL (), set_storage cx mid tr
      (update_storage slot (n2w (len+1))
        (update_storage (slot+n2w (1+len)) w (get_storage cx mid tr))))` by
    (mp_tac (Q.INST [`len` |-> `len`, `es` |-> `mid`, `w` |-> `w`]
       vyperStorageBackendTheory.append_storage_word_success) >>
     (impl_tac >- simp[Abbr `len`]) >>
     Cases_on `tr` >>
     simp[vyperStorageBackendTheory.set_storage_def]) >>
  suspend "source_success"
QED

Resume append_nested_storage_cont_framed[source_success]:
  `allocas_from lo t` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `len = w2n (if tr then tload slot t else sload slot t)` by simp[Abbr `len`] >>
  drule_all append_nested_storage_success_path >>
  disch_then (qspecl_then [`PG`, `G`, `DF (storage_trace_horizon mid.storage_trace)`]
    strip_assume_tac) >>
  `!D. inst_seq_ptr F D lo ctx func PG G tn (emitted_insts sm sb) t Gf tf` by
    (gen_tac >> drule_all append_nested_storage_success_path >>
     disch_then (qspecl_then [`PG`, `G`, `D`] strip_assume_tac) >>
     metis_tac[fragGasSeqPtrTheory.inst_seq_ptr_ghost_unique]) >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t,G,tn) []
      (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),Gf,tf)` by
    (rpt gen_tac >>
     qpat_assum `run_inst_seq (emitted_insts sm sb) t = OK u`
       (mp_then (Pat `run_inst_seq _ _ = _`) mp_tac
          fragGasOriginPtrLoopTheory.emitted_origin_ptr_path) >>
     simp[EVERY_MEM] >> disch_then irule >> simp[] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all stmtAppendStoragePathPtrTheory.append_storage_word_suffix_code >> strip_tac >>
  `alloca_history func (u with vs_inst_idx := LENGTH sb.cs_current_insts)` by
    (`alloca_inv t` by fs[exprLoweringPropsTheory.stmt_state_rel_def] >>
     `?rest. DROP t.vs_inst_idx bb.bb_instructions = emitted_insts sm sb ++ rest` by
       metis_tac[rich_listTheory.IS_PREFIX_APPEND] >>
     `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sm sb)` by
       (fs[EVERY_MEM] >> metis_tac[]) >>
     drule_all allocaHistoryFragmentTheory.alloca_history_run_inst_seq >> simp[]) >>
  qmatch_asmsub_abbrev_tac `append_place _ _ _ mid = (INL (),ee)` >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
      (mid with gas_obs := tail) = (INL (),ee with gas_obs := tail)` by
    (gen_tac >> mp_tac (Q.INST [`len` |-> `len`,
       `es` |-> `mid with gas_obs := tail`, `w` |-> `w`]
       vyperStorageBackendTheory.append_storage_word_success) >>
     (impl_tac >- (Cases_on `tr` >> simp[Abbr `len`, vyperStorageBackendTheory.get_storage_def])) >>
     Cases_on `tr` >> simp[Abbr `ee`, vyperStorageBackendTheory.set_storage_def,
       vyperStorageBackendTheory.get_storage_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >>
  conj_tac >- (qexistsl_tac [`Gf`, `ee`, `INL ()`,
     `u with vs_inst_idx := LENGTH sb.cs_current_insts`, `tf`] >>
     simp[] >> gen_tac >> disch_tac >>
     `ee.storage_trace = mid.storage_trace /\ ee.scopes = mid.scopes` by
       (Cases_on `tr` >> simp[NoAsms, Abbr `ee`, vyperStorageBackendTheory.set_storage_def]) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- fs[]) >> strip_tac >>
     `regions_consistent (FST H)` by
       fs[vyperStorageFootprintTheory.valid_horizon_def] >>
     qpat_assum `storage_place_observed H _`
       (strip_assume_tac o PURE_REWRITE_RULE
          [vyperStoragePlaceObservedTheory.storage_place_observed_def]) >>
     `w2n root + type_slot_size tv' <= dimword (:256)` by
       metis_tac[vyperStorageFootprintTheory.regions_consistent_def] >>
     `w2n slot = w2n root + delta` by
       (drule_then assume_tac vyperStoragePlaceRegionTheory.storage_subregion_bounds >>
        `w2n root + delta < dimword (:256)` by
          (fs[vyperValueTheory.type_slot_size_def] >> decide_tac) >>
        `delta < dimword (:256)` by decide_tac >>
        simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w]) >>
     `well_formed_type_value (ArrayTV tv (Dynamic cap))` by
       (`well_formed_type_value tv` by
          metis_tac[vyperTypingTheory.evaluate_type_well_formed] >>
        simp[vyperTypingTheory.well_formed_type_value_def,
          vyperValueTheory.type_slot_size_def]) >>
     `local_ptrs_reserved cenv sm /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
      (!x. not_fresh_at sm x ==> not_fresh_at sb x)` by
       (conj_tac >- (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
          qexists_tac `sa` >> simp[]) >>
        `sm.cs_next_var <= sb.cs_next_var` by
          metis_tac[bodyMemAppendFactsTheory.append_storage_word_suffix_grows_mem] >>
        metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
     `ee = set_storage cx mid tr (update_storage slot (n2w (len+1))
         (update_storage (slot+n2w (1+len)) w (get_storage cx mid tr)))` by
       simp[Abbr `ee`] >>
     `dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
     rename1 `MEM (tr,rk,tv') (FST H)` >>
     mp_tac (Q.INST [`z` |-> `u with vs_inst_idx := LENGTH sb.cs_current_insts`,
        `D` |-> `DF H`, `rootk` |-> `rk`, `root` |-> `tv'`]
        append_nested_storage_endpoint_full) >>
     (impl_tac >- (rpt conj_tac >> rewrite_tac[] >> first_assum ACCEPT_TAC)) >>
     strip_tac >>
     `u.vs_current_bb = t.vs_current_bb /\ u.vs_halted = t.vs_halted` by
       (qpat_x_assum `state_frame u = _` mp_tac >> Cases_on `tr` >>
        simp[NoAsms, stateFrameTheory.state_frame_def,
          venomStateTheory.tstore_def, venomStateTheory.sstore_def,
          venomStateTheory.venom_state_component_equality]) >>
     `ghost_sites_placed ctx Gf (u with vs_inst_idx := LENGTH sb.cs_current_insts)` by
       (`EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
          drule_then ACCEPT_TAC append_dynarray_no_param >>
        `alloca_inv t` by
          (qpat_assum `stmt_state_rel H ctx func cenv cx mid t`
             (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
        `cs_extends sm sb` by
          (qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ sm = ((),sb)`
             mp_tac >> POP_ASSUM_LIST kall_tac >>
           metis_tac[ci_mono_def, ci_mono_compile_dynarray_append, pairTheory.SND]) >>
        `(u with vs_inst_idx := LENGTH sb.cs_current_insts).vs_current_bb = sb.cs_current_bb` by simp[] >>
        `(u with vs_inst_idx := LENGTH sb.cs_current_insts).vs_inst_idx = LENGTH sb.cs_current_insts` by simp[] >>
        qpat_assum `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
           (t,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),Gf,tf)`
          (qspecl_then [`DF H`, `{}:(string # num) set`] assume_tac) >>
        irule ghost_sites_placed_compiled_fragment >>
        qpat_assum `gas_origin_ptr_path F _ (t,G,tn) [] (OK _,Gf,tf)` (irule_at Any) >>
        qpat_assum `contract_inv mods exps ctx cenv cx` (irule_at Any) >>
        qpat_assum `cs_extends sm sb` (irule_at Any) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- simp[loweringPostsTheory.stmt_lands_def] >>
     conj_tac >- simp[] >>
     conj_tac >- metis_tac[bodyMemAppendFactsTheory.append_storage_word_suffix_open_mem] >>
     conj_tac >- simp[loweringPostsTheory.cenv_top_ext_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (`storage_well_formed_on cx (ee with gas_obs := []) (FST H) <=>
                    storage_well_formed_on cx ee (FST H)` by
        (irule vyperStorageFootprintTheory.storage_well_formed_on_backends >>
         simp[NoAsms]) >> asm_rewrite_tac[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >-
       (qpat_assum `ghost_sites_placed ctx Gf (u with vs_inst_idx := _)`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
     conj_tac >- (qpat_x_assum `(_ with vs_inst_idx := _).vs_alloca_next = _` mp_tac >>
        simp_tac (srw_ss()) [] >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     conj_tac >- (qpat_assum `ghost_inv_at (DF H) lo d cenv cx ee Gf tf _` mp_tac >>
        rpt (pop_assum kall_tac) >>
        simp_tac (srw_ss()) [bodyPtrDefsTheory.ghost_inv_at_def,
          bodyPtrDefsTheory.stor_taint_ok_at_def] >> metis_tac[]) >>
     `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
       metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     conj_tac >- metis_tac[] >>
     conj_tac >- (qpat_x_assum `(_ with vs_inst_idx := _).vs_allocas = _` mp_tac >>
        simp_tac (srw_ss()) [] >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     conj_tac >- metis_tac[] >>
     `u.vs_memory = t.vs_memory` by
       (qpat_assum `state_frame u = _` mp_tac >> Cases_on `tr` >>
        simp[NoAsms, stateFrameTheory.state_frame_def,
          venomStateTheory.tstore_def, venomStateTheory.sstore_def,
          venomStateTheory.venom_state_component_equality]) >>
     conj_tac >-
       (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.alloca_frame_of_mem_frame) >>
        simp[] >> qexistsl_tac [`H`, `ctx`, `cx`, `func`] >> simp[]) >>
     simp[] >> irule ctor_immutable_kept_from_frame >>
     simp[pred_setTheory.SUBSET_DEF]) >> simp[]
QED


Resume append_nested_storage_cont_framed[capacity]:
  `append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v mid =
     (INR (Error (RuntimeError "append full storage array")),mid)` by
    (irule vyperStorageBackendTheory.append_storage_full >> decide_tac) >>
  `allocas_from lo t` by
    fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  mp_tac (Q.INST [`D` |->
    `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
    `len` |-> `w2n (lookup_storage slot (get_storage cx mid tr))`]
    append_nested_storage_abort_path) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  strip_tac >>
  drule_all stmtAppendStoragePathPtrTheory.append_storage_word_suffix_code >>
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
    ~is_terminator i.inst_opcode) (emitted_insts sm sb)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all bodyUnopFragMemoryTheory.run_inst_seq_abort_zero_path_mem >>
  strip_tac >>
  fs[fragGasModeTheory.gas_marked_path_def] >>
  suspend "capacity_joint"
QED

Resume append_nested_storage_cont_framed[capacity_joint]:
  rename1 `gas_path_mem ctx func t 0 (Abort Revert_abort (r with vs_inst_idx := jm))` >>
  `r with vs_inst_idx := jm = r with vs_inst_idx := j` by
    (qpat_assum `gas_path_mem _ _ _ _ _` mp_tac >>
     qpat_assum `gas_path_ptr F _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     drule gasPathPtrExecTheory.gas_path_ptr_exec >>
     simp[fragExecTheory.exit_result_def] >> strip_tac >>
     drule fragGasPathMemTheory.gas_path_mem_exec >>
     simp[fragExecTheory.exit_result_def] >> strip_tac >>
     `run_from (fuel + fuel') ctx func t = Abort Revert_abort (r with vs_inst_idx := j)` by
       (irule fragGasPathTheory.gas_run_from_fuel_mono >>
        conj_tac >- simp[] >> qexists_tac `fuel` >> simp[]) >>
     `run_from (fuel + fuel') ctx func t = Abort Revert_abort (r with vs_inst_idx := jm)` by
       (irule fragGasPathTheory.gas_run_from_fuel_mono >>
        conj_tac >- simp[] >> qexists_tac `fuel'` >> simp[]) >> gvs[]) >>
  `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (t,G,tn) [] (Abort Revert_abort (r with vs_inst_idx := j),Gf,tf)` by
    (gen_tac >> irule fragGasOriginPtrExecTheory.gas_zero_paths_joint >>
     simp[fragExecTheory.exit_result_def] >>
     conj_tac >- metis_tac[] >>
     irule ptrSafetyTransportTheory.gas_path_ptr_from_no_dead >> first_assum ACCEPT_TAC) >>
  suspend "capacity_exit"
QED

Resume append_nested_storage_cont_framed[capacity_exit]:
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
       (mid with gas_obs := tail) =
     (INR (Error (RuntimeError "append full storage array")),mid with gas_obs := tail)` by
    (gen_tac >> irule vyperStorageBackendTheory.append_storage_full >>
     Cases_on `tr` >>
     fs[vyperStorageBackendTheory.get_storage_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  conj_tac >- (qexistsl_tac [`Gf`, `mid`, `Abort Revert_abort (r with vs_inst_idx := j)`,
    `INR (Error (RuntimeError "append full storage array"))`, `tf`] >>
  simp[fragExecTheory.exit_result_def, bodyPtrDefsTheory.stmt_exit_ptr_def,
    exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def]) >> simp[]
QED

Resume append_nested_storage_cont_framed[static]:
  `allocas_from lo t` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `w2n (if tr then tload slot t else sload slot t) < cap` by simp[] >>
  `t.vs_call_ctx.cc_static` by simp[] >>
  drule_all appendStorageStaticPtrTheory.append_storage_word_static_origin_path >>
  disch_then (qspecl_then [`PG`, `G`] strip_assume_tac) >>
  `((halt_state (set_returndata [] u)) with vs_inst_idx := j).vs_call_ctx.cc_static` by
    (qpat_assum `state_frame u = state_frame t` mp_tac >>
     simp[stateFrameTheory.state_frame_def, venomStateTheory.halt_state_def,
          venomStateTheory.set_returndata_def]) >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
      (mid with gas_obs := tail) =
      (INR (Error (RuntimeError "write in static context")),mid with gas_obs := tail)` by
    (gen_tac >> irule stmtSimAppendStorageTheory.append_storage_static >>
     Cases_on `tr` >> gvs[vyperStorageBackendTheory.get_storage_def]) >>
  qabbrev_tac `cursor = u with vs_inst_idx := j` >>
  `halt_state (set_returndata [] cursor) =
   (halt_state (set_returndata [] u) with vs_inst_idx := j)` by
    simp[Abbr `cursor`, venomStateTheory.halt_state_def,
         venomStateTheory.set_returndata_def, venomStateTheory.venom_state_component_equality] >>
  `u.vs_requests = t.vs_requests` by
    (qpat_assum `state_frame u = state_frame t`
        (mp_tac o BETA_RULE o AP_TERM ``\q:venom_state. q.vs_requests``) >>
     simp[NoAsms,stateFrameTheory.state_frame_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  conj_tac >- (qexistsl_tac [`Gf`, `mid`,
    `Abort ExHalt_abort ((halt_state (set_returndata [] u)) with vs_inst_idx := j)`,
    `INR (Error (RuntimeError "write in static context"))`, `tf`] >>
    simp[fragExecTheory.exit_result_def, bodyPtrDefsTheory.stmt_exit_ptr_def,
      exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def] >>
    rpt strip_tac
    >- (qpat_assum `halt_state (set_returndata [] cursor) = _`
          (fn th => REWRITE_TAC [GSYM th]) >>
        irule storage_static_result_ok_at_cursor >>
        qexistsl_tac [`bb`, `func`, `i`, `tr`] >> simp[Abbr `cursor`]) >>
    irule static_write_request_agreement_abort >>
    simp[venomStateTheory.halt_state_def, venomStateTheory.set_returndata_def] >>
    `stmt_state_rel H ctx func cenv cx mid t` by
      (qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then strip_assume_tac) >> simp[]) >>
    qpat_assum `stmt_state_rel H ctx func cenv cx mid t`
      (mp_tac o MATCH_MP stmt_state_rel_state_rel) >>
    simp[NoAsms,state_rel_def]) >> simp[]
QED

Finalise append_nested_storage_cont_framed

Theorem append_outcome_scopes[local]:
  eval_stmt cx (Append bt e) es = (res,ee) ==>
  MAP FDOM ee.scopes = MAP FDOM es.scopes /\
  res <> INR BreakException /\ res <> INR ContinueException
Proof
  strip_tac >> conj_tac
  >- (qpat_x_assum `eval_stmt _ _ _ = _` mp_tac >>
      Cases_on `target_argument_rechecks cx bt e` >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, return_def, AllCaseEqs()] >>
      strip_tac >>
      `MAP FDOM (SND (eval_target_reference cx bt es)).scopes =
       MAP FDOM es.scopes` by
        (rewrite_tac[cj 3 eval_base_place_reference_bridge] >>
         Cases_on `eval_base_place cx bt es` >>
         metis_tac[eval_base_place_preserves_scopes_dom, pairTheory.SND]) >>
      gvs[] >>
      qmatch_asmsub_rename_tac `eval_target_reference _ _ _ = (INL result,_)` >>
      PairCases_on `result` >>
      gvs[bind_def, ignore_bind_def, AllCaseEqs()] >>
      imp_res_tac vyperPlaceFramesTheory.get_place_state >>
      imp_res_tac eval_expr_preserves_scopes_dom >>
      imp_res_tac read_result_state >> imp_res_tac append_place_scopes_dom >>
      gvs[return_def] >>
      qpat_x_assum `recheck_target_indices _ _ _ = _`
        (mp_tac o AP_TERM ``SND : (unit + exception) # evaluation_state -> evaluation_state``) >>
      simp[vyperEvalFrameTheory.recheck_target_indices_state] >> strip_tac >> gvs[]) >>
  Cases_on `res` >> simp[] >>
  irule (cj 1 vyperTypeEvalProofsTheory.stmt_no_control_escape_eval_no_loop_control) >>
  qexistsl_tac [`cx`, `Append bt e`, `es`, `ee`] >>
  simp[stmt_no_control_escape_def]
QED

Theorem append_return_buf_sep:
  return_buf_frame d cenv sa s0 /\ return_buf_sep d cenv es s0 /\
  local_ptrs_reserved cenv sa /\ cenv' = cenv /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0) /\
  gas_outcome_full F (DF,lo,explicit,ctx,func,PG) tops cx st0
    (eval_stmt cx (Append bt e)) (es,s0,G0,tn0)
    (\H res ee G tn t. ?cenv''.
      stmt_lands lctx sb res t /\ ~t.vs_halted /\
      (res = INL () ==> ~block_is_terminated sb /\ cenv'' = cenv') /\
      cenv_top_ext cenv cenv'' ee.scopes /\
      stmt_state_rel H ctx func cenv'' cx ee t /\
      storage_well_formed_on cx ee (FST H) /\
      return_buf_frame d cenv'' sb t /\ alloca_history func t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv'' cx ee G tn t /\
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
             lookup_var x t = SOME w) /\
      (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
               FLOOKUP t.vs_allocas aid = SOME b) /\
      (!x. not_fresh_at sa x ==>
           FLOOKUP G x = FLOOKUP G0 x /\
           op_taint tn (Var x) = op_taint tn0 (Var x)) /\
      alloca_frame cenv es sa s0 cenv'' ee t /\
      (!aid off sz i.
         FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
         (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                    off + sz <= b \/ b + sz' <= off) /\
         off <= i /\ i < off + sz /\ i IN tn.t_mem ==>
         i IN tn0.t_mem) /\
      post t tn) R ==>
  gas_outcome_full F (DF,lo,explicit,ctx,func,PG) tops cx st0
    (eval_stmt cx (Append bt e)) (es,s0,G0,tn0)
    (\H res ee G tn t. ?cenv''.
      stmt_lands lctx sb res t /\ ~t.vs_halted /\
      (res = INL () ==> ~block_is_terminated sb /\ cenv'' = cenv') /\
      cenv_top_ext cenv cenv'' ee.scopes /\
      stmt_state_rel H ctx func cenv'' cx ee t /\
      storage_well_formed_on cx ee (FST H) /\
      return_buf_frame d cenv'' sb t /\ alloca_history func t /\
      return_buf_sep d cenv'' ee t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv'' cx ee G tn t /\
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
             lookup_var x t = SOME w) /\
      (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
               FLOOKUP t.vs_allocas aid = SOME b) /\
      (!x. not_fresh_at sa x ==>
           FLOOKUP G x = FLOOKUP G0 x /\
           op_taint tn (Var x) = op_taint tn0 (Var x)) /\
      alloca_frame cenv es sa s0 cenv'' ee t /\
      (!aid off sz i.
         FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
         (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                    off + sz <= b \/ b + sz' <= off) /\
         off <= i /\ i < off + sz /\ i IN tn.t_mem ==>
         i IN tn0.t_mem) /\
      post t tn) R
Proof
  strip_tac >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ _ _` (fn outcome =>
    qpat_assum `return_buf_frame d cenv sa s0` (fn frame =>
      qpat_assum `return_buf_sep d cenv es s0` (fn sep =>
        assume_tac (MATCH_MP gas_outcome_full_return_buf_allocas
          (LIST_CONJ [outcome,frame,sep]))))) >>
  irule gas_outcome_full_post_source >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ (\H res ee G tn t. _ /\
       (!bw cap. d = SOME (bw,cap) ==> allocas_from _ t)) R` (irule_at Any) >>
  simp[] >> rpt gen_tac >>
  disch_then (map_every strip_assume_tac o CONJUNCTS) >>
  `ee with gas_obs := [] = ee` by
    (qpat_x_assum `ee.gas_obs = []` (fn th => simp[GSYM th])) >>
  `eval_stmt cx (Append bt e) (es with gas_obs := xs) = (res,ee)` by
    (qpat_assum `ee with gas_obs := [] = ee` (fn eq =>
       qpat_assum `!tail. eval_stmt _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [listTheory.APPEND_NIL,eq])))) >>
  drule_then strip_assume_tac append_outcome_scopes >>
  `res = INL ()` by
    (qpat_assum `stmt_lands lctx sb res t`
       (strip_assume_tac o REWRITE_RULE [stmt_lands_def]) >> gvs[]) >>
  `cenv'' = cenv'` by fs[] >>
  `valid_horizon cx st0 H es.storage_trace` by
    (mp_tac (Q.INST [`st` |-> `es with gas_obs := xs`,
       `f` |-> `eval_stmt cx (Append bt e)`,
       `res` |-> `res`, `st'` |-> `ee`, `H` |-> `H`,
       `st0` |-> `st0`, `cx` |-> `cx`]
       (INST_TYPE [alpha |-> oneSyntax.one_ty] valid_horizon_frame)) >>
     simp[evaluate_storage_trace_frame]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by metis_tac[] >>
  qexists_tac `cenv''` >> asm_rewrite_tac[] >>
  irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
  conj_tac >- fs[arithmeticTheory.ADD_COMM] >>
  qexistsl_tac [`H`,`ctx`,`cx`,`es`,`func`,`s0`,`sa`] >> simp[]
QED

Theorem append_memory_copy_suffix_parts[local]:
  compile_dynarray_append cenv bop src 32 stride elem elem cap F LocMemory a0 = ((),a9) <=>
  ?len valid data off dst next a1 a2 a3 a4 a5 a6 a7 a8.
    emit_op MLOAD [bop] a0 = (len,a1) /\
    emit_op LT [len; Lit (n2w cap)] a1 = (valid,a2) /\
    emit_void ASSERT [valid] a2 = ((),a3) /\
    emit_op ADD [bop; Lit 32w] a3 = (data,a4) /\
    emit_op MUL [len; Lit (n2w stride)] a4 = (off,a5) /\
    emit_op ADD [data; off] a5 = (dst,a6) /\
    compile_store_memory cenv src dst elem elem a6 = ((),a7) /\
    emit_op ADD [len; Lit 1w] a7 = (next,a8) /\
    emit_void MSTORE [bop; next] a8 = ((),a9)
Proof
  simp[compile_dynarray_append_def, contextTheory.compile_ptr_load_def,
       contextTheory.compile_ptr_store_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def,
       fresh_var_def, fresh_id_def, emit_def] >>
  pairarg_tac >> simp[] >> eq_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `(\(_0,cs'). _) _ = _` mp_tac >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  goal_assum (drule_at Any) >> simp[]
QED


Theorem append_memory_robust_array:
  (!mem. mem_agree_outside old_taint old_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) off mem) /\
  (!j. j < LENGTH vs ==> val_wf tv (EL j vs)) /\
  mem_word_at off new_memory = n2w (LENGTH vs + 1) /\
  DISJOINT {i | off <= i /\ i < off + 32} new_taint /\
  (!mem. mem_agree_outside new_taint new_memory mem ==>
    val_in_memory tv v (off + 32 + LENGTH vs * type_memory_size tv) mem) /\
  (!i. ~(off <= i /\ i < off + 32) /\
       ~(off + 32 + LENGTH vs * type_memory_size tv <= i /\
         i < off + 32 + (LENGTH vs + 1) * type_memory_size tv) ==>
    mem_bytes_at i 1 new_memory = mem_bytes_at i 1 old_memory /\
    (i IN new_taint <=> i IN old_taint)) ==>
  !mem. mem_agree_outside new_taint new_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic cap))
      (ArrayV (DynArrayV (vs ++ [v]))) off mem
Proof
  strip_tac >> match_mp_tac normalizationPrefixPtrTheory.robust_dynarray_clean_count_assemble >>
  simp[LENGTH_APPEND] >> qx_gen_tac `j` >> strip_tac >>
  Cases_on `j = LENGTH vs`
  >- (qpat_x_assum `j = LENGTH vs` SUBST_ALL_TAC >>
      simp_tac (srw_ss()) [EL_APPEND_EQN] >>
      qpat_assum `!mem. mem_agree_outside new_taint new_memory mem ==> _` mp_tac >>
      simp_tac (srw_ss()) [arithmeticTheory.ADD_ASSOC, arithmeticTheory.ADD_COMM]) >>
  `j < LENGTH vs` by decide_tac >>
  `val_wf tv (EL j vs)` by metis_tac[] >>
  `val_footprint tv (EL j vs) <= type_memory_size tv` by
    metis_tac[exprSimPropsTheory.val_footprint_le] >>
  `(j+1) * type_memory_size tv <= LENGTH vs * type_memory_size tv` by simp[] >>
  `!mem. mem_agree_outside old_taint old_memory mem ==>
    val_in_memory tv (EL j vs) (off+32+j*type_memory_size tv) mem` by
    (rpt strip_tac >>
     `val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) off mem` by
       metis_tac[] >>
     `elems_in_memory vs (off+32) tv mem` by
       (qpat_assum `val_in_memory (ArrayTV _ _) _ _ _`
          (strip_assume_tac o PURE_ONCE_REWRITE_RULE [val_in_memory_def]) >>
        fs[]) >>
     drule_all exprSimAggregateEncodingTheory.elems_in_memory_EL >> simp[]) >>
  simp[EL_APPEND_EQN] >>
  match_mp_tac robust_val_in_memory_exterior_frame >>
  qexistsl_tac [`old_taint`, `old_memory`,
    `{i | off <= i /\ i < off+32} UNION
     {i | off+32+LENGTH vs*type_memory_size tv <= i /\
          i < off+32+(LENGTH vs+1)*type_memory_size tv}`] >>
  simp[]
  >- (qpat_assum `!mem. mem_agree_outside old_taint old_memory mem ==>
         val_in_memory tv (EL j vs) _ mem` mp_tac >>
      simp_tac (srw_ss()) [DECIDE ``off+32+n:num = off+(n+32)``]) >>
  rpt strip_tac >> first_assum irule >>
  qpat_assum `(j+1) * type_memory_size tv <= _` mp_tac >>
  simp[arithmeticTheory.RIGHT_ADD_DISTRIB] >> decide_tac
QED

Theorem append_memory_load_ready:
  emit_op MLOAD [Var p] a = (lop,b) /\ fn_has_code a b func /\
  lookup_var p s = SOME bp /\ ptr_covers G tn p s 32 /\
  (!i. w2n bp <= i /\ i < w2n bp+32 ==> i NOTIN tn.t_mem) /\
  w2n bp+32 <= s.vs_alloca_next /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?x t Gf tf.
    lop = Var x /\ not_fresh_at b x /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    lookup_var x t = SOME (mload (w2n bp) s) /\
    op_taint tf lop = {} /\ op_prov Gf lop = NONE /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  strip_tac >> drule emitHelperPropsTheory.emitted_insts_emit_op >> strip_tac >>
  rename1 `lop = Var x` >>
  qabbrev_tac `u = update_var x (mload (w2n bp) s) s` >>
  `run_inst_seq (emitted_insts a b) s = OK u` by
    simp[Abbr `u`, run_inst_seq_def, venomStateTheory.eval_operand_def,
      venomExecSemanticsTheory.step_inst_base_opcode_eqs,
      venomExecSemanticsTheory.exec_read1_def, venomInstTheory.mk_inst_def] >>
  drule_all (Q.SPECL [`a`,`lop`,`b`,`p`,`s`,`u`,`bp`,`G`,`tn`,`ARB`,`ctx`,`PG`,`ARB`]
     decoderNavigationPtrTheory.emit_mload_clean_endpoint_ptr_origin_core_exact_frame) >>
  disch_then (qspecl_then [`ctx`,`PG`,`ARB`] (qx_choosel_then [`Gf`,`tf`] strip_assume_tac)) >>
  qexistsl_tac [`x`,`u with vs_inst_idx := LENGTH b.cs_current_insts`,`Gf`,`tf`] >>
  `a.cs_current_bb = b.cs_current_bb` by
    (drule exprLoweringPropsTheory.emit_op_same_blocks >> simp[exprLoweringPropsTheory.same_blocks_def]) >>
  `not_fresh_at b x` by metis_tac[typedMemoryCopyTheory.typed_copy_emit_op_fresh] >>
  `x = STRING #"%" (toString a.cs_next_var)` by
    (drule emitHelperPropsTheory.emitted_insts_emit_op >> simp[]) >>
  `!y. not_fresh_at a y ==> y <> x` by
    (simp[not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  simp[typed_copy_state_frame_def, Abbr `u`, ptrDisciplineTheory.allocas_from_def,
    ptrDisciplineTheory.allocas_below_fmp_def, venomStateTheory.update_var_def,
    venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE,
    venomStateTheory.venom_state_component_equality] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem append_memory_test_ready[local]:
  emit_op LT [lop; Lit (n2w cap)] a = (valid,b) /\ fn_has_code a b func /\
  eval_operand lop s = SOME len /\ cap < dimword (:256) /\
  op_taint tn lop = {} /\ op_prov G lop = NONE /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?x t Gf tf.
    valid = Var x /\ not_fresh_at b x /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand valid t = SOME (bool_to_word (w2n len < cap)) /\
    op_taint tf valid = {} /\ op_prov Gf valid = NONE /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  qabbrev_tac `w = bool_to_word (w2n len < cap)` >>
  `!out. step_inst_base (mk_inst a.cs_next_id LT [lop; Lit (n2w cap)] [out]) s =
    OK (update_var out w s)` by
    simp[Abbr `w`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
      venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_pure2_def,
      venomStateTheory.eval_operand_def] >>
  `!D out. ptr_inst_ok D lo 0 ctx func G tn
    (mk_inst a.cs_next_id LT [lop; Lit (n2w cap)] [out]) s` by
    (rpt gen_tac >> irule ptrSafetyTransportTheory.ptr_inst_ok_lower_bound_transport >>
     conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `0` >> simp[] >>
     irule bodyPtrBopScalarStepTheory.bop_scalar_ptr_inst_ok >>
     simp[ptrDisciplineTheory.op_prov_def, ptrDisciplineTheory.op_taint_def]) >>
  `!out. inst_mem_below_frontier (mk_inst a.cs_next_id LT [lop; Lit (n2w cap)] [out]) s /\
    inst_dload_in_section (mk_inst a.cs_next_id LT [lop; Lit (n2w cap)] [out]) s` by
    (simp[memSafeRunTheory.inst_dload_in_section_def, venomInstTheory.mk_inst_def] >>
     simp[GSYM venomInstTheory.mk_inst_def, instMemFrontierTheory.below_frontier_no_ranges,
       venomInstTheory.mk_inst_def]) >>
  `LT <> INVOKE /\ LT <> GAS /\ ~is_terminator LT` by
    simp[venomInstTheory.is_terminator_def] >>
  qabbrev_tac `x = STRING #"%" (toString a.cs_next_var)` >>
  `valid = Var x /\ not_fresh_at b x` by
    (drule emitHelperPropsTheory.emitted_insts_emit_op >>
     simp[Abbr `x`] >> metis_tac[typedMemoryCopyTheory.typed_copy_emit_op_fresh]) >>
  qabbrev_tac `u = update_var x w s` >>
  qabbrev_tac `ins = mk_inst a.cs_next_id LT [lop; Lit (n2w cap)] [x]` >>
  qabbrev_tac `t = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `Gf = step_prov PG G ins u` >>
  qabbrev_tac `tf = step_taint ins s u tn` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    eval_operand valid t = SOME w /\ typed_copy_state_frame a 0 0 s t /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts` by
    (gen_tac >> mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`, `opc` |-> `LT`,
      `args` |-> `[lop; Lit (n2w cap)]`, `op` |-> `valid`, `s` |-> `s`,
      `off` |-> `0`, `len` |-> `0`, `w` |-> `w`, `ctx` |-> `ctx`,
      `lo` |-> `lo`, `G` |-> `G`, `tn` |-> `tn`, `func` |-> `func`,
      `D` |-> `D`, `PG` |-> `PG`, `explicit` |-> `explicit`]
      (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_emit_op_path)) >>
     simp[Abbr `t`, Abbr `Gf`, Abbr `tf`, Abbr `ins`, Abbr `u`] >> metis_tac[]) >>
  `!y. not_fresh_at a y ==> y <> x` by
    (simp[Abbr `x`, not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  qexistsl_tac [`x`,`t`,`Gf`,`tf`] >> simp[] >>
  mp_tac (Q.INST [`opc` |-> `LT`, `ops` |-> `[lop; Lit (n2w cap)]`,
      `tn` |-> `tn`, `G` |-> `G`, `PG` |-> `PG`, `u` |-> `u`, `s` |-> `s`,
      `tmp` |-> `x`, `id` |-> `a.cs_next_id`]
    bodyPtrBopScalarStepTheory.bop_scalar_ghost_frame) >>
  simp[Abbr `Gf`, Abbr `tf`, Abbr `ins`, Abbr `t`, Abbr `u`, ptrDisciplineTheory.op_prov_def, ptrDisciplineTheory.op_taint_def,
    ptrDisciplineTheory.allocas_from_def, ptrDisciplineTheory.allocas_below_fmp_def,
    venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE, Abbr `w`] >> metis_tac[]
QED

Theorem append_memory_add_offset[local]:
  emit_op ADD [Var p;op] a = (dst,b) /\ fn_has_code a b func /\
  lookup_var p s = SOME bp /\ eval_operand op s = SOME (n2w delta) /\
  op_taint tn op = {} /\ ptr_covers G tn p s extent /\ delta + n <= extent /\
  w2n bp + delta < dimword (:256) /\ not_fresh_at a p /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?x t Gf tf.
    dst = Var x /\ not_fresh_at b x /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    lookup_var x t = SOME (n2w (w2n bp + delta)) /\ ptr_covers Gf tf x t n /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  `eval_operand (Var p) s = SOME bp /\ op_taint tn (Var p) = {}` by
    (simp[venomStateTheory.eval_operand_def] >> fs[ptr_covers_def]) >>
  `!D. ?out t G' tn'.
    dst = Var out /\ not_fresh_at b out /\
    t = (update_var out (bp + n2w delta) s with vs_inst_idx := SUC s.vs_inst_idx) /\
    G' = step_prov PG G (mk_inst a.cs_next_id ADD [Var p;op] [out])
      (update_var out (bp + n2w delta) s) /\
    tn' = step_taint (mk_inst a.cs_next_id ADD [Var p;op] [out]) s
      (update_var out (bp + n2w delta) s) tn /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn') /\
    eval_operand dst t = SOME (bp + n2w delta) /\ t.vs_memory = s.vs_memory /\
    typed_copy_state_frame a 0 0 s t /\ ~t.vs_halted /\
    t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts` by
    (gen_tac >> mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`, `opc` |-> `ADD`,
      `left` |-> `Var p`, `right` |-> `op`, `op` |-> `dst`, `s` |-> `s`,
      `off` |-> `0`, `len` |-> `0`, `w` |-> `bp + n2w delta`, `ctx` |-> `ctx`,
      `x` |-> `bp`, `y` |-> `n2w delta`, `lo` |-> `lo`, `G` |-> `G`, `tn` |-> `tn`,
      `func` |-> `func`, `D` |-> `D`, `PG` |-> `PG`, `explicit` |-> `explicit`]
      (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_binop_path)) >> simp[]) >>
  qpat_assum `!D. ?out t G' tn'. _` (qspec_then `ARB` strip_assume_tac) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')` by
    (gen_tac >> qpat_assum `!D. ?out t G' tn'. _` (qspec_then `D` strip_assume_tac) >> gvs[]) >>
  `out = STRING #"%" (toString a.cs_next_var)` by
    (drule emitHelperPropsTheory.emitted_insts_emit_op >> simp[]) >>
  `!y. not_fresh_at a y ==> y <> out` by
    (simp[not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `ptr_covers G' tn' out t n` by
    (`p <> out` by metis_tac[] >>
     mp_tac (Q.SPECL [`PG`,`G`,`tn`,`s`,`p`,`op`,`out`,`a.cs_next_id`,`bp`,`delta`,`extent`,`n`]
       typed_copy_origin_ptr_offset_covers) >>
     simp[ptr_covers_def, venomStateTheory.lookup_var_def]) >>
  `bp + n2w delta = n2w (w2n bp + delta)` by
    simp[GSYM wordsTheory.word_add_n2w] >>
  qexistsl_tac [`out`,`t`,`G'`,`tn'`] >>
  gvs[venomStateTheory.eval_operand_def] >>
  simp[typed_copy_origin_ptr_binop_ghost_frame, ptrDisciplineTheory.allocas_from_def,
    ptrDisciplineTheory.allocas_below_fmp_def] >>
  rpt strip_tac >>
  `x <> STRING #"%" (toString a.cs_next_var)` by
    (fs[not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  simp[typed_copy_origin_ptr_binop_ghost_frame] >>
  gvs[venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
      finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem append_frame_inst_idx:
  typed_copy_state_frame a off len s t ==>
  typed_copy_state_frame a off len s (t with vs_inst_idx := i)
Proof
  rw[typed_copy_state_frame_def, venomStateTheory.lookup_var_def] >>
  fs[venomStateTheory.venom_state_component_equality]
QED

Theorem append_memory_guard_path:
  compile_ptr_load ctor imm loc bop a = (lop,b) /\
  emit_op LT [lop; Lit (n2w cap)] b = (valid,c) /\
  emit_void ASSERT [valid] c = ((),d) /\ fn_has_code a d func /\
  eval_operand bop s = SOME bp /\ mload (w2n bp) s = n2w len /\
  ((loc = LocMemory /\ (?p. bop = Var p /\ ptr_covers G tn p s 32) /\
    (!i. w2n bp <= i /\ i < w2n bp+32 ==> i NOTIN tn.t_mem) /\
    w2n bp+32 <= s.vs_alloca_next) \/
   (loc = LocCode /\ ctor /\ copy_old_operand a bop /\
    op_taint tn bop = {} /\ op_prov G bop = NONE /\
    w2n bp+32 <= lo /\ lo <= s.vs_alloca_next /\ mem_word_taint tn.t_mem (w2n bp) = {} /\
    (!region. imm = SOME region ==> eval_operand region s = SOME 0w /\
      copy_old_operand a region /\ op_taint tn region = {} /\ op_prov G region = NONE))) /\
  len <= cap /\ cap < dimword (:256) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  if len < cap then
    ?x t Gf tf.
      lop = Var x /\ not_fresh_at d x /\ lookup_var x t = SOME (n2w len) /\
      op_taint tf lop = {} /\ op_prov Gf lop = NONE /\
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK t,Gf,tf)) /\
      allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
      tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
      tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
      ~t.vs_halted /\ t.vs_current_bb = d.cs_current_bb /\
      t.vs_inst_idx = LENGTH d.cs_current_insts /\
      (!x. not_fresh_at a x ==> not_fresh_at d x /\ lookup_var x t = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
  else
    ?r Gf tf. (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort r,Gf,tf))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ci_mono a b /\ ci_mono b c /\ ci_mono c d` by
    metis_tac[exprLoweringPropsTheory.ci_mono_compile_ptr_load,typed_copy_emit_op_mono,
       exprLoweringPropsTheory.ci_mono_emit_void,pairTheory.SND] >>
  `cs_extends a b /\ cs_extends b c /\ cs_extends c d` by fs[ci_mono_def] >>
  `fn_has_code a b func /\ fn_has_code b c func /\ fn_has_code c d func` by
    metis_tac[fragExecTheory.fn_has_code_split, compileEnvTheory.cs_extends_trans] >>
  `!x. (not_fresh_at a x ==> not_fresh_at b x) /\
       (not_fresh_at b x ==> not_fresh_at c x) /\
       (not_fresh_at c x ==> not_fresh_at d x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono, ci_mono_def] >>
  `?x t1 G1 tn1. lop = Var x /\ not_fresh_at b x /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t1,G1,tn1)) /\
    lookup_var x t1 = SOME (n2w len) /\ op_taint tn1 lop = {} /\ op_prov G1 lop = NONE /\
    typed_copy_state_frame a 0 0 s t1 /\ t1.vs_memory = s.vs_memory /\ allocas_from lo t1 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t1) /\
    ~t1.vs_halted /\ t1.vs_current_bb = b.cs_current_bb /\
    t1.vs_inst_idx = LENGTH b.cs_current_insts /\
    tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\ tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> lookup_var x t1 = lookup_var x s /\
      FLOOKUP G1 x = FLOOKUP G x /\ op_taint tn1 (Var x) = op_taint tn (Var x))`
    by suspend "load" >>
  `eval_operand lop t1 = SOME (n2w len)` by simp[venomStateTheory.eval_operand_def] >>
  drule_all append_memory_test_ready >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t1,G1,tn1) [] (OK t2,G2,tn2)` >>
  `eval_operand valid t2 = SOME (bool_to_word (len < cap))` by simp[] >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t2,G2,tn2)` by
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans] >>
  Cases_on `len < cap` >> simp[]
  >- suspend "success" >> suspend "capacity"
QED

Resume append_memory_guard_path[load]:
  qpat_x_assum `(loc = LocMemory /\ _) \/ _` strip_assume_tac
  >- (gvs[contextTheory.compile_ptr_load_def,venomStateTheory.eval_operand_def] >>
      drule_all append_memory_load_ready >>
      disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
      qexistsl_tac [`x`,`t`,`Gf`,`tf`] >> simp[venomStateTheory.eval_operand_def]) >>
  gvs[] >>
  drule_all bodyFullExtendBoundsTheory.extend_guard_code_length >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `?x. lop = Var x` by
    (qpat_assum `compile_ptr_load T imm LocCode bop a = _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     simp[contextTheory.compile_ptr_load_def] >> Cases_on `imm`
     >- (simp[contextTheory.compile_imm_load_word_def] >> strip_tac >>
         drule emitHelperPropsTheory.emitted_insts_emit_op >> simp[]) >>
     strip_tac >> drule contextTheory.compile_imm_load_word_ctor_result >> simp[]) >>
  qpat_x_assum `lop = Var x` SUBST_ALL_TAC >>
  qexistsl_tac [`x`,`t`,`Gf`,`tf`] >> fs[venomStateTheory.eval_operand_def] >>
  conj_tac
  >- (drule fragFuelExprHelpersTheory.compile_ptr_load_var >> simp[not_fresh_at_def,fragFuelTheory.var_below_def]) >>
  qpat_assum `typed_copy_state_frame a 0 0 s t`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
  fs[venomStateTheory.venom_state_component_equality,ptrDisciplineTheory.allocas_from_def,
    ptrDisciplineTheory.allocas_below_fmp_def] >> metis_tac[]
QED

Resume append_memory_guard_path[success]:
  qpat_x_assum `lop = Var x` SUBST_ALL_TAC >>
  `run_inst_seq (emitted_insts c d) t2 = OK t2` by
    (irule appendStorageStageTransportPtrTheory.emit_append_assert_actual >> qexists_tac `valid` >> simp[]) >>
  qabbrev_tac `u = t2 with vs_inst_idx := LENGTH d.cs_current_insts` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t2,G2,tn2) [] (OK u,G2,tn2)` by
    (gen_tac >>
     mp_tac (Q.INST [`sa` |-> `c`, `sb` |-> `d`, `op` |-> `valid`,
      `s` |-> `t2`, `t` |-> `t2`, `G` |-> `G2`, `tn` |-> `tn2`, `PG` |-> `PG`]
      decoderGuardClampCorePtrTheory.emit_assert_endpoint_ptr_origin_core) >>
     simp[] >> disch_then (mp_tac o Q.SPECL [`D`,`lo`,`explicit`,`ctx`,`func`] o CONJUNCT1) >>
     simp[Abbr `u`]) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G2,tn2)` by
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans] >>
  `typed_copy_state_frame a 0 0 s t2` by
    metis_tac[typedMemoryCopyTheory.typed_copy_state_frame_mono, typed_copy_state_frame_trans] >>
  `typed_copy_state_frame a 0 0 s u` by
    (simp[Abbr `u`] >> irule append_frame_inst_idx >> simp[]) >>
  `d.cs_current_bb = c.cs_current_bb` by
    (drule exprLoweringPropsTheory.emit_void_same_blocks >> simp[exprLoweringPropsTheory.same_blocks_def]) >>
  qexistsl_tac [`u`, `G2`, `tn2`] >>
  simp[Abbr `u`, venomStateTheory.lookup_var_def, ptrDisciplineTheory.op_prov_def,
    ptrDisciplineTheory.allocas_from_def, ptrDisciplineTheory.allocas_below_fmp_def] >>
  fs[venomStateTheory.lookup_var_def, ptrDisciplineTheory.op_prov_def,
    ptrDisciplineTheory.allocas_from_def, ptrDisciplineTheory.allocas_below_fmp_def] >>
  metis_tac[]
QED

Resume append_memory_guard_path[capacity]:
  drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
  `d.cs_current_bb = c.cs_current_bb` by
    (drule exprLoweringPropsTheory.emit_void_same_blocks >> simp[exprLoweringPropsTheory.same_blocks_def]) >>
  mp_tac (Q.SPECL [`c`,`d`,`func`,`[mk_inst c.cs_next_id ASSERT [valid] []]`]
    fragExecTheory.fn_has_code_same_block) >> simp[] >> strip_tac >>
  `get_instruction bb t2.vs_inst_idx = SOME (mk_inst c.cs_next_id ASSERT [valid] [])` by simp[] >>
  `eval_operand valid t2 = SOME 0w` by fs[venomExecSemanticsTheory.bool_to_word_def] >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t2,G2,tn2) []
    (Abort Revert_abort (revert_state (set_returndata [] t2)),G2,tn2)` by
    (gen_tac >>
     mp_tac (Q.INST [`s` |-> `t2`,`fn` |-> `func`,`bb` |-> `bb`,
       `id` |-> `c.cs_next_id`,`op` |-> `valid`,`tn` |-> `tn2`,
       `lo` |-> `lo`,`ctx` |-> `ctx`,`G` |-> `G2`,`PG` |-> `PG`]
        entryChecksRejectJointTheory.assert_revert_origin_ptr) >> simp[]) >>
  qexistsl_tac [`revert_state (set_returndata [] t2)`,`G2`,`tn2`] >>
  gen_tac >> metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]
QED

Finalise append_memory_guard_path

Theorem append_memory_address_ready[local]:
  emit_op ADD [Var p; Lit 32w] a = (dop,b) /\
  emit_op MUL [lop; Lit (n2w stride)] b = (off,c) /\
  emit_op ADD [dop;off] c = (dst,d) /\ fn_has_code a d func /\
  not_fresh_at a p /\ (!x. lop = Var x ==> not_fresh_at a x) /\
  lookup_var p s = SOME bp /\ eval_operand lop s = SOME (n2w len) /\
  ptr_covers G tn p s (32+cap*stride) /\ op_taint tn lop = {} /\
  0 < stride /\ len < cap /\ w2n bp + (32+cap*stride) < dimword (:256) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?x t Gf tf.
    dst = Var x /\ not_fresh_at d x /\
    lookup_var x t = SOME (n2w (w2n bp+32+len*stride)) /\
    ptr_covers Gf tf x t stride /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    ~t.vs_halted /\ t.vs_current_bb = d.cs_current_bb /\
    t.vs_inst_idx = LENGTH d.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> not_fresh_at d x /\
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tf (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  `ci_mono a b /\ ci_mono b c /\ ci_mono c d` by metis_tac[typed_copy_emit_op_mono] >>
  `cs_extends a b /\ cs_extends b c /\ cs_extends c d` by fs[ci_mono_def] >>
  `fn_has_code a b func /\ fn_has_code b c func /\ fn_has_code c d func` by
    metis_tac[fragExecTheory.fn_has_code_split, compileEnvTheory.cs_extends_trans] >>
  `!x. (not_fresh_at a x ==> not_fresh_at b x) /\
       (not_fresh_at b x ==> not_fresh_at c x) /\
       (not_fresh_at c x ==> not_fresh_at d x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono, ci_mono_def] >>
  `eval_operand (Lit 32w) s = SOME (n2w 32) /\ op_taint tn (Lit 32w) = {} /\
   32 + cap*stride <= 32+cap*stride /\ w2n bp + 32 < dimword (:256)` by
    (simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >> decide_tac) >>
  mp_tac (Q.INST [`delta` |-> `32`, `n` |-> `cap*stride`, `extent` |-> `32+cap*stride`,
    `op` |-> `Lit 32w`, `dst` |-> `dop`, `a` |-> `a`, `b` |-> `b`,
    `s` |-> `s`, `bp` |-> `bp`, `p` |-> `p`, `G` |-> `G`, `tn` |-> `tn`,
    `func` |-> `func`, `ctx` |-> `ctx`, `lo` |-> `lo`, `PG` |-> `PG`,
    `explicit` |-> `explicit`] append_memory_add_offset) >>
  simp[] >> strip_tac >>
  rename1 `dop = Var vdata` >>
  qpat_x_assum `dop = Var vdata` SUBST_ALL_TAC >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK q1,G1,tn1)` >>
  `q1.vs_labels = s.vs_labels` by
    fs[typed_copy_state_frame_def, venomStateTheory.venom_state_component_equality] >>
  `eval_operand lop q1 = SOME (n2w len) /\ op_taint tn1 lop = {}` by
    (Cases_on `lop` >> fs[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  `eval_operand (Lit (n2w stride)) q1 = SOME (n2w stride) /\
    op_taint tn1 (Lit (n2w stride)) = {}` by simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `MUL`, `w` |-> `x*y`]
    append_storage_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G1`] strip_assume_tac) >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (q1,G1,tn1) [] (OK q2,G2,tn2)` >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp q2` by
    metis_tac[typedCopyOriginPtrBaseTheory.typed_copy_state_frame_allocas_below_fmp] >>
  `lookup_var vdata q2 = SOME (n2w (w2n bp+32)) /\
   ptr_covers G2 tn2 vdata q2 (cap*stride)` by
    metis_tac[assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame] >>
  `eval_operand off q2 = SOME (n2w (len*stride))` by fs[wordsTheory.word_mul_n2w] >>
  `len*stride + stride <= cap*stride` by
    (irule vyperLookupStorageTheory.array_index_element_end_bound >> simp[]) >>
  `w2n bp+32 < dimword (:256)` by decide_tac >>
  `w2n ((n2w (w2n bp+32)):bytes32) + len*stride < dimword (:256)` by
    (simp[] >> decide_tac) >>
  `not_fresh_at c vdata` by metis_tac[] >>
  mp_tac (Q.INST [`delta` |-> `len*stride`, `n` |-> `stride`, `extent` |-> `cap*stride`,
    `op` |-> `off`, `dst` |-> `dst`, `a` |-> `c`, `b` |-> `d`,
    `s` |-> `q2`, `bp` |-> `(n2w (w2n bp+32)):bytes32`, `p` |-> `vdata`,
    `G` |-> `G2`, `tn` |-> `tn2`, `func` |-> `func`, `ctx` |-> `ctx`, `lo` |-> `lo`,
    `PG` |-> `PG`, `explicit` |-> `explicit`] append_memory_add_offset) >>
  simp[] >> strip_tac >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (q2,G2,tn2) [] (OK t,Gf,tf)` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)` by
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans] >>
  `typed_copy_state_frame a 0 0 s t` by
    (`ci_mono a c` by metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
     `typed_copy_state_frame a 0 0 q1 q2 /\ typed_copy_state_frame a 0 0 q2 t` by
       metis_tac[typedMemoryCopyTheory.typed_copy_state_frame_mono] >>
     metis_tac[typed_copy_state_frame_trans]) >>
  qexistsl_tac [`x`,`t`,`Gf`,`tf`] >> simp[] >> metis_tac[]
QED

Theorem append_memory_set_length[local]:
  emit_void MSTORE [Var p;op] a = ((),b) /\ fn_has_code a b func /\
  lookup_var p s = SOME bp /\ eval_operand op s = SOME w /\
  op_taint tn op = {} /\ ptr_covers G tn p s 32 /\
  w2n bp+32 <= s.vs_alloca_next /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G,tf)) /\
    mem_word_at (w2n bp) t.vs_memory = w /\
    typed_copy_state_frame a (w2n bp) 32 s t /\
    tf.t_mem = tn.t_mem DIFF {i | w2n bp <= i /\ i < w2n bp+32} /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
    tf.t_imm = tn.t_imm /\ tf.t_var = tn.t_var /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts
Proof
  strip_tac >> drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
  `b.cs_current_bb = a.cs_current_bb` by
    (drule exprLoweringPropsTheory.emit_void_same_blocks >> simp[exprLoweringPropsTheory.same_blocks_def]) >>
  mp_tac (Q.SPECL [`a`,`b`,`func`,`[mk_inst a.cs_next_id MSTORE [Var p;op] []]`]
    fragExecTheory.fn_has_code_same_block) >> simp[] >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME (mk_inst a.cs_next_id MSTORE [Var p;op] [])` by simp[] >>
  `inst_mem_below_frontier (mk_inst a.cs_next_id MSTORE [Var p;op] []) s /\
    inst_dload_in_section (mk_inst a.cs_next_id MSTORE [Var p;op] []) s` by
    simp[unitTransformDefsTheory.inst_mem_below_frontier_def,
      memSafeRunTheory.inst_dload_in_section_def, venomInstTheory.mk_inst_def,
      codegenRelTheory.source_memory_write_ranges_def,
      contextCodegenRelTheory.source_memory_read_ranges_def,
      codegenRelTheory.fixed_source_write_range_def, venomStateTheory.eval_operand_def] >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (mstore (w2n bp) w s with vs_inst_idx := SUC s.vs_inst_idx),G,
     step_taint (mk_inst a.cs_next_id MSTORE [Var p;op] []) s (mstore (w2n bp) w s) tn)` by
    (gen_tac >> irule bodyFullAbiEncodeStoreTheory.abi_encode_mstore_origin_path >>
     goal_assum (drule_at Any) >> simp[]) >>
  qexistsl_tac [`mstore (w2n bp) w s with vs_inst_idx := SUC s.vs_inst_idx`,
    `step_taint (mk_inst a.cs_next_id MSTORE [Var p;op] []) s
      (mstore (w2n bp) w s) tn`] >>
  simp[typedMemoryCopyTheory.typed_copy_mstore_state_frame,
    valueEncodingPropsTheory.mstore_mem_word_at_same,
    bodyPtrBytestringBuiltinsUintGhostTheory.clean_mstore_taint_state] >>
  simp[venomStateTheory.mstore_def, venomStateTheory.write_memory_with_expansion_def]
QED

Theorem append_frame_unchanged_memory[local]:
  typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory ==>
  typed_copy_state_frame a off len s t
Proof
  simp[typed_copy_state_frame_def]
QED

Theorem append_copy_frame_byte[local]:
  typed_copy_state_frame a off len s t /\ ~(off <= i /\ i < off+len) ==>
  mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory
Proof
  rw[typed_copy_state_frame_def,typed_copy_frame_def] >>
  first_x_assum irule >> decide_tac
QED

(* The word and aggregate stores expose the same bounded destination frame. *)
Theorem append_memory_store_element[local]:
  compile_store_memory cenv src (Var xd) elem elem sa = ((),sb) /\
  evaluate_type tenv elem = SOME tv /\ type_memory_bytes cenv elem = type_memory_size tv /\
  0 < type_memory_size tv /\ type_memory_size tv + 64 < dimword (:256) /\
  value_has_type tv v /\ val_wf tv v /\
  not_fresh_at sa xd /\ (!x. src = Var x ==> not_fresh_at sa x) /\
  lookup_var xd s = SOME dw /\ ptr_covers G tn xd s (type_memory_size tv) /\
  w2n dw + type_memory_size tv <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256) /\
  (if is_word_type elem then
     eval_operand src s = SOME (typed_val_to_w256 tv v) /\ op_taint tn src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs s = SOME sw /\
     ptr_covers G tn xs s (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= s.vs_alloca_next /\
     !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory tv v (w2n sw) mem) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory tv v (w2n dw) mem) /\
    typed_copy_state_frame sa (w2n dw) (type_memory_size tv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n dw <= i /\ i < w2n dw+type_memory_size tv) ==>
      (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `is_word_type elem` >> fs[]
  >- suspend "word" >>
  `w2n dw + type_memory_size tv < dimword (:256) /\
    w2n sw + val_store_size tv v < dimword (:256)` by decide_tac >>
  qpat_x_assum `src = Var xs` SUBST_ALL_TAC >>
  `not_fresh_at sa xs` by metis_tac[] >>
  `w2n dw + type_memory_size tv <= s.vs_alloca_next` by decide_tac >>
  drule_all (Q.INST [`retaint` |-> `F`] bodyFullMemorySameTypeStoreTheory.body_full_memory_same_type_store_path) >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[]
QED

Resume append_memory_store_element[word]:
  `type_memory_size tv = 32` by metis_tac[entryDecodeStaticPropsTheory.word_type_memory_size] >>
  `emit_void MSTORE [Var xd;src] sa = ((),sb)` by fs[contextTheory.compile_store_memory_def] >>
  `ptr_covers G tn xd s 32` by fs[] >>
  `w2n (dw:bytes32) + 32 <= s.vs_alloca_next` by decide_tac >>
  drule_all append_memory_set_length >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choosel_then [`t`,`tf`] strip_assume_tac)) >>
  qexistsl_tac [`t`,`G`,`tf`] >> simp[] >> conj_tac
  >- (gen_tac >> strip_tac >>
      `mem_word_at (w2n (dw:bytes32)) t.vs_memory = mem_word_at (w2n (dw:bytes32)) mem` by
        (irule bodyPtrPrecompileBuiltinsArithmeticValueTheory.clean_word_mem_agree >>
         goal_assum (drule_at Any) >> simp[]) >>
      mp_tac (Q.SPECL [`tenv`,`elem`,`tv`,`v`,`w2n (dw:bytes32)`,`mem`]
        exprSimPropsTheory.val_in_memory_word) >> simp[] >> metis_tac[]) >>
  fs[typed_copy_state_frame_def,ptrDisciplineTheory.op_taint_def]
QED

Finalise append_memory_store_element[local]

Theorem append_memory_input_frame[local]:
  (!x. src = Var x ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas /\
  t.vs_labels = s.vs_labels /\
  tf.t_mem = tn.t_mem /\ t.vs_memory = s.vs_memory /\
  (if is_word_type elem then
     eval_operand src s = SOME (typed_val_to_w256 tv v) /\ op_taint tn src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs s = SOME sw /\
     ptr_covers G tn xs s (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= s.vs_alloca_next /\
     !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory tv v (w2n sw) mem) ==>
  (if is_word_type elem then
     eval_operand src t = SOME (typed_val_to_w256 tv v) /\ op_taint tf src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs t = SOME sw /\
     ptr_covers Gf tf xs t (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= t.vs_alloca_next /\
     !mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory tv v (w2n sw) mem)
Proof
  strip_tac >> Cases_on `is_word_type elem` >> fs[]
  >- (Cases_on `src` >>
      gvs[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  metis_tac[assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame]
QED

Theorem append_memory_copy_payload_path[local]:
  emit_op ADD [Var p; Lit 32w] a = (dop,a1) /\
  emit_op MUL [Var lenvar; Lit (n2w (type_memory_size tv))] a1 = (off,a2) /\
  emit_op ADD [dop;off] a2 = (dst,a3) /\
  compile_store_memory cenv src dst elem elem a3 = ((),a4) /\
  emit_op ADD [Var lenvar; Lit 1w] a4 = (next,a5) /\
  emit_void MSTORE [Var p; next] a5 = ((),b) /\ fn_has_code a b func /\
  not_fresh_at a p /\ (!x. src = Var x ==> not_fresh_at a x) /\ not_fresh_at a lenvar /\
  lookup_var p s = SOME bp /\
  lookup_var lenvar s = SOME (n2w (LENGTH vs)) /\ op_taint tn (Var lenvar) = {} /\
  evaluate_type tenv elem = SOME tv /\
  type_memory_bytes cenv elem = type_memory_size tv /\
  0 < type_memory_size tv /\ type_memory_size tv + 64 < dimword (:256) /\
  value_has_type tv v /\ val_wf tv v /\ (!j. j < LENGTH vs ==> val_wf tv (EL j vs)) /\
  LENGTH vs < cap /\ cap < dimword (:256) /\
  ptr_covers G tn p s (32+cap*type_memory_size tv) /\
  w2n bp+32+cap*type_memory_size tv <= s.vs_alloca_next /\
  s.vs_alloca_next < dimword (:256) /\
  (if is_word_type elem then
     eval_operand src s = SOME (typed_val_to_w256 tv v) /\ op_taint tn src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs s = SOME sw /\
     ptr_covers G tn xs s (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= s.vs_alloca_next /\
     !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory tv v (w2n sw) mem) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) mem) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (vs ++ [v]))) (w2n bp) mem) /\
    typed_copy_state_frame a (w2n bp) (32+cap*type_memory_size tv) s t /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n bp <= i /\ i < w2n bp+32+cap*type_memory_size tv) ==>
      (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts
Proof
  strip_tac >>
  `ci_mono a a1 /\ ci_mono a1 a2 /\ ci_mono a2 a3 /\ ci_mono a3 a4 /\
   ci_mono a4 a5 /\ ci_mono a5 b` by
    metis_tac[typed_copy_emit_op_mono, exprLoweringPropsTheory.ci_mono_emit_void,
      exprLoweringPropsTheory.ci_mono_compile_store_memory, pairTheory.SND] >>
  `ci_mono a a3 /\ ci_mono a a4 /\ ci_mono a a5 /\ ci_mono a b` by
    metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  `cs_extends a a3 /\ cs_extends a3 a4 /\ cs_extends a4 a5 /\ cs_extends a5 b` by fs[ci_mono_def] >>
  `fn_has_code a a3 func /\ fn_has_code a3 a4 func /\ fn_has_code a4 a5 func /\
   fn_has_code a5 b func` by
    metis_tac[fragExecTheory.fn_has_code_split, compileEnvTheory.cs_extends_trans] >>
  `!x. (not_fresh_at a3 x ==> not_fresh_at a4 x) /\
       (not_fresh_at a4 x ==> not_fresh_at a5 x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono, ci_mono_def] >>
  qabbrev_tac `arrsize = 32+cap*type_memory_size tv` >>
  qabbrev_tac `elemaddr = w2n bp+32+LENGTH vs*type_memory_size tv` >>
  `LENGTH vs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv` by
    (irule vyperLookupStorageTheory.array_index_element_end_bound >> simp[]) >>
  `w2n bp + arrsize < dimword (:256) /\
   elemaddr + type_memory_size tv <= s.vs_alloca_next /\ elemaddr < dimword (:256)` by
    (fs[Abbr `arrsize`, Abbr `elemaddr`] >> decide_tac) >>
  `eval_operand (Var lenvar) s = SOME (n2w (LENGTH vs))` by simp[venomStateTheory.eval_operand_def] >>
  mp_tac (Q.INST [`a` |-> `a`,`b` |-> `a1`,`c` |-> `a2`,`d` |-> `a3`,
    `lop` |-> `Var lenvar`,`stride` |-> `type_memory_size tv`,`len` |-> `LENGTH (vs : value list)`,
    `s` |-> `s`,`bp` |-> `bp`,`p` |-> `p`,`G` |-> `G`,`tn` |-> `tn`,
    `func` |-> `func`,`ctx` |-> `ctx`,`PG` |-> `PG`,`lo` |-> `lo`,
    `explicit` |-> `explicit`] append_memory_address_ready) >>
  (impl_tac >- simp[Abbr `arrsize`]) >>
  disch_then (qx_choosel_then [`xd`,`q1`,`G1`,`tn1`] strip_assume_tac) >>
  suspend "copy"
QED

Resume append_memory_copy_payload_path[copy]:
  qpat_x_assum `dst = Var xd` SUBST_ALL_TAC >>
  `q1.vs_allocas = s.vs_allocas /\ q1.vs_alloca_next = s.vs_alloca_next /\
    q1.vs_labels = s.vs_labels` by
    fs[typed_copy_state_frame_def, venomStateTheory.venom_state_component_equality] >>
  `(if is_word_type elem then
     eval_operand src q1 = SOME (typed_val_to_w256 tv v) /\ op_taint tn1 src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs q1 = SOME sw /\
     ptr_covers G1 tn1 xs q1 (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= q1.vs_alloca_next /\
     !mem. mem_agree_outside tn1.t_mem q1.vs_memory mem ==> val_in_memory tv v (w2n sw) mem)` by
    (mp_tac (Q.INST [`sa` |-> `a`, `s` |-> `s`, `t` |-> `q1`,
       `G` |-> `G`, `Gf` |-> `G1`, `tn` |-> `tn`, `tf` |-> `tn1`,
       `src` |-> `src`, `elem` |-> `elem`, `tv` |-> `tv`, `v` |-> `v`]
       append_memory_input_frame) >> simp[]) >>
  mp_tac (Q.INST [`s` |-> `q1`, `sa` |-> `a3`, `sb` |-> `a4`, `G` |-> `G1`,
    `tn` |-> `tn1`, `dw` |-> `(n2w elemaddr):bytes32`, `elem` |-> `elem`,
    `src` |-> `src`, `tv` |-> `tv`, `tenv` |-> `tenv`, `xd` |-> `xd`,
    `ctx` |-> `ctx`, `func` |-> `func`, `lo` |-> `lo`, `explicit` |-> `explicit`,
    `PG` |-> `PG`, `cenv` |-> `cenv`, `v` |-> `v`]
    append_memory_store_element) >>
  (impl_tac >- (simp[Abbr `elemaddr`] >> rpt strip_tac >> res_tac >> decide_tac)) >>
  disch_then (qx_choosel_then [`q2`,`G2`,`tn2`] strip_assume_tac) >>
  `q2.vs_alloca_next = s.vs_alloca_next /\ allocas_from lo q2 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp q2)` by
    (fs[typed_copy_state_frame_def, venomStateTheory.venom_state_component_equality,
        ptrDisciplineTheory.allocas_from_def, ptrDisciplineTheory.allocas_below_fmp_def] >>
     metis_tac[]) >>
  `eval_operand (Var lenvar) q2 = SOME (n2w (LENGTH vs)) /\ op_taint tn2 (Var lenvar) = {}` by
    (simp[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  `eval_operand (Lit 1w) q2 = SOME 1w /\ op_taint tn2 (Lit 1w) = {}` by
    simp[venomStateTheory.eval_operand_def, ptrDisciplineTheory.op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`]
    append_storage_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G2`] strip_assume_tac) >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (q2,G2,tn2) [] (OK q3,G3,tn3)` >>
  suspend "store"
QED

Resume append_memory_copy_payload_path[store]:
  `ctx_has_dalloca ctx ==> allocas_below_fmp q3` by
    metis_tac[typedCopyOriginPtrBaseTheory.typed_copy_state_frame_allocas_below_fmp] >>
  `lookup_var p q3 = SOME bp /\ ptr_covers G3 tn3 p q3 arrsize` by
    metis_tac[assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame] >>
  `ptr_covers G3 tn3 p q3 32` by
    (fs[ptr_covers_def, Abbr `arrsize`] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `q3.vs_alloca_next = s.vs_alloca_next` by
    fs[typed_copy_state_frame_def, venomStateTheory.venom_state_component_equality] >>
  `w2n bp+32 <= q3.vs_alloca_next` by decide_tac >>
  `eval_operand next q3 = SOME (n2w (LENGTH vs+1))` by
    fs[GSYM wordsTheory.word_add_n2w] >>
  drule_all append_memory_set_length >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (q3,G3,tn3) [] (OK t,G3,tf)` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G3,tf)` by
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans] >>
  `typed_copy_state_frame a (w2n bp) arrsize s t` by suspend "memory_frame" >>
  `!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (vs ++ [v]))) (w2n bp) mem`
    by suspend "robust_array" >>
  qexistsl_tac [`t`,`G3`,`tf`] >> simp[GSYM markerTheory.Abbrev_def] >>
  conj_tac >- suspend "exterior_taint" >>
  rpt strip_tac >> fs[typed_copy_state_frame_def, ptrDisciplineTheory.op_taint_def] >> metis_tac[]
QED

Resume append_memory_copy_payload_path[memory_frame]:
  `w2n ((n2w elemaddr):bytes32) = elemaddr` by simp[] >>
  `w2n bp <= elemaddr /\ elemaddr + type_memory_size tv <= w2n bp + arrsize /\
    w2n bp + 32 <= w2n bp + arrsize` by
    (fs[Abbr `elemaddr`, Abbr `arrsize`] >> decide_tac) >>
  `typed_copy_state_frame a (w2n bp) arrsize s q1` by
    metis_tac[append_frame_unchanged_memory] >>
  `typed_copy_state_frame a (w2n bp) arrsize q1 q2` by
    metis_tac[typed_copy_state_frame_subinterval, typed_copy_state_frame_mono] >>
  `typed_copy_state_frame a (w2n bp) arrsize q2 q3` by
    metis_tac[append_frame_unchanged_memory, typed_copy_state_frame_mono] >>
  `typed_copy_state_frame a (w2n bp) 32 q3 t` by
    (match_mp_tac (Q.INST [`sb` |-> `a5`] typed_copy_state_frame_mono) >>
     simp[]) >>
  `typed_copy_state_frame a (w2n bp) arrsize q3 t` by
    (match_mp_tac (Q.INST [`child` |-> `w2n (bp:bytes32)`, `clen` |-> `32`]
       typed_copy_state_frame_subinterval) >> simp[Abbr `arrsize`] >> decide_tac) >>
  metis_tac[typed_copy_state_frame_trans]
QED

Resume append_memory_copy_payload_path[robust_array]:
  `w2n ((n2w elemaddr):bytes32) = elemaddr` by simp[] >>
  `!i. ~(w2n bp <= i /\ i < w2n bp+32) ==>
    mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 q3.vs_memory` by
    metis_tac[append_copy_frame_byte] >>
  `!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory tv v elemaddr mem` by
    (match_mp_tac robust_val_in_memory_exterior_frame >>
     qexistsl_tac [`tn3.t_mem`,`q3.vs_memory`,`{i | w2n bp <= i /\ i < w2n bp+32}`] >>
     simp[] >> rpt strip_tac >> fs[Abbr `elemaddr`] >> decide_tac) >>
  `!i. ~(elemaddr <= i /\ i < elemaddr+type_memory_size tv) ==>
    mem_bytes_at i 1 q2.vs_memory = mem_bytes_at i 1 q1.vs_memory` by
    metis_tac[append_copy_frame_byte] >>
  `DISJOINT {i | w2n bp <= i /\ i < w2n bp+32} tf.t_mem` by
    (simp[pred_setTheory.DISJOINT_DEF,pred_setTheory.EXTENSION] >> metis_tac[]) >>
  mp_tac (Q.INST [`off` |-> `w2n (bp:bytes32)`, `old_taint` |-> `tn.t_mem`,
    `old_memory` |-> `s.vs_memory`, `new_taint` |-> `tf.t_mem`,
    `new_memory` |-> `t.vs_memory`] append_memory_robust_array) >>
  impl_tac >-
   (simp[Abbr `elemaddr`] >> qx_gen_tac `i` >> strip_tac >>
    `~(w2n bp+32+LENGTH vs*type_memory_size tv <= i /\
       i < w2n bp+32+LENGTH vs*type_memory_size tv+type_memory_size tv)` by
      (fs[arithmeticTheory.LEFT_ADD_DISTRIB] >> decide_tac) >>
    metis_tac[pred_setTheory.IN_DIFF, pred_setTheory.GSPECIFICATION]) >>
  simp[]
QED

Resume append_memory_copy_payload_path[exterior_taint]:
  rpt strip_tac >> fs[Abbr `arrsize`, Abbr `elemaddr`] >> res_tac >> decide_tac
QED

Finalise append_memory_copy_payload_path[local]

Theorem append_nested_memory_cont_full:
  compile_dynarray_append cenv (Var p) src 32 (type_memory_size tv)
    elem elem cap F LocMemory sa = ((),sb) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ expr_sim_inv_mods mods cenv cx env mid /\
  gas_admissible (append_place cx (MemoryPlace id path) v) (stmt_res_ok lctx) mid /\
  lookup_scopes id mid.scopes = SOME entry /\
  subscripts_type entry.type path = SOME (ArrayTV tv (Dynamic cap)) /\
  evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
  value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) bp (SOME LocMemory)
    (Type (ArrayT elem (Dynamic cap))) /\
  (!t0. cenv.ce_var_type id = SOME t0 ==> evaluate_type (get_tenv cx) t0 = SOME entry.type) /\
  evaluate_type (get_tenv cx) elem = SOME tv /\
  type_memory_bytes cenv elem = type_memory_size tv /\
  type_memory_size tv + 64 < dimword (:256) /\ 0 < type_memory_size tv /\
  cap < dimword (:256) /\ value_has_type tv v /\ val_wf tv v /\
  lookup_var p s = SOME bp /\
  not_fresh_at sa p /\ (!x. src = Var x ==> not_fresh_at sa x) /\
  ptr_covers G tn p s (32+cap*type_memory_size tv) /\
  w2n bp+32+cap*type_memory_size tv <= s.vs_alloca_next /\ lo <= w2n bp /\
  (if is_word_type elem then
     eval_operand src s = SOME (typed_val_to_w256 tv v) /\ op_taint tn src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs s = SOME sw /\
     ptr_covers G tn xs s (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= s.vs_alloca_next /\
     !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory tv v (w2n sw) mem) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) mem) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid s /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid G tn s) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ MEM func ctx.ctx_functions /\
  ghost_sites_placed ctx G s /\
  local_ptrs_reserved cenv sa /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s /\ alloca_history func s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (append_place cx (MemoryPlace id path) v) (mid,s,G,tn)
    (\H res ee Gf tf u. ?cenv''.
      stmt_lands lctx sb res u /\ ~u.vs_halted /\
      (res = INL () ==> ~block_is_terminated sb /\ cenv'' = cenv) /\
      cenv_top_ext cenv cenv'' ee.scopes /\ stmt_state_rel H ctx func cenv'' cx ee u /\
      storage_well_formed_on cx ee (FST H) /\ return_buf_frame d cenv'' sb u /\
      alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      ghost_sites_placed ctx Gf u /\
      s.vs_alloca_next <= u.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv'' cx ee Gf tf u /\
      (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
      (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
      alloca_frame cenv mid sa s cenv'' ee u /\
      (!aid off sz i. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\
        aid < sa.cs_next_id /\ off <= i /\ i < off+sz /\
        (!name a len. local_region cenv mid.scopes s name a len ==>
          off+sz <= a \/ a+len <= off) /\ i IN tf.t_mem ==> i IN tn.t_mem) /\
      ctor_immutable_kept lo [] cenv cx s tn u tf)
    (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      (!ir u. r <> IntRet ir u) /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==>
        allocas_below_fmp s))
Proof
  strip_tac >>
  `state_well_typed mid` by fs[expr_sim_inv_mods_def] >>
  qabbrev_tac `H0 = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 H0 mid.storage_trace` by
    fs[Abbr `H0`, vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  `s.vs_alloca_next < dimword (:256)` by
    metis_tac[stateRelProjTheory.stmt_state_rel_alloca_room,
      exprLoweringPropsTheory.alloca_room_next_lt] >>
  `LENGTH vs <= cap /\ (!j. j < LENGTH vs ==> val_wf tv (EL j vs))` by
    (`val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) s.vs_memory`
       by fs[mem_agree_outside_def] >>
     drule_all (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >>
     simp[valueEncodingDefsTheory.val_wf_def,memoryValueFrameTheory.elems_val_wf_every,EVERY_EL]) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==> mem_word_at (w2n bp) m = n2w (LENGTH vs)` by
    (rpt strip_tac >>
     `val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) m` by
       metis_tac[] >>
     qpat_x_assum `val_in_memory _ _ _ m`
       (mp_tac o PURE_ONCE_REWRITE_RULE [val_in_memory_def]) >> simp[]) >>
  `(!i. w2n bp <= i /\ i < w2n bp+32 ==> i NOTIN tn.t_mem) /\
    mem_word_at (w2n bp) s.vs_memory = n2w (LENGTH vs)` by
    metis_tac[representationCleanPtrTheory.robust_mem_word_at_clean,
      mem_agree_outside_def] >>
  `mload (w2n bp) s = n2w (LENGTH vs)` by
    fs[valueEncodingPropsTheory.mem_word_at_eq_mload] >>
  `ptr_covers G tn p s 32 /\ w2n bp+32 <= s.vs_alloca_next` by
    (fs[ptr_covers_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
  qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [append_memory_copy_suffix_parts]) >>
  rename1 `emit_op MLOAD [Var p] sa = (lop,a1)` >>
  rename1 `emit_op LT [lop; Lit (n2w cap)] a1 = (valid,a2)` >>
  rename1 `emit_void ASSERT [valid] a2 = ((),a3)` >>
  `ci_mono sa a3 /\ ci_mono a3 sb` by suspend "code" >>
  `fn_has_code sa a3 func /\ fn_has_code a3 sb func` by
    metis_tac[fragExecTheory.fn_has_code_split, ci_mono_def] >>
  `compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca LocMemory (Var p) sa = (lop,a1)` by
    simp[contextTheory.compile_ptr_load_def] >>
  `eval_operand (Var p) s = SOME bp` by simp[venomStateTheory.eval_operand_def] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`loc` |-> `LocMemory`, `bop` |-> `Var p`] append_memory_guard_path)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
  Cases_on `LENGTH vs < cap` >> simp[] >> strip_tac
  >- suspend "success" >> suspend "capacity"
QED

Resume append_nested_memory_cont_full[code]:
  `ci_mono sa a1 /\ ci_mono a1 a2 /\ ci_mono a3 a4 /\ ci_mono a4 a5 /\
   ci_mono a5 a6 /\ ci_mono a7 a8` by metis_tac[typed_copy_emit_op_mono] >>
  `ci_mono a2 a3 /\ ci_mono a8 sb` by
    metis_tac[exprLoweringPropsTheory.ci_mono_emit_void, pairTheory.SND] >>
  `ci_mono a6 a7` by
    metis_tac[exprLoweringPropsTheory.ci_mono_compile_store_memory, pairTheory.SND] >>
  conj_tac
  >- (irule exprLoweringPropsTheory.ci_mono_trans >> qexists_tac `a2` >>
      simp[] >> metis_tac[exprLoweringPropsTheory.ci_mono_trans]) >>
  `ci_mono a3 a6 /\ ci_mono a6 sb` by metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  metis_tac[exprLoweringPropsTheory.ci_mono_trans]
QED

Resume append_nested_memory_cont_full[capacity]:
  `!tail. append_place cx (MemoryPlace id path) v (mid with gas_obs := tail) =
    (INR (Error (RuntimeError "append overflow")),mid with gas_obs := tail)` by
    (simp[append_place_def, place_type_value_def, read_place_def,
       vyperValueOperationTheory.append_element_def, vyperValueTheory.compatible_bound_def,
       get_scopes_def, lift_option_type_def, lift_option_def, bind_def, return_def,
       raise_def, lift_sum_def] >> decide_tac) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  conj_tac
  >- (qexistsl_tac [`Gf`,`mid`,`Abort Revert_abort r`,
      `INR (Error (RuntimeError "append overflow"))`,`tf`] >>
      simp[fragExecTheory.exit_result_def, bodyPtrDefsTheory.stmt_exit_ptr_def,
           exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def]) >>
  simp[]
QED

Resume append_nested_memory_cont_full[success]:
  rename1 `!D. gas_origin_ptr_path F
    (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (s,G,tn) [] (OK guarded,Gg,tg)` >>
  qpat_x_assum `lop = Var x` SUBST_ALL_TAC >>
  `guarded.vs_alloca_next = s.vs_alloca_next /\ guarded.vs_allocas = s.vs_allocas /\
    guarded.vs_labels = s.vs_labels` by
    fs[typed_copy_state_frame_def, venomStateTheory.venom_state_component_equality] >>
  `lo <= guarded.vs_alloca_next /\ guarded.vs_alloca_next < dimword (:256) /\
   w2n bp+32+cap*type_memory_size tv <= guarded.vs_alloca_next` by simp[] >>
  `not_fresh_at a3 p /\ (!x. src = Var x ==> not_fresh_at a3 x)` by metis_tac[] >>
  `lookup_var p guarded = SOME bp /\ ptr_covers Gg tg p guarded (32+cap*type_memory_size tv)` by
    metis_tac[assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame] >>
  `!mem. mem_agree_outside tg.t_mem guarded.vs_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) mem` by metis_tac[] >>
  `(if is_word_type elem then
     eval_operand src guarded = SOME (typed_val_to_w256 tv v) /\ op_taint tg src = {}
   else ?xs sw. src = Var xs /\ lookup_var xs guarded = SOME sw /\
     ptr_covers Gg tg xs guarded (type_memory_size tv) /\
     w2n sw + val_store_size tv v <= guarded.vs_alloca_next /\
     !mem. mem_agree_outside tg.t_mem guarded.vs_memory mem ==> val_in_memory tv v (w2n sw) mem)` by
    (mp_tac (Q.INST [`sa` |-> `sa`, `s` |-> `s`, `t` |-> `guarded`,
       `G` |-> `G`, `Gf` |-> `Gg`, `tn` |-> `tn`, `tf` |-> `tg`,
       `src` |-> `src`, `elem` |-> `elem`, `tv` |-> `tv`, `v` |-> `v`]
       append_memory_input_frame) >> simp[]) >>
  drule_all append_memory_copy_payload_path >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] strip_assume_tac) >>
  rename1 `!D. gas_origin_ptr_path F
    (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (guarded,Gg,tg) [] (OK t,Gf,tf)` >>
  `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (s,G,tn) [] (OK t,Gf,tf)` by
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans] >>
  `typed_copy_state_frame sa (w2n bp) (32+cap*type_memory_size tv) s t` by
    (`typed_copy_state_frame sa (w2n bp) (32+cap*type_memory_size tv) s guarded /\
      typed_copy_state_frame sa (w2n bp) (32+cap*type_memory_size tv) guarded t` by
       metis_tac[append_frame_unchanged_memory, typedMemoryCopyTheory.typed_copy_state_frame_mono] >>
     metis_tac[typedMemoryCopyTheory.typed_copy_state_frame_trans]) >>
  `ghost_sites_placed ctx Gf t` by
    (`EVERY (\i. i.inst_opcode <> PARAM) (added_insts sa sb)` by
       (qpat_assum `compile_dynarray_append cenv (Var p) src _ _ _ _ _ F LocMemory sa = ((),sb)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o
           AP_TERM ``SND:unit # compile_state -> compile_state``) >>
        rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM state_inst_suffix_def] >>
        mp_tac (Q.INST [`prefix_len` |-> `LENGTH (state_insts sa)`]
          (append_no_param ctorCallFreeStmtAssignTheory.outcomes_free_dynarray_append)) >>
        impl_tac
        >- simp[append_no_param ctorCallFreeValuesTheory.opcode_every_store_memory,
                cj 1 (append_no_param ctorCallFreeStmtStorageTheory.opcode_every_store_slots)] >>
        disch_then (qspecl_then
          [`cenv`,`Var p`,`src`,`32`,`type_memory_size tv`,`elem`,`elem`,`cap`,`F`,`LocMemory`,`sa`]
          mp_tac) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     `alloca_inv s` by
       (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid s`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) [] (OK t,Gf,tf)`
       (qspec_then `DF H0` (fn path =>
         qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
           mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
             (Q.INST [`sa` |-> `sa`, `sb` |-> `sb`]
               ghost_sites_placed_compiled_fragment)) path) inv)))) >>
     fs[ci_mono_def] >> metis_tac[cs_extends_trans]) >>
  suspend "source_and_post"
QED

Resume append_nested_memory_cont_full[source_and_post]:
  `?pre sc rest. find_containing_scope id mid.scopes = SOME (pre,sc,entry,rest)` by
    metis_tac[vyperLookupTheory.lookup_scopes_find_containing_scope] >>
  `entry.assignable` by
    (CCONTR_TAC >>
     `append_place cx (MemoryPlace id path) v (mid with gas_obs := []) =
       (INR (Error (TypeError "write_place not assignable")),mid with gas_obs := [])` by
       simp[append_place_def, read_place_def, place_type_value_def,
         vyperValueOperationTheory.append_element_def, vyperValueTheory.compatible_bound_def,
         vyperTypingTheory.safe_cast_well_typed, write_place_def, bind_def, ignore_bind_def, get_scopes_def,
         lift_option_type_def, lift_option_def, type_check_def, assert_def, lift_sum_def,
         return_def, raise_def] >>
     drule_all gasContextTheory.gas_admissible_result >> simp[stmtSimDefsTheory.stmt_res_ok_def]) >>
  qabbrev_tac `arr = ArrayV (DynArrayV (vs ++ [v]))` >>
  `?entry'. replace_memory_entry entry path arr = INL entry'` by suspend "replace" >>
  qabbrev_tac `ff = mid with scopes := pre ++ (sc |+ (id,entry'))::rest` >>
  `write_place cx (MemoryPlace id path) arr mid = (INL (),ff)` by
    simp[write_place_def, bind_def, ignore_bind_def, get_scopes_def, lift_option_type_def, lift_option_def,
         type_check_def, assert_def, lift_sum_def, return_def, set_scopes_def, Abbr `ff`] >>
  `!tail. append_place cx (MemoryPlace id path) v (mid with gas_obs := tail) =
    (INL (),ff with gas_obs := tail)` by
    simp[append_place_def, read_place_def, place_type_value_def,
      vyperValueOperationTheory.append_element_def, vyperValueTheory.compatible_bound_def,
      vyperTypingTheory.safe_cast_well_typed, SNOC_APPEND, write_place_def, bind_def, ignore_bind_def,
      get_scopes_def, lift_option_type_def, lift_option_def, type_check_def, assert_def,
      lift_sum_def, return_def, set_scopes_def, Abbr `ff`, GSYM markerTheory.Abbrev_def] >>
  `typed_copy_effect ctx func sa sb s t (w2n bp) (type_memory_size (ArrayTV tv (Dynamic cap)))`
    by suspend "effect" >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gf`,`ff`,`INL ()`,`t`,`tf`] >> simp[] >> suspend "post"
QED

Resume append_nested_memory_cont_full[replace]:
  simp[replace_memory_entry_def] >>
  `value_has_type entry.type entry.value` by
    metis_tac[vyperTypeStatePreservationTheory.lookup_scopes_state_well_typed_value_has_type] >>
  `value_has_type (ArrayTV tv (Dynamic cap)) arr` by
    fs[Abbr `arr`, vyperTypingTheory.value_has_type_def,
      vyperTypingTheory.all_have_type_EVERY, EVERY_APPEND] >>
  Cases_on `assign_subscripts entry.type entry.value path (Replace arr)` >> simp[] >>
  drule_all stmtSimAugAssignPlaceMemoryTheory.aug_place_replace_read_error >> strip_tac >> gvs[] >>
  `?pre sc rest. find_containing_scope id mid.scopes = SOME (pre,sc,entry,rest)` by
    metis_tac[vyperLookupTheory.lookup_scopes_find_containing_scope] >>
  `append_place cx (MemoryPlace id path) v (mid with gas_obs := []) =
     (INR (Error (TypeError msg)),mid with gas_obs := [])` by
    simp[append_place_def, read_place_def, place_type_value_def,
      vyperValueOperationTheory.append_element_def, vyperValueTheory.compatible_bound_def,
      vyperTypingTheory.safe_cast_well_typed, SNOC_APPEND, write_place_def, bind_def, ignore_bind_def,
      get_scopes_def, lift_option_type_def, lift_option_def, type_check_def, assert_def,
      lift_sum_def, return_def, set_scopes_def, raise_def, replace_memory_entry_def,
      GSYM markerTheory.Abbrev_def] >>
  drule_all gasContextTheory.gas_admissible_result >> simp[stmtSimDefsTheory.stmt_res_ok_def]
QED

Resume append_nested_memory_cont_full[effect]:
  `gas_marked_path F ctx func s 0 (OK t)` by
    (qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) [] (OK t,Gf,tf)`
        (qspec_then `DF H0` mp_tac) >>
     disch_then (mp_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections) >>
     strip_tac >> drule fragGasOriginTheory.gas_origin_path_erase >>
     simp[fragGasModeTheory.gas_marked_path_def] >>
     metis_tac[fragGasPathMemTheory.gas_path_mem_exec]) >>
  fs[placeMemoryCopyEffectTheory.typed_copy_effect_def, typed_copy_state_frame_def,
    typedMemoryCopyTheory.typed_copy_frame_def, valueEncodingTheory.type_memory_size_def,
    venomStateTheory.venom_state_component_equality] >> metis_tac[]
QED

Resume append_nested_memory_cont_full[post]:
  gen_tac >> strip_tac >>
  `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME (ArrayTV tv (Dynamic cap))` by
    (qpat_assum `place_ptr_rel _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [loweringPostsTheory.place_ptr_rel_def]) >>
     drule_then strip_assume_tac exprSimPropsTheory.mem_path_offset_sound >>
     qpat_assum `!t0. cenv.ce_var_type id = SOME t0 ==> _`
       (qspec_then `t0` mp_tac) >> simp[] >> strip_tac >> gvs[]) >>
  `value_has_type (ArrayTV tv (Dynamic cap)) arr` by
    fs[Abbr `arr`, vyperTypingTheory.value_has_type_def,
      vyperTypingTheory.all_have_type_EVERY, EVERY_APPEND] >>
  `valid_horizon cx st0 H mid.storage_trace` by fs[Abbr `ff`] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    metis_tac[] >>
  mp_tac (Q.INST [`p` |-> `MemoryPlace id path`, `dw` |-> `bp`,
    `ee` |-> `mid`, `v` |-> `arr`, `D` |-> `DF H`,
    `dty` |-> `ArrayT elem (Dynamic cap)`, `dtv` |-> `ArrayTV tv (Dynamic cap)`]
    (INST_TYPE [alpha |-> ``:256``]
      assignPlaceMemoryCopyPostTheory.memory_place_copy_post_well_typed)) >>
  (impl_tac >- (simp[valueEncodingTheory.type_memory_size_def,
     GSYM markerTheory.Abbrev_def] >> metis_tac[])) >>
  strip_tac >> suspend "finish"
QED

Resume append_nested_memory_cont_full[finish]:
  simp[loweringPostsTheory.stmt_lands_def, loweringPostsTheory.cenv_top_ext_def] >>
  rpt conj_tac >> TRY (qpat_assum `ghost_sites_placed ctx Gf t` ACCEPT_TAC)
  >- (drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
      Cases_on `a8.cs_current_insts` >>
      simp[compileEnvTheory.block_is_terminated_def, listTheory.LAST_APPEND_CONS,
        listTheory.LAST_CONS_cond, venomInstTheory.mk_inst_def, venomInstTheory.is_terminator_def])
  >- (`!b. get_storage cx (ff with gas_obs := []) b = get_storage cx mid b` by
        (Cases >> simp[Abbr `ff`,vyperStorageBackendTheory.get_storage_def]) >>
      fs[vyperStorageFootprintTheory.storage_well_formed_on_def])
  >- (irule bodyMemoryDefsTheory.return_buf_frame_frame >> qexistsl_tac [`cenv`,`s`,`sa`] >>
      `ci_mono sa sb` by metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
      fs[ci_mono_def,typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality])
  >- (irule bodyFullPathHistoryTheory.body_full_path_alloca_history >>
      qpat_assum `stmt_state_rel H0 ctx func cenv cx mid s`
        (strip_assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >>
      metis_tac[]) >>
  all_tac >~ [`ctx_has_dalloca ctx ==> allocas_below_fmp t`]
  >- (qpat_assum `stmt_state_rel H ctx func cenv cx ff t`
        (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  all_tac >~ [`ghost_inv_at _ _ _ _ _ (ff with gas_obs := []) _ _ _`]
  >- (qpat_assum `ghost_inv_at (DF H) lo d cenv cx ff Gf tf t`
        (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >>
      simp_tac (srw_ss()) [ghost_inv_at_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  all_tac >~ [`ctor_immutable_kept _ _ _ _ _ _ _ _`]
  >- (irule ctor_immutable_kept_from_frame >>
      conj_tac
      >- (qpat_assum `typed_copy_state_frame sa _ _ s t`
            (mp_tac o cj 1 o REWRITE_RULE [typed_copy_frame_def] o
              cj 3 o REWRITE_RULE [typed_copy_state_frame_def]) >>
          disch_tac >> rpt strip_tac >> first_assum irule >> decide_tac) >>
      rpt strip_tac >>
      qpat_assum `tg.t_mem = tn.t_mem` (SUBST1_TAC o SYM) >>
      qpat_assum `!i. ~(w2n bp <= i /\ _) ==> (i IN tf.t_mem <=> i IN tg.t_mem)`
        (qspec_then `i` mp_tac) >>
      `~(w2n bp <= i /\ i < w2n bp+32+cap*type_memory_size tv)` by decide_tac >>
      simp[]) >>
  qpat_assum `typed_copy_state_frame sa _ _ s t`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [typed_copy_state_frame_def, venomStateTheory.venom_state_component_equality]) >>
  simp[] >> qx_genl_tac [`aid`, `base_loc`, `alloc_len`, `i`] >> strip_tac >>
  qpat_assum `!aid off sz j. _ ==> j IN tn.t_mem`
    (qspecl_then [`aid`, `base_loc`, `alloc_len`, `i`] mp_tac) >>
  simp[] >>
  qpat_assum `!name a len. local_region cenv mid.scopes s name a len ==> _`
    (fn th => POP_ASSUM_LIST (K ALL_TAC) >> mp_tac th) >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Finalise append_nested_memory_cont_full

Theorem append_memory_copy_cont_full:
  compile_dynarray_append cenv (Var p) (Var xs) 32 (type_memory_size tv)
    elem elem cap F LocMemory sa = ((),sb) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ expr_sim_inv_mods mods cenv cx env mid /\
  gas_admissible (append_place cx (MemoryPlace id path) v) (stmt_res_ok lctx) mid /\
  lookup_scopes id mid.scopes = SOME entry /\
  subscripts_type entry.type path = SOME (ArrayTV tv (Dynamic cap)) /\
  evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
  value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) bp (SOME LocMemory)
    (Type (ArrayT elem (Dynamic cap))) /\
  (!t0. cenv.ce_var_type id = SOME t0 ==> evaluate_type (get_tenv cx) t0 = SOME entry.type) /\
  ~is_word_type elem /\ evaluate_type (get_tenv cx) elem = SOME tv /\
  type_memory_bytes cenv elem = type_memory_size tv /\
  type_memory_size tv + 64 < dimword (:256) /\ 0 < type_memory_size tv /\
  cap < dimword (:256) /\ value_has_type tv v /\ val_wf tv v /\
  lookup_var p s = SOME bp /\ lookup_var xs s = SOME sw /\
  not_fresh_at sa p /\ not_fresh_at sa xs /\
  ptr_covers G tn p s (32+cap*type_memory_size tv) /\
  ptr_covers G tn xs s (type_memory_size tv) /\
  w2n bp+32+cap*type_memory_size tv <= s.vs_alloca_next /\ lo <= w2n bp /\
  w2n sw+val_store_size tv v <= s.vs_alloca_next /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem /\
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) mem) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid s /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid G tn s) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ MEM func ctx.ctx_functions /\
  ghost_sites_placed ctx G s /\
  local_ptrs_reserved cenv sa /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s /\ alloca_history func s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (append_place cx (MemoryPlace id path) v) (mid,s,G,tn)
    (\H res ee Gf tf u. ?cenv''.
      stmt_lands lctx sb res u /\ ~u.vs_halted /\
      (res = INL () ==> ~block_is_terminated sb /\ cenv'' = cenv) /\
      cenv_top_ext cenv cenv'' ee.scopes /\ stmt_state_rel H ctx func cenv'' cx ee u /\
      storage_well_formed_on cx ee (FST H) /\ return_buf_frame d cenv'' sb u /\
      alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      ghost_sites_placed ctx Gf u /\
      s.vs_alloca_next <= u.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv'' cx ee Gf tf u /\
      (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
      (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
      alloca_frame cenv mid sa s cenv'' ee u /\
      (!aid off sz i. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\
        aid < sa.cs_next_id /\ off <= i /\ i < off+sz /\
        (!name a len. local_region cenv mid.scopes s name a len ==>
          off+sz <= a \/ a+len <= off) /\ i IN tf.t_mem ==> i IN tn.t_mem) /\
      ctor_immutable_kept lo [] cenv cx s tn u tf)
    (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      (!ir u. r <> IntRet ir u) /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==>
        allocas_below_fmp s))
Proof
  strip_tac >>
  mp_tac (Q.INST [`bp` |-> `(bp:bytes32)`, `cap` |-> `cap`, `elem` |-> `elem`,
    `entry` |-> `entry`, `p` |-> `p`, `src` |-> `Var xs`, `tv` |-> `tv`,
    `vs` |-> `vs`, `env` |-> `env`, `tops` |-> `tops`] append_nested_memory_cont_full) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  simp[]
QED

Theorem append_memory_local_inputs:
  expr_sim_inv_mods mods cenv cx env es /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  target_mutable env (NameTarget id) /\
  FLOOKUP env.var_types id = SOME (ArrayT elem (Dynamic cap)) /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
  stmt_state_rel H ctx func cenv cx es s /\ ghost_inv_at D lo d cenv cx es G tn s /\
  dead_lo_ok H D lo cenv cx ==>
  ?entry bp tv vs.
    lookup_scopes id es.scopes = SOME entry /\ entry.assignable /\
    entry.type = ArrayTV tv (Dynamic cap) /\
    evaluate_subscripts entry.type entry.value [] = INL (ArrayV (DynArrayV vs)) /\
    subscripts_type entry.type [] = SOME (ArrayTV tv (Dynamic cap)) /\
    value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
    lookup_var p s = SOME bp /\
    evaluate_type (get_tenv cx) elem = SOME tv /\ 0 < type_memory_size tv /\
    cenv.ce_var_type id = SOME (ArrayT elem (Dynamic cap)) /\
    place_ptr_rel cenv cx s (PlaceR (MemoryPlace id [])) bp (SOME LocMemory)
      (Type (ArrayT elem (Dynamic cap))) /\
    ptr_covers G tn p s (32+cap*type_memory_size tv) /\
    w2n bp+32+cap*type_memory_size tv <= s.vs_alloca_next /\ lo <= w2n bp /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) mem)
Proof
  strip_tac >>
  drule_all_then (strip_assume_tac o CONJUNCT2) targetPlaceSimTheory.expr_sim_inv_local_mods >>
  `cenv.ce_var_type id = SOME (ArrayT elem (Dynamic cap))` by fs[expr_sim_inv_mods_def] >>
  `entry.assignable` by
    (drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_scopes_consistent_def] >>
     fs[vyperTypeSystemTheory.target_mutable_def] >> strip_tac >>
     qpat_assum `!i. FLOOKUP env.var_assignable i = SOME T ==> _`
       (qspec_then `id` (drule_then strip_assume_tac)) >> gvs[]) >>
  `value_has_type entry.type entry.value` by
    (irule vyperTypeStatePreservationTheory.lookup_scopes_state_well_typed_value_has_type >>
     qexistsl_tac [`id`,`es`] >> fs[expr_sim_inv_mods_def]) >>
  `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME entry.type` by
    (first_x_assum irule >> simp[]) >>
  drule_then (qx_choose_then `tv` strip_assume_tac)
    vyperTypeValuesTheory.evaluate_type_ArrayT_cases >>
  `0 < type_slot_size tv` by
    (Cases_on `0 < type_slot_size tv` >> simp[] >>
     qpat_assum `evaluate_type _ (ArrayT elem _) = SOME entry.type`
       (mp_tac o PURE_ONCE_REWRITE_RULE [evaluate_type_def]) >>
     simp[LET_THM]) >>
  `0 < type_memory_size tv` by metis_tac[cj 1 valueEncodingPropsTheory.type_memory_size_pos] >>
  `?vs. entry.value = ArrayV (DynArrayV vs)` by
    (Cases_on `entry.value` >> gvs[vyperTypingTheory.value_has_type_def] >>
     rename1 `entry.value = ArrayV av` >> Cases_on `av` >>
     gvs[vyperTypingTheory.value_has_type_def]) >>
  drule stateRelProjTheory.stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  `?bp. lookup_var p s = SOME bp /\ w2n bp+sz <= s.vs_alloca_next /\
        32+cap*type_memory_size tv <= sz` by
    (qpat_assum `local_ptrs_rel _ _ _ _`
       (qspecl_then [`id`,`entry`,`p`,`sz`] mp_tac o CONJUNCT1 o
        REWRITE_RULE [local_ptrs_rel_def]) >>
     simp[valueEncodingTheory.type_memory_size_def] >> strip_tac >>
     qexists_tac `w` >> simp[]) >>
  `local_region cenv es.scopes s id (w2n bp) sz` by simp[local_region_def] >>
  `0 < sz` by decide_tac >>
  `lo <= w2n bp` by
    (`dead_lo_ok_mods H D lo cenv cx` by
       fs[bodyFullShadowBodyInvTheory.dead_lo_ok_mods_def,dead_lo_ok_def] >>
     `immutable_decl_sep_mods cenv cx es.scopes s.vs_vars s.vs_allocas s.vs_alloca_next` by
       (rw[bodyInvSplitTheory.immutable_decl_sep_mods_def] >>
        `immutable_alloca_sep func (cenv with ce_module := src) cx es s` by
          (irule placeMemoryProtectedFrameTheory.stmt_state_rel_immutable_alloca_sep_source >>
           simp[] >> qexistsl_tac [`H`,`ctx`] >> simp[]) >>
        fs[immutable_alloca_sep_def]) >>
     drule_all_then ACCEPT_TAC bodyFullMemoryFramesTheory.body_full_local_region_lower_bound_mods) >>
  `ptr_covers G tn p s sz /\
   !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory entry.type entry.value (w2n bp) mem` by
    (qpat_assum `ghost_inv_at D lo d cenv cx es G tn s`
       (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     disch_then (mp_tac o CONJUNCT1) >>
     disch_then (qspecl_then [`id`,`entry`,`p`,`sz`] mp_tac) >> simp[]) >>
  qexistsl_tac [`entry`,`bp`,`tv`,`vs`] >>
  fs[evaluate_subscripts_def, subscripts_type_def] >>
  conj_tac >- (pure_rewrite_tac[loweringPostsTheory.place_ptr_rel_def] >>
    qexistsl_tac [`p`,`sz`,`bp`,`ArrayT elem (Dynamic cap)`,
      `ArrayTV tv (Dynamic cap)`,`0`,`ArrayTV tv (Dynamic cap)`,`ArrayT elem (Dynamic cap)`] >>
    simp[mem_path_offset_def, wordsTheory.WORD_ADD_0]) >>
  conj_tac >- (irule reasonCopySourcePtrTheory.ptr_covers_mono >>
    qexists_tac `sz` >> simp[arithmeticTheory.ADD_COMM]) >>
  qpat_assum `entry.type = ArrayTV tv (Dynamic cap)` (fn ty =>
    qpat_assum `entry.value = ArrayV (DynArrayV vs)` (fn value =>
      qpat_assum `!mem. mem_agree_outside _ _ mem ==> val_in_memory entry.type entry.value _ mem`
        (ACCEPT_TAC o PURE_REWRITE_RULE [ty,value])))
QED

Theorem append_local_copy_return_sep:
  return_buf_frame d cenv sa s0 /\ return_buf_sep d cenv es s0 /\
  local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es s0) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (Append bt e)) (es,s0,G0,tn0)
    (\H res ee G tn t. stmt_lands lctx sb res t /\
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
             lookup_var x t = SOME w) /\ Q H res ee G tn t) R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (Append bt e)) (es,s0,G0,tn0)
    (\H res ee G tn t. Q H res ee G tn t /\ return_buf_sep d cenv ee t /\
      res = INL () /\ stmt_lands lctx sb res t /\
      (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
             lookup_var x t = SOME w)) R
Proof
  strip_tac >> drule_all gas_outcome_full_mods_return_buf_allocas >>
  disch_then (fn th =>
    irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
    irule_at (Pos hd) th) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `ee with gas_obs := [] = ee` by
    (qpat_x_assum `ee.gas_obs = []` (fn th => simp[GSYM th])) >>
  `eval_stmt cx (Append bt e) (es with gas_obs := xs) = (res,ee)` by
    (qpat_assum `ee with gas_obs := [] = ee` (fn eq =>
       qpat_assum `!tail. eval_stmt _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [listTheory.APPEND_NIL,eq])))) >>
  drule_then strip_assume_tac append_outcome_scopes >>
  `res = INL ()` by (fs[stmt_lands_def] >> gvs[]) >> simp[] >>
  `valid_horizon cx st0 H es.storage_trace` by
    (mp_tac (Q.INST [`st` |-> `es with gas_obs := xs`,
       `f` |-> `eval_stmt cx (Append bt e)`, `res` |-> `res`, `st'` |-> `ee`,
       `H` |-> `H`, `st0` |-> `st0`, `cx` |-> `cx`]
       (INST_TYPE [alpha |-> oneSyntax.one_ty] valid_horizon_frame)) >>
     simp[evaluate_storage_trace_frame]) >>
  irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
  conj_tac >- fs[arithmeticTheory.ADD_COMM] >>
  qexistsl_tac [`H`,`ctx`,`cx`,`es`,`func`,`s0`,`sa`] >> simp[]
QED
