(* The storage/transient Append receiver after execution of its staging prefix. *)
Theory bodyAppendSlotTail
Ancestors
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

Libs bodyAppendProofLib

val _ = Parse.hide "body";
val append_no_param = bodyAppendProofLib.append_no_param;
val append_compiled_placement = bodyAppendProofLib.append_compiled_placement;

(* Retain the primitive's exact endpoint while varying only the horizon. *)
Theorem append_storage_address_binop_uniform:
  emit_op opc [left;right] a = (op,b) /\ fn_has_code a b func /\
  (opc = MUL /\ w = x*y \/ opc = ADD /\ w = x+y) /\
  eval_operand left s = SOME x /\ eval_operand right s = SOME y /\
  op_taint tn left = {} /\ op_taint tn right = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?out t Gf tf.
    op = Var out /\ not_fresh_at b out /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand op t = SOME w /\ op_taint tf op = {} /\
    ((opc = MUL \/ op_prov G left = NONE /\ op_prov G right = NONE) ==>
      op_prov Gf op = NONE) /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    t.vs_labels = s.vs_labels /\ tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    (!p. not_fresh_at a p ==> lookup_var p t = lookup_var p s /\
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_binop_path) >>
  disch_then (qspecl_then [`0`,`0`,`explicit`,`PG`,`G`,`ARB`] strip_assume_tac) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) [] (OK t,G',tn')` by
    (gen_tac >> drule_all (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_binop_path) >>
     disch_then (qspecl_then [`0`,`0`,`explicit`,`PG`,`G`,`D`] strip_assume_tac) >>
     gvs[]) >>
  `!p. not_fresh_at a p ==> p <> out` by
    (drule emitHelperPropsTheory.emitted_insts_emit_op >> strip_tac >>
     gvs[not_fresh_at_def] >> metis_tac[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `(opc = MUL \/ op_prov G left = NONE /\ op_prov G right = NONE) ==>
    op_prov G' op = NONE` by
    (strip_tac >>
     qpat_assum `G' = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `op = Var out` (PURE_ONCE_REWRITE_TAC o single) >>
     irule bodyPtrDefsTheory.step_prov_out_none >>
     Cases_on `opc = MUL` >>
     fs[bodyPtrDefsTheory.out_prov_other_none,bodyPtrDefsTheory.out_prov_arith_none,
        venomInstTheory.mk_inst_def]) >>
  qexistsl_tac [`out`,`t`,`G'`,`tn'`] >>
  gvs[] >>
  simp[typed_copy_origin_ptr_binop_ghost_frame] >>
  rpt strip_tac >> `p <> out` by metis_tac[] >>
  simp[typed_copy_origin_ptr_binop_ghost_frame,
    venomStateTheory.update_var_def,venomStateTheory.lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE]
QED

(* The cursor here is the successful guard endpoint, not its input. *)
Theorem append_storage_aggregate_address_ready:
  emit_op ADD [bop; Lit (n2w overhead)] a = (dop,b) /\
  emit_op MUL [lop; Lit (n2w stride)] b = (off,c) /\
  emit_op ADD [dop;off] c = (addr,d) /\ fn_has_code a d func /\
  (!x. bop = Var x \/ lop = Var x ==> not_fresh_at a x) /\
  eval_operand bop s = SOME slot /\ eval_operand lop s = SOME (n2w len) /\
  op_taint tn bop = {} /\ op_taint tn lop = {} /\
  0 < stride /\ len < cap /\
  w2n slot + (overhead+cap*stride) <= dimword (:256) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?out t Gf tf.
    addr = Var out /\ not_fresh_at d out /\
    eval_operand addr t = SOME (slot+n2w (overhead+len*stride)) /\
    op_taint tf addr = {} /\
    (op_prov G bop = NONE /\ op_prov G lop = NONE ==> op_prov Gf addr = NONE) /\
    w2n (slot+n2w (overhead+len*stride)) + stride <= dimword (:256) /\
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ci_mono a b /\ ci_mono b c /\ ci_mono c d` by
    metis_tac[typed_copy_emit_op_mono] >>
  `cs_extends a b /\ cs_extends b c /\ cs_extends c d` by fs[ci_mono_def] >>
  `fn_has_code a b func /\ fn_has_code b c func /\ fn_has_code c d func` by
    metis_tac[fragExecTheory.fn_has_code_split,compileEnvTheory.cs_extends_trans] >>
  `!x. not_fresh_at a x ==> not_fresh_at b x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono,ci_mono_def] >>
  `!x. not_fresh_at b x ==> not_fresh_at c x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono,ci_mono_def] >>
  `!x. not_fresh_at c x ==> not_fresh_at d x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono,ci_mono_def] >>
  `op_prov G (Lit (n2w overhead)) = NONE` by simp[ptrDisciplineTheory.op_prov_def] >>
  `eval_operand (Lit (n2w overhead)) s = SOME (n2w overhead) /\ op_taint tn (Lit (n2w overhead)) = {}` by
    simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`]
    append_storage_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`] strip_assume_tac) >>
  rename1 `dop = Var vdata` >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK q1,G1,tn1)` >>
  `op_prov G lop = NONE ==> op_prov G1 lop = NONE` by
    (Cases_on `lop` >> fs[ptrDisciplineTheory.op_prov_def] >> metis_tac[]) >>
  `op_prov G bop = NONE ==> op_prov G1 dop = NONE` by metis_tac[] >>
  `eval_operand lop q1 = SOME (n2w len) /\ op_taint tn1 lop = {}` by
    (Cases_on `lop` >> fs[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  `eval_operand (Lit (n2w stride)) q1 = SOME (n2w stride) /\
    op_taint tn1 (Lit (n2w stride)) = {}` by
    simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `MUL`, `w` |-> `x*y`]
    append_storage_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G1`] strip_assume_tac) >>
  rename1 `off = Var vscale` >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (q1,G1,tn1) [] (OK q2,G2,tn2)` >>
  `op_prov G2 off = NONE` by metis_tac[] >>
  `op_prov G bop = NONE ==> op_prov G2 dop = NONE` by
    (gvs[ptrDisciplineTheory.op_prov_def] >> metis_tac[]) >>
  `eval_operand dop q2 = SOME (slot+n2w overhead) /\ op_taint tn2 dop = {}` by
    (gvs[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`]
    append_storage_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G2`] strip_assume_tac) >>
  rename1 `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (q2,G2,tn2) [] (OK t,Gf,tf)` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) [] (OK t,Gf,tf)` by suspend "paths" >>
  `typed_copy_state_frame a 0 0 s t` by suspend "frame" >>
  `w2n (slot+n2w (overhead+len*stride)) + stride <= dimword (:256)`
    by suspend "bound" >>
  `slot+n2w overhead+n2w len*n2w stride =
    slot+n2w (overhead+len*stride)` by
    (pure_rewrite_tac[wordsTheory.word_mul_n2w,
       GSYM wordsTheory.word_add_n2w,wordsTheory.WORD_ADD_ASSOC] >> REFL_TAC) >>
  qexistsl_tac [`out`,`t`,`Gf`,`tf`] >> simp[] >>
  metis_tac[]
QED

Resume append_storage_aggregate_address_ready[paths]:
  gen_tac >> metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]
QED

Resume append_storage_aggregate_address_ready[frame]:
  `ci_mono a c` by metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  `typed_copy_state_frame a 0 0 q1 q2 /\
   typed_copy_state_frame a 0 0 q2 t` by
    metis_tac[typed_copy_state_frame_mono] >>
  metis_tac[typed_copy_state_frame_trans]
QED

Resume append_storage_aggregate_address_ready[bound]:
  `len * stride + stride <= cap * stride` by
    (irule vyperLookupStorageTheory.array_index_element_end_bound >> simp[]) >>
  `w2n slot + (overhead + len * stride) < dimword (:256)` by decide_tac >>
  simp[wordsTheory.word_add_def,wordsTheory.w2n_n2w,arithmeticTheory.LESS_MOD] >>
  decide_tac
QED

Finalise append_storage_aggregate_address_ready

(* Unpack the observed storage place once, with a natural (non-wrapping)
   slot address and a range bound for the whole array. *)
Theorem append_observed_array_bounds:
  storage_place_observed H (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) /\
  regions_consistent (FST H) ==>
  ?rootk root path delta.
    MEM (tr,rootk,root) (FST H) /\
    storage_subregion root path delta (ArrayTV tv (Dynamic cap)) /\
    w2n slot = w2n rootk + delta /\
    w2n rootk + type_slot_size root <= dimword (:256) /\
    w2n slot + (1+cap*type_slot_size tv) <= dimword (:256)
Proof
  strip_tac >>
  qpat_x_assum `storage_place_observed _ _`
    (qx_choosel_then [`rootk`,`root`,`path`,`delta`] strip_assume_tac o
     PURE_REWRITE_RULE [vyperStoragePlaceObservedTheory.storage_place_observed_def]) >>
  drule_then assume_tac vyperStoragePlaceRegionTheory.storage_subregion_bounds >>
  `w2n rootk + type_slot_size root <= dimword (:256)` by
    metis_tac[vyperStorageFootprintTheory.regions_consistent_def] >>
  `w2n rootk + delta < dimword (:256) /\ delta < dimword (:256)` by
    (fs[vyperValueTheory.type_slot_size_def] >> decide_tac) >>
  `w2n slot = w2n rootk+delta` by
    simp[wordsTheory.word_add_def,wordsTheory.w2n_n2w] >>
  qexistsl_tac [`rootk`,`root`,`path`,`delta`] >>
  simp[] >> fs[vyperValueTheory.type_slot_size_def] >> decide_tac
QED

Theorem append_subregion_sparse_state[local]:
  stmt_state_rel H ctx func cenv cx es s /\
  MEM (tr,rootk,root) (FST H) /\ regions_consistent (FST H) /\
  storage_locks_separated (FST H) (SND H) /\
  storage_subregion root path delta (ArrayTV tv (Dynamic cap)) /\
  w2n slot = w2n rootk + delta /\ w2n rootk + type_slot_size root <= dimword (:256) /\
  0 < type_slot_size tv /\ len < cap /\
  k = slot + n2w (1+len*type_slot_size tv) /\
  encode_value tv v = SOME writes /\ value_has_type tv v /\
  (!i. MEM i ks <=> MEM i (MAP FST writes)) /\
  (!i b. i < type_slot_size tv /\ b < 32 /\ MEM i (MAP FST writes) /\
    ~dead_bytes (apply_writes k writes (get_storage cx es tr)) (w2n k) tv (w2n k+i) b ==>
    EL b (word_to_bytes (lookup_storage (k+n2w i)
       (apply_writes k writes (get_storage cx es tr))) T) = EL b (word_to_bytes (rd i) T)) ==>
  stmt_state_rel H ctx func cenv cx
    (set_storage cx es tr (update_storage slot h (apply_writes k writes (get_storage cx es tr))))
    ((if tr then tstore else sstore) slot h
      (FOLDL (\q i. (if tr then tstore else sstore) (k+n2w i) (rd i) q) s ks))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac append_observed_child >>
  drule_all_then strip_assume_tac placeStoreStorageTheory.place_store_root_layout >>
  drule_then (qspec_then `tr` assume_tac) stmtSimAssignStorageCopyTheory.storage_copy_initial_agree >>
  qabbrev_tac `raw = apply_writes k writes (get_storage cx es tr)` >>
  qabbrev_tac `low = FOLDL (\st i. update_storage (k+n2w i) (rd i) st)
    (if tr then contract_transient s else contract_storage s) ks` >>
  `storage_agree (storage_dead H tr raw) raw low` by suspend "leaf" >>
  `storage_agree (storage_dead H tr (update_storage slot h raw))
     (update_storage slot h raw) (update_storage slot h low)` by suspend "header" >>
  mp_tac (Q.SPECL [`ctx`,`func`,`cenv`,`cx`,`es`,`s`,`tr`,
    `update_storage slot h raw`,`update_storage slot h low`]
      (INST_TYPE [alpha |-> ``:256``]
        placeStoreStorageTheory.place_store_storage_replace)) >>
  impl_tac >- simp[] >>
  Cases_on `tr` >>
  simp[Abbr `low`,stmtSimAssignStorageCopyTheory.storage_copy_backend_fold,
    venomStateTheory.sstore_def,venomStateTheory.tstore_def,venomStateTheory.contract_storage_def,
    vfmStateTheory.lookup_account_def,venomStateTheory.contract_transient_def,
    combinTheory.APPLY_UPDATE_THM,combinTheory.UPDATE_EQ]
QED

Resume append_subregion_sparse_state[leaf]:
  mp_tac (Q.SPECL [`H`,`tr`,`rootk`,`root`,
    `path ++ [ValueSubscript (IntV (&len))]`,
    `delta + (1+len*type_slot_size tv)`,`tv`,`w2n (k:bytes32)`,
    `writes`,`v`,`ks`,`rd`,`get_storage cx es tr`,
    `if tr then contract_transient s else contract_storage s`]
      placeStoreSlotsTheory.place_store_encoded_copy_agree_sparse) >>
  simp_tac std_ss [GSYM wordsTheory.word_add_n2w,wordsTheory.n2w_w2n] >>
  simp[Abbr `raw`,Abbr `low`]
QED

Resume append_subregion_sparse_state[header]:
  `!j b. storage_dead H tr (update_storage slot h raw) j b <=> storage_dead H tr raw j b` by
    (rpt gen_tac >>
     mp_tac (Q.INST [`H` |-> `H`,`tr` |-> `tr`,`rootk` |-> `(rootk:bytes32)`,
       `root` |-> `root`,`path` |-> `path`,`delta` |-> `delta`,`tv` |-> `tv`,
       `cap` |-> `cap`,`slot` |-> `(slot:bytes32)`,`st` |-> `raw`,`h` |-> `h`]
       append_subregion_header_storage_dead) >> simp[]) >>
  fs[storage_agree_def] >> rpt strip_tac >>
  rename1 `EL b (word_to_bytes (lookup_storage q _) T)` >>
  Cases_on `q = slot` >>
  gvs[vfmStateTheory.lookup_storage_def,vfmStateTheory.update_storage_def,combinTheory.APPLY_UPDATE_THM]
QED

Finalise append_subregion_sparse_state[local]

Theorem append_operand_frame[local]:
  (!label. op <> Label label) /\ (!x. op = Var x ==> not_fresh_at a x) /\
  (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
    op_taint tf (Var x) = op_taint tn (Var x)) /\
  eval_operand op s = SOME w /\ op_taint tn op = {} ==>
  eval_operand op t = SOME w /\ op_taint tf op = {}
Proof
  Cases_on `op` >> simp[venomStateTheory.eval_operand_def,
    ptrDisciplineTheory.op_taint_def] >> metis_tac[]
QED

(* The sparse endpoint bridge is independent of the implementation of the
   slots path.  In particular, it assumes neither nonstatic execution nor a
   no-dalloca context for that path. *)
Theorem append_storage_aggregate_endpoint_post[local]:
  ~cx.txn.is_static /\
  stmt_state_rel H ctx func cenv cx es s /\
  storage_well_formed_on cx es (FST H) /\
  ghost_inv_at D lo d cenv cx es G tn s /\ dead_lo_ok H D lo cenv cx /\
  return_buf_frame d cenv sa s /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==> not_fresh_at sb x) /\
  storage_place_observed H (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) /\
  regions_consistent (FST H) /\ storage_locks_separated (FST H) (SND H) /\
  0 < type_slot_size tv /\ well_formed_type_value tv /\ value_has_type tv v /\
  encode_value tv v = SOME writes /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv v (w2n b) mem) /\
  w2n b + 32 * type_slot_size tv <= dimword (:256) /\
  len = w2n (lookup_storage slot (get_storage cx es tr)) /\ len < cap /\
  k = slot+n2w (1+len*type_slot_size tv) /\
  (!i. MEM i ks <=> MEM i (MAP FST writes)) /\
  store_copy_normalize s u =
    (if tr then tstore else sstore) slot (n2w (len+1))
      (FOLDL (\q i. (if tr then tstore else sstore) (k+n2w i)
        (mem_word_at (w2n b+32*i) s.vs_memory) q) s ks) /\
  (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
  u.vs_alloca_next = s.vs_alloca_next /\ u.vs_call_ctx = s.vs_call_ctx /\
  u.vs_immutables = s.vs_immutables /\ tf.t_mem = tn.t_mem /\ tf.t_imm = tn.t_imm /\
  (if tr then contract_storage u = contract_storage s /\ tf.t_stor = tn.t_stor
   else contract_transient u = contract_transient s /\ tf.t_trans = tn.t_trans) /\
  (if tr then tf.t_trans else tf.t_stor) SUBSET
    key_update
      (FOLDL (\X j. key_update X (k+n2w j)
        (mem_word_taint tn.t_mem (w2n b+32*j)))
        (if tr then tn.t_trans else tn.t_stor) ks) slot {} /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gf,tf) /\
  fn_inst_ids_distinct func /\ alloca_history func s /\
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v es = (res,ee) /\
  ee = set_storage cx es tr
    (update_storage slot (n2w (len+1)) (apply_writes k writes (get_storage cx es tr))) ==>
  res = INL () /\ stmt_state_rel H ctx func cenv cx ee u /\
  storage_well_formed_on cx ee (FST H) /\
  ghost_inv_at D lo d cenv cx ee Gf tf u /\ return_buf_frame d cenv sb u /\
  alloca_history func u /\ alloca_frame cenv es sa s cenv ee u /\
  tf.t_mem = tn.t_mem /\ u.vs_alloca_next = s.vs_alloca_next /\
  (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (qx_choosel_then [`rootk`,`root`,`path`,`delta`] strip_assume_tac)
    append_observed_array_bounds >>
  drule_all_then strip_assume_tac append_observed_child >>
  `val_in_memory tv v (w2n b) s.vs_memory` by
    metis_tac[bodyPtrDefsTheory.mem_agree_outside_def] >>
  `(!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s)` by metis_tac[] >>
  `res = INL ()` by suspend "result" >>
  `stmt_state_rel H ctx func cenv cx ee u` by suspend "relation" >>
  `storage_well_formed_on cx ee (FST H)` by suspend "well_formed" >>
  simp[] >>
  conj_tac >- suspend "ghost" >>
  conj_tac >- suspend "return" >>
  conj_tac >- (irule bodyFullPathHistoryTheory.body_full_path_alloca_history >>
    goal_assum (drule_at Any) >>
    metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca]) >>
  suspend "frame"
QED

Resume append_storage_aggregate_endpoint_post[result]:
  qpat_x_assum `append_place _ _ _ _ = _` mp_tac >>
  qpat_assum `len = w2n (lookup_storage slot _)` SUBST_ALL_TAC >>
  simp[stmtSimAppendStorageTheory.append_storage_writes, ignore_bind_def, bind_def,
    vyperStorageBackendTheory.write_storage_slot_eq,
    vyperStorageBackendTheory.get_storage_after_set, vyperStorageTheory.encode_value_def,
    vyperStorageTheory.encode_base_to_slot_def, vyperStorageTheory.apply_writes_def,
    integer_wordTheory.i2w_def] >>
  Cases_on `tr` >>
  simp[vyperStorageBackendTheory.set_storage_def, combinTheory.APPLY_UPDATE_THM]
QED

Resume append_storage_aggregate_endpoint_post[relation]:
  irule placeStoreStorageTheory.place_store_normalized_stmt_state >>
  qexistsl_tac [`s`,`sa`] >> simp[] >>
  qpat_assum `store_copy_normalize s u = _` SUBST1_TAC >>
  qpat_assum `ee = _` SUBST1_TAC >>
  mp_tac (Q.INST [`H` |-> `H`,`ctx` |-> `ctx`,`func` |-> `func`,`cenv` |-> `cenv`,
    `cx` |-> `cx`,`es` |-> `es`,`s` |-> `s`,`tr` |-> `tr`,`rootk` |-> `(rootk:bytes32)`,
    `root` |-> `root`,`path` |-> `path`,`delta` |-> `delta`,`tv` |-> `tv`,
    `cap` |-> `cap`,`slot` |-> `(slot:bytes32)`,`k` |-> `(k:bytes32)`,`len` |-> `len`,
    `v` |-> `v`,`writes` |-> `writes`,`ks` |-> `ks`,`h` |-> `(n2w (len+1):bytes32)`,
    `rd` |-> `\i. mem_word_at (w2n b+32*i) s.vs_memory`]
      append_subregion_sparse_state) >>
  BETA_TAC >> impl_tac >- suspend "memory_live" >>
  simp[]
QED

Resume append_storage_aggregate_endpoint_post[memory_live]:
  rename1 `val_in_memory tv v (w2n buf_word) s.vs_memory` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  qx_genl_tac [`i`,`byidx`] >> strip_tac >>
  `w2n k < dimword (:256)` by simp[wordsTheory.w2n_lt] >>
  `EL byidx (word_to_bytes (lookup_storage (n2w (w2n k+i))
     (apply_writes (n2w (w2n k)) writes (get_storage cx es tr))) T) =
   EL byidx (word_to_bytes (mload (w2n buf_word+32*i) s) T)` suffices_by
    simp[GSYM wordsTheory.word_add_n2w,valueEncodingPropsTheory.mem_word_at_eq_mload] >>
  mp_tac (Q.INST [`tv` |-> `tv`,`v` |-> `v`,`off` |-> `w2n buf_word`,
    `s` |-> `s`,`start` |-> `w2n (k:bytes32)`,`writes` |-> `writes`,
    `i` |-> `i`,`b` |-> `byidx`,`st` |-> `get_storage cx es tr`]
      placeStoreStorageTheory.place_store_memory_live_at) >>
  impl_tac >-
    (pure_rewrite_tac[wordsTheory.n2w_w2n] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac std_ss []
QED

Resume append_storage_aggregate_endpoint_post[well_formed]:
  `well_formed_type_value (ArrayTV tv (Dynamic cap))` by
    (`cap <= cap * type_slot_size tv` by
       (Cases_on `type_slot_size tv` >> gvs[arithmeticTheory.MULT_CLAUSES]) >>
     qpat_assum `w2n slot + (1 + cap * type_slot_size tv) <= _` mp_tac >>
     simp[vyperTypingTheory.well_formed_type_value_def,vyperValueTheory.type_slot_size_def] >>
     fs[wordsTheory.dimword_def] >> decide_tac) >>
  irule vyperFiniteStoragePreservationTheory.append_subregion_preserves_storage_well_formed_on >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`tr`,`delta`,`tv`,`cap`,`path`,`res`,`rootk`,`slot`,`es`,`root`,`v`] >>
  asm_rewrite_tac[]
QED

Resume append_storage_aggregate_endpoint_post[ghost]:
  `stor_taint_ok_at D tf u` by suspend "storage_taint" >>
  `!p sz. not_fresh_at sa p /\ ptr_covers G tn p s sz ==>
    ptr_covers Gf tf p u sz` by
    (rw[bodyPtrDefsTheory.ptr_covers_def] >> metis_tac[]) >>
  gvs[bodyPtrDefsTheory.ghost_inv_at_def, vyperStorageBackendTheory.set_storage_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `not_fresh_at sa p` by
        metis_tac[loweringStateRelDefsTheory.local_ptrs_reserved_def] >>
      metis_tac[]) >>
  conj_tac
  >- (Cases_on `d` >> gvs[bodyPtrDefsTheory.return_buf_ptr_def] >>
      rename1 `return_buf_ptr (SOME rb)` >> PairCases_on `rb` >>
      gvs[bodyPtrDefsTheory.return_buf_ptr_def] >> metis_tac[]) >>
  gvs[ptrDisciplineTheory.allocas_from_def] >> metis_tac[]
QED

Resume append_storage_aggregate_endpoint_post[storage_taint]:
  `s.vs_call_ctx.cc_address = cx.txn.target` by
    (drule stateRelProjTheory.stmt_state_rel_state_rel >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  `storage_dead H tr (if tr then contract_transient s else contract_storage s) =
    storage_dead H tr (get_storage cx es tr)` by
    metis_tac[stmtSimAssignStorageCopyTheory.storage_copy_initial_agree,
      accountsRelPropsTheory.storage_agree_storage_dead] >>
  `storage_dead H tr (if tr then contract_transient u else contract_storage u) =
    storage_dead H tr (get_storage cx ee tr)` by
    metis_tac[stmtSimAssignStorageCopyTheory.storage_copy_initial_agree,
      accountsRelPropsTheory.storage_agree_storage_dead] >>
  `(if tr then tn.t_trans else tn.t_stor) SUBSET
    {(q,by) | storage_dead H tr (get_storage cx es tr) (w2n q) by}` by
    suspend "initial_bank" >>
  `!j by. j < type_slot_size tv /\ by < 32 /\ MEM j (MAP FST writes) /\
    ~dead_bytes (apply_writes k writes (get_storage cx es tr)) (w2n k) tv (w2n k+j) by
    ==> w2n b+32*j+by NOTIN tn.t_mem` by
    (rpt strip_tac >> (metis_tac[bodyFullAppendLocalFramesTheory.append_encoded_live_byte_clean])) >>
  `key_update
    (FOLDL (\X j. key_update X (k+n2w j)
      (mem_word_taint tn.t_mem (w2n b+32*j)))
      (if tr then tn.t_trans else tn.t_stor) ks) slot {} SUBSET
    {(q,by) | storage_dead H tr
      (update_storage slot (n2w (len+1)) (apply_writes k writes (get_storage cx es tr)))
      (w2n q) by}` by
    (irule append_subregion_sparse_keys_dead >>
     goal_assum (drule_at Any) >> metis_tac[]) >>
  suspend "final_banks"
QED

Resume append_storage_aggregate_endpoint_post[initial_bank]:
  qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  Cases_on `tr` >>
  gvs[bodyPtrDefsTheory.ghost_inv_at_def, bodyPtrDefsTheory.stor_taint_ok_at_def,
    bodyPtrDefsTheory.dead_lo_ok_def, sourceUnitExecutionTheory.cx_dead_def,
    venomStateTheory.contract_storage_def,
    venomStateTheory.contract_transient_def, vfmStateTheory.lookup_account_def]
QED

Resume append_storage_aggregate_endpoint_post[final_banks]:
  `stor_taint_ok_at D tn s` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  Cases_on `tr` >>
  gvs[bodyPtrDefsTheory.stor_taint_ok_at_def, bodyPtrDefsTheory.dead_lo_ok_def,
    sourceUnitExecutionTheory.cx_dead_def, venomStateTheory.contract_storage_def,
    venomStateTheory.contract_transient_def, vfmStateTheory.lookup_account_def,
    vyperStorageBackendTheory.set_storage_def, vyperStorageBackendTheory.get_storage_def] >>
  metis_tac[pred_setTheory.SUBSET_TRANS]
QED

Resume append_storage_aggregate_endpoint_post[return]:
  Cases_on `d` >> gvs[loweringPostsTheory.return_buf_frame_def] >>
  rename1 `return_buf_frame (SOME rb)` >> PairCases_on `rb` >>
  gvs[loweringPostsTheory.return_buf_frame_def] >> metis_tac[]
QED

Resume append_storage_aggregate_endpoint_post[frame]:
  irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.alloca_frame_of_mem_frame) >>
  goal_assum (drule_at Any) >>
  gvs[vyperStorageBackendTheory.set_storage_def] >> metis_tac[]
QED

Finalise append_storage_aggregate_endpoint_post[local]

Theorem append_dynarray_no_param:
  compile_dynarray_append ce a b ws sz ty sty cap prim loc sa = ((),sb) ==>
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts sa sb)
Proof
  disch_tac >>
  qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
  rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM state_inst_suffix_def] >>
  mp_tac (Q.INST [`prefix_len` |-> `LENGTH (state_insts sa)`]
    (append_no_param ctorCallFreeStmtAssignTheory.outcomes_free_dynarray_append)) >>
  impl_tac
  >- simp[append_no_param ctorCallFreeValuesTheory.opcode_every_store_memory,
          cj 1 (append_no_param ctorCallFreeStmtStorageTheory.opcode_every_store_slots)] >>
  disch_then (qspecl_then [`ce`,`a`,`b`,`ws`,`sz`,`ty`,`sty`,`cap`,`prim`,`loc`,`sa`] mp_tac) >>
  simp[state_inst_suffix_def, DROP_LENGTH_NIL]
QED

(* The receiver tail only needs the executed stage and its frames.  In
   particular the stage prefix may include a second read with its own scratch. *)
Theorem append_storage_aggregate_cont_with_mem_frame:
 !(P : num set -> bool) DF lo d ctx shadow_ctx PG func cx st0 lctx RetQ cenv sa sd sf
   mid s G tn staged Gs ts tr slot tv v elem cap vop root baseN writes bop.
  contract_inv mods exps ctx cenv cx /\ MEM func ctx.ctx_functions /\
  ghost_sites_placed ctx G s /\ evaluate_type (get_tenv cx) elem = SOME tv /\
  0 < type_slot_size tv /\ well_formed_type_value tv /\ cap < dimword (:256) /\
  value_has_type tv v /\ val_wf tv v /\ encode_value tv v = SOME writes /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  compile_dynarray_append cenv bop vop 1 (type_slot_size tv)
    elem elem cap F (if tr then LocTransient else LocStorage) sd = ((),sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  eval_operand bop s = SOME slot /\ op_taint tn bop = {} /\
  (!label. bop <> Label label) /\ (!x. bop = Var x ==> not_fresh_at sa x) /\
  ci_mono sa sd /\ EVERY (\i. i.inst_opcode <> PARAM) (added_insts sa sd) /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s,G,tn) [] (OK staged,Gs,ts)) /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid staged /\
    ghost_inv_at (DF H) lo d cenv cx mid Gs ts staged) /\
  ~staged.vs_halted /\ staged.vs_current_bb = sd.cs_current_bb /\
  staged.vs_inst_idx = LENGTH sd.cs_current_insts /\
  vop = Var root /\ not_fresh_at sd root /\
  lookup_var root staged = SOME (n2w baseN) /\
  ptr_covers Gs ts root staged (type_memory_size tv) /\ op_taint ts vop = {} /\
  baseN + type_memory_size tv < dimword (:256) /\
  baseN + type_memory_size tv <= staged.vs_alloca_next /\
  (!mem. mem_agree_outside ts.t_mem staged.vs_memory mem ==>
    val_in_memory tv v baseN mem) /\
  allocas_from lo staged /\ lo <= staged.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp staged) /\
  (!x. not_fresh_at sa x ==> not_fresh_at sd x /\
    lookup_var x staged = lookup_var x s /\ FLOOKUP Gs x = FLOOKUP G x /\
    op_taint ts (Var x) = op_taint tn (Var x)) /\
  s.vs_alloca_next <= staged.vs_alloca_next /\
  (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==> FLOOKUP staged.vs_allocas aid = SOME b) /\
  alloca_history func staged /\ alloca_frame cenv mid sa s cenv mid staged /\
  P ts.t_mem /\
  ctor_immutable_kept lo [] cenv cx s tn staged ts /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid s /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid G tn s /\
    storage_place_observed H (StoragePlace tr slot (ArrayTV tv (Dynamic cap)))) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  local_ptrs_reserved cenv sa /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s /\ alloca_history func s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (cx_tops cx) cx st0
    (append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v) (mid,s,G,tn)
    (\H res ee Gf tf u. ?cenv''.
      stmt_lands lctx sf res u /\ ~u.vs_halted /\
      (res = INL () ==> ~block_is_terminated sf /\ cenv'' = cenv) /\
      cenv_top_ext cenv cenv'' ee.scopes /\
      stmt_state_rel H ctx func cenv'' cx ee u /\
      storage_well_formed_on cx ee (FST H) /\
      return_buf_frame d cenv'' sf u /\ alloca_history func u /\
      ghost_sites_placed ctx Gf u /\ s.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv'' cx ee Gf tf u /\
      (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
      (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
      alloca_frame cenv mid sa s cenv'' ee u /\
      P tf.t_mem /\
      ctor_immutable_kept lo [] cenv cx s tn u tf)
    (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      (!ir u. r <> IntRet ir u) /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !t. (r = Halt t \/ ?ir. r = IntRet ir t) ==>
        allocas_below_fmp t))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ci_mono sd sf` by
    metis_tac[stmtLoweringMonoTheory.ci_mono_compile_dynarray_append,pairTheory.SND] >>
  `cs_extends sa sd /\ cs_extends sd sf` by fs[ci_mono_def] >>
  `fn_has_code sa sd func /\ fn_has_code sd sf func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sd sf)` by
    drule_then ACCEPT_TAC append_dynarray_no_param >>
  qabbrev_tac `H0 = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 H0 mid.storage_trace` by
    fs[Abbr `H0`,vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ s /\ _`
    (qspec_then `H0` (drule_then strip_assume_tac)) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ staged /\ _`
    (qspec_then `H0` (drule_then strip_assume_tac)) >>
  `ghost_sites_placed ctx Gs staged` by
    (`alloca_inv s` by
       (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid s`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (s,G,tn) [] _`
       (qspec_then `H0` (drule_then (append_compiled_placement `sa` `sd`)))) >>
  qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [stmtSimAppendStorageComposeTheory.append_storage_copy_suffix_parts]) >>
  suspend "guard_ready"
QED

Resume append_storage_aggregate_cont_with_mem_frame[guard_ready]:
  `regions_consistent (FST H0)` by
    fs[vyperStorageFootprintTheory.valid_horizon_def] >>
  `w2n slot + (1+cap*type_slot_size tv) <= dimword (:256)` by
    metis_tac[append_observed_array_bounds] >>
  `storage_read_live H0 tr (get_storage cx mid tr) slot (ArrayTV tv (Dynamic cap))` by
    (irule accountsRelPropsTheory.storage_place_observed_read_live >>
     simp[type_slot_size_def]) >>
  `eval_operand bop staged = SOME slot /\ op_taint ts bop = {} /\
   (!x. bop = Var x ==> not_fresh_at sd x)` by
    (mp_tac (Q.INST [`op` |-> `bop`,`a` |-> `sa`,`s` |-> `s`,
       `t` |-> `staged`,`tn` |-> `tn`,`tf` |-> `ts`,`w` |-> `(slot:bytes32)`]
       append_operand_frame) >>
     impl_tac >-
       (asm_rewrite_tac[] >> gen_tac >> strip_tac >>
        qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sd x /\ _`
          (qspec_then `x` (drule_then strip_assume_tac)) >> simp[]) >>
     strip_tac >> asm_rewrite_tac[] >>
     rpt strip_tac >>
     qpat_assum `!x. bop = Var x ==> not_fresh_at sa x` (qspec_then `x` (drule_then assume_tac)) >>
     qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sd x /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >> first_assum ACCEPT_TAC) >>
  `(if tr then tload slot staged else sload slot staged) =
   lookup_storage slot (get_storage cx mid tr)` by
    (irule (INST_TYPE [alpha |-> ``:256``]
       (cj 2 targetSubscriptStorageTheory.target_storage_array_len_ok)) >>
     conj_tac >- (qexists_tac `bop` >> simp[]) >>
     qexistsl_tac [`H0`,`cenv`,`ctx`,`func`,`cap`,`tv`] >>
     simp[type_slot_size_def,Once arithmeticTheory.ADD_COMM]) >>
  `key_taint (if tr then ts.t_trans else ts.t_stor) slot = {}` by
    suspend "header_clean" >>
  `ci_mono sd s1 /\ ci_mono s1 s2 /\ ci_mono s2 s3 /\
   ci_mono s3 s4 /\ ci_mono s4 s5 /\ ci_mono s5 s6 /\
   ci_mono s6 s7 /\ ci_mono s7 s8 /\ ci_mono s8 sf` by
    suspend "suffix_mono" >>
  `fn_has_code sd s3 func /\ fn_has_code s3 s6 func /\
   fn_has_code s6 s7 func /\ fn_has_code s7 s8 func /\ fn_has_code s8 sf func` by
    suspend "suffix_code" >>
  qabbrev_tac `len = w2n (lookup_storage slot (get_storage cx mid tr))` >>
  Cases_on `len < cap` >- suspend "guard_pass" >> suspend "capacity"
QED

Resume append_storage_aggregate_cont_with_mem_frame[header_clean]:
  `staged.vs_call_ctx.cc_address = cx.txn.target` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid staged`
       (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_state_rel) >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  `storage_dead H0 tr (if tr then contract_transient staged else contract_storage staged) =
    storage_dead H0 tr (get_storage cx mid tr)` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid staged`
       (qspec_then `tr` mp_tac o MATCH_MP stmtSimAssignStorageCopyTheory.storage_copy_initial_agree) >>
     metis_tac[accountsRelPropsTheory.storage_agree_storage_dead]) >>
  `(if tr then ts.t_trans else ts.t_stor) SUBSET
    {(q,by) | storage_dead H0 tr (get_storage cx mid tr) (w2n q) by}` by
    (qpat_assum `ghost_inv_at (DF H0) lo d cenv cx mid Gs ts staged` mp_tac >>
     qpat_assum `!H. dead_lo_ok H (DF H) lo cenv cx` (qspec_then `H0` mp_tac) >>
     qpat_assum `storage_dead H0 tr _ = _` (mp_tac o SYM) >>
     qpat_assum `staged.vs_call_ctx.cc_address = cx.txn.target` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `tr` >>
     simp[bodyPtrDefsTheory.ghost_inv_at_def,bodyPtrDefsTheory.stor_taint_ok_at_def,
       bodyPtrDefsTheory.dead_lo_ok_def,sourceUnitExecutionTheory.cx_dead_def,
       venomStateTheory.contract_storage_def,venomStateTheory.contract_transient_def,
       vfmStateTheory.lookup_account_def, SF CONJ_ss]) >>
  irule (INST_TYPE [alpha |-> ``:256``] storage_dead_key_taint_empty) >>
  qexistsl_tac [`H0`,`get_storage cx mid tr`,`tr`,`ArrayTV tv (Dynamic cap)`] >>
  simp[type_slot_size_def]
QED

Resume append_storage_aggregate_cont_with_mem_frame[suffix_mono]:
  rpt conj_tac >>
  metis_tac[typed_copy_emit_op_mono,exprLoweringPropsTheory.ci_mono_emit_void,
    stmtLoweringMonoTheory.ci_mono_compile_store_slots,pairTheory.SND]
QED

Resume append_storage_aggregate_cont_with_mem_frame[suffix_code]:
  `ci_mono sd s3 /\ ci_mono s3 s6 /\ ci_mono s6 sf /\
   ci_mono s7 sf /\ ci_mono s3 sf` by
    metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  `cs_extends sd s3 /\ cs_extends s3 s6 /\ cs_extends s6 s7 /\
   cs_extends s7 s8 /\ cs_extends s8 sf /\ cs_extends s3 sf /\
   cs_extends s6 sf /\ cs_extends s7 sf` by
    (rpt conj_tac >> irule (cj 1 (iffLR ci_mono_def)) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`sd`,`s3`,`sf`,`func`] fragExecTheory.fn_has_code_split) >>
  simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`s3`,`s6`,`sf`,`func`] fragExecTheory.fn_has_code_split) >>
  simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`s6`,`s7`,`sf`,`func`] fragExecTheory.fn_has_code_split) >>
  simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`s7`,`s8`,`sf`,`func`] fragExecTheory.fn_has_code_split) >> simp[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[capacity]:
  `~(w2n (if tr then tload slot staged else sload slot staged) < cap)` by
    fs[Abbr `len`] >>
  drule_all append_storage_guard_abort_conditional_uniform >>
  disch_then (qspecl_then [`PG`,`Gs`]
    (qx_choose_then `r` (qx_choose_then `j` (qx_choose_then `Gr`
      (qx_choose_then `tR` strip_assume_tac))))) >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
        (mid with gas_obs := tail) =
        (INR (Error (RuntimeError "append full storage array")),mid with gas_obs := tail)` by
    (gen_tac >> irule vyperStorageBackendTheory.append_storage_full >>
     Cases_on `tr` >> fs[Abbr `len`,vyperStorageBackendTheory.get_storage_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_exit >>
  conj_tac >- (qexistsl_tac [`Gr`, `mid`, `Abort Revert_abort (r with vs_inst_idx := j)`,
    `INR (Error (RuntimeError "append full storage array"))`, `tR`] >>
    simp[fragExecTheory.exit_result_def,bodyPtrDefsTheory.stmt_exit_ptr_def,
      exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def] >>
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]) >> simp[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[guard_pass]:
  `w2n (if tr then tload slot staged else sload slot staged) < cap` by
    fs[Abbr `len`] >>
  drule_all append_storage_guard_conditional_uniform >>
  disch_then (qspecl_then [`PG`,`Gs`]
    (qx_choose_then `graw` (qx_choose_then `Gg` (qx_choose_then `tg` strip_assume_tac)))) >>
  qabbrev_tac `guarded = graw with vs_inst_idx := LENGTH s3.cs_current_insts` >>
  `guarded.vs_current_bb = s3.cs_current_bb /\ ~guarded.vs_halted /\
   guarded.vs_inst_idx = LENGTH s3.cs_current_insts /\
   allocas_from lo guarded /\ (ctx_has_dalloca ctx ==> allocas_below_fmp guarded)` by
    suspend "guard_fields" >>
  `eval_operand bop graw = SOME slot /\ op_taint tg bop = {}` by
    (match_mp_tac (Q.INST [`a` |-> `sd`,`s` |-> `staged`,`tn` |-> `ts`]
        append_operand_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. not_fresh_at sd x ==> _`
       (qspec_then `x` (drule_then strip_assume_tac)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand bop guarded = SOME slot /\ op_taint tg bop = {} /\
   eval_operand lop guarded = SOME (n2w len)` by
    (fs[Abbr `guarded`,Abbr `len`,venomStateTheory.eval_operand_def,
      venomStateTheory.lookup_var_def, CaseEq "operand"]) >>
  `!x. bop = Var x \/ lop = Var x ==> not_fresh_at s3 x` by
    metis_tac[typed_copy_emit_op_fresh,exprOperandVarTheory.compiler_ci_mono_not_fresh,
      venomStateTheory.operand_distinct] >>
  drule_all append_storage_aggregate_address_ready >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`,`Gg`]
    (qx_choose_then `out` (qx_choose_then `placed` (qx_choose_then `Gp`
      (qx_choose_then `tp` strip_assume_tac))))) >>
  suspend "slots_inputs"
QED

Resume append_storage_aggregate_cont_with_mem_frame[guard_fields]:
  `s3.cs_current_bb = sd.cs_current_bb` by
    (qpat_assum `emit_op _ _ sd = (_,s1)`
       (mp_tac o MATCH_MP exprLoweringPropsTheory.emit_op_same_blocks) >>
     qpat_assum `emit_op LT _ s1 = (_,s2)`
       (mp_tac o MATCH_MP exprLoweringPropsTheory.emit_op_same_blocks) >>
     qpat_assum `emit_void ASSERT _ s2 = ((),s3)`
       (mp_tac o MATCH_MP exprLoweringPropsTheory.emit_void_same_blocks) >>
     simp[exprLoweringPropsTheory.same_blocks_def] >> rpt strip_tac >> simp[]) >>
  qpat_assum `allocas_from lo staged`
    (assume_tac o SRULE [ptrDisciplineTheory.allocas_from_def]) >>
  qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp staged`
    (assume_tac o SRULE [ptrDisciplineTheory.allocas_below_fmp_def]) >>
  qpat_assum `state_frame graw = state_frame staged` (strip_assume_tac o
    SRULE [stateFrameTheory.state_frame_def,venomStateTheory.venom_state_component_equality]) >>
  simp[Abbr `guarded`,ptrDisciplineTheory.allocas_from_def,
    ptrDisciplineTheory.allocas_below_fmp_def] >>
  metis_tac[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[slots_inputs]:
  `placed.vs_memory = staged.vs_memory /\ placed.vs_allocas = staged.vs_allocas /\
   placed.vs_alloca_next = staged.vs_alloca_next /\
   placed.vs_call_ctx = staged.vs_call_ctx /\ placed.vs_labels = staged.vs_labels /\
   placed.vs_immutables = staged.vs_immutables` by suspend "placed_fields" >>
  `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\
    lookup_var x placed = lookup_var x staged /\ FLOOKUP Gp x = FLOOKUP Gs x /\
    op_taint tp (Var x) = op_taint ts (Var x)` by suspend "placed_old" >>
  `w2n (n2w baseN : bytes32) = baseN` by
    simp[wordsTheory.w2n_n2w,arithmeticTheory.LESS_MOD] >>
  `eval_operand vop placed = SOME (n2w baseN) /\
   op_taint tp vop = {} /\ ptr_covers Gp tp root placed (type_memory_size tv) /\
   (!mem. mem_agree_outside tp.t_mem placed.vs_memory mem ==>
      val_in_memory tv v (w2n (n2w baseN : bytes32)) mem) /\
   (!x. vop = Var x \/ pop = Var x ==> not_fresh_at s6 x)` by
    suspend "placed_operand" >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s,G,tn) [] (OK placed,Gp,tp)` by suspend "placed_path" >>
  `placed.vs_call_ctx.cc_static = cx.txn.is_static` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid staged`
       (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_state_rel) >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  `type_memory_size tv <> 0 ==>
   ?x. vop = Var x /\ ptr_covers Gp tp x placed (type_memory_size tv)` by
    (strip_tac >> qexists_tac `root` >> simp[]) >>
  `w2n (n2w baseN : bytes32) + type_memory_size tv < dimword (:256) /\
   lo <= placed.vs_alloca_next` by simp[] >>
  `type_memory_size tv = 0 \/
    w2n (n2w baseN : bytes32) + type_memory_size tv <= placed.vs_alloca_next`
    suffices_by (disch_tac >> Cases_on `placed.vs_call_ctx.cc_static` >-
      suspend "slots_static" >> suspend "slots_nonstatic") >> simp[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[placed_fields]:
  qpat_assum `state_frame graw = state_frame staged` (strip_assume_tac o
    SRULE [stateFrameTheory.state_frame_def,venomStateTheory.venom_state_component_equality]) >>
  qpat_assum `typed_copy_state_frame s3 0 0 guarded placed` (strip_assume_tac o
    SRULE [typedMemoryCopyTheory.typed_copy_state_frame_def,
      venomStateTheory.venom_state_component_equality]) >>
  simp[Abbr `guarded`]
QED

Resume append_storage_aggregate_cont_with_mem_frame[placed_old]:
  `ci_mono sd s3` by metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  gen_tac >> disch_tac >>
  `not_fresh_at s3 x` by metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  qpat_assum `!x. not_fresh_at s3 x ==> _` (qspec_then `x` mp_tac) >>
  qpat_assum `!x. not_fresh_at sd x ==> _` (qspec_then `x` mp_tac) >>
  qpat_assum `Abbrev (guarded = _)` mp_tac >>
  qpat_assum `not_fresh_at s3 x` mp_tac >>
  qpat_assum `not_fresh_at sd x` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[markerTheory.Abbrev_def,venomStateTheory.lookup_var_def, SF CONJ_ss]
QED

Resume append_storage_aggregate_cont_with_mem_frame[placed_operand]:
  qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\ _`
    (qspec_then `root` mp_tac) >>
  simp[venomStateTheory.eval_operand_def,bodyPtrDefsTheory.ptr_covers_def] >>
  qpat_assum `ptr_covers Gs ts root staged (type_memory_size tv)`
    (mp_tac o SRULE [bodyPtrDefsTheory.ptr_covers_def]) >>
  qpat_assum `op_taint ts vop = {}` mp_tac >>
  qpat_assum `vop = Var root` mp_tac >>
  qpat_assum `not_fresh_at s6 out` mp_tac >>
  qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\ _`
    (qspec_then `root` (mp_tac o cj 1)) >>
  qpat_assum `not_fresh_at sd root` mp_tac >>
  qpat_assum `lookup_var root staged = SOME _` mp_tac >>
  qpat_assum `w2n (n2w baseN : bytes32) = baseN` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[] >> metis_tac[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[placed_path]:
  gen_tac >> disch_tac >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gg`,`guarded`,`tg`] >> simp[] >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gs`,`staged`,`ts`] >> simp[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[slots_static]:
  drule_all bodyFullStoreSlotsStaticTheory.compile_store_slots_static_origin_ptr_path >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choose_then `blocked` (qx_choose_then `Gb` (qx_choose_then `tb` strip_assume_tac)))) >>
  `type_slot_size tv <> 0` by decide_tac >>
  qpat_x_assum `!D. gas_origin_ptr_path F _ (placed,Gp,tp) [] ((if _ then _ else _),Gb,tb)`
    (mp_tac) >>
  simp[] >> disch_tac >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
    (mid with gas_obs := tail) =
    (INR (Error (RuntimeError "write in static context")),mid with gas_obs := tail)` by
    (gen_tac >> irule stmtSimAppendStorageTheory.append_storage_static >>
     qpat_assum `placed.vs_call_ctx.cc_static <=> cx.txn.is_static` mp_tac >>
     simp[stmtSimAppendStorageComposeTheory.get_storage_gas_obs] >>
     fs[Abbr `len`]) >>
  `(halt_state (set_returndata [] blocked)).vs_call_ctx.cc_static` by
    (simp[venomStateTheory.halt_state_def, venomStateTheory.set_returndata_def,
          NoAsms] >>
     qpat_assum `blocked.vs_call_ctx = placed.vs_call_ctx` SUBST1_TAC >>
     first_assum ACCEPT_TAC) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_exit >>
  conj_tac >- (qexistsl_tac [`Gb`,`mid`,`Abort ExHalt_abort (halt_state (set_returndata [] blocked))`,
    `INR (Error (RuntimeError "write in static context"))`,`tb`] >>
    simp[fragExecTheory.exit_result_def,bodyPtrDefsTheory.stmt_exit_ptr_def,
      exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def] >>
    rpt strip_tac
    >- (irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
        qexistsl_tac [`Gp`,`placed`,`tp`] >> simp[])
    >- (qpat_assum `type_slot_size tv <> 0 ==> ?bb inst. _`
          (drule_then strip_assume_tac) >>
        irule storage_static_result_ok_at_cursor >>
        qexistsl_tac [`bb`, `func`, `inst`, `tr`] >> simp[]) >>
    `blocked.vs_requests = placed.vs_requests` by
      (qpat_assum `store_copy_normalize placed blocked = placed`
        (mp_tac o BETA_RULE o AP_TERM ``\q:venom_state. q.vs_requests``) >>
       simp[NoAsms,stmtSimStoreCopyTheory.store_copy_normalize_def]) >>
    `placed.vs_requests = guarded.vs_requests` by
      (qpat_assum `typed_copy_state_frame s3 0 0 guarded placed`
         (mp_tac o BETA_RULE o AP_TERM ``\q:venom_state. q.vs_requests`` o cj 1 o
          REWRITE_RULE [typed_copy_state_frame_def]) >> simp[NoAsms]) >>
    `guarded.vs_requests = staged.vs_requests` by
      (qpat_assum `state_frame graw = state_frame staged`
        (mp_tac o BETA_RULE o AP_TERM ``\q:venom_state. q.vs_requests``) >>
       simp[NoAsms,Abbr `guarded`,stateFrameTheory.state_frame_def]) >>
    `stmt_state_rel H ctx func cenv cx mid staged` by metis_tac[] >>
    irule static_write_request_agreement_abort >>
    simp[venomStateTheory.halt_state_def,venomStateTheory.set_returndata_def] >>
    qpat_assum `stmt_state_rel H ctx func cenv cx mid staged`
      (mp_tac o MATCH_MP stmt_state_rel_state_rel) >>
    simp[NoAsms,state_rel_def]) >> simp[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[slots_nonstatic]:
  drule_all bodyFullStoreSlotsPathTheory.compile_store_slots_origin_ptr_path >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choose_then `stored` (qx_choose_then `ks` (qx_choose_then `Gk`
      (qx_choose_then `tk` strip_assume_tac))))) >>
  suspend "header_path"
QED

Resume append_storage_aggregate_cont_with_mem_frame[header_path]:
  `eval_operand lop stored = SOME (n2w len) /\ op_taint tk lop = {}` by
    (qpat_assum `emit_op _ [bop] sd = (lop,s1)`
       (mp_tac o cj 2 o MATCH_MP emitHelperPropsTheory.emitted_insts_emit_op) >>
     disch_then SUBST_ALL_TAC >>
     qpat_assum `!x. bop = Var x \/ _ ==> _`
       (qspec_then `STRING #"%" (toString sd.cs_next_var)` (assume_tac o SRULE [])) >>
     qpat_assum `!x. not_fresh_at s3 x ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at s6 x ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `eval_operand (Var _) guarded = _`
       (assume_tac o REWRITE_RULE [venomStateTheory.eval_operand_def]) >>
     pure_rewrite_tac[venomStateTheory.eval_operand_def] >>
     map_every (fn q => qpat_assum q (fn th => pure_rewrite_tac[th]))
       [`lookup_var _ stored = lookup_var _ placed`,
        `lookup_var _ placed = lookup_var _ guarded`,
        `lookup_var _ guarded = SOME (n2w len)`,
        `op_taint tk (Var _) = op_taint tp (Var _)`,
        `op_taint tp (Var _) = op_taint tg (Var _)`, `op_taint tg (Var _) = {}`] >>
     simp[]) >>
  `allocas_from lo stored` by
    (qpat_assum `allocas_from lo placed` mp_tac >>
     qpat_assum `stored.vs_allocas = placed.vs_allocas`
       (fn th => rewrite_tac[ptrDisciplineTheory.allocas_from_def,th])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp stored` by
    (qpat_assum `store_copy_normalize placed stored = _`
       (mp_tac o MATCH_MP bodyFullStoreSlotsFrameTheory.store_slots_normalize_allocas_below_fmp) >>
     simp[bodyFullStoreSlotsFrameTheory.store_slots_fold_allocas_below_fmp, SF CONJ_ss]) >>
  `eval_operand (Lit 1w) stored = SOME 1w /\ op_taint tk (Lit 1w) = {}` by
    simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`]
    append_storage_address_binop_uniform)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`,`Gk`]
    (qx_choose_then `nvar` (qx_choose_then `counted` (qx_choose_then `Gc`
      (qx_choose_then `tc` strip_assume_tac))))) >>
  `counted.vs_call_ctx = stored.vs_call_ctx` by
    (qpat_assum `typed_copy_state_frame s7 0 0 stored counted`
       (mp_tac o Q.AP_TERM `\z. z.vs_call_ctx` o cj 1 o
        SRULE [typed_copy_state_frame_def]) >> simp[]) >>
  `~cx.txn.is_static /\ ~counted.vs_call_ctx.cc_static` by
    (qpat_assum `~placed.vs_call_ctx.cc_static` mp_tac >>
     qpat_assum `placed.vs_call_ctx.cc_static <=> cx.txn.is_static` mp_tac >>
     pure_asm_rewrite_tac[] >> metis_tac[]) >>
  `eval_operand bop guarded = SOME slot /\ op_taint tg bop = {}` by simp[] >>
  `!x. bop = Var x ==> not_fresh_at s3 x` by
    (gen_tac >> strip_tac >>
     qpat_assum `!x. bop = Var x \/ lop = Var x ==> not_fresh_at s3 x`
       (qspec_then `x` mp_tac) >> simp[]) >>
  `!x. bop = Var x ==> not_fresh_at s6 x` by
    (gen_tac >> strip_tac >>
     qpat_assum `!x. bop = Var x ==> not_fresh_at s3 x` (qspec_then `x` (drule_then assume_tac)) >>
     qpat_assum `!x. not_fresh_at s3 x ==> not_fresh_at s6 x /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >> first_assum ACCEPT_TAC) >>
  `!x. bop = Var x ==> not_fresh_at s7 x` by
    (`ci_mono s6 s7` by
      (mp_tac (Q.SPECL [`cenv`,`vop`,`pop`,`elem`,`tr`,`s6`]
         (cj 1 stmtLoweringMonoTheory.ci_mono_compile_store_slots)) >> simp[]) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. bop = Var x ==> not_fresh_at s6 x` (qspec_then `x` (drule_then assume_tac)) >>
     irule exprOperandVarTheory.compiler_ci_mono_not_fresh >> qexists_tac `s6` >> simp[]) >>
  `eval_operand bop placed = SOME slot /\ op_taint tp bop = {}` by
    (match_mp_tac (Q.INST [`a` |-> `s3`,`s` |-> `guarded`,`tn` |-> `tg`]
        append_operand_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. not_fresh_at s3 x ==> not_fresh_at s6 x /\ lookup_var x placed = lookup_var x guarded /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand bop stored = SOME slot /\ op_taint tk bop = {}` by
    (match_mp_tac (Q.INST [`a` |-> `s6`,`s` |-> `placed`,`tn` |-> `tp`]
        append_operand_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. not_fresh_at s6 x ==> lookup_var x stored = lookup_var x placed /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand bop counted = SOME slot /\ op_taint tc bop = {}` by
    (match_mp_tac (Q.INST [`a` |-> `s7`,`s` |-> `stored`,`tn` |-> `tk`]
        append_operand_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. not_fresh_at s7 x ==> lookup_var x counted = lookup_var x stored /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand nop counted = SOME (n2w (len+1))` by
    simp[GSYM wordsTheory.word_add_n2w] >>
  drule_all bodyFullStoreSlotsTaintStoreTheory.storage_tainted_word_store_origin_ptr >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`,`Gc`] assume_tac) >>
  qabbrev_tac `u = ((if tr then tstore else sstore) slot (n2w (len+1)) counted)
    with vs_inst_idx := LENGTH sf.cs_current_insts` >>
  qabbrev_tac `tf = if tr then tc with t_trans := key_update tc.t_trans slot {}
    else tc with t_stor := key_update tc.t_stor slot {}` >>
  `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (counted,Gc,tc) [] (OK u,Gc,tf)` by
    (qpat_assum `!D. gas_origin_ptr_path F _ (counted,Gc,tc) [] _` mp_tac >>
     simp[Abbr `u`,Abbr `tf`] >> metis_tac[]) >>
  `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged,Gs,ts) [] (OK u,Gc,tf)` by suspend "store_paths" >>
  suspend "store_normalize"
QED

Resume append_storage_aggregate_cont_with_mem_frame[store_paths]:
  gen_tac >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gc`,`counted`,`tc`] >> simp[] >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gk`,`stored`,`tk`] >> simp[] >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gp`,`placed`,`tp`] >> simp[] >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gg`,`guarded`,`tg`] >> simp[]
QED

Resume append_storage_aggregate_cont_with_mem_frame[store_normalize]:
  `store_copy_normalize staged placed = staged` by
    (qpat_assum `typed_copy_state_frame s3 0 0 guarded placed`
       (mp_tac o Q.AP_TERM `(\z. (store_copy_normalize staged z) with
          vs_memory := staged.vs_memory)` o cj 1 o SRULE [typed_copy_state_frame_def]) >>
     qpat_assum `state_frame graw = state_frame staged`
       (mp_tac o Q.AP_TERM `store_copy_normalize staged`) >>
     qpat_assum `placed.vs_memory = staged.vs_memory` mp_tac >>
     qpat_assum `Abbrev (guarded = _)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[markerTheory.Abbrev_def,stateFrameTheory.state_frame_def,
       stmtSimStoreCopyTheory.store_copy_normalize_def,venomStateTheory.venom_state_component_equality]) >>
  `store_copy_normalize placed counted = store_copy_normalize placed stored` by
    (qpat_assum `typed_copy_state_frame s7 0 0 stored counted`
       (mp_tac o Q.AP_TERM `store_copy_normalize placed` o cj 1 o
        SRULE [typed_copy_state_frame_def]) >>
     qpat_assum `counted.vs_memory = stored.vs_memory` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
       venomStateTheory.venom_state_component_equality]) >>
  `store_copy_normalize staged u =
    (if tr then tstore else sstore) slot (n2w (len+1))
      (FOLDL (\q i. (if tr then tstore else sstore)
        (slot+n2w (1+len*type_slot_size tv)+n2w i)
        (mem_word_at (w2n (n2w baseN : bytes32)+32*i) staged.vs_memory) q) staged ks)` by
    (simp[Abbr `u`,placeStoreSlotsTheory.store_slots_normalize_store] >>
     once_rewrite_tac[GSYM (Q.INST [`a` |-> `staged`, `b` |-> `placed`,
       `t` |-> `counted`] placeStoreSlotsTheory.store_slots_normalize_compose)] >>
     simp[placeStoreSlotsTheory.store_slots_normalize_fold,
       valueEncodingPropsTheory.mem_word_at_eq_mload,venomStateTheory.mload_def]) >>
  suspend "endpoint_fields"
QED

Resume append_storage_aggregate_cont_with_mem_frame[endpoint_fields]:
  `u.vs_memory = staged.vs_memory /\ u.vs_allocas = staged.vs_allocas /\
   u.vs_alloca_next = staged.vs_alloca_next /\ u.vs_call_ctx = staged.vs_call_ctx /\
   ~u.vs_halted` by
    (qpat_assum `typed_copy_state_frame s7 0 0 stored counted`
       (mp_tac o Q.AP_TERM `\z. (z.vs_allocas,z.vs_alloca_next)` o cj 1 o
        SRULE [typed_copy_state_frame_def]) >>
     Cases_on `tr` >>
     simp[Abbr `u`,venomStateTheory.sstore_def,venomStateTheory.tstore_def]) >>
  qabbrev_tac `payload = FOLDL (\q i. (if tr then tstore else sstore)
    (slot+n2w (1+len*type_slot_size tv)+n2w i)
    (mem_word_at (w2n (n2w baseN : bytes32)+32*i) staged.vs_memory) q) staged ks` >>
  `payload = if tr then staged with vs_transient :=
     (staged.vs_call_ctx.cc_address =+
       FOLDL (\q i. update_storage (slot+n2w (1+len*type_slot_size tv)+n2w i)
          (mem_word_at (w2n (n2w baseN : bytes32)+32*i) staged.vs_memory) q)
         (contract_transient staged) ks) staged.vs_transient
    else staged with vs_accounts :=
     (staged.vs_call_ctx.cc_address =+
       (lookup_account staged.vs_call_ctx.cc_address staged.vs_accounts with storage :=
          FOLDL (\q i. update_storage (slot+n2w (1+len*type_slot_size tv)+n2w i)
            (mem_word_at (w2n (n2w baseN : bytes32)+32*i) staged.vs_memory) q)
            (contract_storage staged) ks)) staged.vs_accounts` by
    (qpat_assum `Abbrev (payload = _)`
       (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     ACCEPT_TAC (BETA_RULE (Q.SPECL [`ks`, `(slot+n2w (1+len*type_slot_size tv)) : bytes32`,
       `\i. mem_word_at (w2n (n2w baseN : bytes32)+32*i) staged.vs_memory`, `staged`, `tr`]
       stmtSimAssignStorageCopyTheory.storage_copy_backend_fold))) >>
  `u.vs_immutables = staged.vs_immutables /\
   (if tr then contract_storage u = contract_storage staged
    else contract_transient u = contract_transient staged)` by
    (qpat_assum `store_copy_normalize staged u = _`
       (mp_tac o BETA_RULE o Q.AP_TERM `\z. (z.vs_immutables,
          if tr then contract_storage z else contract_transient z)`) >>
     qpat_assum `payload = _` SUBST1_TAC >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `tr` >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
       venomStateTheory.sstore_def,venomStateTheory.tstore_def,
       venomStateTheory.contract_storage_def,venomStateTheory.contract_transient_def]) >>
  `tf.t_mem = ts.t_mem /\ tf.t_imm = ts.t_imm /\
   (if tr then tf.t_stor = ts.t_stor else tf.t_trans = ts.t_trans)` by
    (qpat_assum `if tr then tk.t_stor = _ else tk.t_trans = _` mp_tac >>
     Cases_on `tr` >> simp[Abbr `tf`] >> metis_tac[]) >>
  `(if tr then tf.t_trans else tf.t_stor) SUBSET
   key_update
     (FOLDL (\X j. key_update X (slot+n2w (1+len*type_slot_size tv)+n2w j)
       (mem_word_taint ts.t_mem (w2n (n2w baseN : bytes32)+32*j)))
       (if tr then ts.t_trans else ts.t_stor) ks) slot {}` by
    (Cases_on `tr` >> simp[Abbr `tf`] >>
     irule ptrDisciplineTaintPropsTheory.key_update_mono >> simp[] >>
     qpat_x_assum `(if _ then tk.t_trans else tk.t_stor) SUBSET _` mp_tac >>
     qpat_assum `w2n (n2w baseN : bytes32) = baseN` mp_tac >>
     qpat_assum `tp.t_mem = tg.t_mem` mp_tac >>
     qpat_assum `tg.t_mem = ts.t_mem` mp_tac >>
     qpat_assum `tp.t_trans = tg.t_trans` mp_tac >>
     qpat_assum `tg.t_trans = ts.t_trans` mp_tac >>
     qpat_assum `tp.t_stor = tg.t_stor` mp_tac >>
     qpat_assum `tg.t_stor = ts.t_stor` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> ntac 7 disch_tac >> simp[]) >>
  suspend "endpoint_old"
QED

Resume append_storage_aggregate_cont_with_mem_frame[endpoint_old]:
  `ci_mono sa sd /\ ci_mono sd s6 /\ ci_mono s6 s7 /\ ci_mono sd sf` by
    metis_tac[exprLoweringPropsTheory.ci_mono_trans] >>
  `!x. not_fresh_at sd x ==> not_fresh_at sf x /\
    lookup_var x u = lookup_var x staged /\ FLOOKUP Gc x = FLOOKUP Gs x /\
    op_taint tf (Var x) = op_taint ts (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\ _`
       (qspec_then `x` (strip_assume_tac o SRULE [])) >>
     `not_fresh_at s7 x /\ not_fresh_at sf x` by
       metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
     qpat_assum `!x. not_fresh_at s6 x ==> lookup_var x stored = _ /\ _`
       (qspec_then `x` (strip_assume_tac o SRULE [])) >>
     qpat_assum `!x. not_fresh_at s7 x ==> lookup_var x counted = _ /\ _`
       (qspec_then `x` (strip_assume_tac o SRULE [])) >>
     `lookup_var x u = lookup_var x counted /\
      op_taint tf (Var x) = op_taint tc (Var x)` by
       (qpat_assum `Abbrev (u = _)`
          (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        qpat_assum `Abbrev (tf = _)`
          (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        Cases_on `tr` >>
        simp[NoAsms,venomStateTheory.sstore_def,venomStateTheory.tstore_def,
          venomStateTheory.lookup_var_def,ptrDisciplineTheory.op_taint_def]) >>
     simp[]) >>
  `!x. not_fresh_at sd x ==> not_fresh_at sf x` by simp[] >>
  `local_ptrs_reserved cenv sd` by
    (irule exprOperandVarTheory.compiler_ci_mono_reserved >> qexists_tac `sa` >> simp[]) >>
  `!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sd x` by
    (rpt strip_tac >> irule exprOperandVarTheory.compiler_ci_mono_not_fresh >>
     qexists_tac `sa` >> simp[]) >>
  `!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sd x` by
    (rpt strip_tac >> irule exprOperandVarTheory.compiler_ci_mono_not_fresh >>
     qexists_tac `sa` >> simp[]) >>
  `!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sd x` by
    (rpt strip_tac >>
     irule exprLoweringPropsTheory.local_ptrs_reserved_imm_base >>
     qexists_tac `cenv` >> simp[]) >>
  `sa.cs_next_var <= sd.cs_next_var` by
    (qpat_assum `ci_mono sa sd`
       (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [ci_mono_def])) >>
  `!x w. not_fresh_at sa x /\ lookup_var x s = SOME w ==>
     lookup_var x staged = SOME w` by
    (rpt strip_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sd x /\ _`
       (qspec_then `x` (strip_assume_tac o SRULE [])) >> simp[]) >>
  `return_buf_frame d cenv sd staged` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s`,`sa`] >> simp[]) >>
  suspend "source_success"
QED

Resume append_storage_aggregate_cont_with_mem_frame[source_success]:
  qabbrev_tac `ee = set_storage cx mid tr (update_storage slot (n2w (len+1))
     (apply_writes (slot+n2w (1+len*type_slot_size tv)) writes (get_storage cx mid tr)))` >>
  `append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v mid = (INL (),ee)` by
    (qpat_assum `Abbrev (ee = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `Abbrev (len = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `len < cap` mp_tac >>
     qpat_assum `encode_value tv v = SOME writes` mp_tac >>
     qpat_assum `~cx.txn.is_static` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> ntac 3 disch_tac >> disch_then SUBST_ALL_TAC >>
     simp[stmtSimAppendStorageTheory.append_storage_writes, ignore_bind_def, bind_def,
          vyperStorageBackendTheory.write_storage_slot_eq,
          vyperStorageBackendTheory.get_storage_after_set, vyperStorageTheory.encode_value_def,
          vyperStorageTheory.encode_base_to_slot_def, vyperStorageTheory.apply_writes_def,
          integer_wordTheory.i2w_def] >>
     Cases_on `tr` >>
     simp[vyperStorageBackendTheory.set_storage_def, combinTheory.APPLY_UPDATE_THM]) >>
  suspend "outcome_success"
QED

Resume append_storage_aggregate_cont_with_mem_frame[outcome_success]:
  `ee.storage_trace = mid.storage_trace` by
    (Cases_on `tr` >> simp[NoAsms,Abbr `ee`,vyperStorageBackendTheory.set_storage_def]) >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
      (mid with gas_obs := tail) = (INL (),ee with gas_obs := tail)` by
    (gen_tac >> irule stmtSimAppendStorageComposeTheory.append_storage_place_gas_obs >>
     first_assum ACCEPT_TAC) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_pure >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gc`,`ee`,`INL ()`,`u`,`tf`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> disch_tac >>
  `valid_horizon cx st0 H mid.storage_trace` by
    (qpat_assum `ee.storage_trace = mid.storage_trace` (fn th =>
       qpat_assum `valid_horizon cx st0 H ee.storage_trace`
         (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
  conj_tac
  >- (irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gs`,`staged`,`ts`] >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ s /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ staged /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  `regions_consistent (FST H) /\ storage_locks_separated (FST H) (SND H)` by
    (qpat_assum `valid_horizon cx st0 H mid.storage_trace`
       (strip_assume_tac o REWRITE_RULE [vyperStorageFootprintTheory.valid_horizon_def]) >>
     simp[]) >>
  `stmt_state_rel H ctx func cenv cx mid staged /\
    ghost_inv_at (DF H) lo d cenv cx mid Gs ts staged /\
    dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
  suspend "outcome_endpoint"
QED

Resume append_storage_aggregate_cont_with_mem_frame[outcome_endpoint]:
  `w2n (n2w baseN : bytes32) + 32 * type_slot_size tv <= dimword (:256)` by
    (irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >>
     qpat_assum `w2n (n2w baseN : bytes32) + type_memory_size tv < dimword (:256)`
       (ACCEPT_TAC o PURE_REWRITE_RULE [valueEncodingPropsTheory.type_memory_size_slots])) >>
  `!mem. mem_agree_outside ts.t_mem staged.vs_memory mem ==>
     val_in_memory tv v (w2n (n2w baseN : bytes32)) mem` by simp[] >>
  `len = w2n (lookup_storage slot (get_storage cx mid tr))` by simp[Abbr `len`] >>
  `ee = set_storage cx mid tr (update_storage slot (n2w (len+1))
     (apply_writes (slot+n2w (1+len*type_slot_size tv)) writes (get_storage cx mid tr)))` by
    simp[Abbr `ee`] >>
  `gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged,Gs,ts) [] (OK u,Gc,tf)` by simp[] >>
  qpat_assum `Abbrev (payload = _)` (fn ab =>
    qpat_assum `store_copy_normalize staged u = _`
      (assume_tac o PURE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] ab])) >>
  `!x. not_fresh_at sd x ==> lookup_var x u = lookup_var x staged /\
    FLOOKUP Gc x = FLOOKUP Gs x /\ op_taint tf (Var x) = op_taint ts (Var x)` by
    (qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at sf x /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `(if tr then contract_storage u = contract_storage staged /\ tf.t_stor = ts.t_stor
    else contract_transient u = contract_transient staged /\ tf.t_trans = ts.t_trans)` by
    (qpat_assum `if tr then contract_storage u = _ else contract_transient u = _` mp_tac >>
     qpat_assum `if tr then tf.t_stor = _ else tf.t_trans = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `tr` >> simp[]) >>
  qpat_assum `gas_origin_ptr_path F (DF H,lo,_,ctx,func,PG)
                      (staged,Gs,ts) [] (OK u,Gc,tf)`
    (mp_then (Pat `gas_origin_ptr_path F _ _ _ _`) (fn path_th =>
      qpat_assum `stmt_state_rel H ctx func cenv cx mid staged`
        (mp_then (Pat `stmt_state_rel _ _ _ _ _ _ _`) (fn rel_th =>
          qpat_assum `return_buf_frame d cenv sd staged`
            (mp_then (Pat `return_buf_frame _ _ _ _`) (fn buf_th =>
              qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at sf x`
                (mp_then (Pat `!x. not_fresh_at _ x ==> not_fresh_at _ x`) (fn fresh_th =>
                  qpat_assum `append_place cx _ v mid = (INL (),ee)`
                    (mp_then (Pat `append_place _ _ _ _ = _`) (fn eval_th =>
                      qpat_assum `encode_value tv v = SOME writes`
                        (mp_then (Pat `encode_value _ _ = _`) (fn enc_th =>
                          qpat_assum `!i. MEM i ks <=> MEM i (MAP FST writes)`
                            (mp_then (Pat `!i. MEM i _ <=> MEM i (MAP FST _)`)
                              (Q.ISPECL_THEN
                                [`len:num`, `(slot:bytes32)+n2w (1+len*type_slot_size tv)`,
                                 `n2w baseN : bytes32`] mp_tac) enc_th)) eval_th)) fresh_th))
                  buf_th)) rel_th)) path_th)) append_storage_aggregate_endpoint_post) >>
  (impl_tac >- (rewrite_tac[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >> suspend "outcome_post"
QED

Resume append_storage_aggregate_cont_with_mem_frame[outcome_post]:
  `stmt_lands lctx sf (INL ()) u` by
    (qpat_assum `emit_void _ [bop;nop] s8 = ((),sf)`
       (mp_tac o MATCH_MP emit_void_same_blocks) >>
     qpat_assum `counted.vs_current_bb = s8.cs_current_bb` mp_tac >>
     qpat_assum `Abbrev (u = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `tr` >> simp[loweringPostsTheory.stmt_lands_def,
       same_blocks_def,venomStateTheory.tstore_def,venomStateTheory.sstore_def]) >>
  `u.vs_current_bb = sf.cs_current_bb /\ u.vs_inst_idx = LENGTH sf.cs_current_insts` by
    fs[loweringPostsTheory.stmt_lands_def] >>
  `ghost_sites_placed ctx Gc u` by
    (`alloca_inv staged` by
       (qpat_assum `stmt_state_rel H ctx func cenv cx mid staged`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     qpat_assum `gas_origin_ptr_path F _ (staged,Gs,ts) [] (OK u,Gc,tf)`
       (append_compiled_placement `sd` `sf`)) >>
  BETA_TAC >> qexists_tac `cenv` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `emit_void _ [bop;nop] s8 = ((),sf)`
       (mp_tac o MATCH_MP exprOpenPrimitivesTheory.emit_void_terminated) >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `tr` >> simp[venomInstTheory.is_terminator_def]) >>
  conj_tac >- simp[NoAsms,loweringPostsTheory.cenv_top_ext_def] >>
  conj_tac >- (rewrite_tac[stmt_state_rel_start_gas_obs] >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (`storage_well_formed_on cx (ee with gas_obs := []) (FST H) <=>
     storage_well_formed_on cx ee (FST H)` by
       (irule vyperStorageFootprintTheory.storage_well_formed_on_backends >> simp[NoAsms]) >>
     pop_assum (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qpat_assum `u.vs_alloca_next = staged.vs_alloca_next` SUBST1_TAC >>
               first_assum ACCEPT_TAC) >>
  conj_tac >-
    (`ghost_inv_at (DF H) lo d cenv cx (ee with gas_obs := []) Gc tf u =
      ghost_inv_at (DF H) lo d cenv cx ee Gc tf u` by
       simp[NoAsms,bodyPtrDefsTheory.ghost_inv_at_def] >>
     pop_assum (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sd x /\ _`
       (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at sd x ==> lookup_var x u = _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  conj_tac >-
    (qpat_assum `u.vs_allocas = staged.vs_allocas` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (rewrite_tac[stmtSimDefsTheory.alloca_frame_gas_obs] >>
     irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`mid`,`staged`,`sd`] >>
     `sa.cs_next_id <= sd.cs_next_id` by
       (qpat_assum `ci_mono sa sd` mp_tac >> simp[NoAsms,ci_mono_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `tf.t_mem = ts.t_mem` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[bodyPtrDefsTheory.ctor_immutable_kept_def] >>
  qpat_assum `u.vs_memory = staged.vs_memory` (PURE_REWRITE_TAC o single) >>
  qpat_assum `tf.t_mem = ts.t_mem` (PURE_REWRITE_TAC o single) >>
  qpat_assum `ctor_immutable_kept lo [] cenv cx s tn staged ts`
    (ACCEPT_TAC o PURE_REWRITE_RULE [bodyPtrDefsTheory.ctor_immutable_kept_def])
QED

Finalise append_storage_aggregate_cont_with_mem_frame
