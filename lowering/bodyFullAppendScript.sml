(*
 * Dynamic-array append over the finite-horizon joint judgment.
 * Stated over the finite-horizon full family (bodySimFull), one sub-shape
 * per S1 dispatch arm of bodySimStmtCases/bodySimDeclCases, so the case in
 * bodyFullCases closes by the same case split.
 *
 * TOP-LEVEL: the body_*_full sub-shape theorems below.
 *)
Theory bodyFullAppend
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
  stmtSimAppendStorageCompose bodyFullMemoryStage bodyFullPathHistory
  bodyFullTarget targetRecheckLocal bodyAppendResolvedPre gasOutcomeFullCompose stmtLoweringMono
  loweringPosts supportedTypes exprSimSource gasShadowCompileStmtHelpers
  exprLoweringProps bodyGhostSiteFragment ctorCallFreeRules
  ctorCallFreeValues[qualified] ctorCallFreeStmtAssign[qualified] ctorCallFreeStmtStorage[qualified]
  bodyFullAppendResolved placeStore bodyPtrDefs valueEncodingDefs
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

Libs bodyArrayRecheckLib

val _ = Parse.hide "body";

Theorem append_staged_store_path[local]:
  compile_store_memory cenv (Var xs) (Var xd) dty sty sa = ((),sb) /\
  ~is_word_type dty /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields tenv /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv. evaluate_type tenv fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  type_widens_to tenv sty dty /\
  evaluate_type tenv sty = SOME stv /\ evaluate_type tenv dty = SOME dtv /\
  0 < type_memory_size stv /\ type_memory_size dtv + 64 < dimword (:256) /\
  type_memory_bytes cenv sty = type_memory_size stv /\
  type_memory_bytes cenv dty = type_memory_size dtv /\
  value_has_type stv v /\ value_has_type dtv v /\ val_wf stv v /\ val_wf dtv v /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory stv v (w2n sw) mem) /\
  ptr_covers G tn xs s (type_memory_size stv) /\
  ptr_covers G tn xd s (type_memory_size dtv) /\
  w2n sw + val_store_size stv v < dimword (:256) /\
  w2n dw + type_memory_size dtv < dimword (:256) /\
  w2n sw + val_store_size stv v <= s.vs_alloca_next /\
  w2n dw + type_memory_size dtv <= s.vs_alloca_next /\
  (~is_bytestring_type sty ==> w2n sw + type_memory_size stv <= w2n dw \/
    w2n dw + type_memory_size dtv <= w2n sw) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    typed_copy_state_frame sa (w2n dw) (type_memory_size dtv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n dw <= i /\ i < w2n dw+type_memory_size dtv) ==>
      (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `is_bytestring_type sty`
  >- suspend "bytestring" >>
  `val_store_size stv v = type_memory_size stv` by
    metis_tac[bodyDeclMemoryCoreTheory.val_store_size_non_bytestring] >>
  mp_tac (SPEC_ALL (Q.INST [`retaint` |-> `F`] bodyFullMemoryStoreTheory.body_full_memory_store_path)) >>
  fs[] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Resume append_staged_store_path[bytestring]:
  `is_bytestring_type dty` by
    metis_tac[typedMemoryCopyTheory.type_widens_from_bytestring] >>
  `~is_word_type sty` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  `compile_store_memory cenv (Var xs) (Var xd) sty sty sa = ((),sb)` by
    fs[contextTheory.compile_store_memory_def] >>
  `arg_type_fits sty dty` by fs[vyperTypeSystemTheory.type_widens_to_def] >>
  `type_memory_bytes cenv sty <= type_memory_bytes cenv dty` by
    simp[memoryLocalRhsPropsTheory.arg_type_fits_bytestring_memory_bytes] >>
  `type_memory_size stv <= type_memory_size dtv` by fs[] >>
  `type_memory_size stv + 64 < dimword (:256)` by decide_tac >>
  `ptr_covers G tn xd s (type_memory_size stv)` by
    metis_tac[reasonCopySourcePtrTheory.ptr_covers_mono] >>
  `w2n dw + type_memory_size stv < dimword (:256) /\
    w2n dw + type_memory_size stv <= s.vs_alloca_next` by decide_tac >>
  drule_all (Q.INST [`retaint` |-> `F`]
    bodyFullMemorySameTypeStoreTheory.body_full_memory_same_type_store_path) >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `typed_copy_state_frame sa (w2n dw) (type_memory_size dtv) s t` by
    (irule typedMemoryCopyTheory.typed_copy_state_frame_subinterval >>
     qexistsl_tac [`w2n dw`,`type_memory_size stv`] >> simp[]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[] >>
  conj_tac >- metis_tac[valueCopyBytesTheory.bytestring_val_in_memory_transfer] >>
  rpt strip_tac >> metis_tac[valueCopyBytesTheory.bytestring_val_in_memory_transfer]
QED

Finalise append_staged_store_path[local]

(* Staging ends before the storage guard; it needs no static/no-dalloca
   restriction.  The allocation/copy compiler cut is kept explicit. *)
Theorem append_storage_aggregate_stage_ready[local]:
  stmt_state_rel H0 ctx func cenv cx es s /\
  compile_alloc_buffer n sa = (buf,sm) /\
  compile_store_memory cenv (Var xs) buf.buf_operand dty sty sm = ((),sb) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  type_widens_to (get_tenv cx) sty dty /\
  fn_has_code sa sm func /\ fn_has_code sm sb func /\
  local_ptrs_reserved cenv sa /\ fn_inst_ids_distinct func /\
  n + 64 < dimword (:256) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  not_fresh_at sa xs /\ lookup_var xs s = SOME sw /\
  evaluate_type (get_tenv cx) sty = SOME tv /\ ~is_word_type sty /\
  ~is_word_type dty /\ type_memory_bytes cenv sty = type_memory_size tv /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ type_memory_size dtv = n /\
  type_memory_bytes cenv dty = n /\ 0 < type_memory_size tv /\
  value_has_type tv v /\ value_has_type dtv v /\ val_wf tv v /\ val_wf dtv v /\
  expr_val_at cenv cx sty start sa es v (Var xs) s /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem) /\
  ptr_covers G tn xs s (type_memory_size tv) /\
  w2n sw + val_store_size tv v < dimword (:256) /\
  w2n sw + val_store_size tv v <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t root b Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    (!H. stmt_state_rel H ctx func cenv cx es s ==>
      stmt_state_rel H ctx func cenv cx es t) /\
    (!D d. ghost_inv_at D lo d cenv cx es G tn s ==>
      ghost_inv_at D lo d cenv cx es Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    buf.buf_operand = Var root /\ not_fresh_at sb root /\
    lookup_var root t = SOME (n2w b) /\ ptr_covers Gf tf root t n /\
    op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (b,n) /\
    lo <= b /\ b+n < dimword (:256) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv es.scopes t name a len ==>
      regions_disjoint b n a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v b mem) /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==>
      FLOOKUP t.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sa x ==>
      not_fresh_at sb x /\ lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    s.vs_alloca_next <= t.vs_alloca_next /\
    alloca_history func t /\ alloca_frame cenv es sa s cenv es t /\
    (!aid off sz. aid < sa.cs_next_id /\
      FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
      !i. off <= i /\ i < off+sz ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!i. ~(b <= i /\ i < b+n) ==>
      mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory /\
      (i IN tf.t_mem <=> i IN tn.t_mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n < dimword (:256)` by decide_tac >>
  drule_all bodyFullMemoryFramesTheory.body_full_alloc_buffer_path >>
  disch_then (qspecl_then [`tn`,`explicit`,`PG`,`G`] strip_assume_tac) >>
  `b < dimword (:256)` by decide_tac >>
  `not_fresh_at sm xs /\ lookup_var xs u = SOME sw` by metis_tac[] >>
  `!name a len. local_region cenv es.scopes u name a len <=>
    local_region cenv es.scopes s name a len` by
    (rw[loweringStateRelDefsTheory.local_region_def] >>
     metis_tac[loweringStateRelDefsTheory.local_ptrs_reserved_def]) >>
  `!mem. mem_agree_outside tn1.t_mem u.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem` by suspend "source" >>
  `s.vs_alloca_next <= u.vs_alloca_next` by suspend "frontier" >>
  `w2n sw + val_store_size tv v <= u.vs_alloca_next` by decide_tac >>
  `b+n <= u.vs_alloca_next` by suspend "end_bound" >>
  `compile_store_memory cenv (Var xs) (Var root) dty sty sm = ((),sb)` by metis_tac[] >>
  `ptr_covers G1 tn1 xs u (type_memory_size tv)` by metis_tac[] >>
  `w2n ((n2w b):bytes32) = b` by simp[] >>
  SUBGOAL_THEN
    ``~is_bytestring_type sty ==>
      w2n (sw:bytes32) + type_memory_size tv <= b \/ b+n <= w2n sw``
    ASSUME_TAC >- suspend "separation" >>
  mp_tac (Q.INST [`sa` |-> `sm`, `s` |-> `u`, `tn` |-> `tn1`,
    `G` |-> `G1`, `xd` |-> `root`, `dw` |-> `(n2w b):bytes32`,
    `tenv` |-> `get_tenv cx`, `stv` |-> `tv`]
    (SPEC_ALL append_staged_store_path)) >>
  (impl_tac >-
    (simp[] >> conj_tac
     >- (rpt gen_tac >> strip_tac >> res_tac >> simp[]) >>
     strip_tac >> res_tac >> decide_tac)) >>
  strip_tac >>
  qpat_assum `w2n ((n2w b):bytes32) = b` (fn addr =>
    qpat_assum `type_memory_size dtv = n` (fn size =>
      RULE_ASSUM_TAC (PURE_REWRITE_RULE [addr,size]))) >>
  `t.vs_allocas = u.vs_allocas /\ t.vs_alloca_next = u.vs_alloca_next` by
    (fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `ci_mono sm sb` by metis_tac[exprLoweringPropsTheory.ci_mono_compile_store_memory,pairTheory.SND] >>
  `!x. not_fresh_at sm x ==> not_fresh_at sb x` by
    (fs[exprLoweringPropsTheory.ci_mono_def] >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `lookup_var root t = SOME (n2w b) /\
    FLOOKUP Gf root = FLOOKUP G1 root /\
    op_taint tf (Var root) = op_taint tn1 (Var root)` by metis_tac[] >>
  `ptr_covers Gf tf root t n` by metis_tac[assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame] >>
  `op_taint tf buf.buf_operand = {}` by fs[ptr_covers_def] >>
  `!name a len. local_region cenv es.scopes t name a len <=>
    local_region cenv es.scopes u name a len` by
    (rw[local_region_def] >> metis_tac[local_ptrs_reserved_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sb x /\
    lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)` by metis_tac[] >>
  `allocas_from lo t` by (fs[ptrDisciplineTheory.allocas_from_def] >> metis_tac[]) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) [] (OK t,Gf,tf)` by
    (gen_tac >>
     qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
       (qspec_then `D` (mp_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_append)) >>
     disch_then (qspecl_then [`u`,`G1`,`tn1`,`[]`,`OK t`,`Gf`,`tf`] mp_tac) >>
     simp[]) >>
  `alloca_history func t` by
    (irule bodyFullPathHistoryTheory.body_full_path_alloca_history >>
     goal_assum (drule_at Any) >>
     metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca]) >>
  qexistsl_tac [`t`,`root`,`b`,`Gf`,`tf`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- suspend "state" >>
  conj_tac >- suspend "ghost" >>
  simp[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- suspend "frame" >>
  conj_tac >- suspend "older_taint" >> suspend "exterior"
QED

Resume append_storage_aggregate_stage_ready[source]:
  mp_tac (Q.SPECL [`tn.t_mem`,`tn1.t_mem`,`s.vs_memory`,`u.vs_memory`,
    `{i | b <= i /\ i < b+n}`,`tv`,`v`,`w2n (sw:bytes32)`]
    robust_val_in_memory_exterior_frame) >>
  (impl_tac >-
    (simp[] >> rpt strip_tac >>
     qpat_assum `expr_val_at _ _ _ _ _ _ _ _ _`
       (mp_tac o Q.SPEC `tv` o REWRITE_RULE [loweringPostsTheory.expr_val_at_def]) >>
     simp[venomStateTheory.eval_operand_def] >> strip_tac >>
     gvs[regions_disjoint_def] >> res_tac >> decide_tac)) >> simp[]
QED

Resume append_storage_aggregate_stage_ready[separation]:
  strip_tac >>
  `eval_operand (Var xs) s = SOME sw` by simp[venomStateTheory.eval_operand_def] >>
  drule_all immutableDeployAssignRangesTheory.immutable_assign_nonbytes_source_owned >>
  strip_tac
  >- fs[]
  >- (`regions_disjoint b n b' sz` by metis_tac[] >>
      fs[regions_disjoint_def] >> decide_tac) >>
  `regions_disjoint b n b' sz` by metis_tac[] >>
  fs[regions_disjoint_def] >> decide_tac
QED

Resume append_storage_aggregate_stage_ready[frontier]:
  qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
    (qspec_then `cx_dead H0 cx` mp_tac) >>
  disch_then (strip_assume_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections) >>
  drule fragGasOriginTheory.gas_origin_path_erase >> strip_tac >>
  drule fragGasModeTheory.gas_marked_path_exec >> strip_tac >>
  drule bodyMemBopRestWordPathTheory.rest_word_path_frontier >> simp[]
QED

Resume append_storage_aggregate_stage_ready[end_bound]:
  `alloca_inv s` by
    metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca] >>
  qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
    (qspec_then `cx_dead H0 cx` mp_tac) >>
  disch_then (strip_assume_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections) >>
  `gas_path_mem ctx func s 0 (OK u)` by
    (drule fragGasOriginTheory.gas_origin_path_erase >>
     simp[fragGasModeTheory.gas_marked_path_def]) >>
  `alloca_inv u` by metis_tac[bodyMemAggregatePathTheory.aggregate_mem_path_alloca_inv] >>
  fs[venomMemDefsTheory.alloca_inv_def,venomMemDefsTheory.alloca_next_valid_def] >>
  qpat_x_assum `!aid base sz. FLOOKUP u.vs_allocas aid = SOME (base,sz) ==> _`
    (qspecl_then [`sa.cs_next_id`,`b`,`n`] mp_tac) >> simp[]
QED

Resume append_storage_aggregate_stage_ready[state]:
  rpt strip_tac >>
  `copy_static t = copy_static u` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o AP_TERM ``copy_static`` o CONJUNCT1 o
        REWRITE_RULE [typed_copy_state_frame_def]) >> simp[exprSimStorageCopyTheory.copy_static_def]) >>
  `MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)` by
    metis_tac[exprSimAllocTheory.buffer_alloc_code] >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE
      [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  irule literal_copy_window_stmt_state_rel >>
  qexistsl_tac [`sa.cs_next_id`,`b`,`n`,
    `STRING #"%" (toString sa.cs_next_var)`,`sa`,`sm`,`u`] >>
  rpt conj_tac >> rpt strip_tac >> simp[] >> metis_tac[]
QED

Resume append_storage_aggregate_stage_ready[ghost]:
  rpt strip_tac >>
  `ghost_inv_at D lo d cenv cx es G1 tn1 u` by metis_tac[] >>
  `t.vs_call_ctx = u.vs_call_ctx /\ t.vs_immutables = u.vs_immutables /\
   t.vs_accounts = u.vs_accounts /\ t.vs_transient = u.vs_transient /\
   t.vs_allocas = u.vs_allocas /\ t.vs_alloca_next = u.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o AP_TERM ``\z. (z.vs_call_ctx,z.vs_immutables,z.vs_accounts,
          z.vs_transient,z.vs_allocas,z.vs_alloca_next)`` o CONJUNCT1 o
        REWRITE_RULE [typed_copy_state_frame_def]) >> simp[]) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by
    (fs[ptrDisciplineTheory.allocas_from_def] >> metis_tac[]) >>
  `!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==>
    not_fresh_at sm x` by metis_tac[] >>
  `!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==>
    not_fresh_at sm x` by metis_tac[] >>
  irule bodyFullMemoryFramesTheory.body_full_memory_ghost_frame >>
  simp[] >> qexistsl_tac [`G1`,`u`,`sm`,`tn1`,`{i | b <= i /\ i < b+n}`] >>
  simp[] >> rpt conj_tac
  >- (qx_genl_tac [`name`,`entry`,`p`,`cap`,`w`] >> strip_tac >>
      `not_fresh_at sa p` by metis_tac[local_ptrs_reserved_def] >>
      `lookup_var p s = SOME w` by metis_tac[] >>
      `!name a len. local_region cenv es.scopes s name a len ==>
        regions_disjoint b n a len` by
        (qpat_assum `!name a len. local_region cenv es.scopes u name a len ==> _` mp_tac >>
         simp[]) >>
      drule_all exprSimPtrLiteralBufferTheory.literal_ptr_local_footprint_exterior >> simp[])
  >- (qx_gen_tac `i` >> strip_tac >>
      qpat_assum `typed_copy_state_frame _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE
          [typed_copy_state_frame_def,typed_copy_frame_def]) >>
      qpat_assum `!a len. a+len <= b \/ b+n <= a ==> _`
        (qspecl_then [`i`,`1`] mp_tac) >>
      (impl_tac >-
        (irule (DECIDE ``!b i n:num.
          ~(b <= i /\ i < b+n) ==> i+1 <= b \/ b+n <= i``) >> simp[])) >> simp[])
  >- (qx_gen_tac `i` >> strip_tac >>
      `~(b <= i /\ i < b+n)` by
        (irule (DECIDE ``!i lo b n:num.
          i < lo /\ lo <= b ==> ~(b <= i /\ i < b+n)``) >>
         qexists_tac `lo` >> simp[]) >>
      qpat_assum `!i. _ ==> (i IN tf.t_mem <=> i IN tn1.t_mem)`
        (qspec_then `i` mp_tac) >>
      qpat_assum `!i. _ ==> (i IN tn1.t_mem <=> i IN tn.t_mem)`
        (qspec_then `i` mp_tac) >> simp[])
  >- (qpat_assum `typed_copy_state_frame _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE
          [typed_copy_state_frame_def,typed_copy_frame_def]) >>
      qpat_assum `!a len. a+len <= b \/ b+n <= a ==> _`
        (qspecl_then [`0`,`lo`] mp_tac) >>
      (impl_tac >- simp[]) >> simp[]) >>
  fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality,
    ptrDisciplineTheory.allocas_from_def] >> metis_tac[]
QED

Resume append_storage_aggregate_stage_ready[frame]:
  irule stmtSimDefsTheory.alloca_frame_of_mem_frame >>
  simp[] >> reverse conj_tac
  >- (qexistsl_tac [`H0`,`ctx`,`cx`,`func`] >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `regions_disjoint b n off sz` by metis_tac[] >>
  fs[typed_copy_state_frame_def,typed_copy_frame_def,regions_disjoint_def] >>
  metis_tac[]
QED

Resume append_storage_aggregate_stage_ready[older_taint]:
  rpt strip_tac >>
  `regions_disjoint b n off sz` by metis_tac[] >>
  `~(b <= i /\ i < b+n)` by (fs[regions_disjoint_def] >> decide_tac) >>
  metis_tac[]
QED

Resume append_storage_aggregate_stage_ready[exterior]:
  qx_gen_tac `i` >> strip_tac >>
  `i+1 <= b \/ b+n <= i` by decide_tac >>
  qpat_assum `typed_copy_state_frame sm b n u t`
    (qspecl_then [`i`,`1`] mp_tac o cj 3 o
      PURE_REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  simp[]
QED

Finalise append_storage_aggregate_stage_ready[local]

(* Retain the primitive's exact endpoint while varying only the horizon. *)
Theorem append_storage_address_binop_uniform[local]:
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
Theorem append_storage_aggregate_address_ready[local]:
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

Finalise append_storage_aggregate_address_ready[local]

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

val append_no_param = SIMP_RULE (srw_ss()) [] o
  Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`];

fun append_compiled_placement sa sb path =
  qpat_assum `contract_inv _ _ ctx cenv cx` (fn inv =>
    mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
      (Q.INST [`sa` |-> sa, `sb` |-> sb] ghost_sites_placed_compiled_fragment)) path) inv)) >>
  disch_then (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC;

Triviality append_dynarray_no_param:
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

Theorem append_storage_aggregate_cont_full[local]:
 !DF lo d ctx shadow_ctx PG func cx st0 lctx RetQ cenv sa sc sd sf
   mid s G tn tr slot tv stv v xs sw elem sty cap buf writes bop.
  contract_inv mods exps ctx cenv cx /\ MEM func ctx.ctx_functions /\
  ghost_sites_placed ctx G s /\ evaluate_type (get_tenv cx) elem = SOME tv /\ ~is_word_type elem /\
  ~is_word_type sty /\ type_memory_bytes cenv sty = type_memory_size stv /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  type_widens_to (get_tenv cx) sty elem /\
  type_memory_bytes cenv elem = type_memory_size tv /\
  value_has_type stv v /\ val_wf stv v /\ 0 < type_memory_size stv /\
  0 < type_slot_size tv /\ well_formed_type_value tv /\
  type_memory_size tv + 64 < dimword (:256) /\ cap < dimword (:256) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  value_has_type tv v /\ val_wf tv v /\ encode_value tv v = SOME writes /\
  compile_alloc_buffer (type_memory_size tv) sa = (buf,sc) /\
  compile_store_memory cenv (Var xs) buf.buf_operand elem sty sc = ((),sd) /\
  compile_dynarray_append cenv bop buf.buf_operand 1 (type_slot_size tv)
    elem elem cap F (if tr then LocTransient else LocStorage) sd = ((),sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  eval_operand bop s = SOME slot /\ op_taint tn bop = {} /\
  (!label. bop <> Label label) /\ (!x. bop = Var x ==> not_fresh_at sa x) /\
  not_fresh_at sa xs /\ lookup_var xs s = SOME sw /\
  (?start. expr_val_at cenv cx sty start sa mid v (Var xs) s) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory stv v (w2n sw) mem) /\
  ptr_covers G tn xs s (type_memory_size stv) /\
  w2n sw + val_store_size stv v < dimword (:256) /\
  w2n sw + val_store_size stv v <= s.vs_alloca_next /\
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
      (!aid off sz. aid < sa.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
        !i. off <= i /\ i < off+sz ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
      ctor_immutable_kept lo [] cenv cx s tn u tf)
    (\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
      (!ir u. r <> IntRet ir u) /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !t. (r = Halt t \/ ?ir. r = IntRet ir t) ==>
        allocas_below_fmp t))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?start. expr_val_at _ _ _ start _ _ _ _ _` strip_assume_tac >>
  `ci_mono sa sc /\ ci_mono sc sd /\ ci_mono sd sf` by
    metis_tac[exprLoweringPropsTheory.ci_mono_compile_alloc_buffer,
      exprLoweringPropsTheory.ci_mono_compile_store_memory,
      stmtLoweringMonoTheory.ci_mono_compile_dynarray_append,pairTheory.SND] >>
  `cs_extends sa sc /\ cs_extends sc sd /\ cs_extends sd sf` by fs[ci_mono_def] >>
  `fn_has_code sa sc func /\ fn_has_code sc sd func /\ fn_has_code sd sf func` by
    metis_tac[fragExecTheory.fn_has_code_split,compileEnvTheory.cs_extends_trans] >>
  `cs_extends sa sd /\ cs_extends sa sf` by
    metis_tac[compileEnvTheory.cs_extends_trans] >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sa sf)` by
    (qabbrev_tac `n = LENGTH (state_insts sa)` >>
     `EVERY (\i. i.inst_opcode <> PARAM) (state_inst_suffix n sc)` by
       (qpat_assum `compile_alloc_buffer _ sa = (buf,sc)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        irule (append_no_param ctorCallFreeValuesTheory.opcode_every_alloc_buffer) >>
        simp[Abbr `n`, state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (state_inst_suffix n sd)` by
       (qpat_assum `compile_store_memory _ _ _ _ _ sc = ((),sd)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        irule (append_no_param ctorCallFreeValuesTheory.opcode_every_store_memory) >>
        first_assum ACCEPT_TAC) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sd sf)` by
       drule_then ACCEPT_TAC append_dynarray_no_param >>
     mp_tac (Q.INST [`a` |-> `sa`,`b` |-> `sd`,`c` |-> `sf`] (SPEC_ALL compilerInstructionSuffixTheory.added_insts_append)) >>
     impl_tac >- simp[] >>
     disch_then SUBST1_TAC >>
     fs[loweringShapeDefsTheory.added_insts_def, state_inst_suffix_def, Abbr `n`]) >>
  qabbrev_tac `H0 = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 H0 mid.storage_trace` by
    fs[Abbr `H0`,vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  drule_all (SRULE [] (Q.INST [`n` |-> `type_memory_size dtv`]
    (INST_TYPE [beta |-> ``:256``] append_storage_aggregate_stage_ready))) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choose_then `staged` (qx_choose_then `root` (qx_choose_then `baseN`
      (qx_choose_then `Gs` (qx_choose_then `ts` strip_assume_tac)))))) >>
  qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [stmtSimAppendStorageComposeTheory.append_storage_copy_suffix_parts]) >>
  suspend "guard_ready"
QED

Resume append_storage_aggregate_cont_full[guard_ready]:
  `stmt_state_rel H0 ctx func cenv cx mid staged /\
   ghost_inv_at (DF H0) lo d cenv cx mid Gs ts staged` by
    (conj_tac >- (first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
     first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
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

Resume append_storage_aggregate_cont_full[header_clean]:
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

Resume append_storage_aggregate_cont_full[suffix_mono]:
  rpt conj_tac >>
  metis_tac[typed_copy_emit_op_mono,exprLoweringPropsTheory.ci_mono_emit_void,
    stmtLoweringMonoTheory.ci_mono_compile_store_slots,pairTheory.SND]
QED

Resume append_storage_aggregate_cont_full[suffix_code]:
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

Resume append_storage_aggregate_cont_full[capacity]:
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

Resume append_storage_aggregate_cont_full[guard_pass]:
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

Resume append_storage_aggregate_cont_full[guard_fields]:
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

Resume append_storage_aggregate_cont_full[slots_inputs]:
  `placed.vs_memory = staged.vs_memory /\ placed.vs_allocas = staged.vs_allocas /\
   placed.vs_alloca_next = staged.vs_alloca_next /\
   placed.vs_call_ctx = staged.vs_call_ctx /\ placed.vs_labels = staged.vs_labels /\
   placed.vs_immutables = staged.vs_immutables` by suspend "placed_fields" >>
  `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\
    lookup_var x placed = lookup_var x staged /\ FLOOKUP Gp x = FLOOKUP Gs x /\
    op_taint tp (Var x) = op_taint ts (Var x)` by suspend "placed_old" >>
  `w2n (n2w baseN : bytes32) = baseN` by
    simp[wordsTheory.w2n_n2w,arithmeticTheory.LESS_MOD] >>
  `eval_operand buf.buf_operand placed = SOME (n2w baseN) /\
   op_taint tp buf.buf_operand = {} /\ ptr_covers Gp tp root placed (type_memory_size tv) /\
   (!mem. mem_agree_outside tp.t_mem placed.vs_memory mem ==>
      val_in_memory tv v (w2n (n2w baseN : bytes32)) mem) /\
   (!x. buf.buf_operand = Var x \/ pop = Var x ==> not_fresh_at s6 x)` by
    suspend "placed_operand" >>
  `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (s,G,tn) [] (OK placed,Gp,tp)` by suspend "placed_path" >>
  `placed.vs_call_ctx.cc_static = cx.txn.is_static` by
    (qpat_assum `stmt_state_rel H0 ctx func cenv cx mid staged`
       (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_state_rel) >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  `type_memory_size tv <> 0 ==>
   ?x. buf.buf_operand = Var x /\ ptr_covers Gp tp x placed (type_memory_size tv)` by
    (strip_tac >> qexists_tac `root` >> simp[]) >>
  `w2n (n2w baseN : bytes32) + type_memory_size tv < dimword (:256) /\
   lo <= placed.vs_alloca_next` by simp[] >>
  `type_memory_size tv = 0 \/
    w2n (n2w baseN : bytes32) + type_memory_size tv <= placed.vs_alloca_next`
    suffices_by (disch_tac >> Cases_on `placed.vs_call_ctx.cc_static` >-
      suspend "slots_static" >> suspend "slots_nonstatic") >> simp[]
QED

Resume append_storage_aggregate_cont_full[placed_fields]:
  qpat_assum `state_frame graw = state_frame staged` (strip_assume_tac o
    SRULE [stateFrameTheory.state_frame_def,venomStateTheory.venom_state_component_equality]) >>
  qpat_assum `typed_copy_state_frame s3 0 0 guarded placed` (strip_assume_tac o
    SRULE [typedMemoryCopyTheory.typed_copy_state_frame_def,
      venomStateTheory.venom_state_component_equality]) >>
  simp[Abbr `guarded`]
QED

Resume append_storage_aggregate_cont_full[placed_old]:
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

Resume append_storage_aggregate_cont_full[placed_operand]:
  qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\ _`
    (qspec_then `root` mp_tac) >>
  simp[venomStateTheory.eval_operand_def,bodyPtrDefsTheory.ptr_covers_def] >>
  qpat_assum `ptr_covers Gs ts root staged (type_memory_size tv)`
    (mp_tac o SRULE [bodyPtrDefsTheory.ptr_covers_def]) >>
  qpat_assum `op_taint ts buf.buf_operand = {}` mp_tac >>
  qpat_assum `buf.buf_operand = Var root` mp_tac >>
  qpat_assum `not_fresh_at s6 out` mp_tac >>
  qpat_assum `!x. not_fresh_at sd x ==> not_fresh_at s6 x /\ _`
    (qspec_then `root` (mp_tac o cj 1)) >>
  qpat_assum `not_fresh_at sd root` mp_tac >>
  qpat_assum `lookup_var root staged = SOME _` mp_tac >>
  qpat_assum `w2n (n2w baseN : bytes32) = baseN` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[] >> metis_tac[]
QED

Resume append_storage_aggregate_cont_full[placed_path]:
  gen_tac >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gg`,`guarded`,`tg`] >> simp[] >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gs`,`staged`,`ts`] >> simp[]
QED

Resume append_storage_aggregate_cont_full[slots_static]:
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

Resume append_storage_aggregate_cont_full[slots_nonstatic]:
  drule_all bodyFullStoreSlotsPathTheory.compile_store_slots_origin_ptr_path >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choose_then `stored` (qx_choose_then `ks` (qx_choose_then `Gk`
      (qx_choose_then `tk` strip_assume_tac))))) >>
  suspend "header_path"
QED

Resume append_storage_aggregate_cont_full[header_path]:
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
      (mp_tac (Q.SPECL [`cenv`,`buf.buf_operand`,`pop`,`elem`,`tr`,`s6`]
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

Resume append_storage_aggregate_cont_full[store_paths]:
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

Resume append_storage_aggregate_cont_full[store_normalize]:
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

Resume append_storage_aggregate_cont_full[endpoint_fields]:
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
     irule lowerDloadMaskedStorageTheory.ld_key_update_mono >> simp[] >>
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

Resume append_storage_aggregate_cont_full[endpoint_old]:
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

Resume append_storage_aggregate_cont_full[source_success]:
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

Resume append_storage_aggregate_cont_full[outcome_success]:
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
  conj_tac
  >- (irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gs`,`staged`,`ts`] >> simp[]) >>
  `valid_horizon cx st0 H mid.storage_trace` by
    (qpat_assum `ee.storage_trace = mid.storage_trace` (fn th =>
       qpat_assum `valid_horizon cx st0 H ee.storage_trace`
         (ACCEPT_TAC o PURE_REWRITE_RULE [th]))) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `regions_consistent (FST H) /\ storage_locks_separated (FST H) (SND H)` by
    (qpat_assum `valid_horizon cx st0 H mid.storage_trace`
       (strip_assume_tac o REWRITE_RULE [vyperStorageFootprintTheory.valid_horizon_def]) >>
     simp[]) >>
  `stmt_state_rel H ctx func cenv cx mid staged /\
    ghost_inv_at (DF H) lo d cenv cx mid Gs ts staged /\
    dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
  suspend "outcome_endpoint"
QED

Resume append_storage_aggregate_cont_full[outcome_endpoint]:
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

Resume append_storage_aggregate_cont_full[outcome_post]:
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
    (`alloca_inv s` by
       (qpat_assum `stmt_state_rel H ctx func cenv cx mid s`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     `gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (s,G,tn) [] (OK u,Gc,tf)` by
       (irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
        qexistsl_tac [`Gs`,`staged`,`ts`] >> simp[]) >>
     qpat_assum `gas_origin_ptr_path F _ (s,G,tn) [] (OK u,Gc,tf)`
       (append_compiled_placement `sa` `sf`)) >>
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
  irule ctor_immutable_kept_from_frame >>
  qpat_assum `u.vs_memory = staged.vs_memory` (PURE_REWRITE_TAC o single) >>
  qpat_assum `tf.t_mem = ts.t_mem` SUBST1_TAC >>
  conj_tac
  >- (rpt strip_tac >> irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
      qx_gen_tac `byte` >> strip_tac >>
      qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _` (qspec_then `byte` mp_tac) >>
      impl_tac >- decide_tac >> simp[]) >>
  qx_gen_tac `byte` >> strip_tac >>
  qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _` (qspec_then `byte` mp_tac) >>
  impl_tac >- decide_tac >> simp[]
QED

Finalise append_storage_aggregate_cont_full[local]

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

Theorem append_nested_storage_cont_framed[local]:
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
      run_inst_seq pre t = OK u ==> unitTransformDefs$dalloca_no_wrap i u` by
    (drule_then (mp_tac o CONJUNCT2 o CONJUNCT2)
       bodyMemAppendFactsTheory.append_storage_word_suffix_footprint_mem >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     irule memSafeRunTheory.dalloca_no_wrap_non_dalloca >>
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

Finalise append_nested_storage_cont_framed[local]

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

Theorem append_return_buf_sep[local]:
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

Theorem append_resolved_copy_code_parts[local]:
  stmt_env cenv lctx ty (Append bt e) sa = (c,sf) /\
  compile_get_target_ptr compile_expr cenv bt sa =
    ((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),sp) /\
  ~is_word_type elem ==>
  c = cenv /\ ?sm raw tmp sc sd ancestors sr.
    compile_target_reference compile_expr cenv bt sa =
      (((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),sp) /\
    lower_value compile_expr cenv elem e sp = (raw,sm) /\
    (if target_argument_overlap cenv.ce_modules bt e then
       compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
    compile_alloc_buffer (type_memory_bytes cenv elem) sr = (tmp,sc) /\
    compile_store_memory cenv raw tmp.buf_operand elem
      (lowered_value_type cenv e) sc = ((),sd) /\
    compile_dynarray_append cenv bop tmp.buf_operand (word_scale loc)
      (elem_size_in_location cenv loc elem) elem elem cap F loc sd = ((),sf)
Proof
  strip_tac >>
  Cases_on `compile_target_reference compile_expr cenv bt sa` >>
  rename1 `compile_target_reference _ _ _ _ = (ref,sp')` >>
  Cases_on `ref` >> rename1 `compile_target_reference _ _ _ _ = ((target_result,ancestors),_)` >>
  fs[compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
  qpat_x_assum `stmt_env _ _ _ _ _ = _` mp_tac >>
  simp[stmt_env_def, declare_stmt_local_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, Once compile_stmt_def] >>
  Cases_on `lower_value compile_expr cenv elem e sp` >>
  rename1 `lower_value _ _ _ _ _ = (raw,sm)` >> simp[] >>
  qabbrev_tac `recheck = if target_argument_overlap cenv.ce_modules bt e then
                           compile_recheck_target cenv ancestors else comp_return ()` >>
  Cases_on `recheck sm` >> rename1 `recheck sm = (rechecked,sr)` >>
  Cases_on `rechecked` >> simp[] >>
  Cases_on `compile_alloc_buffer (type_memory_bytes cenv elem) sr` >>
  rename1 `compile_alloc_buffer _ _ = (tmp,sc)` >> simp[] >>
  Cases_on `compile_store_memory cenv raw tmp.buf_operand elem (lowered_value_type cenv e) sc` >>
  rename1 `compile_store_memory _ _ _ _ _ _ = (u,sd)` >>
  Cases_on `u` >> simp[] >> pairarg_tac >> simp[] >>
  unabbrev_all_tac >> strip_tac >> gvs[]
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


Theorem append_memory_robust_array[local]:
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

Theorem append_memory_load_ready[local]:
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

Theorem append_frame_inst_idx[local]:
  typed_copy_state_frame a off len s t ==>
  typed_copy_state_frame a off len s (t with vs_inst_idx := i)
Proof
  rw[typed_copy_state_frame_def, venomStateTheory.lookup_var_def] >>
  fs[venomStateTheory.venom_state_component_equality]
QED

Theorem append_memory_guard_path[local]:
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

Finalise append_memory_guard_path[local]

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
  drule_all (Q.INST [`retaint` |-> `F`]
    bodyFullMemorySameTypeStoreTheory.body_full_memory_same_type_store_path) >>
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

Theorem append_nested_memory_cont_full[local]:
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
    (fs[vyperTypingTheory.value_has_type_def, vyperTypingTheory.all_have_type_EVERY,
        listTheory.EVERY_EL] >> metis_tac[valueEncodingTypingTheory.value_has_type_val_wf]) >>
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

Finalise append_nested_memory_cont_full[local]

Theorem append_memory_copy_cont_full[local]:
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

Theorem append_aggregate_input[local]:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s0 ee v op s /\
  lower_value compile_expr cenv dty e sa = (op,sb) /\
  local_ptrs_reserved cenv sa /\
  ptr_val_ok cx (post_value_type cenv e) v op G tn s /\
  (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G s) /\
  expr_store_bound cx (post_value_type cenv e) v op s /\
  ~is_word_type dty /\ type_widens_to env.type_defs (expr_type e) dty /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ 0 < type_memory_size dtv ==>
  ?stv src w.
    type_widens_to (get_tenv cx) (lowered_value_type cenv e) dty /\
    evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv /\
    ~is_word_type (lowered_value_type cenv e) /\
    type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size stv /\
    0 < type_memory_size stv /\ value_has_type stv v /\ val_wf stv v /\
    value_has_type dtv v /\ val_wf dtv v /\
    expr_val_at cenv cx (lowered_value_type cenv e) sa sb ee v op s /\
    op = Var src /\ not_fresh_at sb src /\ lookup_var src s = SOME w /\
    ptr_covers G tn src s (type_memory_size stv) /\
    w2n w + val_store_size stv v <= s.vs_alloca_next /\
    w2n w + val_store_size stv v < dimword (:256) /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory stv v (w2n w) mem)
Proof
  strip_tac >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
  drule_all_then assume_tac bodyCopyReadPhysicalTypeModsTheory.copy_lowered_fits_mods >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `well_formed_type env.type_defs (expr_type e)` by
    (irule exprSafeOperandTheory.well_typed_expr_type_well_formed >>
     simp[well_formed_type_def] >>
     metis_tac[exprSimSourceTheory.env_consistent_var_type_evaluates]) >>
  `type_widens_to env.type_defs (lowered_value_type cenv e) (expr_type e)` by
    simp[vyperTypeSystemTheory.type_widens_to_def] >>
  `type_widens_to (get_tenv cx) (lowered_value_type cenv e) dty` by
    metis_tac[assignRelayoutCallerTheory.type_widens_to_trans] >>
  `~is_word_type (expr_type e) /\ ~is_word_type (lowered_value_type cenv e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  drule_all
    (SRULE [SF ETA_ss] bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_mods) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`ptv`,`stv`] strip_assume_tac))) >>
  `0 < type_memory_size stv` by
    (drule_all placeMemoryTypeInterfacesTheory.type_widens_to_zero_memory_size >>
     decide_tac) >>
  `value_has_type dtv v` by
    metis_tac[vyperTypeArgFitsTheory.type_widens_to_value_has_type, optionTheory.SOME_11] >>
  qpat_x_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ s`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  qpat_x_assum `expr_val_rel _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_val_rel_def]) >>
  `op_taint tn op = {} /\ ptr_mem_ok cx (post_value_type cenv e) v op G tn s` by
    fs[ptr_val_ok_def] >>
  `?src. op = Var src /\ ptr_covers G tn src s (type_memory_size stv)` by
    (irule assignBasePtrBoundaryTheory.ptr_buf_ok_read_covers >> simp[] >>
     qexistsl_tac [`cenv`,`e`] >> simp[]) >>
  `not_fresh_at sb src` by (drule_all exprOperandVarTheory.compile_lower_value_var >> simp[]) >>
  `lookup_var src s = SOME w` by fs[venomStateTheory.eval_operand_def] >>
  `val_store_size stv v = val_store_size ptv v` by
    (Cases_on `post_value_type cenv e = lowered_value_type cenv e`
     >- fs[] >>
     irule valueCopyBytesTheory.bytestring_val_store_size_eq >> simp[] >>
     qexistsl_tac [`lowered_value_type cenv e`,`post_value_type cenv e`,`get_tenv cx`] >>
     fs[]) >>
  `0 < val_store_size stv v` by simp[bodyDeclCopyMemoryTheory.val_store_size_pos] >>
  `w2n w + val_store_size stv v <= s.vs_alloca_next` by
    (qpat_assum `expr_store_bound _ _ _ _ _`
       (mp_tac o REWRITE_RULE [exprSimMemDefsTheory.expr_store_bound_def]) >>
     disch_then (qspecl_then [`ptv`,`w`] mp_tac) >> simp[] >> decide_tac) >>
  `s.vs_alloca_next < dimword (:256)` by
    (drule_then assume_tac stateRelProjTheory.stmt_state_rel_alloca_room >>
     drule exprLoweringPropsTheory.alloca_room_next_lt >> simp[]) >>
  `w2n w + val_store_size stv v < dimword (:256)` by decide_tac >>
  qexistsl_tac [`stv`,`src`,`w`] >> simp[valueTypingMemoryPropsTheory.value_has_type_memory_wf] >>
  conj_tac
  >- (Cases_on `post_value_type cenv e = lowered_value_type cenv e`
      >- fs[] >>
      fs[] >>
      irule exprValAtBytestringRetagTheory.expr_val_at_bytestring_retag >> simp[] >>
      qexistsl_tac [`post_value_type cenv e`,`ptv`] >> simp[]) >>
  rpt strip_tac >>
  `val_in_memory ptv v (w2n w) mem` by fs[ptr_mem_ok_def] >>
  Cases_on `post_value_type cenv e = lowered_value_type cenv e`
  >- fs[] >>
  irule valueCopyBytesTheory.bytestring_val_in_memory_transfer >> simp[] >>
  qexistsl_tac [`post_value_type cenv e`,`lowered_value_type cenv e`,`get_tenv cx`,`ptv`] >> fs[]
QED

Theorem append_memory_local_inputs[local]:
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

Theorem append_local_copy_return_sep[local]:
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

Theorem named_append_copy_code_parts[local]:
  stmt_env cenv lctx ty (Append (NameTarget id) e) sa = (c,sf) /\
  compile_get_target_ptr compile_expr cenv (NameTarget id) sa =
    ((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),sp) /\
  ~is_word_type elem ==>
  c = cenv /\ ?sm raw tmp sc sd.
    lower_value compile_expr cenv elem e sp = (raw,sm) /\
    compile_alloc_buffer (type_memory_bytes cenv elem) sm = (tmp,sc) /\
    compile_store_memory cenv raw tmp.buf_operand elem
      (lowered_value_type cenv e) sc = ((),sd) /\
    compile_dynarray_append cenv bop tmp.buf_operand (word_scale loc)
      (elem_size_in_location cenv loc elem) elem elem cap F loc sd = ((),sf)
Proof
  strip_tac >> drule_all_then strip_assume_tac append_resolved_copy_code_parts >>
  drule stmtSimAppendResolvedTheory.compile_target_reference_name_empty >>
  simp[compile_recheck_target_def, comp_return_def] >>
  strip_tac >> gvs[compile_recheck_target_def, comp_return_def] >> metis_tac[]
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
      ci_mono_compile_store_memory,exprLoweringPropsTheory.ci_mono_trans,pairTheory.SND] >>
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
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx elem e mid` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`elem`,`mid`] mp_tac) >>
     simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened,
       exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs, body_const_cells_agree_state_updates]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`vop`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (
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
    simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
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
  drule_all_then (qx_choosel_then [`stv`,`src`,`sw`] strip_assume_tac) append_aggregate_input >>
  qpat_x_assum `vop = Var src` SUBST_ALL_TAC >>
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
    (`cap <= cap*type_memory_size tv` by
       (Cases_on `type_memory_size tv` >> fs[] >> simp[arithmeticTheory.MULT_CLAUSES]) >>
     decide_tac) >>
  `ci_mono sm sc /\ ci_mono sc sd /\ ci_mono sd sb` by
    metis_tac[ci_mono_compile_alloc_buffer,ci_mono_compile_store_memory,
      ci_mono_compile_dynarray_append,pairTheory.SND] >>
  `cs_extends sm sc /\ cs_extends sc sd /\ cs_extends sd sb` by fs[ci_mono_def] >>
  `fn_has_code sm sc func /\ fn_has_code sc sd func /\ fn_has_code sd sb func` by
    metis_tac[fragExecTheory.fn_has_code_split,compileEnvTheory.cs_extends_trans] >>
  `local_ptrs_reserved cenv sm` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
     qexists_tac `sa` >> fs[ci_mono_def]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> fs[ci_mono_def] >> goal_assum (drule_at Any)) >>
  `return_buf_frame d cenv sm t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> fs[expr_post_def,ci_mono_def]) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >>
  qpat_assum `expr_sim_inv_mods _ cenv cx env mid'`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [th]) >> assume_tac th) >>
  `word_scale LocMemory = 32 /\ elem_size_in_location cenv LocMemory elem = type_memory_size tv` by
    simp[word_scale_def,elem_size_in_location_def,is_slot_addressed_def] >>
  `compile_dynarray_append cenv (Var p) tmp.buf_operand 32 (type_memory_size tv)
    elem elem cap F LocMemory sd = ((),sb)` by
    (qpat_assum `word_scale LocMemory = 32` (fn scale =>
      qpat_assum `elem_size_in_location cenv LocMemory elem = type_memory_size tv` (fn size =>
        qpat_assum `compile_dynarray_append cenv (Var p) _ (word_scale LocMemory) _ _ _ _ F LocMemory sd = _`
          (ACCEPT_TAC o PURE_REWRITE_RULE [scale,size])))) >>
  drule_all (SRULE [] (Q.INST [`n` |-> `type_memory_size dtv`]
    (INST_TYPE [beta |-> ``:256``] append_storage_aggregate_stage_ready))) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choosel_then [`staged`,`root`,`b`,`Gs`,`ts`] strip_assume_tac)) >>
  qpat_x_assum `tmp.buf_operand = Var root` SUBST_ALL_TAC >>
  suspend "staged_suffix"
QED

Resume body_append_local_nonword_frag_full[staged_suffix]:
  `!H. valid_horizon cx st0 H mid'.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid' staged /\ storage_well_formed_on cx mid' (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid' Gs ts staged` by metis_tac[] >>
  `local_ptrs_reserved cenv sd` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
     qexists_tac `sm` >> fs[ci_mono_def]) >>
  `not_fresh_at sd p` by
    (qpat_assum `local_ptrs_reserved cenv sd` (mp_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
     qpat_assum `FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x)` by metis_tac[] >>
  `return_buf_frame d cenv sd staged` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`t`,`sm`] >> fs[ci_mono_def] >> decide_tac) >>
  `!H. gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (t,G1,tn1) [] (OK staged,Gs,ts)` by simp[] >>
  `ghost_sites_placed ctx Gs staged` by
    (qabbrev_tac `n = LENGTH (state_insts sm)` >>
     `EVERY (\i. i.inst_opcode <> PARAM) (state_inst_suffix n sc)` by
       (qpat_assum `compile_alloc_buffer _ sm = (tmp,sc)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        irule (append_no_param ctorCallFreeValuesTheory.opcode_every_alloc_buffer) >>
        simp[Abbr `n`, state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (state_inst_suffix n sd)` by
       (qpat_assum `compile_store_memory cenv (Var src) (Var root) _ _ sc = ((),sd)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        irule (append_no_param ctorCallFreeValuesTheory.opcode_every_store_memory) >>
        first_assum ACCEPT_TAC) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sd)` by
       fs[Abbr `n`, loweringShapeDefsTheory.added_insts_def, state_inst_suffix_def] >>
     `alloca_inv t` by
       (qpat_assum `stmt_state_rel (storage_trace_horizon _) ctx func cenv cx mid' t`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     qpat_assum `!H. gas_origin_ptr_path F _ (t,G1,tn1) [] (OK staged,Gs,ts)`
       (qspec_then `storage_trace_horizon mid'.storage_trace` (fn path =>
         qpat_assum `contract_inv cenv.ce_modules exps ctx cenv cx` (fn inv =>
           mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
             (Q.INST [`sa` |-> `sm`, `sb` |-> `sd`]
               ghost_sites_placed_compiled_fragment)) path) inv)))) >>
     `cs_extends sm sd /\ fn_has_code sm sd func` by
       metis_tac[cs_extends_trans, fragExecTheory.fn_has_code_split] >>
     asm_rewrite_tac[]) >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  goal_assum (drule_at Any) >>
  `stmt_state_rel (storage_trace_horizon mid'.storage_trace) ctx func cenv cx mid' staged` by
    metis_tac[] >>
  `ghost_inv_at (DF (storage_trace_horizon mid'.storage_trace)) lo d cenv cx mid' Gs ts staged` by
    metis_tac[] >>
  drule_all_then (qx_choosel_then [`staged_entry`,`staged_bp`,`staged_tv`,`staged_vs`] strip_assume_tac)
    (Q.INST [`s` |-> `staged`] append_memory_local_inputs) >>
  `staged_tv = tv` by fs[] >>
  qpat_x_assum `staged_tv = tv` SUBST_ALL_TAC >>
  `w2n ((n2w b):bytes32) = b` by simp[] >>
  `w2n ((n2w b):bytes32) + val_store_size tv v <= staged.vs_alloca_next` by
    (qpat_assum `val_wf tv v` (mp_tac o MATCH_MP exprSimPropsTheory.val_store_size_le) >>
     qpat_assum `b + type_memory_size tv <= staged.vs_alloca_next` mp_tac >>
     qpat_assum `w2n ((n2w b):bytes32) = b` SUBST1_TAC >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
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
  `MAP FDOM mid'.scopes = MAP FDOM gas_in.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,mid')`
      (ACCEPT_TAC o MATCH_MP stmtSimDefsTheory.eval_read_preserves_scopes_dom)) >>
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
     qexistsl_tac [`staged`,`ts`] >> conj_tac >- (
       irule ctor_immutable_kept_from_frame >>
       conj_tac
       >- (qx_genl_tac [`off`,`len`] >> strip_tac >>
           irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
           qx_gen_tac `j` >> strip_tac >>
           qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _`
             (qspec_then `j` mp_tac) >>
           (impl_tac >-
             (disj1_tac >> qpat_assum `lo <= b` mp_tac >>
              qpat_assum `off + len <= lo` mp_tac >> qpat_assum `j < off + len` mp_tac >>
              POP_ASSUM_LIST kall_tac >> decide_tac)) >> simp[]) >>
       rpt strip_tac >>
       qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _`
         (qspec_then `i` mp_tac) >>
       (impl_tac >-
         (disj1_tac >> qpat_assum `lo <= b` mp_tac >>
          qpat_assum `i < lo` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac)) >>
       simp[]) >> first_assum ACCEPT_TAC) >>
  simp[] >>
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
  `i IN ts.t_mem` by
    (qpat_assum `!aid off sz i. FLOOKUP staged.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN ts.t_mem`
       (qspecl_then [`aid`,`off`,`sz0`,`i`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  `i IN tn1.t_mem` by
    (qpat_assum `!aid off sz. aid < sm.cs_next_id /\ FLOOKUP t.vs_allocas aid = SOME (off,sz) ==> _`
       (qspecl_then [`aid`,`off`,`sz0`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN tn0.t_mem`
    (qspecl_then [`aid`,`off`,`sz0`,`i`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]
QED
Finalise body_append_local_nonword_frag_full

Theorem append_subscript_operand_var[local]:
  (compile_mapping_subscript bop kop sa = (op,sb) \/
   compile_array_subscript bop kop is_dyn arr_count ws elem_sz is_signed loader sa = (op,sb)) ==>
  ?x. op = Var x
Proof
  simp[compile_mapping_subscript_def,compile_array_subscript_def,LET_THM,
       comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  drule emitHelperPropsTheory.emitted_insts_emit_op >> metis_tac[]
QED

Theorem append_nested_target_operand_var[local]:
  ((?bt idx. t = SubscriptTarget bt idx) \/
   (?bt fld. t = AttributeTarget bt fld)) /\
  compile_get_target_ptr compile_expr cenv t sa = (r,sb) ==>
  ?x. FST r = Var x
Proof
  strip_tac >> gvs[]
  >- (drule targetSubscriptContinuationTheory.target_subscript_compile_decompose >>
      disch_then (qx_choosel_then [`rb`,`sm`] (CONJUNCTS_THEN2 assume_tac strip_assume_tac))
      >- (qpat_x_assum `target_subscript_suffix _ _ _ _ _ = _` mp_tac >>
          Cases_on `SND (SND rb)` >>
          simp[targetSubscriptContinuationTheory.target_subscript_suffix_def,
               LET_THM, comp_bind_def, comp_return_def]
          >- (rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
              irule append_subscript_operand_var >> metis_tac[]) >>
          rename1 `SND (SND rb) = SOME pty` >> Cases_on `pty` >>
          simp[LET_THM, comp_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
          irule append_subscript_operand_var >> metis_tac[])
      >- (simp[] >> irule append_subscript_operand_var >> metis_tac[]) >>
      gvs[compile_tuple_subscript_def] >>
      drule emitHelperPropsTheory.emitted_insts_emit_op >> metis_tac[]) >>
  drule targetPlaceSimCasesBaseTheory.compile_get_target_ptr_attr >>
  strip_tac >> gvs[] >> drule emitHelperPropsTheory.emitted_insts_emit_op >> metis_tac[]
QED

Theorem append_resolved_rhs_code_full:
  stmt_env cenv lctx ty (Append bt e) sa = (cenv,sf) /\
  compile_get_target_ptr compile_expr cenv bt sa =
    ((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),sp) /\
  fn_has_code sp sf func ==>
  ?vop sm ancestors sr.
    compile_target_reference compile_expr cenv bt sa =
      (((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),sp) /\
    lower_value compile_expr cenv elem e sp = (vop,sm) /\
    (if target_argument_overlap cenv.ce_modules bt e then
       compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
    ci_mono sp sm /\ ci_mono sm sr /\ ci_mono sr sf /\ ci_mono sm sf /\
    fn_has_code sp sm func /\ fn_has_code sm sr func /\
    fn_has_code sr sf func /\ fn_has_code sm sf func /\
    (if is_word_type elem then
      compile_dynarray_append cenv bop vop (word_scale loc)
        (elem_size_in_location cenv loc elem) elem (lowered_value_type cenv e)
        cap T loc sr = ((),sf)
    else ?tmp sc sd. compile_alloc_buffer (type_memory_bytes cenv elem) sr = (tmp,sc) /\
      compile_store_memory cenv vop tmp.buf_operand elem
        (lowered_value_type cenv e) sc = ((),sd) /\
      compile_dynarray_append cenv bop tmp.buf_operand (word_scale loc)
        (elem_size_in_location cenv loc elem) elem elem cap F loc sd = ((),sf))
Proof
  strip_tac >> Cases_on `is_word_type elem`
  >- (drule_all_then strip_assume_tac stmtSimAppendResolvedTheory.append_resolved_word_code_parts >>
      `ci_mono sp sm` by metis_tac[ci_mono_lower_value_compile_expr, pairTheory.SND] >>
      `ci_mono sm sr` by
        (Cases_on `target_argument_overlap cenv.ce_modules bt e` >>
         fs[comp_return_def, ci_mono_refl] >>
         metis_tac[ci_mono_compile_recheck_target, pairTheory.SND]) >>
      `ci_mono sr sf` by metis_tac[ci_mono_compile_dynarray_append, pairTheory.SND] >>
      `ci_mono sm sf` by metis_tac[ci_mono_trans] >>
      qexistsl_tac [`vop`,`sm`,`ancestors`,`sr`] >> simp[] >>
      fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  drule_all_then strip_assume_tac append_resolved_copy_code_parts >>
  `ci_mono sp sm` by metis_tac[ci_mono_lower_value_compile_expr, pairTheory.SND] >>
  `ci_mono sm sr` by
    (Cases_on `target_argument_overlap cenv.ce_modules bt e` >>
     fs[comp_return_def, ci_mono_refl] >>
     metis_tac[ci_mono_compile_recheck_target, pairTheory.SND]) >>
  `ci_mono sr sf` by
    metis_tac[ci_mono_compile_dynarray_append, ci_mono_compile_alloc_buffer,
      ci_mono_compile_store_memory, ci_mono_trans, pairTheory.SND] >>
  `ci_mono sm sf` by metis_tac[ci_mono_trans] >>
  qexistsl_tac [`raw`,`sm`,`ancestors`,`sr`] >> simp[] >>
  `fn_has_code sp sm func /\ fn_has_code sm sr func /\
   fn_has_code sr sf func /\ fn_has_code sm sf func` by
    (fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  simp[] >> qexistsl_tac [`tmp`,`sc`,`sd`] >> simp[]
QED

Theorem append_nested_reference_splice[local]:
  eval_stmt cx (Append t e) =
    bind (eval_target_reference cx t)
      (\(pv,src). bind (get_place pv) (\p.
        bind (bind (eval_expr cx e) (read_result cx)) (\v.
          ignore_bind
            (if target_argument_rechecks cx t e then recheck_target_indices cx src
             else return ()) (append_place cx p v)))) /\
  (!s pv src mid. eval_target_reference cx t s = (INL (pv,src),mid) ==>
     eval_target_place cx t s = get_place pv mid) /\
  (!s ex mid. eval_target_place cx t s = (INR ex,mid) ==>
     eval_stmt cx (Append t e) s = (INR ex,mid))
Proof
  conj_asm1_tac
  >- simp[Once evaluate_def, bind_assoc] >>
  conj_tac
  >- simp[eval_target_place_eq, eval_base_place_def, bind_def, return_def] >>
  rpt gen_tac >>
  Cases_on `eval_base_place cx t s` >> rename1 `_ = (res,base_mid)` >>
  Cases_on `res`
  >- (rename1 `_ = (INL pv,base_mid)` >>
      drule_then (qx_choose_then `src` assume_tac)
        (iffLR (cj 1 eval_base_place_reference_bridge)) >>
      simp[eval_target_place_eq, bind_def] >>
      Cases_on `pv` >> simp[get_place_def, return_def, raise_def]) >>
  drule_then assume_tac (iffLR (cj 2 eval_base_place_reference_bridge)) >>
  simp[eval_target_place_eq, bind_def]
QED

Theorem append_nested_shadow_overlap[local]:
  target_argument_overlap (gas_shadow_env sd cenv).ce_modules
    (gas_shadow_target t) (gas_shadow_expr e) =
  target_argument_overlap cenv.ce_modules t e
Proof
  Cases_on `sd` >>
  simp[gasShadowCompileBaseTheory.gas_shadow_env_def,
       vyperSubscriptOverlapTheory.target_argument_overlap_def]
QED

Theorem append_nested_recheck_code_pair[local]:
  stmt_env cenv lctx ty (Append t e) sa = (cenv,sf) /\
  stmt_env (gas_shadow_env sd cenv) lctx ty (gas_shadow_stmt (Append t e)) shadow_sa =
    (gas_shadow_env sd cenv,shadow_sf) /\
  compile_get_target_ptr compile_expr cenv t sa =
    ((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),sp) /\
  compile_get_target_ptr compile_expr (gas_shadow_env sd cenv) (gas_shadow_target t) shadow_sa =
    ((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),shadow_sp) /\
  fn_has_code sp sf func /\ fn_has_code shadow_sp shadow_sf shadow_func /\
  gas_shadow_state sa shadow_sa ==>
  ?ancestors vop sm shadow_sm sr shadow_sr.
    compile_target_reference compile_expr cenv t sa =
      (((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),sp) /\
    compile_target_reference compile_expr (gas_shadow_env sd cenv) (gas_shadow_target t) shadow_sa =
      (((bop,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap)))),ancestors),shadow_sp) /\
    lower_value compile_expr cenv elem e sp = (vop,sm) /\
    lower_value compile_expr (gas_shadow_env sd cenv) elem (gas_shadow_expr e) shadow_sp =
      (vop,shadow_sm) /\
    target_argument_overlap (gas_shadow_env sd cenv).ce_modules
      (gas_shadow_target t) (gas_shadow_expr e) = target_argument_overlap cenv.ce_modules t e /\
    (if target_argument_overlap cenv.ce_modules t e then
       compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr) /\
    (if target_argument_overlap cenv.ce_modules t e then
       compile_recheck_target (gas_shadow_env sd cenv) ancestors else comp_return ()) shadow_sm =
      ((),shadow_sr) /\
    gas_shadow_state sp shadow_sp /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_state sr shadow_sr /\
    ci_mono sp sm /\ ci_mono sm sr /\ ci_mono sr sf /\ ci_mono sm sf /\
    ci_mono shadow_sp shadow_sm /\ ci_mono shadow_sm shadow_sr /\
    ci_mono shadow_sr shadow_sf /\ ci_mono shadow_sm shadow_sf /\
    fn_has_code sp sm func /\ fn_has_code sm sr func /\
    fn_has_code sr sf func /\ fn_has_code sm sf func /\
    fn_has_code shadow_sp shadow_sm shadow_func /\ fn_has_code shadow_sm shadow_sr shadow_func /\
    fn_has_code shadow_sr shadow_sf shadow_func /\ fn_has_code shadow_sm shadow_sf shadow_func /\
    (if is_word_type elem then
       compile_dynarray_append cenv bop vop (word_scale loc)
         (elem_size_in_location cenv loc elem) elem (lowered_value_type cenv e)
         cap T loc sr = ((),sf)
     else ?tmp sc st. compile_alloc_buffer (type_memory_bytes cenv elem) sr = (tmp,sc) /\
       compile_store_memory cenv vop tmp.buf_operand elem
         (lowered_value_type cenv e) sc = ((),st) /\
       compile_dynarray_append cenv bop tmp.buf_operand (word_scale loc)
         (elem_size_in_location cenv loc elem) elem elem cap F loc st = ((),sf)) /\
    (if is_word_type elem then
       compile_dynarray_append (gas_shadow_env sd cenv) bop vop (word_scale loc)
         (elem_size_in_location (gas_shadow_env sd cenv) loc elem) elem
         (lowered_value_type (gas_shadow_env sd cenv) (gas_shadow_expr e))
         cap T loc shadow_sr = ((),shadow_sf)
     else ?tmp sc st.
       compile_alloc_buffer (type_memory_bytes (gas_shadow_env sd cenv) elem) shadow_sr = (tmp,sc) /\
       compile_store_memory (gas_shadow_env sd cenv) vop tmp.buf_operand elem
         (lowered_value_type (gas_shadow_env sd cenv) (gas_shadow_expr e)) sc = ((),st) /\
       compile_dynarray_append (gas_shadow_env sd cenv) bop tmp.buf_operand (word_scale loc)
         (elem_size_in_location (gas_shadow_env sd cenv) loc elem) elem elem
         cap F loc st = ((),shadow_sf))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac append_resolved_rhs_code_full >>
  qpat_x_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (assume_tac o REWRITE_RULE [gasShadowTheory.gas_shadow_stmt_def]) >>
  drule_all_then strip_assume_tac
    (Q.INST [`bt` |-> `gas_shadow_target t`, `e` |-> `gas_shadow_expr e`,
             `cenv` |-> `gas_shadow_env sd cenv`, `func` |-> `shadow_func`]
       append_resolved_rhs_code_full) >>
  rename1 `compile_target_reference _ _ (gas_shadow_target t) shadow_sa = ((_,shadow_ancestors),shadow_sp)` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e) shadow_sp = (shadow_op,shadow_sm)` >>
  rename1 `(if target_argument_overlap _ (gas_shadow_target t) _ then _ else _) shadow_sm = ((),shadow_sr)` >>
  `shadow_ancestors = ancestors /\ gas_shadow_state sp shadow_sp` by
    (assume_tac (Q.INST [`target` |-> `t`] gas_shadow_stmt_target_reference) >>
     drule_all bodyFullSharedTheory.gas_shadow_step >> simp[]) >>
  `shadow_op = vop /\ gas_shadow_state sm shadow_sm` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sp = _` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sp = _` (irule_at Any) >>
     simp[gas_shadow_stmt_lower_value_env]) >>
  qpat_x_assum `shadow_ancestors = ancestors` SUBST_ALL_TAC >>
  qpat_x_assum `shadow_op = vop` SUBST_ALL_TAC >>
  fs[append_nested_shadow_overlap] >>
  `gas_shadow_state sr shadow_sr` by
    (Cases_on `target_argument_overlap cenv.ce_modules t e`
     >- (fs[] >> mp_tac (Q.SPEC `ancestors`
           gasShadowCompileStmtOpsTheory.gas_shadow_compiles_recheck_target) >>
         rewrite_tac[gasShadowStateTheory.gas_shadow_compiles_def] >>
         disch_then (qspecl_then [`sm`,`shadow_sm`] mp_tac) >> simp[]) >>
     gvs[comp_return_def]) >>
  qexistsl_tac [`ancestors`,`vop`,`sm`,`shadow_sm`,`sr`,`shadow_sr`] >>
  simp[append_nested_shadow_overlap]
QED

(* The ancestor guard performs scalar reads into fresh variables.  Package
 * their unmarked paths with the no-write frame, before composing the guard. *)
Theorem append_recheck_scalar_emit[local]:
  emit_op opc args a = (op,b) /\ fn_has_code a b func /\
  MEM opc [SLOAD; TLOAD; LT] /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\
  (!out. step_inst_base (mk_inst a.cs_next_id opc args [out]) s =
           OK (update_var out w s)) /\
  (!D out. ptr_inst_ok D lo 0 ctx func G tn
             (mk_inst a.cs_next_id opc args [out]) s) /\
  (!out.
    op_taint (step_taint (mk_inst a.cs_next_id opc args [out]) s (update_var out w s) tn)
      (Var out) = {} /\
    op_prov (step_prov PG G (mk_inst a.cs_next_id opc args [out]) (update_var out w s))
      (Var out) = NONE /\
    (step_taint (mk_inst a.cs_next_id opc args [out]) s (update_var out w s) tn).t_mem = tn.t_mem /\
    (step_taint (mk_inst a.cs_next_id opc args [out]) s (update_var out w s) tn).t_stor = tn.t_stor /\
    (step_taint (mk_inst a.cs_next_id opc args [out]) s (update_var out w s) tn).t_trans = tn.t_trans /\
    (step_taint (mk_inst a.cs_next_id opc args [out]) s (update_var out w s) tn).t_imm = tn.t_imm /\
    (!x. x <> out ==>
      FLOOKUP (step_prov PG G (mk_inst a.cs_next_id opc args [out]) (update_var out w s)) x = FLOOKUP G x /\
      op_taint (step_taint (mk_inst a.cs_next_id opc args [out]) s (update_var out w s) tn)
        (Var x) = op_taint tn (Var x))) ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand op t = SOME w /\
    op_taint tf op = {} /\ op_prov Gf op = NONE /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> FLOOKUP Gf x = FLOOKUP G x /\
                               op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc /\
   (!out. inst_mem_below_frontier (mk_inst a.cs_next_id opc args [out]) s /\
          inst_dload_in_section (mk_inst a.cs_next_id opc args [out]) s)` by
    (qpat_x_assum `MEM opc _` mp_tac >> simp[] >>
     rpt strip_tac >> gvs[venomInstTheory.is_terminator_def] >>
     simp[memSafeRunTheory.inst_dload_in_section_def, venomInstTheory.mk_inst_def] >>
     irule instMemFrontierTheory.below_frontier_no_ranges >>
     simp[venomInstTheory.mk_inst_def]) >>
  qabbrev_tac `out = STRING #"%" (toString a.cs_next_var)` >>
  `op = Var out` by
    (drule emitHelperPropsTheory.emitted_insts_emit_op >> simp[Abbr `out`]) >>
  `!x. not_fresh_at a x ==> x <> out` by
    simp[Abbr `out`, not_fresh_at_def] >>
  qabbrev_tac `i = mk_inst a.cs_next_id opc args [out]` >>
  qabbrev_tac `u = update_var out w s` >>
  qabbrev_tac `t = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `Gf = step_prov PG G i u` >>
  qabbrev_tac `tf = step_taint i s u tn` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
       eval_operand op t = SOME w /\ typed_copy_state_frame a 0 0 s t /\
       t.vs_memory = s.vs_memory /\ ~t.vs_halted /\
       t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts` by
    (gen_tac >>
     qpat_assum `!D out. ptr_inst_ok D _ _ _ _ _ _ _ _` (qspec_then `D` assume_tac) >>
     mp_tac (Q.INST [`off` |-> `0`, `len` |-> `0`] (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_emit_op_path)) >>
     (impl_tac >- simp[]) >> strip_tac >>
     gvs[Abbr `t`, Abbr `Gf`, Abbr `tf`, Abbr `i`, Abbr `u`]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >>
  qpat_assum `!out. op_taint (step_taint _ _ _ _) _ = _ /\ _`
    (qspec_then `out` mp_tac) >>
  simp[Abbr `Gf`, Abbr `tf`, Abbr `i`, Abbr `u`] >> metis_tac[]
QED

Theorem append_recheck_slot_load[local]:
  emit_op (if tr then TLOAD else SLOAD) [bop] a = (lop,b) /\
  fn_has_code a b func /\ eval_operand bop s = SOME p /\ op_taint tn bop = {} /\
  key_taint (if tr then tn.t_trans else tn.t_stor) p = {} /\
  len = (if tr then tload p s else sload p s) /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand lop t = SOME len /\ op_taint tf lop = {} /\ op_prov Gf lop = NONE /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> FLOOKUP Gf x = FLOOKUP G x /\
                               op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `opc = if tr then TLOAD else SLOAD` >>
  `MEM opc [SLOAD;TLOAD;LT]` by (Cases_on `tr` >> simp[Abbr `opc`]) >>
  `!out. step_inst_base (mk_inst a.cs_next_id opc [bop] [out]) s =
             OK (update_var out len s)` by
    (Cases_on `tr` >>
     gvs[Abbr `opc`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         venomExecSemanticsTheory.exec_read1_def, venomInstTheory.mk_inst_def]) >>
  `!D out. ptr_inst_ok D lo 0 ctx func G tn
            (mk_inst a.cs_next_id opc [bop] [out]) s` by
    (rpt gen_tac >> irule ptrSafetyTransportTheory.ptr_inst_ok_lower_bound_transport >>
     simp[] >> qexists_tac `0` >> simp[] >>
     irule stmtAppendStorageRunPtrTheory.append_scalar_inst_check >>
     Cases_on `tr` >> simp[Abbr `opc`] >>
     qexists_tac `update_var out len s` >> simp[venomStateTheory.update_var_def]) >>
  qpat_x_assum `len = _` kall_tac >>
  qpat_assum `MEM opc _` (assume_tac o SIMP_RULE bool_ss [MEM]) >>
  irule append_recheck_scalar_emit >> simp[] >> qexistsl_tac [`[bop]`,`opc`] >>
  simp[] >> gen_tac >>
  `step_taint (mk_inst a.cs_next_id opc [bop] [out]) s (update_var out len s) tn =
   tn with t_var := tn.t_var |+ (out,{})` by
    (simp[Abbr `opc`] >> irule stmtAppendStorageRunPtrTheory.scalar_storage_load_taint >>
     simp[venomStateTheory.update_var_def] >> goal_assum (drule_at Any) >> simp[]) >>
  simp[ptrDisciplineTheory.op_taint_def, FLOOKUP_UPDATE,
    stmtAppendStorageRunPtrTheory.scalar_step_old_prov] >>
  irule bodyPtrDefsTheory.step_prov_out_none >>
  simp[venomInstTheory.mk_inst_def] >> irule bodyPtrDefsTheory.out_prov_other_none >>
  Cases_on `tr` >> simp[Abbr `opc`, venomInstTheory.mk_inst_def]
QED

Theorem append_recheck_compare[local]:
  emit_op LT [iop;lop] b = (ok,c) /\ fn_has_code b c func /\
  eval_operand iop s = SOME iw /\ eval_operand lop s = SOME len /\
  op_taint tn iop = {} /\ op_prov G iop = NONE /\
  op_taint tn lop = {} /\ op_prov G lop = NONE /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = b.cs_current_bb /\
  s.vs_inst_idx = LENGTH b.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand ok t = SOME (bool_to_word (w2n iw < w2n len)) /\
    op_taint tf ok = {} /\ op_prov Gf ok = NONE /\
    typed_copy_state_frame b 0 0 s t /\ t.vs_memory = s.vs_memory /\
    ~t.vs_halted /\ t.vs_current_bb = c.cs_current_bb /\
    t.vs_inst_idx = LENGTH c.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at b x ==> FLOOKUP Gf x = FLOOKUP G x /\
                               op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `w = bool_to_word (w2n iw < w2n len)` >>
  `!out. step_inst_base (mk_inst b.cs_next_id LT [iop;lop] [out]) s =
             OK (update_var out w s)` by
    simp[Abbr `w`, venomExecSemanticsTheory.step_inst_base_opcode_eqs,
      venomExecSemanticsTheory.exec_pure2_def, venomInstTheory.mk_inst_def] >>
  `!D out. ptr_inst_ok D lo 0 ctx func G tn
              (mk_inst b.cs_next_id LT [iop;lop] [out]) s` by
    (rpt gen_tac >> irule ptrSafetyTransportTheory.ptr_inst_ok_lower_bound_transport >>
     simp[] >> qexists_tac `0` >> simp[] >>
     irule bodyPtrBopScalarStepTheory.bop_scalar_ptr_inst_ok >>
     simp[] >> qexists_tac `update_var out w s` >> simp[]) >>
  qpat_x_assum `Abbrev (w = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  irule append_recheck_scalar_emit >> simp[] >> qexistsl_tac [`[iop;lop]`,`LT`] >>
  simp[] >> gen_tac >>
  mp_tac (Q.INST [`opc` |-> `LT`,`ops` |-> `[iop;lop]`,
      `u` |-> `update_var out w s`,`id` |-> `b.cs_next_id`,`tmp` |-> `out`]
      bodyPtrBopScalarStepTheory.bop_scalar_ghost_frame) >>
  simp[venomStateTheory.update_var_def] >> simp[ptrDisciplineTheory.op_taint_def]
QED

Theorem append_recheck_assert[local]:
  emit_void ASSERT [ok] c = ((),q) /\ fn_has_code c q func /\
  eval_operand ok s = SOME (bool_to_word pass) /\
  op_taint tn ok = {} /\ op_prov G ok = NONE /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = c.cs_current_bb /\
  s.vs_inst_idx = LENGTH c.cs_current_insts ==>
  q.cs_current_bb = c.cs_current_bb /\
  (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    ((if pass then OK (s with vs_inst_idx := LENGTH q.cs_current_insts)
      else Abort Revert_abort (revert_state (set_returndata [] s))),G,tn))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `q.cs_current_bb = c.cs_current_bb` by
    (drule exprLoweringPropsTheory.emit_void_same_blocks >>
     simp[exprLoweringPropsTheory.same_blocks_def]) >>
  simp[] >> Cases_on `pass` >> simp[]
  >- (`run_inst_seq (emitted_insts c q) s = OK s` by
        (irule appendStorageStageTransportPtrTheory.emit_append_assert_actual >>
         qexists_tac `ok` >> simp[]) >>
      mp_tac (Q.INST [`sa` |-> `c`,`sb` |-> `q`,`op` |-> `ok`,`t` |-> `s`]
        decoderGuardClampCorePtrTheory.emit_assert_endpoint_ptr_origin_core) >>
      simp[] >> disch_then (mp_tac o CONJUNCT1) >> simp[]) >>
  drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
  drule_all fragExecTheory.fn_has_code_same_block >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME (mk_inst c.cs_next_id ASSERT [ok] [])` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `eval_operand ok s = SOME 0w` by fs[venomExecSemanticsTheory.bool_to_word_def] >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  gen_tac >> irule entryChecksRejectJointTheory.assert_revert_origin_ptr >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`c.cs_next_id`,`ok`] >> fs[]
QED

Theorem append_recheck_head_code[local]:
  compile_recheck_target cenv ((bop,iop,loc)::rest) a = ((),sf) /\
  fn_has_code a sf func ==>
  ?b c q lop ok.
    compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc bop a = (lop,b) /\
    emit_op LT [iop;lop] b = (ok,c) /\ emit_void ASSERT [ok] c = ((),q) /\
    compile_recheck_target cenv [(bop,iop,loc)] a = ((),q) /\
    compile_recheck_target cenv rest q = ((),sf) /\
    ci_mono a b /\ ci_mono b c /\ ci_mono c q /\ ci_mono a q /\ ci_mono q sf /\
    fn_has_code a b func /\ fn_has_code b c func /\ fn_has_code c q func /\
    fn_has_code q sf func
Proof
  simp[compile_recheck_target_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[comp_return_def]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `compile_ptr_load _ _ _ _ a = (lop,b)` >>
  rename1 `emit_op LT [iop;lop] b = (ok,c)` >>
  rename1 `emit_void ASSERT [ok] c = (uu,q)` >>
  `ci_mono a b /\ ci_mono b c /\ ci_mono c q /\ ci_mono q sf` by
    metis_tac[ci_mono_compile_ptr_load, ci_mono_emit_op, ci_mono_emit_void,
      ci_mono_compile_recheck_target, pairTheory.SND] >>
  `cs_extends a b /\ cs_extends b c /\ cs_extends c q /\ cs_extends q sf` by
    fs[ci_mono_def] >>
  `fn_has_code a b func /\ fn_has_code b c func /\ fn_has_code c q func /\
   fn_has_code q sf func` by
    metis_tac[fragExecTheory.fn_has_code_split, compileEnvTheory.cs_extends_trans] >>
  simp[] >> metis_tac[ci_mono_trans]
QED

Theorem append_recheck_load[local]:
  compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc bop a = (lop,b) /\
  fn_has_code a b func /\ eval_operand bop s = SOME p /\
  ((loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers G tn x s 32) /\
    (!i. w2n p <= i /\ i < w2n p + 32 ==> i NOTIN tn.t_mem) /\
    w2n p + 32 <= s.vs_alloca_next /\ len = mload (w2n p) s) \/
   (?tr. loc = (if tr then LocTransient else LocStorage) /\
    op_taint tn bop = {} /\ key_taint (if tr then tn.t_trans else tn.t_stor) p = {} /\
    len = (if tr then tload p s else sload p s))) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand lop t = SOME len /\ op_taint tf lop = {} /\ op_prov Gf lop = NONE /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> FLOOKUP Gf x = FLOOKUP G x /\
                               op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `(loc = LocMemory /\ _) \/ _` strip_assume_tac
  >- (gvs[contextTheory.compile_ptr_load_def,venomStateTheory.eval_operand_def] >>
      drule_all append_memory_load_ready >>
      disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
      qexistsl_tac [`t`,`Gf`,`tf`] >> fs[venomStateTheory.eval_operand_def]) >>
  `emit_op (if tr then TLOAD else SLOAD) [bop] a = (lop,b)` by
    (Cases_on `tr` >> gvs[contextTheory.compile_ptr_load_def]) >>
  drule_all append_recheck_slot_load >> simp[]
QED

Theorem append_recheck_rebase:
  ci_mono a q /\ local_ptrs_reserved cenv a /\
  typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
  tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
  tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
  (!x. not_fresh_at a x ==> FLOOKUP Gf x = FLOOKUP G x /\
                             op_taint tf (Var x) = op_taint tn (Var x)) /\
  ret_pc_ok cenv a s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) ==>
  local_ptrs_reserved cenv q /\ ret_pc_ok cenv q t /\
  (!H. stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t) /\
  (!D. ghost_inv_at D lo d cenv cx es G tn s ==> ghost_inv_at D lo d cenv cx es Gf tf t) /\
  (return_buf_frame d cenv a s ==> return_buf_frame d cenv q t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `a.cs_next_var <= q.cs_next_var` by fs[ci_mono_def] >>
  `!x. not_fresh_at a x ==> not_fresh_at q x /\ lookup_var x t = lookup_var x s` by
    metis_tac[typed_copy_state_frame_def,freshWritesTheory.not_fresh_at_mono] >>
  qpat_x_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
   t.vs_call_ctx = s.vs_call_ctx /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_immutables = s.vs_immutables` by
    fs[venomStateTheory.venom_state_component_equality] >>
  conj_tac >- metis_tac[local_ptrs_reserved_next_var] >>
  conj_tac >- (fs[ret_pc_ok_def] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >>
      qabbrev_tac `u = s with <|vs_prev_bb := t.vs_prev_bb;
        vs_current_bb := t.vs_current_bb; vs_inst_idx := t.vs_inst_idx|>` >>
      `stmt_state_rel H ctx func cenv cx es u` by
        simp[Abbr `u`,bodyPtrMakeArrayCopyStateFrameTheory.literal_stmt_state_rel_cursor] >>
      `state_frame t = state_frame (u with vs_inst_idx := t.vs_inst_idx)` by
        fs[Abbr `u`,stateFrameTheory.state_frame_def,venomStateTheory.venom_state_component_equality] >>
      irule assignTuplePtrLoadStepTheory.stmt_state_rel_old_vars_frame_ptr >>
      qexistsl_tac [`u`,`a`] >> simp[Abbr `u`,venomStateTheory.lookup_var_def] >>
      fs[venomStateTheory.lookup_var_def]) >>
  conj_tac
  >- (rpt strip_tac >> irule bodyFullGhostFrameTheory.ghost_inv_at_exterior_frame >>
      qexistsl_tac [`G`,`es`,`s`,`a`,`tn`] >> fs[ret_pc_ok_def]) >>
  strip_tac >> irule bodyMemoryDefsTheory.return_buf_frame_frame >>
  qexistsl_tac [`cenv`,`s`,`a`] >> simp[] >> metis_tac[]
QED

Theorem append_recheck_allocas_frame:
  typed_copy_state_frame a 0 0 s t ==>
  t.vs_alloca_next = s.vs_alloca_next /\
  (allocas_from lo t <=> allocas_from lo s) /\
  (allocas_below_fmp t <=> allocas_below_fmp s)
Proof
  disch_tac >> conj_tac >- fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality] >>
  conj_tac >- fs[typed_copy_state_frame_def,ptrDisciplineTheory.allocas_from_def,
                venomStateTheory.venom_state_component_equality] >>
  drule typed_copy_state_frame_allocas_below_fmp >> simp[]
QED

Theorem target_recheck_head_run:
  compile_recheck_target cenv ((bop,iop,loc)::rest) a = ((),sf) /\
  compile_recheck_target (gas_shadow_env sd cenv) ((bop,iop,loc)::rest) shadow_a =
    ((),shadow_sf) /\
  gas_shadow_state a shadow_a /\ fn_has_code a sf func /\
  fn_has_code shadow_a shadow_sf shadow_func /\
  (!lop b.
    compile_ptr_load cenv.ce_is_ctor cenv.ce_imm_alloca loc bop a = (lop,b) /\
    fn_has_code a b func ==>
    ?t Gf tf.
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK t,Gf,tf)) /\
      eval_operand lop t = SOME len /\ op_taint tf lop = {} /\ op_prov Gf lop = NONE /\
      typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
      ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
      t.vs_inst_idx = LENGTH b.cs_current_insts /\
      tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
      tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
      (!x. not_fresh_at a x ==> FLOOKUP Gf x = FLOOKUP G x /\
                                 op_taint tf (Var x) = op_taint tn (Var x))) /\
  (!x. iop = Var x ==> not_fresh_at a x) /\
  eval_operand iop s = SOME iw /\ op_taint tn iop = {} /\ op_prov G iop = NONE /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\
  local_ptrs_reserved cenv a /\ ret_pc_ok cenv a s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) ==>
  ?q shadow_q.
    compile_recheck_target cenv [(bop,iop,loc)] a = ((),q) /\
    compile_recheck_target (gas_shadow_env sd cenv) [(bop,iop,loc)] shadow_a =
      ((),shadow_q) /\
    compile_recheck_target cenv rest q = ((),sf) /\
    compile_recheck_target (gas_shadow_env sd cenv) rest shadow_q = ((),shadow_sf) /\
    gas_shadow_state q shadow_q /\ ci_mono a q /\ ci_mono shadow_a shadow_q /\
    fn_has_code q sf func /\ fn_has_code shadow_q shadow_sf shadow_func /\
    (if w2n iw < w2n len then
       ?t Gf tf.
         (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
         ~t.vs_halted /\ t.vs_current_bb = q.cs_current_bb /\
         t.vs_inst_idx = LENGTH q.cs_current_insts /\
         typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
         t.vs_alloca_next = s.vs_alloca_next /\ allocas_from lo t /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
         tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
         tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
         (!x. not_fresh_at a x ==> not_fresh_at q x /\ lookup_var x t = lookup_var x s /\
             FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
         local_ptrs_reserved cenv q /\ ret_pc_ok cenv q t /\
         (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at q x) /\
         (return_buf_frame d cenv a s ==> return_buf_frame d cenv q t) /\
         (fn_inst_ids_distinct func /\ alloca_inv s /\ alloca_history func s ==>
          alloca_history func t) /\
         (!H. stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t) /\
         (!D. ghost_inv_at D lo d cenv cx es G tn s ==> ghost_inv_at D lo d cenv cx es Gf tf t)
     else ?u Gf tf. !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
                            (Abort Revert_abort u,Gf,tf))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac append_recheck_head_code >> simp[] >>
  disch_then (qx_choosel_then [`b`,`c`,`q`,`lop`,`ok`] strip_assume_tac) >>
  mp_tac (Q.INST [`cenv` |-> `gas_shadow_env sd cenv`,`a` |-> `shadow_a`,
    `sf` |-> `shadow_sf`,`func` |-> `shadow_func`] append_recheck_head_code) >> simp[] >>
  disch_then (qx_choosel_then [`shadow_b`,`shadow_c`,`shadow_q`,`shadow_lop`,`shadow_ok`]
    strip_assume_tac) >>
  `gas_shadow_state q shadow_q` by
    (mp_tac (Q.SPEC `[(bop,iop,loc)]` gasShadowCompileStmtOpsTheory.gas_shadow_compiles_recheck_target) >>
     rewrite_tac[gasShadowStateTheory.gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`a`,`shadow_a`] mp_tac) >> simp[]) >>
  qexists_tac `shadow_q` >> simp[] >>
  qpat_x_assum `!lop b. compile_ptr_load _ _ loc bop a = (lop,b) /\ _ ==> _`
    (qspecl_then [`lop`,`b`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`t1`,`G1`,`tn1`] strip_assume_tac) >>
  `t1.vs_labels = s.vs_labels` by
    fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality] >>
  `eval_operand iop t1 = SOME iw /\ op_taint tn1 iop = {} /\ op_prov G1 iop = NONE` by
    (Cases_on `iop` >> fs[ptrDisciplineTheory.op_taint_def,ptrDisciplineTheory.op_prov_def,
       venomStateTheory.eval_operand_def,typed_copy_state_frame_def] >> metis_tac[]) >>
  `allocas_from lo t1 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t1)` by
    (qpat_assum `typed_copy_state_frame _ _ _ s t1`
       (assume_tac o MATCH_MP append_recheck_allocas_frame) >> fs[]) >>
  drule_all append_recheck_compare >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choosel_then [`t2`,`G2`,`tn2`] strip_assume_tac)) >>
  `allocas_from lo t2 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t2)` by
    (qpat_assum `typed_copy_state_frame _ _ _ t1 t2`
       (assume_tac o MATCH_MP append_recheck_allocas_frame) >> fs[]) >>
  drule_all append_recheck_assert >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t2,G2,tn2)` by
    metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans] >>
  Cases_on `w2n iw < w2n len` >> fs[]
  >- suspend "pass" >>
  qexistsl_tac [`revert_state (set_returndata [] t2)`,`G2`,`tn2`] >>
  metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]
QED

Resume target_recheck_head_run[pass]:
  qabbrev_tac `checked = t2 with vs_inst_idx := LENGTH q.cs_current_insts` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK checked,G2,tn2)` by
    (simp[Abbr `checked`] >> metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]) >>
  `typed_copy_state_frame a 0 0 s t2` by
    metis_tac[typed_copy_state_frame_mono, typed_copy_state_frame_trans] >>
  `typed_copy_state_frame a 0 0 s checked` by
    (simp[Abbr `checked`] >> irule append_frame_inst_idx >> simp[]) >>
  `!x. not_fresh_at a x ==> not_fresh_at q x /\ lookup_var x checked = lookup_var x s /\
      FLOOKUP G2 x = FLOOKUP G x /\ op_taint tn2 (Var x) = op_taint tn (Var x)` by
    metis_tac[typed_copy_state_frame_def, freshWritesTheory.not_fresh_at_mono, ci_mono_def] >>
  `checked.vs_memory = s.vs_memory /\ ~checked.vs_halted /\
   checked.vs_current_bb = q.cs_current_bb /\ checked.vs_inst_idx = LENGTH q.cs_current_insts` by simp[Abbr `checked`] >>
  `!x. not_fresh_at a x ==> FLOOKUP G2 x = FLOOKUP G x /\
                           op_taint tn2 (Var x) = op_taint tn (Var x)` by
    (qpat_assum `!x. not_fresh_at a x ==> not_fresh_at q x /\ _` mp_tac >> metis_tac[]) >>
  mp_tac (Q.INST [`t` |-> `checked`,`Gf` |-> `G2`,`tf` |-> `tn2`] append_recheck_rebase) >> simp[] >> strip_tac >>
  qpat_assum `typed_copy_state_frame a 0 0 s checked`
    (mp_tac o MATCH_MP append_recheck_allocas_frame) >> strip_tac >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at q x` by
    metis_tac[] >>
  qexistsl_tac [`checked`,`G2`,`tn2`] >> simp[] >>
  strip_tac >>
  qpat_assum `!D. gas_origin_ptr_path F _ _ _ (OK checked,G2,tn2)` (qspec_then `ARB` mp_tac) >>
  qpat_assum `alloca_inv s` mp_tac >>
  qpat_assum `alloca_history func s` mp_tac >>
  qpat_assum `fn_inst_ids_distinct func` mp_tac >>
  POP_ASSUM_LIST kall_tac >>
  metis_tac[bodyFullPathHistoryTheory.body_full_path_alloca_history]
QED

Finalise target_recheck_head_run

Theorem append_nested_recheck_head_run[local]:
  compile_recheck_target cenv ((bop,iop,loc)::rest) a = ((),sf) /\
  compile_recheck_target (gas_shadow_env sd cenv) ((bop,iop,loc)::rest) shadow_a =
    ((),shadow_sf) /\
  gas_shadow_state a shadow_a /\ fn_has_code a sf func /\
  fn_has_code shadow_a shadow_sf shadow_func /\
  eval_operand bop s = SOME p /\
  ((loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers G tn x s 32) /\
    (!i. w2n p <= i /\ i < w2n p + 32 ==> i NOTIN tn.t_mem) /\
    w2n p + 32 <= s.vs_alloca_next /\ len = mload (w2n p) s) \/
   (?tr. loc = (if tr then LocTransient else LocStorage) /\
    op_taint tn bop = {} /\ key_taint (if tr then tn.t_trans else tn.t_stor) p = {} /\
    len = (if tr then tload p s else sload p s))) /\
  (!x. iop = Var x ==> not_fresh_at a x) /\
  eval_operand iop s = SOME iw /\ op_taint tn iop = {} /\ op_prov G iop = NONE /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\
  local_ptrs_reserved cenv a /\ ret_pc_ok cenv a s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) ==>
  ?q shadow_q.
    compile_recheck_target cenv [(bop,iop,loc)] a = ((),q) /\
    compile_recheck_target (gas_shadow_env sd cenv) [(bop,iop,loc)] shadow_a =
      ((),shadow_q) /\
    compile_recheck_target cenv rest q = ((),sf) /\
    compile_recheck_target (gas_shadow_env sd cenv) rest shadow_q = ((),shadow_sf) /\
    gas_shadow_state q shadow_q /\ ci_mono a q /\ ci_mono shadow_a shadow_q /\
    fn_has_code q sf func /\ fn_has_code shadow_q shadow_sf shadow_func /\
    (if w2n iw < w2n len then
       ?t Gf tf.
         (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
         ~t.vs_halted /\ t.vs_current_bb = q.cs_current_bb /\
         t.vs_inst_idx = LENGTH q.cs_current_insts /\
         typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
         t.vs_alloca_next = s.vs_alloca_next /\ allocas_from lo t /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
         tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
         tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
         (!x. not_fresh_at a x ==> not_fresh_at q x /\ lookup_var x t = lookup_var x s /\
             FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
         local_ptrs_reserved cenv q /\ ret_pc_ok cenv q t /\
         (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at q x) /\
         (return_buf_frame d cenv a s ==> return_buf_frame d cenv q t) /\
         (fn_inst_ids_distinct func /\ alloca_inv s /\ alloca_history func s ==>
          alloca_history func t) /\
         (!H. stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t) /\
         (!D. ghost_inv_at D lo d cenv cx es G tn s ==> ghost_inv_at D lo d cenv cx es Gf tf t)
     else ?u Gf tf. !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
                            (Abort Revert_abort u,Gf,tf))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac target_recheck_head_run >> impl_tac >- (asm_rewrite_tac[] >>
    rpt strip_tac >> mp_tac append_recheck_load >> asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem append_memory_word_uses_store[local]:
  is_word_type elem ==>
  compile_dynarray_append cenv bop vop 32 stride elem sty cap T LocMemory =
  compile_dynarray_append cenv bop vop 32 stride elem elem cap F LocMemory
Proof
  strip_tac >> rw[FUN_EQ_THM,compile_dynarray_append_def,LET_THM,
    contextTheory.compile_ptr_store_def,contextTheory.compile_store_memory_def,
    comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  rpt (pairarg_tac >> simp[])
QED

Theorem append_nested_word_input[local]:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s0 ee v vop s /\
  lower_value compile_expr cenv elem e sa = (vop,sb) /\
  ptr_val_ok cx (post_value_type cenv e) v vop G tn s /\
  is_word_type elem /\ type_widens_to env.type_defs (expr_type e) elem /\
  evaluate_type (get_tenv cx) elem = SOME tv ==>
  value_has_type tv v /\ val_wf tv v /\ type_memory_size tv = 32 /\
  type_slot_size tv = 1 /\ eval_operand vop s = SOME (typed_val_to_w256 tv v) /\
  op_taint tn vop = {} /\ (!x. vop = Var x ==> not_fresh_at sb x)
Proof
  strip_tac >>
  `expr_type e = elem` by metis_tac[compileEnvTheory.type_widens_to_word] >>
  `is_word_type (expr_type e)` by simp[] >>
  `env.type_defs = get_tenv cx` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
     disch_then (mp_tac o MATCH_MP exprBodyPrePropsTheory.expr_sim_inv_mods_env) >>
     metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv]) >>
  `value_has_type tv v` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
     simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def]) >>
  `eval_operand vop s = SOME (typed_val_to_w256 tv v)` by
    metis_tac[exprSimPrecompilesTheory.expr_post_typed_stack_operand] >>
  drule_all_then strip_assume_tac bodyAppendLocalSourceTheory.expr_body_pre_mods_lower_value_word_shape >>
  fs[bodyPtrDefsTheory.ptr_val_ok_def] >>
  metis_tac[cj 1 valueEncodingTypingTheory.value_has_type_val_wf,
    entryDecodeStaticPropsTheory.word_type_memory_size, exprSimUnwrapTheory.word_type_slot_size]
QED

Theorem append_typed_target_place:
  !t cenv cx env es vt.
    expr_sim_inv_mods mods cenv cx env es /\ ~immutable_root cx t /\
    type_place_target env t = SOME vt ==>
    target_place_type cenv t = SOME (value_type_place vt)
Proof
  recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `target_root (NameTarget id) = NameTarget id` by simp[targetPlaceSimTheory.target_root_def] >>
      drule_all_then strip_assume_tac targetLocalLiveTheory.local_target_place_type_mods >>
      simp[exprLoweringTheory.value_type_place_def])
  >- (gen_tac >> PairCases_on `nsid` >> rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >> strip_tac >>
      rename1 `type_place_target env (TopLevelNameTarget (src,id)) = SOME vt` >>
      `!ts. get_module_code cx src = SOME ts ==> find_var_decl_by_name id ts <> NONE` by
        fs[targetPlaceSimTheory.immutable_root_def,targetPlaceSimTheory.target_root_def] >>
      drule_all_then strip_assume_tac targetPlaceSimTheory.toplevel_target_decl >>
      drule_all_then strip_assume_tac targetPlaceSimTheory.toplevel_target_env_mods >>
      gvs[allocLimitsTheory.target_place_type_def,exprLoweringTheory.value_type_place_def])
  >- (simp[vyperTypeEnvTheory.type_place_target_SubscriptTarget,
           targetPlaceSimTheory.immutable_root_def,targetPlaceSimTheory.target_root_def] >>
      rpt strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      metis_tac[allocLimitsPropsTheory.subscript_target_place_type]) >>
  simp[vyperTypeEnvTheory.type_place_target_AttributeTarget,
       targetPlaceSimTheory.immutable_root_def,targetPlaceSimTheory.target_root_def] >>
  rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  drule internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >> strip_tac >>
  Cases_on `tgt_ty` >> gvs[vyperTypeSystemTheory.attribute_type_def] >>
  `attribute_type (get_tenv cx) (StructT p) s = SOME ty` by
    simp[vyperTypeSystemTheory.attribute_type_def] >>
  drule_all_then strip_assume_tac stmtSimAssignAttrTheory.attribute_type_struct_field_consistent >>
  gvs[allocLimitsTheory.target_place_type_def,exprLoweringTheory.value_type_place_def]
QED

(* The dynamic selector uses the post-index state, not the state at
 * which the base pointer was first evaluated. *)
Theorem append_dynamic_capture_bounds[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et (Dynamic cap)
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  valid_horizon cx st0 H mid2.storage_trace /\
  extend_place cx pv (ValueSubscript v) mid2 = (INL child,mid2) ==>
  ?b loc i. v = IntV i /\ 0 <= i /\ Num i < cap /\
    eval_operand (FST rb) t2 = SOME b /\ eval_operand iop t2 = SOME (n2w (Num i)) /\
    FST (SND rb) = SOME loc /\
    place_ptr_rel cenv cx t2 pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
    ((?id path entry etv vs.
        pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
        lookup_scopes id mid2.scopes = SOME entry /\
        evaluate_type (get_tenv cx) et = SOME etv /\
        subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
        evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
        Num i < LENGTH vs) \/
     (?tr slot etv. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
        loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
        storage_read_live H tr (get_storage cx mid2 tr) slot (ArrayTV etv (Dynamic cap)) /\
        Num i < w2n (lookup_storage slot (get_storage cx mid2 tr))))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_source_bounds >>
  drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_index_post >>
  fs[loweringPostsTheory.target_post_def] >>
  `iw = i2w i` by (Cases_on `is_signed_type (expr_type e)` >>
    gvs[integer_wordTheory.i2w_pos]) >>
  qpat_x_assum `i = if _ then _ else _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [GSYM th]) >> REWRITE_TAC [GSYM th]) >>
  `!j:int. 0 <= j ==> (i2w j : bytes32) = n2w (Num j)` by
    (rpt strip_tac >> `j = &Num j` by simp[integerTheory.INT_OF_NUM] >>
     pop_assum SUBST1_TAC >> simp[integer_wordTheory.i2w_pos]) >>
  Cases_on `pv` >> fs[place_ptr_rel_def] >>
  rename1 `PlaceR p` >> Cases_on `p` >> fs[place_ptr_rel_def]
  >- (rename1 `StoragePlace tr slot tv` >>
      `storage_read_live H tr (get_storage cx mid2 tr) slot tv /\
       w2n (lookup_storage slot (get_storage cx mid2 tr)) <= cap` by
        (qhdtm_assum `array_tail_packet`
           (strip_assume_tac o REWRITE_RULE [bodyFullTargetArraySuffixTheory.array_tail_packet_def]) >>
         `valid_horizon cx st0 H mid1.storage_trace` by
           (`storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
              (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
               simp[vyperStorageTraceTheory.evaluate_storage_trace_frame,
                    vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
            drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >>
            simp[] >> metis_tac[gasOutcomeFullTheory.valid_horizon_append]) >>
         drule_all targetSubscriptStorageTheory.eval_base_place_storage_ready >> gvs[]) >>
      qpat_x_assum `extend_place _ _ _ _ = if _ then _ else _` mp_tac >>
      IF_CASES_TAC >> gvs[] >> rpt strip_tac >> gvs[] >> decide_tac) >>
  Cases_on `av` >> gvs[vyperTypingTheory.value_has_type_def,
    vyperValueOperationTheory.array_length_def] >>
  qpat_x_assum `extend_place _ _ _ _ = if _ then _ else _` mp_tac >>
  IF_CASES_TAC >> gvs[] >> rpt strip_tac >> gvs[] >> decide_tac
QED

Theorem append_target_array_capture_code[local]:
  compile_target_reference compile_expr ce bt sa = ((rb,anc),sm) /\
  rb = (bop,SOME loc,SOME (ValPT (ArrayT elem bd))) /\
  lower_value compile_expr ce (expr_type key) key sm = (iop,sn) /\
  compile_target_reference compile_expr ce (SubscriptTarget bt key) sa = ((r,ir),sb) ==>
  target_subscript_suffix ce key rb iop sn = (r,sb) /\
  ir = anc ++ (case bd of Fixed _ => [] | Dynamic _ => [(bop,iop,loc)])
Proof
  strip_tac >> gvs[] >>
  qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  Cases_on `bd` >>
  simp[Once compile_target_reference_def, targetSubscriptContinuationTheory.target_subscript_suffix_def,
       comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> gvs[]
QED

(* Mapping a successful result to its reference result is a pure source
   operation; it leaves the gas replay and the failing paths untouched. *)
Theorem append_reference_map_full[local]:
  !f. gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source (es,s,G,tn)
    Q (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r) /\
  (!H res ee G' tn' u. Q H res ee G' tn' u ==> ISL res) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind source (return o f)) (es,s,G,tn)
    (\H res ee G' tn' u. ?v. res = INL (f v) /\ Q H (INL v) ee G' tn' u)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)
Proof
  rpt strip_tac >>
  `ignore_bind (bind source (return o f)) (return ()) = ignore_bind source (return ())` by
    (simp[FUN_EQ_THM,ignore_bind_def,bind_def] >> qx_gen_tac `st` >>
     Cases_on `source st` >> rename1 `source st = (res,st')` >>
     Cases_on `res` >> simp[return_def]) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [gasOutcomeFullModsTheory.gas_outcome_full_mods_def]) >>
  asm_rewrite_tac[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- (disj1_tac >> fs[gasStorageTheory.gas_bad_storage_at_def] >>
      conj_tac >- (qx_gen_tac `tl` >>
                   qpat_assum `!tail. ~storage_trace_domain _ _ _` (qspec_then `tl` mp_tac) >>
                   Cases_on `source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tl)` >>
                   rename1 `source _ = (res,_)` >> Cases_on `res` >> simp[bind_def,return_def]) >>
      metis_tac[])
  >- (disj2_tac >> disj1_tac >> Cases_on `res`
      >- (qexistsl_tac [`INL (f x)`,`ee`,`r`,`G'`,`tn'`] >>
          simp[bind_def,return_def] >> rpt strip_tac >> res_tac >>
          gvs[exprSimDefsTheory.expr_exit_def,createSizeExitTheory.create_size_exit_ok_def] >>
          qexists_tac `x` >> fs[]) >>
      qexistsl_tac [`INR y`,`ee`,`r`,`G'`,`tn'`] >>
      simp[bind_def,return_def] >> qx_gen_tac `H` >> strip_tac >>
      qpat_assum `!H'. valid_horizon _ _ H' _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
        (drule_then strip_assume_tac)
      >- (qpat_assum `!H res ee G' tn' u. Q H res ee G' tn' u ==> ISL res`
            (drule_then mp_tac) >> simp[]) >>
      simp[createSizeExitTheory.create_size_exit_ok_def,exprSimDefsTheory.halt_exit_def] >>
      fs[createSizeExitTheory.create_size_exit_ok_def,exprSimDefsTheory.halt_exit_def,
         static_write_result_ok_inr] >>
      metis_tac[bodyFullTargetSubscriptTheory.expr_exit_INR_retype]) >>
  disj2_tac >> disj2_tac >> metis_tac[]
QED

Theorem append_eval_reference_project[local]:
  eval_target_reference cx bt st = (INL (pv,anc),mid) ==>
  eval_base_place cx bt st = (INL pv,mid) /\ eval_target_place cx bt st = get_place pv mid
Proof
  strip_tac >>
  `eval_base_place cx bt st = (INL pv,mid)` by
    (simp[eval_base_place_reference_bridge] >> metis_tac[]) >>
  simp[eval_target_place_eq,bind_def]
QED

Theorem append_compile_reference_project[local]:
  compile_target_reference compile_expr ce bt sa = ((r,ir),sb) ==>
  compile_get_target_ptr compile_expr ce bt sa = (r,sb)
Proof
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def]
QED

Theorem append_reference_root_full[local]:
  ((?id. bt = NameTarget id) \/ (?nsid. bt = TopLevelNameTarget nsid)) /\
  compile_target_reference compile_expr ce bt sa = ((r,ir),sb) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_base_place cx bt) (es,s,G,tn) P
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\ R H ee gt q) /\
  (!H res ee J tj u. P H res ee J tj u ==> ISL res) ==>
  ir = [] /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx bt) (es,s,G,tn)
    (\H res ee J tj u. ?pv. res = INL (pv,[]) /\ P H (INL pv) ee J tj u)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\ R H ee gt q)
Proof
  disch_tac >> conj_tac
  >- (pop_assum strip_assume_tac >> gvs[]
      >- (qpat_x_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
          simp[Once compile_target_reference_def,comp_return_def] >>
          Cases_on `FLOOKUP ce.ce_vars id` >> simp[AllCaseEqs(),comp_return_def] >>
          Cases_on `x` >> simp[comp_return_def]) >>
      PairCases_on `nsid` >>
      qpat_x_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
      simp[Once compile_target_reference_def,comp_bind_def,comp_return_def] >>
      Cases_on `FLOOKUP ce.ce_module_vars (nsid0,nsid1)` >> simp[comp_return_def] >>
      Cases_on `x` >> simp[comp_return_def]) >>
  `eval_target_reference cx bt = bind (eval_base_place cx bt) (\pv. return (pv,[]))` by
    (irule append_target_roots_map >> fs[]) >>
  pop_assum SUBST1_TAC >> pop_assum strip_assume_tac >>
  qspecl_then [`(\pv:eval_result. (pv, ([]:(eval_result # subscript) list)))`]
    (irule o SIMP_RULE std_ss [combinTheory.o_DEF]) append_reference_map_full >>
  simp[] >> first_assum ACCEPT_TAC
QED

(* A capture compares identities and ghost operands, not mutable header
 * words. The labels component handles the case of literal-address operands. *)
Theorem append_capture_operand_suffix[local]:
  (!x. op = Var x ==> not_fresh_at sn x) /\ ci_mono sn sb /\
  (!x w. not_fresh_at sn x /\ lookup_var x t2 = SOME w ==> lookup_var x u = SOME w) /\
  (!x. not_fresh_at sn x ==> FLOOKUP G' x = FLOOKUP G x /\
    op_taint tn' (Var x) = op_taint tn (Var x)) /\
  t2.vs_labels = u.vs_labels /\ eval_operand op t2 = SOME w ==>
  (!x. op = Var x ==> not_fresh_at sb x) /\
  eval_operand op u = SOME w /\
  op_taint tn' op = op_taint tn op /\ op_prov G' op = op_prov G op
Proof
  Cases_on `op` >> simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_prov_def,
    ptrDisciplineTheory.op_taint_def] >>
  metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

(* The projected array suffix does not expose the variables allocated for
   the base and index. Keep the sn frame from the same finite run. *)
Theorem append_array_suffix_capture_full[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  ghost_sites_placed ctx G2 t2 /\
  target_subscript_suffix cenv e rb iop sn = (r,sb) ==>
  gas_outcome_full_mods F
    (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
    cenv.ce_modules cx st0 (extend_place cx pv (ValueSubscript v))
    (mid2,t2,G2,tn2)
    (\H res ee G tn u. ?child. res = INL child /\ ee = mid2 /\
      extend_place cx pv (ValueSubscript v) mid2 = (INL child,mid2) /\
      target_post H ctx func cenv cx es sa sb s0 ee child vt r u /\
      u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      ghost_sites_placed ctx G u /\
      s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn u /\ target_ptr_ok cenv child r G tn u /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\ u.vs_labels = t2.vs_labels /\
      u.vs_memory = t2.vs_memory /\ tn.t_mem = tn2.t_mem /\
      (!x. not_fresh_at sn x ==>
        FLOOKUP G x = FLOOKUP G2 x /\ FLOOKUP tn.t_var x = FLOOKUP tn2.t_var x /\
        FLOOKUP u.vs_vars x = FLOOKUP t2.vs_vars x))
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >> drule bodyFullTargetArraySuffixTheory.array_tail_packet_finite_source >>
  disch_then (qspecl_then [`shadow_ctx`, `PG`] strip_assume_tac) >>
  drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_extend_result >>
  `storage_trace_domain cx st0 mid2.storage_trace /\ mid2.gas_obs = []` by
    fs[bodyFullTargetArraySuffixTheory.array_tail_packet_def] >>
  simp[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists `[]` >> disj2_tac >> disj1_tac >>
  qexistsl [`res`, `mid2`,
    `if idx_in_range (is_signed_type (expr_type e)) iw nw then OK t3 else Abort Revert_abort t3`,
    `G3`, `tn3`] >>
  conj_tac
  >- (simp[gasSummaryTheory.gas_explicit_def, targetSubscriptSplitTheory.target_subscript_extend_gas_obs] >> simp[]) >>
  simp[] >> rpt strip_tac >>
  Cases_on `idx_in_range (is_signed_type (expr_type e)) iw nw` >> gvs[]
  >- (`mid2 with gas_obs := [] = mid2` by simp[evaluation_state_component_equality] >> simp[] >>
      drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_endpoint_frame >>
      `target_post H ctx func cenv cx es sa sb s0 mid2 child vt r t3` by
        (irule bodyFullTargetArraySuffixTheory.array_tail_packet_child_post >> simp[] >>
         goal_assum (drule_at (Pos List.last)) >> simp[] >> metis_tac[]) >>
      `target_ptr_ok cenv child r G3 tn3 t3` by
        (irule bodyFullTargetArraySuffixTheory.array_tail_packet_child_ptr_ok >> simp[] >>
         goal_assum (drule_at (Pos List.last)) >> simp[] >> metis_tac[]) >>
      `t3.vs_alloca_next = t2.vs_alloca_next /\ t3.vs_labels = t2.vs_labels /\
       t3.vs_memory = t2.vs_memory` by
        (qpat_assum `t3 with <|vs_vars := _; vs_inst_idx := _|> = _` mp_tac >>
         simp[venomStateTheory.venom_state_component_equality]) >>
      `s0.vs_alloca_next <= t2.vs_alloca_next` by
        (fs[bodyFullTargetArraySuffixTheory.array_tail_packet_def] >> decide_tac) >>
      `ctx_has_dalloca ctx ==> allocas_below_fmp t3` by
        (drule_then ACCEPT_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
      simp[] >>
      `fn_inst_ids_distinct func /\ alloca_history func t2` by
        fs[bodyFullTargetArraySuffixTheory.array_tail_packet_def] >>
      `alloca_inv t2` by
        (drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_source_index >>
         qpat_assum `stmt_state_rel _ _ _ _ _ mid2 t2`
           (mp_tac o MATCH_MP bodyMemBopRestWordPathTheory.rest_word_state_alloca_inv) >> simp[]) >>
      qpat_assum `!H'. valid_horizon _ _ H' _ ==> gas_origin_ptr_path F _ _ _ _`
        (drule_then assume_tac) >>
      irule bodyFullPathHistoryTheory.body_full_path_alloca_history >> simp[] >>
      goal_assum (drule_at Any) >> simp[]) >>
  simp[fragExecTheory.exit_result_def, exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def]
QED

Theorem append_reference_child_admissible[local]:
  gas_admissible (bind (eval_target_reference cx bt) next)
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es ==>
  gas_admissible (eval_target_reference cx bt)
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es
Proof
  simp[gasContextTheory.gas_admissible_def,bind_def] >> rpt strip_tac >>
  Cases_on `res` >- simp[targetPlaceSimDefsTheory.target_res_ok_def] >>
  first_x_assum (qspec_then `gs` mp_tac) >> simp[]
QED

Theorem append_attribute_suffix_capture_full[local]:
  !field. emit_op ADD [FST rb; Lit (n2w off)] sm = (dst,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\ alloca_history func t /\
  s0.vs_alloca_next <= t.vs_alloca_next /\
  eval_operand (FST rb) t = SOME w /\ op_taint tn (FST rb) = {} /\
  allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 ee pv vt rb t /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
     target_ptr_ok cenv field rb G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn) /\
  place_ptr_rel cenv cx t field (w + n2w off) (FST (SND rb)) ft /\ place_readable cx ee field ==>
  ?u J tj.
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,G,tn) [] (OK u,J,tj) /\
      target_post H ctx func cenv cx es sa sb s0 ee field ft
        (dst, FST (SND rb), SOME (value_type_place ft)) u /\
      alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      ghost_inv_at (DF H) lo d cenv cx ee J tj u /\
      target_ptr_ok cenv field (dst,FST (SND rb),SOME (value_type_place ft)) J tj u /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 J tj /\
      (ghost_sites_placed ctx G t ==> ghost_sites_placed ctx J u)) /\
    s0.vs_alloca_next <= u.vs_alloca_next /\ u.vs_labels = t.vs_labels /\
    u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    u.vs_memory = t.vs_memory /\ tj.t_mem = tn.t_mem /\
    (!p. not_fresh_at sm p ==> lookup_var p u = lookup_var p t /\ FLOOKUP J p = FLOOKUP G p /\
                              op_taint tj (Var p) = op_taint tn (Var p))
Proof
  qx_gen_tac `fldv` >> strip_tac >>
  drule_at (Pat `emit_op _ _ _ = _`) bodyFullStoreSlotsAddressesTheory.store_address_binop_uniform >>
  disch_then (qspecl_then [`n2w off:bytes32`,`w`,`w + n2w off`,`tn`,`t`,
                          `lo`,`func`,`explicit`,`ctx`,`PG`,`G`] mp_tac) >>
  impl_tac
  >- simp[venomStateTheory.eval_operand_def, ptrDisciplineTheory.op_taint_def] >>
  disch_then (qx_choose_then `out` (qx_choose_then `u`
    (qx_choose_then `J` (qx_choose_then `tj`
      (REPEAT_TCL CONJUNCTS_THEN assume_tac))))) >>
  `ghost_sites_placed ctx G t ==> ghost_sites_placed ctx J u` by
    (strip_tac >>
     mp_tac (Q.INST [`opc` |-> `ADD`, `s` |-> `t`, `G` |-> `G`,
       `id` |-> `sm.cs_next_id`,
       `left` |-> `FST (rb : operand # data_location option # place_ty option)`,
       `right` |-> `Lit (n2w off)`, `w` |-> `w + n2w off`, `out` |-> `out`,
       `len` |-> `SUC t.vs_inst_idx`]
       bodyFullSubscriptArrayCodeOpsTheory.ghost_sites_placed_scalar_binop) >>
     simp[]) >>
  qexistsl_tac [`u`,`J`,`tj`] >> reverse conj_tac >- simp[] >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` drule >> strip_tac >>
  `!p. not_fresh_at sa p ==> lookup_var p u = lookup_var p t /\
              FLOOKUP J p = FLOOKUP G p /\ op_taint tj (Var p) = op_taint tn (Var p)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `stmt_state_rel H ctx func cenv cx ee t` by fs[target_post_def] >>
  `stmt_state_rel H ctx func cenv cx ee u` by
    (simp[exprLoweringPropsTheory.stmt_state_rel_inst_idx] >>
     irule exprLoweringPropsTheory.stmt_state_rel_update_var >> simp[] >>
     irule exprSimOperandsTheory.fresh_not_local_ptr >>
     qexists_tac `sa` >> simp[] >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `place_ptr_rel cenv cx u fldv (w + n2w off) (FST (SND rb)) ft` by
    (qpat_x_assum `u = _` kall_tac >>
     drule targetPlaceSimCasesBaseTheory.place_ptr_rel_vars_frame >> disch_then irule >>
     qexists_tac `sa` >> simp[]) >>
  conj_tac >- simp[] >>
  conj_tac
  >- (qpat_x_assum `u = _` kall_tac >>
      drule targetSubscriptMemoryTheory.target_post_suffix_frame >> disch_then irule >>
      simp[] >> qexists_tac `w + n2w off` >> simp[]) >>
  conj_tac
  >- (`alloca_inv t` by fs[stmt_state_rel_def] >>
      first_x_assum (qspec_then `DF H` assume_tac) >>
      drule bodyFullPathHistoryTheory.body_full_path_alloca_history >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `ctx_has_dalloca _ ==> allocas_below_fmp t` mp_tac >>
      simp[ptrDisciplineTheory.allocas_below_fmp_def, venomStateTheory.update_var_def] >>
      metis_tac[]) >>
  conj_tac
  >- (`u.vs_immutables = t.vs_immutables /\ u.vs_accounts = t.vs_accounts /\
       u.vs_transient = t.vs_transient` by simp[venomStateTheory.update_var_def] >>
      qpat_x_assum `u = _` kall_tac >> qpat_x_assum `J = _` kall_tac >>
      qpat_x_assum `tj = _` kall_tac >>
      drule bodyFullTargetAttributeTheory.ghost_inv_at_fresh_write >> disch_then irule >>
      simp[] >> qexists_tac `sa` >> simp[]) >>
  conj_tac
  >- (drule targetPtrFactsTheory.target_ptr_ok_operand_transport >> disch_then irule >>
      simp[ptrDisciplineTheory.op_prov_def, bodyPtrAttributeAddTheory.attribute_add_provenance] >>
      metis_tac[local_ptrs_reserved_def]) >>
  conj_tac
  >- (drule bodyFullUnwrapRunTheory.ghost_kept_at_clean_suffix >>
      disch_then irule >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem append_attribute_reference_source[local]:
  eval_target_reference cx bt (es with gas_obs := gs0) = (INL (pv,anc),ee) /\
  target_pre_mods mods cenv cx env (AttributeTarget bt fld) es /\
  attribute_type env.type_defs bty fld = SOME fty /\
  target_post H ctx func cenv cx es sa sm s0 ee pv (Type bty) rb t /\
  (!m. FST (extend_place cx pv (AttrSubscript fld) ee) <> INR (Error (TypeError m))) ==>
  ?fldv w.
    eval_operand (FST rb) t = SOME w /\
    place_readable cx ee fldv /\
    target_field_type cenv (SND (SND rb)) fld = SOME (value_type_place (Type fty)) /\
    place_ptr_rel cenv cx t fldv
      (w + n2w (target_field_offset cenv (FST (SND rb)) (SND (SND rb)) fld))
      (FST (SND rb)) (Type fty) /\
    (!gs. extend_place cx pv (AttrSubscript fld) (ee with gas_obs := gs) =
          (INL fldv,ee with gas_obs := gs)) /\
    (!G tn. target_ptr_ok cenv pv rb G tn t ==> target_ptr_ok cenv fldv rb G tn t)
Proof
  strip_tac >>
  `expr_sim_inv_mods mods cenv cx env ee` by
    (drule append_eval_reference_project >> strip_tac >>
     irule targetLocalLiveTheory.eval_base_place_mods_inv >>
     qexistsl_tac [`INL pv`,`es with gas_obs := gs0`,`bt`] >>
     fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def,
        exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `env.type_defs = get_tenv cx` by
    fs[expr_sim_inv_mods_def,vyperTypeInvariantsTheory.env_consistent_def,
       vyperTypeInvariantsTheory.env_context_consistent_def] >>
  `?sid. bty = StructT sid` by (Cases_on `bty` >> gvs[attribute_type_def]) >>
  pop_assum strip_assume_tac >> gvs[] >>
  qpat_x_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE std_ss [target_post_def,value_type_place_def]) >>
  Cases_on `extend_place cx pv (AttrSubscript fld) ee` >> fs[] >>
  qpat_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  `!nm fields. FLOOKUP cenv.ce_struct_fields nm = SOME fields ==>
      EVERY (\(n,ty,sz). !tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
                               sz = type_memory_size tv) fields` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!nm fields. FLOOKUP cenv.ce_struct_fields nm = SOME fields ==> _`
       (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  drule_all_then strip_assume_tac targetPtrFactsTheory.target_field_source_ptr >>
  metis_tac[]
QED

(* This composition is parametric in the observations kept by the spine.
 * Attributes add no selector; they only transport the previous observations. *)
Theorem append_attribute_reference_full[local]:
  target_pre_mods mods cenv cx env (AttributeTarget bt fld) es /\
  attribute_type env.type_defs bty fld = SOME fty /\
  gas_admissible (eval_target_reference cx (AttributeTarget bt fld))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  emit_op ADD [FST rb; Lit (n2w (target_field_offset cenv (FST (SND rb)) (SND (SND rb)) fld))]
    sm = (dst,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!src ee J tj t J' tj' u.
     P src ee J tj t /\ u.vs_labels = t.vs_labels /\
     (!p. not_fresh_at sm p ==> lookup_var p u = lookup_var p t /\ FLOOKUP J' p = FLOOKUP J p /\
                                 op_taint tj' (Var p) = op_taint tj (Var p)) ==>
     Q src ee J' tj' u) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx bt) (es,s0,G0,tn0)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\ P src ee G tn t /\
      target_post H ctx func cenv cx es sa sm s0 ee pv (Type bty) rb t /\
      t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv rb G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt)) cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\ R H ee gt q) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx (AttributeTarget bt fld)) (es,s0,G0,tn0)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\ Q src ee G tn t /\
      target_post H ctx func cenv cx es sa sb s0 ee pv (Type fty)
        (dst,FST (SND rb),target_field_type cenv (SND (SND rb)) fld) t /\
      t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv (dst,FST (SND rb),target_field_type cenv (SND (SND rb)) fld) G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (AttributeTarget bt fld))) cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\ R H ee gt q)
Proof
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  pure_once_rewrite_tac[evaluate_def] >>
  irule append_reference_bind_full >> conj_tac
  >- (qx_gen_tac `ref` >> PairCases_on `ref` >> simp[] >>
      irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_extend_place,storage_trace_frame_return]) >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\ ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse (rpt conj_tac)
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[Abbr `childR`] >> rpt strip_tac >> Cases_on `res` >> simp[] >>
      fs[exprSimDefsTheory.expr_exit_def])
  >- simp[Abbr `childQ`,PULL_EXISTS] >>
  qx_genl_tac [`marks`,`ref`,`mid`,`J`,`tj`,`u`] >> PairCases_on `ref` >>
  BETA_TAC >> strip_tac >>
  rename1 `INL (pv,src)` >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qunabbrev_tac `childQ` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> (?pv src. _ /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  `mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
  `eval_target_reference cx bt
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL (pv,src),mid)` by
    (qpat_assum `!tail. eval_target_reference _ _ _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC [APPEND_NIL] >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th => REWRITE_TAC [th])) >>
  `!m. FST (extend_place cx pv (AttrSubscript fld) mid) <> INR (Error (TypeError m))` by
    (qpat_assum `gas_admissible _ _ _` (mp_tac o REWRITE_RULE [gasContextTheory.gas_admissible_def]) >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings` mp_tac) >>
     pure_once_rewrite_tac[evaluate_def] >> simp[bind_def] >>
     Cases_on `extend_place cx pv (AttrSubscript fld) mid` >> simp[] >>
     Cases_on `q` >> simp[targetPlaceSimDefsTheory.target_res_ok_def] >>
     rpt strip_tac >> gvs[]) >>
  drule_all_then strip_assume_tac append_attribute_reference_source >>
  `op_taint tj (FST rb) = {}` by
    qpat_assum `target_ptr_ok cenv pv _ _ _ _`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [bodyFullTargetDefsTheory.target_ptr_ok_def]) >>
  `allocas_from lo u` by
    qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
      (ACCEPT_TAC o cj 7 o REWRITE_RULE [ghost_inv_at_def]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 mid pv (Type bty) rb u /\
     ghost_inv_at (DF H) lo d cenv cx mid J tj u /\
     target_ptr_ok cenv fldv rb J tj u /\ ghost_kept_at lo cenv es sa G0 tn0 s0 J tj` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> (?pv src. _ /\ _) /\ _`
       (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >> simp[]) >>
  qspec_then `fldv`
    (drule_all_then (qspecl_then [`explicit`,`PG`] mp_tac)) append_attribute_suffix_capture_full >>
  disch_then (qx_choose_then `u'` (qx_choose_then `J'` (qx_choose_then `tj'`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (AttributeTarget bt fld)))
     cenv cx s0 tn0 u' tj'` by
    (fs[ctor_immutable_kept_def,target_to_expr_def,expr_accesses_def,accesses_expr_def,
        reached_functions_def,vyperTypeCallGraphTheory.int_calls_expr_def] >>
     first_assum ACCEPT_TAC) >>
  `Q src mid J' tj' u'` by (first_x_assum irule >> metis_tac[]) >>
  simp[] >> irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl_tac [`J'`,`mid`,`INL (fldv,src)`,`u'`,`tj'`] >>
  simp[bind_def,return_def] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ [] _ /\ _`
    (drule_then strip_assume_tac) >> simp[]
QED

(* Extract the index call's admissibility from replay of the actual base
 * reference, including its accumulated gas prefix. *)
Theorem append_reference_index_admissible[local]:
  gas_admissible (eval_target_reference cx (SubscriptTarget bt e))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  (!tail. eval_target_reference cx bt (es with gas_obs := gs0 ++ tail) =
          (INL (pv,src),mid with gas_obs := tail)) ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid
Proof
  simp[gasContextTheory.gas_admissible_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> Cases_on `res` >- simp[exprSimDefsTheory.expr_res_ok_def] >>
  qpat_assum `!gs res ee. eval_target_reference _ (SubscriptTarget _ _) _ = _ ==> _`
    (qspec_then `gs0 ++ gs` mp_tac) >>
  pure_once_rewrite_tac[evaluate_def] >> simp[Once bind_def] >>
  pure_rewrite_tac[GSYM bind_assoc] >> simp[Once bind_def] >>
  simp[exprSimDefsTheory.expr_res_ok_def,targetPlaceSimDefsTheory.target_res_ok_def]
QED

Theorem append_reference_index_ready[local]:
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME bvt /\
  body_base_target_full_ok_mods mods exps cx (SubscriptTarget bt e) /\
  body_const_cells_agree mods cx env es /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  eval_target_reference cx bt (es with gas_obs := gs0) = (INL (pv,src),mid) ==>
  expr_sim_inv_mods mods cenv cx env mid /\
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (expr_type e) e mid
Proof
  strip_tac >> drule append_eval_reference_project >> strip_tac >>
  `expr_sim_inv_mods mods cenv cx env mid` by
    (irule targetLocalLiveTheory.eval_base_place_mods_inv >>
     qexistsl_tac [`INL pv`,`es with gas_obs := gs0`,`bt`] >>
     fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def,
        exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `expr_body_pre_mods mods cenv cx env e mid` by
    (qpat_x_assum `target_pre_mods _ _ _ _ _ _` mp_tac >>
     simp[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def] >>
     metis_tac[]) >>
  `body_const_cells_agree mods cx env mid` by
    (irule body_const_cells_agree_base >> goal_assum (drule_at Any) >>
     simp[body_const_cells_agree_def]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    (qpat_x_assum `body_base_target_full_ok_mods _ _ _ _` mp_tac >>
     simp[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >> metis_tac[]) >>
  simp[] >>
  qpat_assum `body_expr_full_ok_mods _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >> metis_tac[]
QED

(* Rebase the checked expression simulation at the endpoint of the base
 * reference rather than running the base again. *)
Theorem append_reference_index_full[local]:
  gas_admissible (eval_target_reference cx (SubscriptTarget bt e))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  (!tail. eval_target_reference cx bt
      (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
      (INL (pv,src),mid with gas_obs := tail)) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) marks (OK t1,G1,tn1) /\
      target_post H ctx func cenv cx es sa sm s0 mid pv bvt rb t1 /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t1) /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  return_buf_frame d cenv sa s0 /\ local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  ~t1.vs_halted /\ alloca_history func t1 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t1) /\
  ghost_sites_placed ctx G1 t1 /\ s0.vs_alloca_next <= t1.vs_alloca_next /\
  t1.vs_current_bb = sm.cs_current_bb /\ t1.vs_inst_idx = LENGTH sm.cs_current_insts /\
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (expr_type e) e mid /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  lower_value compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sm =
    (iop,shadow_sn) /\
  gas_shadow_state sm shadow_sm /\ gas_shadow_state sn shadow_sn /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sm sn func /\ fn_has_code shadow_sm shadow_sn shadow_func /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (bind (eval_expr cx e) (read_result cx)) (mid,t1,G1,tn1)
    (\H res ee G tn t. ?v. res = INL v /\
      expr_post H ctx func cenv cx e mid sm sn t1 ee v iop t /\
      expr_store_bound cx (post_value_type cenv e) v iop t /\
      t.vs_current_bb = sn.cs_current_bb /\ t.vs_inst_idx = LENGTH sn.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
    t1.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      ptr_val_ok cx (post_value_type cenv e) v iop G tn t /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e iop G t) /\
      ghost_kept_at lo cenv mid sm G1 tn1 t1 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx t1 tn1 t tn)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid` by
    (drule_all append_reference_index_admissible >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `!fn inst s. frag_reachable ctx func t1 fn inst s ==> dalloca_fmp_headroom inst s` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (drule_then strip_assume_tac) >>
     drule bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >> simp[] >>
     rpt strip_tac >> first_x_assum irule >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `fn` >> simp[]) >>
  `return_buf_frame d cenv sm t1` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (drule_then strip_assume_tac) >>
     drule_at (Pat `return_buf_frame _ _ _ _`) bodyMemoryDefsTheory.return_buf_frame_frame >> disch_then irule >>
     fs[target_post_def]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` (irule o REWRITE_RULE [expr_sim_full_def]) >>
  simp[] >> rpt conj_tac
  >- metis_tac[local_ptrs_reserved_next_var]
  >- metis_tac[freshWritesTheory.not_fresh_at_mono]
  >- metis_tac[freshWritesTheory.not_fresh_at_mono]
  >- (gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >> fs[target_post_def])
  >- metis_tac[local_ptrs_reserved_next_var] >>
  qexistsl_tac [`shadow_sm`,`shadow_sn`] >> simp[]
QED

(* Once the index has run, both operands (not just the base) are reserved.
 * These are facts about the compiler's saved operands, before the suffix. *)
Theorem append_array_capture_operand_post[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  valid_horizon cx st0 H mid2.storage_trace ==>
  local_ptrs_reserved cenv sn /\
  (!x. FST rb = Var x \/ iop = Var x ==> not_fresh_at sn x) /\
  target_ptr_ok cenv pv rb G2 tn2 t2 /\ op_taint tn2 iop = {} /\ op_prov G2 iop = NONE
Proof
  strip_tac >>
  `target_post H ctx func cenv cx es sa sn s0 mid2 pv (Type (ArrayT et bd)) rb t2` by
    (drule_all_then ACCEPT_TAC bodyFullTargetArraySuffixTheory.array_tail_packet_index_post) >>
  qhdtm_x_assum `array_tail_packet`
    (strip_assume_tac o REWRITE_RULE [bodyFullTargetArraySuffixTheory.array_tail_packet_def]) >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  `local_ptrs_reserved cenv sm /\ local_ptrs_reserved cenv sn` by
    metis_tac[local_ptrs_reserved_next_var,arithmeticTheory.LESS_EQ_TRANS] >>
  `!x. FST rb = Var x ==> not_fresh_at sm x` by fs[target_post_def] >>
  `!x. iop = Var x ==> not_fresh_at sn x` by
    (drule exprOperandVarTheory.compile_lower_value_var >> metis_tac[]) >>
  `well_typed_expr env e /\ subscript_vtype (Type (ArrayT et bd)) e = SOME vt` by
    (qpat_x_assum `type_place_target _ (SubscriptTarget _ _) = _` mp_tac >>
     simp[vyperTypeEnvTheory.type_place_target_SubscriptTarget]) >>
  `post_value_type cenv e = expr_type e` by
    metis_tac[bodyFullTargetSubscriptTheory.target_subscript_index_post_type] >>
  `is_int_type (expr_type e)` by
    (qpat_x_assum `subscript_vtype _ _ = _` mp_tac >>
     simp[subscript_vtype_def, AllCaseEqs()]) >>
  `is_word_type (expr_type e)` by
    (qpat_x_assum `is_int_type _` mp_tac >> Cases_on `expr_type e` >> simp[] >>
     rename1 `is_int_type (BaseT bt')` >> Cases_on `bt'` >> simp[is_word_type_def]) >>
  simp[] >> conj_tac >- metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  reverse conj_tac
  >- (qpat_x_assum `ptr_val_ok _ _ _ _ _ _ _` mp_tac >> simp[ptr_val_ok_def]) >>
  qpat_x_assum `target_ptr_ok _ _ _ _ _ t1` mp_tac >>
  simp[bodyFullTargetDefsTheory.target_ptr_ok_def] >> strip_tac >>
  `!p. not_fresh_at sm p ==> FLOOKUP G2 p = FLOOKUP G1 p /\
                           op_taint tn2 (Var p) = op_taint tn1 (Var p)` by fs[ghost_kept_at_def] >>
  Cases_on `FST rb` >>
  gvs[bodyFullTargetDefsTheory.target_ptr_ok_def,ptrDisciplineTheory.op_taint_def,
      ptrDisciplineTheory.op_prov_def,local_ptrs_reserved_def] >> metis_tac[]
QED

(* A recorded storage base was read by a specific successful source target
 * prefix.  Its trace is included in the eventual horizon, not just in some
 * horizon at which the slot happened to be readable. *)
Theorem append_capture_storage_at_horizon[local]:
  eval_base_place cx bt init = (INL (PlaceR (StoragePlace tr slot tv)),seen) /\
  current_trace = seen.storage_trace ++ extra /\
  valid_horizon cx st0 H current_trace /\ storage_well_formed_on cx fin (FST H) ==>
  storage_read_live H tr (get_storage cx fin tr) slot tv /\
  w2n slot + type_slot_size tv <= dimword (:256) /\
  (!etv cap. tv = ArrayTV etv (Dynamic cap) ==>
     w2n (lookup_storage slot (get_storage cx fin tr)) <= cap)
Proof
  strip_tac >>
  `valid_horizon cx st0 H seen.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  metis_tac[targetSubscriptStorageTheory.eval_base_place_storage_ready]
QED

Theorem append_capture_array_typed[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et (Dynamic cap)
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  valid_horizon cx st0 H mid2.storage_trace /\
  extend_place cx pv (ValueSubscript v) mid2 = (INL child,mid2) ==>
  ?bop b loc i. v = IntV i /\ 0 <= i /\ Num i < cap /\
    rb = (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) /\
    eval_operand bop t2 = SOME b /\ eval_operand iop t2 = SOME (n2w (Num i)) /\
    place_ptr_rel cenv cx t2 pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
    (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sn x) /\
    local_ptrs_reserved cenv sn /\ target_ptr_ok cenv pv rb G2 tn2 t2 /\
    op_taint tn2 iop = {} /\ op_prov G2 iop = NONE /\
    ((?id path entry etv vs.
        pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
        lookup_scopes id mid2.scopes = SOME entry /\
        evaluate_type (get_tenv cx) et = SOME etv /\
        subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
        evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
        Num i < LENGTH vs) \/
     (?tr slot etv extra. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
        loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
        eval_base_place cx bt (es with gas_obs := base_gas) = (INL pv,mid1) /\
        mid2.storage_trace = mid1.storage_trace ++ extra /\
        storage_read_live H tr (get_storage cx mid2 tr) slot (ArrayTV etv (Dynamic cap)) /\
        Num i < w2n (lookup_storage slot (get_storage cx mid2 tr))))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac append_dynamic_capture_bounds >>
  drule_all_then strip_assume_tac append_array_capture_operand_post >>
  `SND (SND rb) = SOME (ValPT (ArrayT et (Dynamic cap)))` by
    (drule_all_then mp_tac bodyFullTargetArraySuffixTheory.array_tail_packet_index_post >>
     simp[target_post_def,value_type_place_def]) >>
  PairCases_on `rb` >> gvs[] >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qhdtm_x_assum `array_tail_packet`
    (strip_assume_tac o REWRITE_RULE [bodyFullTargetArraySuffixTheory.array_tail_packet_def]) >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]
QED

(* Transport only the saved machine operands and their pointer witness.  The
 * source observation (the successful lookup at capture) stays unchanged. *)
Theorem append_capture_array_frame[local]:
  (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sn x) /\
  local_ptrs_reserved cenv sn /\
  place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et bd)) /\
  target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et bd))) G tn t /\
  eval_operand bop t = SOME b /\ eval_operand iop t = SOME iw /\
  op_taint tn iop = {} /\ op_prov G iop = NONE /\
  ci_mono sn sb /\ t.vs_labels = u.vs_labels /\
  (!x w. not_fresh_at sn x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  (!x. not_fresh_at sn x ==> FLOOKUP J x = FLOOKUP G x /\
      op_taint tj (Var x) = op_taint tn (Var x)) ==>
  (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
  local_ptrs_reserved cenv sb /\
  place_ptr_rel cenv cx u pv b (SOME loc) (Type (ArrayT et bd)) /\
  target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et bd))) J tj u /\
  eval_operand bop u = SOME b /\ eval_operand iop u = SOME iw /\
  op_taint tj iop = {} /\ op_prov J iop = NONE
Proof
  strip_tac >>
  `!op w. (!x. op = Var x ==> not_fresh_at sn x) /\ eval_operand op t = SOME w ==>
          (!x. op = Var x ==> not_fresh_at sb x) /\ eval_operand op u = SOME w /\
          op_taint tj op = op_taint tn op /\ op_prov J op = op_prov G op` by
    (rpt strip_tac >> drule_all_then strip_assume_tac append_capture_operand_suffix >>
     first_assum irule >> metis_tac[]) >>
  `(!x. bop = Var x ==> not_fresh_at sb x) /\ eval_operand bop u = SOME b /\
   op_taint tj bop = op_taint tn bop /\ op_prov J bop = op_prov G bop` by
    (first_assum irule >> metis_tac[]) >>
  `(!x. iop = Var x ==> not_fresh_at sb x) /\ eval_operand iop u = SOME iw /\
   op_taint tj iop = op_taint tn iop /\ op_prov J iop = op_prov G iop` by
    (first_assum irule >> metis_tac[]) >>
  simp[] >> conj_tac >- metis_tac[] >>
  `local_ptrs_reserved cenv sb` by
    (fs[ci_mono_def] >> metis_tac[local_ptrs_reserved_next_var]) >> simp[] >>
  conj_tac >- metis_tac[targetSubscriptMemoryTheory.target_place_ptr_values_frame] >>
  irule targetPtrFactsTheory.target_ptr_ok_operand_transport >> simp[] >>
  conj_tac >- fs[bodyFullTargetDefsTheory.target_ptr_ok_def] >>
  qexistsl_tac [`G`,`(bop,SOME loc,SOME (ValPT (ArrayT et bd)))`,`t`,`tn`] >>
  simp[] >> fs[local_ptrs_reserved_def] >> metis_tac[]
QED

Theorem append_reference_extend_admissible[local]:
  gas_admissible (eval_target_reference cx (SubscriptTarget bt e))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  (!tail. eval_target_reference cx bt (es with gas_obs := base_gas ++ tail) =
          (INL (pv,src),mid1 with gas_obs := tail)) /\
  (!tail. bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := index_gas ++ tail) =
          (INL v,mid2 with gas_obs := tail)) ==>
  gas_admissible (extend_place cx pv (ValueSubscript v)) target_res_ok mid2
Proof
  simp[gasContextTheory.gas_admissible_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >> Cases_on `res` >- simp[targetPlaceSimDefsTheory.target_res_ok_def] >>
  qpat_assum `!gs res ee. eval_target_reference _ (SubscriptTarget _ _) _ = _ ==> _`
    (qspec_then `base_gas ++ (index_gas ++ gs)` mp_tac) >>
  pure_once_rewrite_tac[evaluate_def] >> simp[Once bind_def] >>
  pure_rewrite_tac[GSYM bind_assoc] >> simp[Once bind_def] >>
  simp[bind_def,targetPlaceSimDefsTheory.target_res_ok_def]
QED

(* The projected replay is only a way to invoke the checked array suffix;
 * the source and compiler capture lists remain available in the caller. *)
Theorem append_array_reference_packet[local]:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (Type (ArrayT et bd)) /\
  type_place_target env (SubscriptTarget bt e) = SOME vt /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  target_subscript_suffix cenv e rb iop sn = (r,sb) /\
  fn_has_code sn sb func /\ fn_inst_ids_distinct func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t2) /\ local_ptrs_reserved cenv sa /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  gas_admissible (eval_target_reference cx (SubscriptTarget bt e))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  mid1.gas_obs = [] /\ mid2.gas_obs = [] /\ storage_trace_domain cx st0 mid2.storage_trace /\
  (!tail. eval_target_reference cx bt (es with gas_obs := base_gas ++ tail) =
          (INL (pv,src),mid1 with gas_obs := tail)) /\
  (!tail. bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := index_gas ++ tail) =
          (INL v,mid2 with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  ~t1.vs_halted /\ ~t2.vs_halted /\
  t1.vs_current_bb = sm.cs_current_bb /\ t1.vs_inst_idx = LENGTH sm.cs_current_insts /\
  t2.vs_current_bb = sn.cs_current_bb /\ t2.vs_inst_idx = LENGTH sn.cs_current_insts /\
  alloca_history func t1 /\ alloca_history func t2 /\
  s0.vs_alloca_next <= t1.vs_alloca_next /\ t1.vs_alloca_next <= t2.vs_alloca_next /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 mid1 pv (Type (ArrayT et bd)) rb t1 /\
    ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1 /\
    target_ptr_ok cenv pv rb G1 tn1 t1 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1) /\
  (!H. valid_horizon cx st0 H mid2.storage_trace ==>
    expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 /\
    expr_store_bound cx (post_value_type cenv e) v iop t2 /\
    ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2 /\
    ptr_val_ok cx (post_value_type cenv e) v iop G2 tn2 t2 /\
    (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e iop G2 t2) /\
    ghost_kept_at lo cenv mid1 sm G1 tn1 t1 G2 tn2) ==>
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2
Proof
  strip_tac >>
  drule_all_then assume_tac append_reference_extend_admissible >>
  imp_res_tac append_compile_reference_project >>
  drule_all_then strip_assume_tac targetSubscriptContinuationTheory.target_subscript_compile_intervals >>
  `mid1 with gas_obs := [] = mid1 /\ mid2 with gas_obs := [] = mid2` by
    simp[evaluation_state_component_equality] >>
  `eval_target_reference cx bt (es with gas_obs := base_gas) = (INL (pv,src),mid1)` by
    (qpat_assum `!tail. eval_target_reference _ _ _ = _` (qspec_then `[]` mp_tac) >>
     REWRITE_TAC [APPEND_NIL] >>
     qpat_assum `mid1 with gas_obs := [] = mid1` (fn th => REWRITE_TAC [th])) >>
  drule_then strip_assume_tac append_eval_reference_project >>
  `bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := index_gas) = (INL v,mid2)` by
    (qpat_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
     REWRITE_TAC [APPEND_NIL] >>
     qpat_assum `mid2 with gas_obs := [] = mid2` (fn th => REWRITE_TAC [th])) >>
  `?extra. mid2.storage_trace = mid1.storage_trace ++ extra` by
    (`storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
       (irule storage_trace_frame_bind_all >>
        simp[evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
     drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid1` by
    (irule targetLocalLiveTheory.eval_base_place_mods_inv >>
     qexistsl_tac [`INL pv`,`es with gas_obs := base_gas`,`bt`] >>
     fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def,
        exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `post_value_type cenv e = expr_type e` by
    (qpat_assum `type_place_target env (SubscriptTarget _ _) = _` mp_tac >>
     simp[vyperTypeEnvTheory.type_place_target_SubscriptTarget] >>
     metis_tac[bodyFullTargetSubscriptTheory.target_subscript_index_post_type]) >>
  simp[bodyFullTargetArraySuffixTheory.array_tail_packet_def] >> fs[ci_mono_def] >>
  rpt strip_tac >>
  `valid_horizon cx st0 H mid1.storage_trace` by metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  res_tac >> fs[]
QED

Theorem append_array_fixed_capture_typed[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et (Fixed cap)
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  valid_horizon cx st0 H mid2.storage_trace /\
  extend_place cx pv (ValueSubscript v) mid2 = (INL child,mid2) ==>
  ?bop loc i etv. v = IntV i /\ 0 <= i /\ Num i < cap /\
    rb = (bop,SOME loc,SOME (ValPT (ArrayT et (Fixed cap)))) /\
    evaluate_type (get_tenv cx) et = SOME etv /\
    ((?id path entry.
        pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
        lookup_scopes id mid2.scopes = SOME entry /\
        subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
     (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap))) /\
        loc = slot_loc tr))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_source_bounds >>
  drule_all_then strip_assume_tac bodyFullTargetArraySuffixTheory.array_tail_packet_index_post >>
  fs[target_post_def,value_type_place_def] >>
  PairCases_on `rb` >> gvs[] >>
  Cases_on `pv` >> fs[place_ptr_rel_def] >>
  rename1 `PlaceR p` >> Cases_on `p` >> fs[place_ptr_rel_def]
  >- (rename1 `StoragePlace tr slot tv` >>
      qpat_x_assum `extend_place _ _ _ _ = if _ then _ else _` mp_tac >>
      rpt (COND_CASES_TAC >> gvs[])) >>
  Cases_on `av` >> gvs[vyperTypingTheory.value_has_type_def,vyperValueOperationTheory.array_length_def] >>
  qpat_x_assum `(if _ then _ else _) = (INL _,_)` mp_tac >>
  rpt (COND_CASES_TAC >> gvs[])
QED

(* Establish the new tag at the success endpoint of the array run.  In
 * particular the saved operands are framed from sn, not from sm. *)
Theorem append_array_capture_post[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  target_subscript_suffix cenv e rb iop sn = (r,sb) /\
  valid_horizon cx st0 H mid2.storage_trace /\
  extend_place cx pv (ValueSubscript v) mid2 = (INL child,mid2) /\
  u.vs_labels = t2.vs_labels /\
  (!x. not_fresh_at sn x ==>
    FLOOKUP J x = FLOOKUP G2 x /\ FLOOKUP tj.t_var x = FLOOKUP tn2.t_var x /\
    FLOOKUP u.vs_vars x = FLOOKUP t2.vs_vars x) ==>
  ?tag. ir = anc ++ (case tag of NONE => [] | SOME triple => [triple]) /\
    case bd of
      Fixed cap => tag = NONE /\ ?i etv. v = IntV i /\ 0 <= i /\ Num i < cap /\
        evaluate_type (get_tenv cx) et = SOME etv /\
        ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
            lookup_scopes id mid2.scopes = SOME entry /\
            subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
         (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))
    | Dynamic cap => ?bop b loc i. tag = SOME (bop,iop,loc) /\
        v = IntV i /\ 0 <= i /\ Num i < cap /\
        eval_operand bop u = SOME b /\ eval_operand iop u = SOME (n2w (Num i)) /\
        place_ptr_rel cenv cx u pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
        (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
        local_ptrs_reserved cenv sb /\
        target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) J tj u /\
        op_taint tj iop = {} /\ op_prov J iop = NONE /\
        ((?id path entry etv vs.
            pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
            lookup_scopes id mid2.scopes = SOME entry /\
            evaluate_type (get_tenv cx) et = SOME etv /\
            subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
            evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
            Num i < LENGTH vs) \/
         (?tr slot etv extra. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
            loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
            eval_base_place cx bt (es with gas_obs := base_gas) = (INL pv,mid1) /\
            mid2.storage_trace = mid1.storage_trace ++ extra /\
            storage_read_live H tr (get_storage cx mid2 tr) slot (ArrayTV etv (Dynamic cap)) /\
            Num i < w2n (lookup_storage slot (get_storage cx mid2 tr))))
Proof
  strip_tac >> Cases_on `bd` >> gvs[]
  >- (drule_all_then strip_assume_tac append_array_fixed_capture_typed >>
      drule_all_then strip_assume_tac append_target_array_capture_code >>
      (bossLib.gvs [])) >>
  drule_all_then strip_assume_tac append_capture_array_typed >>
  drule_all_then strip_assume_tac append_target_array_capture_code >>
  `ci_mono sn sb` by
    (qpat_assum `target_subscript_suffix _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     disch_tac >> metis_tac[targetSubscriptContinuationTheory.ci_mono_target_subscript_suffix,pairTheory.SND]) >>
  `!x w. not_fresh_at sn x /\ lookup_var x t2 = SOME w ==> lookup_var x u = SOME w` by
    simp[venomStateTheory.lookup_var_def] >>
  `!x. not_fresh_at sn x ==> FLOOKUP J x = FLOOKUP G2 x /\
       op_taint tj (Var x) = op_taint tn2 (Var x)` by simp[ptrDisciplineTheory.op_taint_def] >>
  `t2.vs_labels = u.vs_labels` by simp[] >>
  `target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic n)))) G2 tn2 t2` by
    metis_tac[] >>
  drule_all_then strip_assume_tac append_capture_array_frame >>
  qexists_tac `SOME (bop,iop,loc)` >> simp[] >> metis_tac[]
QED

(* Compose the linked expression frame and the suffix frame.  This transports
 * identity and provenance of old saved operands, not old array contents. *)
Theorem append_array_old_capture_frame[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  valid_horizon cx st0 H mid2.storage_trace /\
  t2.vs_labels = t1.vs_labels /\ u.vs_labels = t2.vs_labels /\
  (!x. not_fresh_at sn x ==>
    FLOOKUP J x = FLOOKUP G2 x /\ FLOOKUP tj.t_var x = FLOOKUP tn2.t_var x /\
    FLOOKUP u.vs_vars x = FLOOKUP t2.vs_vars x) ==>
  (?extra. mid2.storage_trace = mid1.storage_trace ++ extra) /\
  u.vs_labels = t1.vs_labels /\
  (!x w. not_fresh_at sm x /\ lookup_var x t1 = SOME w ==> lookup_var x u = SOME w) /\
  (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP G1 x /\
                            op_taint tj (Var x) = op_taint tn1 (Var x))
Proof
  simp[bodyFullTargetArraySuffixTheory.array_tail_packet_def] >> strip_tac >>
  conj_tac
  >- (`storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
        (irule storage_trace_frame_bind_all >>
         simp[evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
      drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]) >>
  simp[] >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  `!x. not_fresh_at sm x ==> not_fresh_at sn x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  reverse conj_tac
  >- (rpt strip_tac >> fs[ghost_kept_at_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  fs[expr_post_def,venomStateTheory.lookup_var_def] >> metis_tac[]
QED

Theorem append_array_reference_extend_full[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  target_subscript_suffix cenv e rb iop sn = (r,sb) /\
  ghost_sites_placed ctx G2 t2 /\
  t2.vs_labels = t1.vs_labels /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==> P H src mid1 G1 tn1 t1) /\
  (!H J tj u.
     P H src mid1 G1 tn1 t1 /\
     (?extra. mid2.storage_trace = mid1.storage_trace ++ extra) /\
     u.vs_labels = t1.vs_labels /\
     (!x w. not_fresh_at sm x /\ lookup_var x t1 = SOME w ==> lookup_var x u = SOME w) /\
     (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP G1 x /\
                               op_taint tj (Var x) = op_taint tn1 (Var x)) ==>
     Q H src mid2 J tj u) ==>
  gas_outcome_full_mods F
    (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (bind (extend_place cx pv (ValueSubscript v))
          (\child. return (child,src ++ [(pv,ValueSubscript v)]))) (mid2,t2,G2,tn2)
    (\H res ee G tn u. ?child tag. res = INL (child,src ++ [(pv,ValueSubscript v)]) /\
      ee = mid2 /\ extend_place cx pv (ValueSubscript v) mid2 = (INL child,mid2) /\
      target_post H ctx func cenv cx es sa sb s0 ee child vt r u /\
      u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      ghost_sites_placed ctx G u /\
      s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn u /\ target_ptr_ok cenv child r G tn u /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\ Q H src ee G tn u /\
      u.vs_memory = t2.vs_memory /\ tn.t_mem = tn2.t_mem /\
      ir = anc ++ (case tag of NONE => [] | SOME triple => [triple]) /\
      case bd of
        Fixed cap => tag = NONE /\ ?i etv. v = IntV i /\ 0 <= i /\ Num i < cap /\
          evaluate_type (get_tenv cx) et = SOME etv /\
          ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
              lookup_scopes id ee.scopes = SOME entry /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
           (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))
      | Dynamic cap => ?bop b loc i. tag = SOME (bop,iop,loc) /\
          v = IntV i /\ 0 <= i /\ Num i < cap /\
          eval_operand bop u = SOME b /\ eval_operand iop u = SOME (n2w (Num i)) /\
          place_ptr_rel cenv cx u pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
          (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
          local_ptrs_reserved cenv sb /\
          target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn u /\
          op_taint tn iop = {} /\ op_prov G iop = NONE /\
          ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id ee.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
           (?tr slot etv extra. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
              loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
              eval_base_place cx bt (es with gas_obs := base_gas) = (INL pv,mid1) /\
              ee.storage_trace = mid1.storage_trace ++ extra /\
              storage_read_live H tr (get_storage cx ee tr) slot (ArrayTV etv (Dynamic cap)) /\
              Num i < w2n (lookup_storage slot (get_storage cx ee tr)))))
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  drule_all_then (qspecl_then [`shadow_ctx`,`PG`] assume_tac) append_array_suffix_capture_full >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ suffixQ _` >>
  `!H res ee G tn u. suffixQ H res ee G tn u ==> ISL res` by simp[Abbr `suffixQ`,PULL_EXISTS] >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0
     (bind (extend_place cx pv (ValueSubscript v))
           (\child. return (child,src ++ [(pv,ValueSubscript v)]))) (mid2,t2,G2,tn2)
     (\H res ee G tn u. ?child. res = INL (child,src ++ [(pv,ValueSubscript v)]) /\
                                suffixQ H (INL child) ee G tn u)
     (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
       (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))` by
    (ho_match_mp_tac (SIMP_RULE std_ss [combinTheory.o_DEF] append_reference_map_full) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind _ _) _ _ _` (irule_at Any) >>
  simp[Abbr `suffixQ`, PULL_EXISTS] >> rpt strip_tac >>
  `t.vs_labels = t2.vs_labels` by metis_tac[] >>
  drule_all_then strip_assume_tac append_array_old_capture_frame >>
  `valid_horizon cx st0 H mid1.storage_trace` by metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  `P H src mid1 G1 tn1 t1` by
    (qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  `Q H src mid2 G' tn' t` by
    (qpat_assum `!H J tj u. _ ==> Q H src mid2 J tj u`
       (qspecl_then [`H`,`G'`,`tn'`,`t`] match_mp_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qexists_tac `extra` >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all_then strip_assume_tac append_array_capture_post >>
  qexists_tac `tag` >> simp[PULL_EXISTS] >>
  qpat_x_assum `(case bd of Fixed _ => _ | Dynamic _ => _)` mp_tac >>
  Cases_on `bd` >> simp[PULL_EXISTS]
QED

(* Read the actual reference code, bypassing neither runtime key evaluation
 * nor the literal-hash dispatch.  This cut is available before index replay. *)
Theorem append_mapping_reference_key_code[local]:
  compile_target_reference compile_expr cenv bt sa =
    (((bop,loc,SOME (MapPT kt vt)),anc),sm) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  (is_bytestring_type kt ==> bytestring_literal_hash e = NONE) ==>
  ?iop sn hashed sp slot.
    lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
    (if is_bytestring_type kt then compile_keccak256_key iop F sn
     else (iop,sn)) = (hashed,sp) /\
    compile_mapping_subscript bop hashed sp = (slot,sb) /\
    r = (slot,loc,SOME (value_type_place vt)) /\ ir = anc /\
    ci_mono sm sn /\ ci_mono sn sb
Proof
  strip_tac >>
  Cases_on `lower_value compile_expr cenv (expr_type e) e sm` >>
  rename1 `lower_value _ _ _ _ _ = (iop,sn)` >>
  Cases_on `if is_bytestring_type kt then compile_keccak256_key iop F sn else (iop,sn)` >>
  rename1 `_ = (hashed,sp)` >>
  Cases_on `compile_mapping_subscript bop hashed sp` >>
  rename1 `compile_mapping_subscript _ _ _ = (slot,ss)` >>
  `lower_mapping_key compile_expr cenv kt e sm = (hashed,sp)` by
    (Cases_on `is_bytestring_type kt` >>
     gvs[lower_mapping_key_def, comp_bind_def, compile_bytestring_hash_def,
         compile_keccak256_key_def]) >>
  `ci_mono sm sn` by metis_tac[ci_mono_lower_value_compile_expr, pairTheory.SND] >>
  `ci_mono sp ss` by metis_tac[ci_mono_compile_mapping_subscript, pairTheory.SND] >>
  `ci_mono sn sp` by
    (Cases_on `is_bytestring_type kt`
     >- (gvs[] >> metis_tac[ci_mono_compile_keccak256_key, pairTheory.SND]) >>
     gvs[ci_mono_def, cs_extends_def]) >>
  `ci_mono sn ss` by metis_tac[ci_mono_trans] >>
  qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  simp[Once compile_target_reference_def, comp_bind_def, comp_return_def] >>
  strip_tac >> gvs[]
QED

Theorem append_mapping_reference_trace_prefix[local]:
  eval_target_reference cx bt (es with gas_obs := base_gas) = (INL (pv,src),mid1) /\
  bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := index_gas) = (INL v,mid2) ==>
  (?before_index. mid1.storage_trace = es.storage_trace ++ before_index) /\
  (?during_index. mid2.storage_trace = mid1.storage_trace ++ during_index)
Proof
  strip_tac >> drule_then strip_assume_tac append_eval_reference_project >>
  conj_tac
  >- (`storage_trace_frame (eval_base_place cx bt)` by simp[evaluate_storage_trace_frame] >>
      drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]) >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
  drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]
QED

Theorem append_mapping_reference_join_frames[local]:
  target_post (H : (bool # bytes32 # type_value) list # num list)
    ctx func cenv cx es sa sm s0 mid1 pv vt rb t1 /\
  expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 /\
  stmt_state_rel H ctx func cenv cx es s0 /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  ghost_kept_at lo cenv mid1 sm G1 tn1 t1 G2 tn2 /\
  ghost_kept_at lo cenv mid2 sn G2 tn2 t2 G tn /\
  wb_frame cenv mid2 mid2 sn t2 t /\
  local_ptrs_reserved cenv sa /\ ci_mono sa sm /\ ci_mono sm sn ==>
  wb_frame cenv es mid2 sa s0 t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn
Proof
  strip_tac >>
  `wb_frame cenv es mid1 sa s0 t1` by
    (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [target_post_def]) >>
     PURE_REWRITE_TAC [wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_then assume_tac exprSimWordArgsTheory.expr_post_frame >>
  `MAP FDOM es.scopes = MAP FDOM mid1.scopes /\ MAP FDOM es.scopes = MAP FDOM mid2.scopes` by
    fs[wb_frame_def, locals_kept_def] >>
  fs[ci_mono_def, cs_extends_def] >>
  `wb_frame cenv es mid2 sa s0 t2 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2` by
    (irule (INST_TYPE [Type.beta |-> ``:256``] bodyFullTargetMappingRunTheory.mapping_suffix_frames_join) >>
     simp[] >> conj_tac
     >- (qexistsl_tac [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
     qexistsl_tac [`G1`,`mid1`,`t1`,`sm`,`tn1`] >> simp[]) >>
  irule (INST_TYPE [Type.beta |-> ``:256``] bodyFullTargetMappingRunTheory.mapping_suffix_frames_join) >>
  simp[] >> conj_tac
  >- (qexistsl_tac [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
  qexistsl_tac [`G2`,`mid2`,`t2`,`sn`,`tn2`] >> simp[] >> decide_tac
QED

(* The slot endpoint and both frames are for the same execution.  The
 * index is allowed to change storage and local dynamic lengths. *)
Theorem append_mapping_reference_key_run[local]:
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (HashMapT kt vt) /\
  type_place_target env (SubscriptTarget bt e) = SOME et /\
  expr_sim_inv_mods mods cenv cx env mid1 /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  (is_bytestring_type kt ==> bytestring_literal_hash e = NONE) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  fn_has_code sn sb func /\ fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  eval_target_reference cx bt (es with gas_obs := base_gas) = (INL (pv,src),mid1) /\
  bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := index_gas) = (INL v,mid2) /\
  storage_trace_domain cx st0 mid2.storage_trace /\
  ~t2.vs_halted /\ t2.vs_current_bb = sn.cs_current_bb /\
  t2.vs_inst_idx = LENGTH sn.cs_current_insts /\ alloca_history func t2 /\
  s0.vs_alloca_next <= t1.vs_alloca_next /\ t1.vs_alloca_next <= t2.vs_alloca_next /\
  t2.vs_labels = t1.vs_labels /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0) /\
  (!H. valid_horizon cx st0 H mid1.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 mid1 pv (HashMapT kt vt) rb t1 /\
    target_ptr_ok cenv pv rb G1 tn1 t1 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1) /\
  (!H. valid_horizon cx st0 H mid2.storage_trace ==>
    expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 /\
    expr_store_bound cx (post_value_type cenv e) v iop t2 /\
    ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2 /\
    ptr_val_ok cx (post_value_type cenv e) v iop G2 tn2 t2 /\
    (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e iop G2 t2) /\
    ghost_kept_at lo cenv mid1 sm G1 tn1 t1 G2 tn2) ==>
  et = vt /\ ir = anc /\
  (?extra. mid2.storage_trace = mid1.storage_trace ++ extra) /\
  ?tr base_slot slot t G tn.
    pv = HashMapRef tr base_slot kt vt /\ r = (slot,SOME (slot_loc tr),SOME (value_type_place vt)) /\
    eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
    op_taint tn slot = {} /\ op_prov G slot = NONE /\
    (!x. slot = Var x ==> not_fresh_at sb x) /\ local_ptrs_reserved cenv sb /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func t /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    wb_frame cenv es mid2 sa s0 t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
    ctor_immutable_kept lo [] cenv cx t2 tn2 t tn /\
    (ghost_sites_placed ctx G2 t2 ==> ghost_sites_placed ctx G t) /\
    t.vs_labels = t1.vs_labels /\
    (!x. not_fresh_at sn x ==> lookup_var x t = lookup_var x t2 /\
         FLOOKUP G x = FLOOKUP G2 x /\ op_taint tn (Var x) = op_taint tn2 (Var x)) /\
    (!x w. not_fresh_at sm x /\ lookup_var x t1 = SOME w ==> lookup_var x t = SOME w) /\
    (!x. not_fresh_at sm x ==> FLOOKUP G x = FLOOKUP G1 x /\ op_taint tn (Var x) = op_taint tn1 (Var x)) /\
    (!H. valid_horizon cx st0 H mid2.storage_trace ==>
      stmt_state_rel H ctx func cenv cx mid2 t /\ storage_well_formed_on cx mid2 (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx mid2 G tn t /\
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t2,G2,tn2) [] (OK t,G,tn)) /\
    (!res ee H. extend_place cx pv (ValueSubscript v) mid2 = (res,ee) /\
       valid_horizon cx st0 H ee.storage_trace ==> valid_horizon cx st0 H mid2.storage_trace)
Proof
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) mid2.storage_trace` by
    fs[storage_trace_domain_def] >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) mid1.storage_trace` by
    (drule_all_then strip_assume_tac append_mapping_reference_trace_prefix >>
     metis_tac[gasOutcomeFullTheory.valid_horizon_append]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) es.storage_trace` by
    (drule_all_then strip_assume_tac append_mapping_reference_trace_prefix >>
     metis_tac[gasOutcomeFullTheory.valid_horizon_append]) >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _` (drule_then assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> _` (drule_then strip_assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _` (drule_then strip_assume_tac) >>
  qpat_assum `compile_target_reference _ _ bt _ = _`
    (assume_tac o MATCH_MP append_compile_reference_project) >>
  drule_all_then strip_assume_tac bodyFullTargetMappingInputTheory.target_mapping_linked_source_cut >>
  `?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v` by
    (`expr_body_pre_mods mods cenv cx env e (mid1 with gas_obs := index_gas)` by
       fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def] >>
     drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_read_typed >> simp[]) >>
  qpat_x_assum `rb = _` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac append_mapping_reference_key_code >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (drule_all append_mapping_reference_trace_prefix >> simp[]) >>
  gvs[] >>
  suspend "run"
QED

Resume append_mapping_reference_key_run[run]:
  `post_value_type cenv e = expr_type e` by
    (qpat_assum `type_place_target env (SubscriptTarget _ _) = _` mp_tac >>
     simp[vyperTypeEnvTheory.type_place_target_SubscriptTarget] >>
     metis_tac[bodyFullTargetSubscriptTheory.target_subscript_index_post_type]) >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  `expr_store_bound cx (expr_type e) v iop t2` by metis_tac[] >>
  drule_all_then assume_tac bodyFullTargetMappingRepTheory.mapping_fitted_index_key_input >>
  `ci_mono sa sm` by metis_tac[ci_mono_compile_get_target_ptr, pairTheory.SND] >>
  `sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\ sn.cs_next_var <= sb.cs_next_var` by
    fs[ci_mono_def, cs_extends_def] >>
  `local_ptrs_reserved cenv sm /\ local_ptrs_reserved cenv sn /\ local_ptrs_reserved cenv sb` by
    metis_tac[local_ptrs_reserved_next_var, arithmeticTheory.LESS_EQ_TRANS] >>
  `!x. iop = Var x ==> not_fresh_at sn x` by
    (drule exprOperandVarTheory.compile_lower_value_var >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> _`
    (drule_then assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
    (drule_then assume_tac) >>
  `!x. bop = Var x ==> not_fresh_at sm x` by fs[target_post_def] >>
  `!x. iop = Var x \/ bop = Var x ==> not_fresh_at sn x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `op_taint tn2 bop = {}` by
    (Cases_on `bop` >> fs[ptrDisciplineTheory.op_taint_def, bodyFullTargetDefsTheory.target_ptr_ok_def, ghost_kept_at_def] >> metis_tac[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sn x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sn x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono, arithmeticTheory.LESS_EQ_TRANS] >>
  `allocas_from lo t2 /\ lo <= t2.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `!H. valid_horizon cx st0 H mid2.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid2 t2 /\ ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ t2 /\ _`
       (drule_then strip_assume_tac) >> simp[] >>
     drule exprSimWordArgsTheory.expr_post_state >> simp[]) >>
  `?t G tn.
    eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
    op_taint tn slot = {} /\ op_prov G slot = NONE /\
    (!x. slot = Var x ==> not_fresh_at sb x) /\
    (!x. not_fresh_at sn x ==> lookup_var x t = lookup_var x t2 /\
         FLOOKUP G x = FLOOKUP G2 x /\ op_taint tn (Var x) = op_taint tn2 (Var x)) /\
    wb_frame cenv mid2 mid2 sn t2 t /\ pure_frame cenv func mid2 sn t2 t /\
    ghost_kept_at lo cenv mid2 sn G2 tn2 t2 G tn /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func t /\ allocas_from lo t /\ t2.vs_alloca_next <= t.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx t2 tn2 t tn /\
    (ghost_sites_placed ctx G2 t2 ==> ghost_sites_placed ctx G t) /\
    (!H. valid_horizon cx st0 H mid2.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t2,G2,tn2) [] (OK t,G,tn) /\
      stmt_state_rel H ctx func cenv cx mid2 t /\ ghost_inv_at (DF H) lo d cenv cx mid2 G tn t)` by
    (qspecl_then [`iop`, `storage_trace_horizon mid2.storage_trace`] ho_match_mp_tac
       (Q.GENL [`key`, `H0`] bodyFullTargetMappingRunTheory.mapping_suffix_full_run_kept) >>
     simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "finish"
QED

Resume append_mapping_reference_key_run[finish]:
  drule_all_then strip_assume_tac append_mapping_reference_join_frames >>
  qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  drule_then strip_assume_tac fragGasOriginPtrTheory.gas_origin_ptr_path_projections >>
  drule_then assume_tac fragGasPathPtrTheory.gas_path_ptr_erase >>
  `~t.vs_halted /\ t.vs_labels = t1.vs_labels` by
    metis_tac[fragGasPathTheory.gas_path_labels, fragGasPathTheory.gas_path_normal] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ mid2 t`
       (assume_tac o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >> simp[]) >>
  `s0.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
  `!x. not_fresh_at sm x ==> not_fresh_at sn x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  qexistsl_tac [`t`,`G`,`tn`] >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `expr_post (storage_trace_horizon mid2.storage_trace) _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [expr_post_def]) >> metis_tac[])
  >- (rpt strip_tac >> fs[ghost_kept_at_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[])
  >- (rpt gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ t2 /\ _`
        (drule_then strip_assume_tac) >>
      qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >> fs[expr_post_def]) >>
  metis_tac[valid_horizon_frame,storage_trace_frame_extend_place]
QED
Finalise append_mapping_reference_key_run[local]

Theorem append_mapping_literal_read[local]:
  expr_body_pre_mods mods cenv cx env e mid /\
  is_bytestring_type (expr_type e) /\ bytestring_literal_hash e = SOME h ==>
  ?v. (!gs. bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) =
            (INL v,mid with gas_obs := gs)) /\
      h = encode_hashmap_key (expr_type e) v
Proof
  strip_tac >> drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `v` strip_assume_tac)) >>
  qpat_assum `!es. bind _ _ es = _` (qspec_then `mid` assume_tac) >>
  drule_all bodyFullIfExpSourceTypingTheory.ifexp_linked_read_typed >> strip_tac >>
  qexists `v` >> simp[] >>
  qpat_x_assum `is_bytestring_type _`
    (strip_assume_tac o REWRITE_RULE [exprSimConvertBytesTheory.bytestring_type_cases]) >>
  gvs[evaluate_type_def,vyperTypingTheory.value_has_type_def,
      vyperStorageTheory.encode_hashmap_key_def,vyperMiscTheory.n2w_o_ORD_eq,
      byteTheory.word_of_bytes_be_def]
QED

Theorem append_mapping_literal_code[local]:
  compile_target_reference compile_expr cenv bt sa =
    (((bop,loc,SOME (MapPT kt vt)),anc),sm) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  is_bytestring_type kt /\ bytestring_literal_hash e = SOME h ==>
  ?slot. compile_mapping_subscript bop (Lit h) sm = (slot,sb) /\
    r = (slot,loc,SOME (value_type_place vt)) /\ ir = anc /\ ci_mono sm sb
Proof
  strip_tac >> Cases_on `compile_mapping_subscript bop (Lit h) sm` >>
  rename1 `compile_mapping_subscript _ _ _ = (slot,ss)` >>
  `ci_mono sm ss` by metis_tac[ci_mono_compile_mapping_subscript,pairTheory.SND] >>
  qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  simp[Once compile_target_reference_def,lower_mapping_key_def,comp_bind_def,comp_return_def] >>
  strip_tac >> gvs[]
QED

Theorem append_mapping_literal_base[local]:
  target_post H ctx func cenv cx es sa sm s0 mid pv (HashMapT kt vt) rb t1 /\
  target_ptr_ok cenv pv rb G1 tn1 t1 ==>
  wb_frame cenv es mid sa s0 t1 /\
  MAP FDOM es.scopes = MAP FDOM mid.scopes /\
  stmt_state_rel H ctx func cenv cx mid t1 /\ storage_well_formed_on cx mid (FST H) /\
  ?tr base_slot bop.
    pv = HashMapRef tr base_slot kt vt /\ rb = (bop,SOME (slot_loc tr),SOME (MapPT kt vt)) /\
    eval_operand bop t1 = SOME base_slot /\
    op_taint tn1 bop = {} /\ (!x. bop = Var x ==> not_fresh_at sm x)
Proof
  PairCases_on `rb` >> simp[target_post_def,value_type_place_def,
    bodyFullTargetDefsTheory.target_ptr_ok_def] >> strip_tac >>
  conj_tac >- (PURE_REWRITE_TAC [wb_frame_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- fs[locals_kept_def] >> simp[] >>
  Cases_on `pv` >> gvs[place_ptr_rel_def] >>
  rename1 `place_ptr_rel _ _ _ (PlaceR p) _ _ _` >>
  Cases_on `p` >> gvs[place_ptr_rel_def]
QED

(* Literal hashing is done by the compiler. Replay only the source key, and
 * run the slot code directly from the child cut, before any extension. *)
Theorem append_mapping_reference_literal_run[local]:
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (HashMapT kt vt) /\
  type_place_target env (SubscriptTarget bt e) = SOME et /\
  expr_sim_inv_mods mods cenv cx env mid /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  is_bytestring_type kt /\ bytestring_literal_hash e = SOME h /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  eval_target_reference cx bt (es with gas_obs := base_gas) = (INL (pv,src),mid) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  ~t1.vs_halted /\ t1.vs_current_bb = sm.cs_current_bb /\
  t1.vs_inst_idx = LENGTH sm.cs_current_insts /\ alloca_history func t1 /\
  s0.vs_alloca_next <= t1.vs_alloca_next /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0) /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 mid pv (HashMapT kt vt) rb t1 /\
    target_ptr_ok cenv pv rb G1 tn1 t1 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t1) ==>
  et = vt /\ ir = anc /\ ci_mono sm sb /\
  ?v. (!gs. bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) =
            (INL v,mid with gas_obs := gs)) /\
    h = encode_hashmap_key kt v /\
    ?tr base_slot bop slot t G tn.
      pv = HashMapRef tr base_slot kt vt /\ r = (slot,SOME (slot_loc tr),SOME (value_type_place vt)) /\
      compile_mapping_subscript bop (Lit h) sm = (slot,sb) /\
      eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
      op_taint tn slot = {} /\ op_prov G slot = NONE /\
      (!x. slot = Var x ==> not_fresh_at sb x) /\ local_ptrs_reserved cenv sb /\
      ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      wb_frame cenv es mid sa s0 t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo [] cenv cx t1 tn1 t tn /\
      (ghost_sites_placed ctx G1 t1 ==> ghost_sites_placed ctx G t) /\
      t.vs_labels = t1.vs_labels /\
      (!x. not_fresh_at sm x ==> lookup_var x t = lookup_var x t1 /\
           FLOOKUP G x = FLOOKUP G1 x /\ op_taint tn (Var x) = op_taint tn1 (Var x)) /\
      (!H. valid_horizon cx st0 H mid.storage_trace ==>
        stmt_state_rel H ctx func cenv cx mid t /\ storage_well_formed_on cx mid (FST H) /\
        ghost_inv_at (DF H) lo d cenv cx mid G tn t /\
        gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t1,G1,tn1) [] (OK t,G,tn)) /\
      (!res ee H. extend_place cx pv (ValueSubscript v) mid = (res,ee) /\
         valid_horizon cx st0 H ee.storage_trace ==> valid_horizon cx st0 H mid.storage_trace)
Proof
  strip_tac >>
  `et = vt /\ arg_type_fits (expr_type e) kt /\ hashmap_key_type kt` by
    gvs[vyperTypeEnvTheory.type_place_target_SubscriptTarget,subscript_vtype_def,AllCaseEqs()] >>
  `expr_body_pre_mods mods cenv cx env e mid` by
    fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def] >>
  drule_all exprSimMapKeyTheory.arg_type_fits_hashmap_key >> strip_tac >>
  `is_bytestring_type (expr_type e)` by simp[] >>
  drule_all_then strip_assume_tac append_mapping_literal_read >>
  `h = encode_hashmap_key kt v` by metis_tac[] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    (qpat_assum `storage_trace_domain cx st0 mid.storage_trace`
       (ACCEPT_TAC o PURE_REWRITE_RULE [storage_trace_domain_def])) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _` (drule_then strip_assume_tac) >>
  drule_all_then strip_assume_tac append_mapping_literal_base >> gvs[] >>
  drule_all_then strip_assume_tac append_mapping_literal_code >> gvs[] >>
  qexists_tac `bop` >> simp[] >>
  suspend "slot"
QED

Resume append_mapping_reference_literal_run[slot]:
  qpat_assum `compile_target_reference _ _ bt _ = _`
    (assume_tac o MATCH_MP append_compile_reference_project) >>
  `ci_mono sa sm` by metis_tac[ci_mono_compile_get_target_ptr,pairTheory.SND] >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
   sm.cs_next_var <= sb.cs_next_var` by fs[ci_mono_def,cs_extends_def] >>
  `local_ptrs_reserved cenv sm /\ local_ptrs_reserved cenv sb` by
    metis_tac[local_ptrs_reserved_next_var,arithmeticTheory.LESS_EQ_TRANS] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      stmt_state_rel H ctx func cenv cx mid t1 /\ ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t1` by
    (rpt gen_tac >> disch_tac >> qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (drule_then strip_assume_tac) >>
     conj_tac >-
       (qpat_assum `target_post H _ _ _ _ _ _ _ _ mid _ _ _ _`
          (ACCEPT_TAC o cj 1 o PURE_REWRITE_RULE [target_post_def])) >>
     first_assum ACCEPT_TAC) >>
  `allocas_from lo t1 /\ lo <= t1.vs_alloca_next` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     qpat_assum `ghost_inv_at _ lo d cenv cx mid G1 tn1 t1`
       (strip_assume_tac o PURE_REWRITE_RULE [ghost_inv_at_def]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `h = encode_hashmap_key kt v` >>
  `?t G tn.
    eval_operand slot t = SOME (hashmap_slot base_slot h) /\
    op_taint tn slot = {} /\ op_prov G slot = NONE /\
    (!x. not_fresh_at sm x ==> lookup_var x t = lookup_var x t1 /\
       FLOOKUP G x = FLOOKUP G1 x /\ op_taint tn (Var x) = op_taint tn1 (Var x)) /\
    wb_frame cenv mid mid sm t1 t /\ pure_frame cenv func mid sm t1 t /\
    ghost_kept_at lo cenv mid sm G1 tn1 t1 G tn /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func t /\ allocas_from lo t /\ t1.vs_alloca_next <= t.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx t1 tn1 t tn /\
    (ghost_sites_placed ctx G1 t1 ==> ghost_sites_placed ctx G t) /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t1,G1,tn1) [] (OK t,G,tn) /\
      stmt_state_rel H ctx func cenv cx mid t /\ ghost_inv_at (DF H) lo d cenv cx mid G tn t)` by
    (qspecl_then [`Lit h`,`storage_trace_horizon mid.storage_trace`] ho_match_mp_tac
       (Q.GENL [`key`,`H0`] bodyFullTargetMappingScratchTheory.mapping_slot_full_run_kept) >>
     simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "finish"
QED

Resume append_mapping_reference_literal_run[finish]:
  `?extra. mid.storage_trace = es.storage_trace ++ extra` by
    (drule_then strip_assume_tac append_eval_reference_project >>
     `storage_trace_frame (eval_base_place cx bt)` by simp[evaluate_storage_trace_frame] >>
     drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) es.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _` (drule_then assume_tac) >>
  drule_all_then strip_assume_tac
    (INST_TYPE [Type.beta |-> ``:256``] bodyFullTargetMappingRunTheory.mapping_suffix_frames_join) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  drule_then strip_assume_tac fragGasOriginPtrTheory.gas_origin_ptr_path_projections >>
  drule_then assume_tac fragGasPathPtrTheory.gas_path_ptr_erase >>
  `~t.vs_halted /\ t.vs_labels = t1.vs_labels` by
    metis_tac[fragGasPathTheory.gas_path_labels,fragGasPathTheory.gas_path_normal] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ mid t`
       (assume_tac o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >> simp[]) >>
  `s0.vs_alloca_next <= t.vs_alloca_next` by decide_tac >>
  drule_then strip_assume_tac targetSubscriptMappingTheory.target_mapping_suffix_shape >>
  qexistsl_tac [`t`,`G`,`tn`] >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `valid_horizon cx st0 H mid.storage_trace` by simp[] >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
                       target_post H ctx func cenv cx es sa sm s0 mid _ _ _ t1 /\ _`
        (drule_then strip_assume_tac) >> fs[target_post_def]) >>
  metis_tac[valid_horizon_frame,storage_trace_frame_extend_place]
QED
Finalise append_mapping_reference_literal_run[local]

Theorem append_mapping_extension_ptr_ok[local]:
  extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v) mid =
    (INL child,ee) /\ op_taint tn slot = {} /\ op_prov G slot = NONE ==>
  target_ptr_ok cenv child (slot,SOME (slot_loc tr),SOME (value_type_place vt)) G tn t
Proof
  strip_tac >>
  `place_ptr_rel cenv cx t child (hashmap_slot base_slot (encode_hashmap_key kt v))
     (SOME (slot_loc tr)) vt` by metis_tac[targetSubscriptMappingTheory.target_mapping_extend_place] >>
  Cases_on `child` >> gvs[bodyFullTargetDefsTheory.target_ptr_ok_def] >>
  rename1 `PlaceR p` >> Cases_on `p` >>
  gvs[bodyFullTargetDefsTheory.target_ptr_ok_def,place_ptr_rel_def,slot_loc_def] >>
  Cases_on `tr` >> gvs[]
QED

(* Both mapping-key routes supply the slot run; the pure source return
 * appends a source entry with no corresponding compiler triple (NONE). *)
Theorem append_mapping_reference_extend_full[local]:
  extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v) mid2 = (res,ee) /\
  gas_admissible (extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v))
    target_res_ok mid2 /\
  storage_trace_domain cx st0 mid2.storage_trace /\ mid2.gas_obs = [] /\
  ~t2.vs_halted /\ (ir:(operand # operand # data_location) list) = anc /\
  eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
  op_taint tn slot = {} /\ op_prov G slot = NONE /\
  (!x. slot = Var x ==> not_fresh_at sb x) /\
  t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  s0.vs_alloca_next <= t.vs_alloca_next /\
  wb_frame cenv es mid2 sa s0 t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  (!H. valid_horizon cx st0 H mid2.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid2 t /\ storage_well_formed_on cx mid2 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid2 G tn t /\
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t2,G2,tn2) [] (OK t,G,tn)) /\
  (!H child. valid_horizon cx st0 H mid2.storage_trace /\ res = INL child /\
    ee = mid2 with storage_trace := ee.storage_trace /\
    (?extra. ee.storage_trace = mid2.storage_trace ++ extra) ==>
    Q H src ee G tn t) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    (bind (extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v))
          (\child. return (child,src ++ [(HashMapRef tr base_slot kt vt,ValueSubscript v)])))
    (mid2,t2,G2,tn2)
    (\H result ee' J tj u. ?child.
      result = INL (child,src ++ [(HashMapRef tr base_slot kt vt,ValueSubscript v)]) /\
      extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v) mid2 = (INL child,ee') /\
      ee' = mid2 with storage_trace := ee'.storage_trace /\
      (?extra. ee'.storage_trace = mid2.storage_trace ++ extra) /\
      target_post H ctx func cenv cx es sa sb s0 ee' child vt
        (slot,SOME (slot_loc tr),SOME (value_type_place vt)) u /\
      u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee' J tj u /\
      target_ptr_ok cenv child (slot,SOME (slot_loc tr),SOME (value_type_place vt)) J tj u /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 J tj /\ Q H src ee' J tj u /\ ir = anc)
    R
Proof
  strip_tac >>
  `!tail. extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v)
      (mid2 with gas_obs := tail) = (res,ee with gas_obs := tail)` by
    simp[targetSubscriptSplitTheory.target_subscript_extend_gas_obs] >>
  Cases_on `storage_trace_domain cx st0 ee.storage_trace`
  >- (`?child. res = INL child` by
        (Cases_on `vt`
         >- (rename1 `Type typ` >> Cases_on `evaluate_type (get_tenv cx) typ` >>
             gvs[extend_place_def,lift_option_type_def,bind_def,ignore_bind_def,
                 return_def,raise_def,record_storage_event_def,
                 gasContextTheory.gas_admissible_def,targetPlaceSimDefsTheory.target_res_ok_def]) >>
         gvs[extend_place_nested_mapping]) >>
      gvs[] >>
      `ee = mid2 with storage_trace := ee.storage_trace` by
        metis_tac[targetSubscriptMappingTheory.target_mapping_extend_place] >>
      `ee with gas_obs := [] = ee` by
        (qpat_assum `ee = _` (fn th => once_rewrite_tac[th]) >>
         simp[evaluation_state_component_equality]) >>
      `?extra. ee.storage_trace = mid2.storage_trace ++ extra` by
        (`storage_trace_frame (extend_place cx (HashMapRef tr base_slot kt vt)
            (ValueSubscript v))` by simp[storage_trace_frame_extend_place] >>
         drule_all vyperStorageTraceTheory.storage_trace_frame_prefix >> simp[]) >>
      `ee = mid2 with storage_trace := mid2.storage_trace ++ extra` by metis_tac[] >>
      simp[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists_tac `[]` >>
      disj2_tac >> disj1_tac >>
      qexistsl_tac [`INL (child,src ++ [(HashMapRef tr base_slot kt vt,ValueSubscript v)])`,
                    `ee`,`OK t`,`G`,`tn`] >>
      simp[gasSummaryTheory.gas_explicit_def,bind_def,return_def] >> gen_tac >> disch_tac >>
      `valid_horizon cx st0 H mid2.storage_trace` by
        metis_tac[valid_horizon_frame,storage_trace_frame_extend_place] >>
      qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >>
      `Q H src ee G tn t` by
        (qpat_assum `!H. _ ==> Q H src ee G tn t` irule >>
         rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (qexists_tac `extra` >> simp[]))) >>
      simp[fragExecTheory.exit_result_def] >>
      conj_tac >- (irule targetSubscriptMappingTheory.target_mapping_post >> simp[] >>
                   qexistsl_tac [`mid2`,`v`,`kt`,`base_slot`] >> simp[]) >>
      conj_tac >- (drule_all append_mapping_extension_ptr_ok >> simp[]) >>
      qpat_assum `ee = mid2 with storage_trace := mid2.storage_trace ++ extra`
        (fn th => pure_once_rewrite_tac[GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  simp[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists_tac `[]` >> disj1_tac >>
  conj_tac
  >- (irule gasOutcomeFullTheory.gas_bad_storage_at_endpoint >>
      qexists_tac `ee` >> Cases_on `res` >> simp[gasSummaryTheory.gas_explicit_def,bind_def,return_def]) >>
  qexistsl_tac [`storage_trace_horizon mid2.storage_trace`,`func`,`PG`,`G2`,`tn2`,`t2`] >>
  simp[gasOutcomeFullTheory.gas_origin_ptr_focus_nil] >> gvs[storage_trace_domain_def]
QED

Theorem append_reference_attribute_code[local]:
  compile_target_reference compile_expr ce bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr ce (AttributeTarget bt fld) sa = ((r,ir),sb) ==>
  ?dst. emit_op ADD [FST rb; Lit (n2w (target_field_offset ce (FST (SND rb)) (SND (SND rb)) fld))]
          sm = (dst,sb) /\
        r = (dst,FST (SND rb),target_field_type ce (SND (SND rb)) fld) /\
        ir = anc /\ ci_mono sm sb
Proof
  strip_tac >>
  Cases_on `emit_op ADD [FST rb; Lit (n2w (target_field_offset ce (FST (SND rb)) (SND (SND rb)) fld))] sm` >>
  rename1 `emit_op _ _ _ = (dst,se)` >>
  `ci_mono sm se` by metis_tac[ci_mono_emit_op,pairTheory.SND] >>
  qpat_x_assum `compile_target_reference _ _ (AttributeTarget _ _) _ = _` mp_tac >>
  simp[Once compile_target_reference_def,comp_bind_def,comp_return_def,
       targetPlaceSimCasesBaseTheory.target_field_type_def] >>
  fs[targetPlaceSimCasesBaseTheory.target_field_offset_def] >> strip_tac >> gvs[]
QED

Theorem append_reference_compile_prefix[local]:
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  gas_shadow_state sa shadow_sa /\ ci_mono sm sb /\
  ci_mono shadow_sm shadow_sb /\
  compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  ci_mono sa sm /\ fn_has_code sa sm func /\ fn_has_code sm sb func /\
  fn_has_code shadow_sa shadow_sm shadow_func /\ fn_has_code shadow_sm shadow_sb shadow_func
Proof
  strip_tac >> drule_then assume_tac append_compile_reference_project >>
  `ci_mono sa sm /\ ci_mono shadow_sa shadow_sm` by
    metis_tac[stmtLoweringMonoTheory.ci_mono_compile_get_target_ptr,pairTheory.SND] >>
  fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]
QED

Theorem append_reference_child_shadow[local]:
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  gas_shadow_state sa shadow_sa ==>
  ?shadow_sm.
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\ gas_shadow_state sm shadow_sm
Proof
  strip_tac >> drule_then assume_tac append_compile_reference_project >>
  irule (MATCH_MP bodyFullTargetSubscriptTheory.gas_shadow_compile_result
          gas_shadow_stmt_get_target_ptr_env) >>
  qexists_tac `sa` >> simp[]
QED

Theorem append_reference_child_gas[local]:
  (gas_admissible (eval_target_reference cx (SubscriptTarget bt e))
     (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es ==>
   gas_admissible (eval_target_reference cx bt)
     (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es) /\
  (gas_admissible (eval_target_reference cx (AttributeTarget bt fld))
     (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es ==>
   gas_admissible (eval_target_reference cx bt)
     (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es)
Proof
  conj_tac >> disch_then (mp_tac o ONCE_REWRITE_RULE [evaluate_def]) >>
  MATCH_ACCEPT_TAC append_reference_child_admissible
QED

Theorem append_reference_base_gas[local]:
  gas_admissible (eval_target_reference cx bt)
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es ==>
  gas_admissible (eval_base_place cx bt) target_res_ok es
Proof
  simp[gasContextTheory.gas_admissible_def,eval_base_place_reference_bridge] >>
  rpt strip_tac >> Cases_on `res` >- simp[targetPlaceSimDefsTheory.target_res_ok_def] >>
  first_x_assum (qspec_then `gs` mp_tac) >>
  fs[eval_base_place_reference_bridge]
QED

Theorem append_reference_value_bind_full[local]:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    source (es,s,G,tn)
    (\H res ee J tj u. ?v. res = INL v /\ P H v ee J tj u)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r) /\
  storage_trace_frame (source : evaluation_state -> value evaluation_result) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks v mid J tj u.
     (!tail. source (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL v, mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\ mid.gas_obs = [] /\ ~u.vs_halted /\
     u.vs_labels = s.vs_labels /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==> P H v mid J tj u) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
      (next v) (mid,u,J,tj) Q
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind source next) (es,s,G,tn) Q
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)
Proof
  strip_tac >> irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all_path >>
  simp[] >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`,`t`,`v`] >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee J tj u. (?v. res = INL v /\ P H v ee J tj u) /\ ee.gas_obs = [] /\ ~u.vs_halted` >>
  BETA_TAC >> reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[PULL_EXISTS] >> rpt strip_tac >> Cases_on `res` >>
      gvs[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def] >>
      metis_tac[bodyFullTargetSubscriptTheory.expr_exit_INR_retype]) >>
  qx_genl_tac [`marks`,`res`,`mid`,`J`,`tj`,`u`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> (?v. _ /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
  gvs[] >>
  `u.vs_labels = s.vs_labels` by
    metis_tac[gasOriginPtrLabelsTheory.gas_origin_ptr_path_preserves_labels] >>
  first_x_assum irule >> simp[] >> qexists_tac `marks` >> simp[]
QED

Theorem append_reference_subscript_codes[local]:
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target (SubscriptTarget bt e)) shadow_sa = (r,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\ fn_has_code sa sb func /\
  fn_has_code shadow_sa shadow_sb shadow_func ==>
  ?iop sn shadow_sm shadow_sn.
    lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
    lower_value compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sm =
      (iop,shadow_sn) /\
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\
    gas_shadow_state sm shadow_sm /\ gas_shadow_state sn shadow_sn /\
    ci_mono sa sm /\ ci_mono sm sb /\ ci_mono shadow_sm shadow_sb /\
    fn_has_code sa sm func /\ fn_has_code sm sb func /\
    fn_has_code shadow_sa shadow_sm shadow_func /\ fn_has_code shadow_sm shadow_sb shadow_func /\
    ((case SND (SND rb) of
       SOME (MapPT kt _) => ~is_bytestring_type kt \/ bytestring_literal_hash e = NONE
     | SOME (ValPT (TupleT _)) => F
     | _ => T) ==> ci_mono sn sb /\ fn_has_code sm sn func /\ fn_has_code sn sb func /\
                   fn_has_code shadow_sm shadow_sn shadow_func)
Proof
  strip_tac >>
  `?shadow_sm. compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target bt) shadow_sa = (rb,shadow_sm) /\ gas_shadow_state sm shadow_sm` by
    (irule append_reference_child_shadow >> qexistsl_tac [`anc`,`sa`] >> simp[]) >>
  Cases_on `lower_value compile_expr cenv (expr_type e) e sm` >>
  rename1 `lower_value _ _ _ _ _ = (iop,sn)` >>
  `?shadow_sn.
    lower_value compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sm =
       (iop,shadow_sn) /\ gas_shadow_state sn shadow_sn` by
    (irule (MATCH_MP bodyFullTargetSubscriptTheory.gas_shadow_compile_result
            gas_shadow_stmt_lower_value_env) >> qexists_tac `sm` >> simp[]) >>
  imp_res_tac append_compile_reference_project >>
  drule_all_then strip_assume_tac (SIMP_RULE std_ss [compile_expr_ci_mono]
    (Q.SPEC `compile_expr` bodyFullTargetSubscriptTheory.target_subscript_compile_cut)) >>
  `lower_value compile_expr (gas_shadow_env T cenv) (expr_type (gas_shadow_expr e))
     (gas_shadow_expr e) shadow_sm = (iop,shadow_sn)` by simp[gas_shadow_expr_type] >>
  qpat_assum `compile_get_target_ptr _ _ (gas_shadow_target (SubscriptTarget _ _)) _ = _`
    (mp_then (Pos last) mp_tac (SIMP_RULE std_ss [compile_expr_ci_mono]
       (Q.SPEC `compile_expr` bodyFullTargetSubscriptTheory.target_subscript_compile_cut))
     o SIMP_RULE std_ss [gas_shadow_expr_def]) >>
  simp[] >> strip_tac >>
  drule_all_then strip_assume_tac append_reference_compile_prefix >>
  simp[] >> strip_tac >>
  fs[ci_mono_def] >> metis_tac[fragExecTheory.fn_has_code_split]
QED

Theorem append_reference_array_descriptor:
  target_post H ctx func cenv cx es sa sm s0 mid pv (Type (ArrayT et bd)) rb t ==>
  ?loc. rb = (FST rb,SOME loc,SOME (ValPT (ArrayT et bd)))
Proof
  simp[target_post_def,value_type_place_def] >> strip_tac >>
  `?loc. FST (SND rb) = SOME loc` by
    (Cases_on `pv` >> fs[place_ptr_rel_def] >> Cases_on `p` >>
     fs[place_ptr_rel_def] >> metis_tac[]) >>
  PairCases_on `rb` >> gvs[]
QED

Theorem append_reference_subscript_type[local]:
  type_place_target env (SubscriptTarget bt e) = SOME vt ==>
  (?et bd. type_place_target env bt = SOME (Type (ArrayT et bd))) \/
  (?kt mt. type_place_target env bt = SOME (HashMapT kt mt)) \/
  (?tys. type_place_target env bt = SOME (Type (TupleT tys)))
Proof
  simp[vyperTypeEnvTheory.type_place_target_SubscriptTarget] >> strip_tac >>
  Cases_on `vt'` >> simp[] >> Cases_on `t` >> gvs[subscript_vtype_def]
QED

Theorem append_reference_child_bind_ready[local]:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx bt) (es,s,G,tn)
    (\H res ee J tj u. ?pv src. res = INL (pv,src) /\ P H pv src ee J tj u)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks pv src mid J tj u.
     (!tail. eval_target_reference cx bt
         (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL (pv,src), mid with gas_obs := tail)) /\
     storage_trace_domain cx st0 mid.storage_trace /\ mid.gas_obs = [] /\ ~u.vs_halted /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==> P H pv src mid J tj u) /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK u,J,tj)) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
      (next (pv,src)) (mid,u,J,tj) Q
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_target_reference cx bt) next) (es,s,G,tn) Q
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\ R H ee gt r)
Proof
  strip_tac >> irule append_reference_bind_full >> simp[] >>
  qexists_tac `\H res ee J tj u. (?pv src. res = INL (pv,src) /\ P H pv src ee J tj u) /\
    ee.gas_obs = [] /\ ~u.vs_halted` >> BETA_TAC >>
  reverse (rpt conj_tac)
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[PULL_EXISTS] >> rpt strip_tac >> Cases_on `res` >>
      gvs[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def] >>
      metis_tac[bodyFullTargetSubscriptTheory.expr_exit_INR_retype])
  >- simp[PULL_EXISTS] >>
  qx_genl_tac [`marks`,`ref`,`mid`,`J`,`tj`,`u`] >> PairCases_on `ref` >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> (?pv src. _ /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
  gvs[] >> first_x_assum irule >> simp[] >> qexists_tac `marks` >> simp[]
QED

Theorem append_reference_root_join[local]:
  ((?id. bt = NameTarget id) \/ (?nsid. bt = TopLevelNameTarget nsid)) /\
  target_pre_mods mods cenv cx env bt es /\
  target_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx env bt es /\
  type_place_target env bt = SOME vt /\
  compile_target_reference compile_expr cenv bt sa = ((r,ir),sb) /\
  compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
    (gas_shadow_target bt) shadow_sa = (r,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
  fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  gas_admissible (eval_target_reference cx bt)
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
  ghost_sites_placed ctx G0 s0 /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\ s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (eval_target_reference cx bt) (es,s0,G0,tn0)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
       (?tags. LIST_REL (C sb ee G tn t) src tags /\ ir = MAP THE (FILTER IS_SOME tags)) /\
       target_post H ctx func cenv cx es sa sb s0 ee pv vt r t /\
       t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
       alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
       ghost_sites_placed ctx G t /\
       s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
       target_ptr_ok cenv pv r G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
       ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt)) cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  disch_then (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac (CONJUNCT2 th)) >>
  drule_then assume_tac append_compile_reference_project >>
  drule_then assume_tac append_reference_base_gas >>
  qpat_x_assum `target_sim_full _ _ _ _ _ _` (mp_tac o REWRITE_RULE [bodyFullTargetDefsTheory.target_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`vt`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`r`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ (eval_base_place _ _) _ rootQ _` >>
  `!H res ee G tn t. rootQ H res ee G tn t ==> ISL res` by simp[Abbr `rootQ`,PULL_EXISTS] >>
  drule_all_then strip_assume_tac (BETA_RULE (Q.INST
    [`R` |-> `\H ee gt q. ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s`]
    append_reference_root_full)) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (eval_target_reference _ _) _ _ _` (irule_at Any) >>
  simp[Abbr `rootQ`,PULL_EXISTS]
QED

Theorem append_reference_list_snoc[local]:
  (?tags. LIST_REL C src tags /\ anc = MAP THE (FILTER IS_SOME tags)) /\
  C site tag /\ ir = anc ++ (case tag of NONE => [] | SOME q => [q]) ==>
  ?tags. LIST_REL C (src ++ [site]) tags /\ ir = MAP THE (FILTER IS_SOME tags)
Proof
  strip_tac >> qexists_tac `tags ++ [tag]` >>
  simp[listTheory.LIST_REL_APPEND,listTheory.FILTER_APPEND_DISTRIB] >> Cases_on `tag` >> simp[]
QED

Theorem append_reference_list_frame[local]:
  (!site tag. C site tag ==> C' site tag) /\
  (?tags. LIST_REL C src tags /\ anc = MAP THE (FILTER IS_SOME tags)) ==>
  ?tags. LIST_REL C' src tags /\ anc = MAP THE (FILTER IS_SOME tags)
Proof
  strip_tac >> qexists_tac `tags` >> simp[] >>
  irule listTheory.LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]
QED

Theorem append_reference_attribute_shadow_code[local]:
  compile_get_target_ptr compile_expr ce (gas_shadow_target (AttributeTarget bt fld)) sa = (r,sb) /\
  compile_get_target_ptr compile_expr ce (gas_shadow_target bt) sa = (rb,sm) ==>
  ci_mono sm sb
Proof
  simp[gas_shadow_expr_def] >> strip_tac >>
  drule_then strip_assume_tac targetPlaceSimCasesBaseTheory.compile_get_target_ptr_attr >>
  gvs[] >> metis_tac[ci_mono_emit_op,pairTheory.SND]
QED

(* Observation states are snapshots.  Only their trace prefixes and the
 * operands in the captured triple are transported to the current cut. *)
Theorem append_reference_capture_model[local]:
  !cenv cx. ?C.
    C = (\sb ee G tn t site tag.
      ?pv v before after child extra.
        site = (pv,ValueSubscript v) /\
        extend_place cx pv (ValueSubscript v) before = (INL child,after) /\
        ee.storage_trace = after.storage_trace ++ extra /\
        case tag of
          NONE =>
            (?tr slot kt vt. pv = HashMapRef tr slot kt vt) \/
            (?i etv cap. v = IntV i /\ 0 <= i /\ Num i < cap /\
              ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
                lookup_scopes id before.scopes = SOME entry /\
                subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
               (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))) \/
            (?i tvs. v = IntV i /\ 0 <= i /\ Num i < LENGTH tvs /\
              ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
                lookup_scopes id before.scopes = SOME entry /\
                subscripts_type entry.type path = SOME (TupleTV tvs)) \/
               (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))))
        | SOME (bop,iop,loc) =>
          ?et cap i b. v = IntV i /\ 0 <= i /\ Num i < cap /\
            eval_operand bop t = SOME b /\ eval_operand iop t = SOME (n2w (Num i)) /\
            place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
            (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
            local_ptrs_reserved cenv sb /\
            target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
            op_taint tn iop = {} /\ op_prov G iop = NONE /\
            ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id before.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
             (?tr slot etv bt init seen hist.
               pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
               loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
               eval_base_place cx bt init = (INL pv,seen) /\
               before.storage_trace = seen.storage_trace ++ hist /\
               Num i < w2n (lookup_storage slot (get_storage cx before tr))))) /\
    (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
    (!sb ee G tn t tr slot kt vt v before child.
      extend_place cx (HashMapRef tr slot kt vt) (ValueSubscript v) before = (INL child,ee) ==>
      C sb ee G tn t (HashMapRef tr slot kt vt,ValueSubscript v) NONE) /\
    (!sb ee G tn t pv v child tag et bd bt init seen iop.
      extend_place cx pv (ValueSubscript v) ee = (INL child,ee) /\
      (case bd of
        Fixed cap => tag = NONE /\ ?i etv. v = IntV i /\ 0 <= i /\ Num i < cap /\
          ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
              lookup_scopes id ee.scopes = SOME entry /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
           (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))
      | Dynamic cap => ?bop b loc i. tag = SOME (bop,iop,loc) /\
          v = IntV i /\ 0 <= i /\ Num i < cap /\
          eval_operand bop t = SOME b /\ eval_operand iop t = SOME (n2w (Num i)) /\
          place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
          (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
          local_ptrs_reserved cenv sb /\
          target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
          op_taint tn iop = {} /\ op_prov G iop = NONE /\
          ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id ee.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
           (?tr slot etv extra. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
              loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
              eval_base_place cx bt init = (INL pv,seen) /\
              ee.storage_trace = seen.storage_trace ++ extra /\
              Num i < w2n (lookup_storage slot (get_storage cx ee tr))))) ==>
      C sb ee G tn t (pv,ValueSubscript v) tag) /\
    (!sb ee G tn t pv i child tvs.
      extend_place cx pv (ValueSubscript (IntV i)) ee = (INL child,ee) /\
      0 <= i /\ Num i < LENGTH tvs /\
      ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
        lookup_scopes id ee.scopes = SOME entry /\
        subscripts_type entry.type path = SOME (TupleTV tvs)) \/
       (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))) ==>
      C sb ee G tn t (pv,ValueSubscript (IntV i)) NONE)
Proof
  simp[] >> rpt gen_tac >> conj_tac >- suspend "frame" >>
  conj_tac >- suspend "mapping" >>
  conj_tac >- suspend "array" >> suspend "tuple"
QED

Resume append_reference_capture_model[frame]:
  simp[PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  qexistsl_tac [`before`,`after`,`child`,`extra ++ extra'`] >>
  simp[listTheory.APPEND_ASSOC] >>
  qpat_x_assum `(case tag of NONE => _ | SOME _ => _)` mp_tac >>
  Cases_on `tag` >- simp[] >>
  PairCases_on `x` >> simp[] >>
  disch_then (qx_choose_then `et` (qx_choose_then `cap` (qx_choose_then `i`
    (qx_choose_then `b` (map_every assume_tac o CONJUNCTS))))) >>
  `t.vs_labels = u.vs_labels` by simp[] >>
  drule_all_then strip_assume_tac append_capture_array_frame >>
  qexistsl_tac [`et`,`cap`,`i`,`b`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume append_reference_capture_model[mapping]:
  rpt gen_tac >> disch_tac >>
  qexistsl_tac [`before`,`ee`,`child`,`[]`] >> simp[]
QED

Resume append_reference_capture_model[array]:
  rpt gen_tac >> strip_tac >>
  qexistsl_tac [`ee`,`ee`,`child`,`[]`] >> simp[] >>
  qpat_x_assum `(case bd of Fixed _ => _ | Dynamic _ => _)` mp_tac >>
  Cases_on `bd` >> simp[]
  >- (rpt strip_tac >> simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `bop` (qx_choose_then `b` (qx_choose_then `loc`
    (qx_choose_then `i` (map_every assume_tac o CONJUNCTS))))) >>
  simp[] >> qexistsl_tac [`et`,`n`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_x_assum `_ \/ _` strip_assume_tac
  >- (disj1_tac >> metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`tr`,`slot`,`etv`,`bt`,`init`,`seen`,`extra`] >> simp[]
QED

Resume append_reference_capture_model[tuple]:
  rpt gen_tac >> strip_tac >>
  qexistsl_tac [`ee`,`ee`,`child`,`[]`] >> simp[] >>
  disj2_tac >> disj2_tac >> qexists_tac `tvs` >> simp[]
QED

Finalise append_reference_capture_model[local]

(* A linked index only consumes its own gas marks. These replay equations
 * expose its concrete endpoint without re-running either source prefix. *)
Theorem append_reference_empty_gas_cut[local]:
  (!tail. source (st with gas_obs := gs ++ tail) = (res,ee with gas_obs := tail)) /\
  ee.gas_obs = [] ==>
  source (st with gas_obs := gs) = (res,ee)
Proof
  strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
  simp[evaluation_state_component_equality]
QED

Theorem append_reference_literal_bind[local]:
  bytestring_literal_hash e = SOME h /\
  bind (eval_expr cx e) (read_result cx) st = (INL v,st') ==>
  bind (bind (eval_expr cx e) (read_result cx)) next = next v
Proof
  strip_tac >> drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `w` strip_assume_tac)) >>
  qpat_assum `!es. bind _ _ es = _` (qspec_then `st` mp_tac) >>
  simp[FUN_EQ_THM,Once bind_def] >> metis_tac[bind_def]
QED

Theorem append_reference_attribute_join[local]:
  target_pre_mods mods cenv cx env (AttributeTarget bt fld) es /\
  attribute_type env.type_defs bty fld = SOME fty /\
  gas_admissible (eval_target_reference cx (AttributeTarget bt fld))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  compile_target_reference compile_expr cenv (AttributeTarget bt fld) sa = ((r,ir),sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx bt) (es,s0,G0,tn0)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
      (?tags. LIST_REL (C sm ee G tn t) src tags /\ anc = MAP THE (FILTER IS_SOME tags)) /\
      target_post H ctx func cenv cx es sa sm s0 ee pv (Type bty) rb t /\
      t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv rb G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt)) cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_target_reference cx (AttributeTarget bt fld)) (es,s0,G0,tn0)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
      (?tags. LIST_REL (C sb ee G tn t) src tags /\ ir = MAP THE (FILTER IS_SOME tags)) /\
      target_post H ctx func cenv cx es sa sb s0 ee pv (Type fty) r t /\
      t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv r G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (AttributeTarget bt fld)))
        cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >> drule_all_then strip_assume_tac append_reference_attribute_code >>
  qpat_x_assum `r = _` SUBST_ALL_TAC >> qpat_x_assum `ir = _` SUBST_ALL_TAC >>
  ho_match_mp_tac (BETA_RULE (Q.INST
    [`R` |-> `\H ee gt q. ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s`]
    (GEN_ALL append_attribute_reference_full))) >>
  qexistsl_tac [`sm`,`env`,`bty`,
    `\src ee G tn t. ?tags. LIST_REL (C sm ee G tn t) src tags /\ anc = MAP THE (FILTER IS_SOME tags)`] >>
  BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  `!site tag. C sm ee J tj t site tag ==> C sb ee G tn t' site tag` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!a b mid ee G tn t J tj u site tag. _ ==> C _ _ _ _ _ _ _` irule >>
     qexistsl_tac [`J`,`ee`,`sm`,`t`,`tj`] >> simp[] >> metis_tac[]) >>
  irule append_reference_list_frame >> qexists_tac `C sm ee J tj t` >>
  conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `tags` >> simp[]
QED

Theorem append_reference_index_join[local]:
  contract_inv cenv.ce_modules exps ctx cenv cx /\
  module_body_inv cenv.ce_modules cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods cenv.ce_modules exps ctx shadow_ctx /\
  target_pre_mods cenv.ce_modules cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME bvt /\
  body_base_target_full_ok_mods cenv.ce_modules exps cx (SubscriptTarget bt e) /\
  body_const_cells_agree cenv.ce_modules cx env es /\
  gas_admissible (eval_target_reference cx (SubscriptTarget bt e))
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
  (!tail. eval_target_reference cx bt
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
       (INL (pv,src),mid with gas_obs := tail)) /\
  storage_trace_domain cx st0 mid.storage_trace /\ mid.gas_obs = [] /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) marks (OK t1,G1,tn1) /\
      target_post H ctx func cenv cx es sa sm s0 mid pv bvt rb t1 /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t1) /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  return_buf_frame d cenv sa s0 /\ local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sm.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  ~t1.vs_halted /\ alloca_history func t1 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t1) /\
  ghost_sites_placed ctx G1 t1 /\ s0.vs_alloca_next <= t1.vs_alloca_next /\
  t1.vs_current_bb = sm.cs_current_bb /\ t1.vs_inst_idx = LENGTH sm.cs_current_insts /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  lower_value compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sm =
    (iop,shadow_sn) /\
  gas_shadow_state sm shadow_sm /\ gas_shadow_state sn shadow_sn /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sm sn func /\ fn_has_code shadow_sm shadow_sn shadow_func /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks2 v mid2 G2 tn2 t2.
    (!tail. bind (eval_expr cx e) (read_result cx)
      (mid with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ tail) =
      (INL v,mid2 with gas_obs := tail)) /\
    storage_trace_domain cx st0 mid2.storage_trace /\ mid2.gas_obs = [] /\
    ~t2.vs_halted /\ t2.vs_labels = t1.vs_labels /\
    (!H. valid_horizon cx st0 H mid2.storage_trace ==>
      expr_post H ctx func cenv cx e mid sm sn t1 mid2 v iop t2 /\
      expr_store_bound cx (post_value_type cenv e) v iop t2 /\
      t2.vs_current_bb = sn.cs_current_bb /\ t2.vs_inst_idx = LENGTH sn.cs_current_insts /\
      alloca_history func t2 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t2) /\
      ghost_sites_placed ctx G2 t2 /\
      t1.vs_alloca_next <= t2.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2 /\
      ptr_val_ok cx (post_value_type cenv e) v iop G2 tn2 t2 /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e iop G2 t2) /\
      ghost_kept_at lo cenv mid sm G1 tn1 t1 G2 tn2 /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx t1 tn1 t2 tn2) ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
      (next v) (mid2,t2,G2,tn2) Q
      (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
        (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (bind (bind (eval_expr cx e) (read_result cx)) next) (mid,t1,G1,tn1) Q
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
  `eval_target_reference cx bt (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
      (INL (pv,src),mid)` by (irule append_reference_empty_gas_cut >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (expr_type e) e mid` by
    (drule_all_then mp_tac append_reference_index_ready >> simp[]) >>
  drule_all_then assume_tac append_reference_index_full >>
  ho_match_mp_tac (BETA_RULE (Q.INST
    [`R` |-> `\H ee gt q. ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s`]
    (GEN_ALL append_reference_value_bind_full))) >>
  qexists_tac `\H v ee G tn t.
    expr_post H ctx func cenv cx e mid sm sn t1 ee v iop t /\
    expr_store_bound cx (post_value_type cenv e) v iop t /\
    t.vs_current_bb = sn.cs_current_bb /\ t.vs_inst_idx = LENGTH sn.cs_current_insts /\
    alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    ghost_sites_placed ctx G t /\
    t1.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
    ptr_val_ok cx (post_value_type cenv e) v iop G tn t /\
    (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e iop G t) /\
    ghost_kept_at lo cenv mid sm G1 tn1 t1 G tn /\
    ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx t1 tn1 t tn` >>
  BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule storage_trace_frame_bind_all >>
  simp[evaluate_storage_trace_frame,storage_trace_frame_read_result]
QED

Theorem append_reference_list_trace_frame[local]:
  (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
  ci_mono sm sb /\ LIST_REL (C sm mid G0 tn0 t0) src tags /\
  t.vs_labels = t0.vs_labels /\
  (!x w. not_fresh_at sm x /\ lookup_var x t0 = SOME w ==> lookup_var x t = SOME w) /\
  (!x. not_fresh_at sm x ==> FLOOKUP G x = FLOOKUP G0 x /\ op_taint tn (Var x) = op_taint tn0 (Var x)) /\
  mid2.storage_trace = mid.storage_trace ++ delta ==>
  !ee. (?extra. ee.storage_trace = mid2.storage_trace ++ extra) ==>
    LIST_REL (C sb ee G tn t) src tags
Proof
  rpt strip_tac >> irule listTheory.LIST_REL_mono >>
  qpat_assum `LIST_REL _ src tags` (irule_at Any) >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >>
  qexistsl_tac [`G0`,`mid`,`sm`,`t0`,`tn0`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `delta ++ extra` >> simp[listTheory.APPEND_ASSOC]
QED

Theorem append_reference_mapping_tag[local]:
  (!sb ee G tn t tr slot kt vt v before child.
     extend_place cx (HashMapRef tr slot kt vt) (ValueSubscript v) before = (INL child,ee) ==>
     C sb ee G tn t (HashMapRef tr slot kt vt,ValueSubscript v) NONE) /\
  extend_place cx (HashMapRef tr slot kt vt) (ValueSubscript v) before = (INL child,ee) /\
  (?tags. LIST_REL (C sb ee G tn t) src tags /\ anc = MAP THE (FILTER IS_SOME tags)) ==>
  ?tags. LIST_REL (C sb ee G tn t) (src ++ [(HashMapRef tr slot kt vt,ValueSubscript v)]) tags /\
    anc = MAP THE (FILTER IS_SOME tags)
Proof
  strip_tac >> irule append_reference_list_snoc >>
  qexistsl_tac [`anc`,`NONE`] >> simp[] >>
  conj_tac >- (qexists_tac `tags` >> simp[]) >>
  first_x_assum irule >> metis_tac[]
QED

Theorem append_reference_mapping_join[local]:
  (!sb ee G tn t tr slot kt vt v before child.
     extend_place cx (HashMapRef tr slot kt vt) (ValueSubscript v) before = (INL child,ee) ==>
     C sb ee G tn t (HashMapRef tr slot kt vt,ValueSubscript v) NONE) /\
  gas_admissible (extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v))
    target_res_ok mid2 /\
  storage_trace_domain cx st0 mid2.storage_trace /\ mid2.gas_obs = [] /\
  ~t2.vs_halted /\ (ir:(operand # operand # data_location) list) = anc /\
  eval_operand slot t = SOME (hashmap_slot base_slot (encode_hashmap_key kt v)) /\
  op_taint tn slot = {} /\ op_prov G slot = NONE /\
  (!x. slot = Var x ==> not_fresh_at sb x) /\
  t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  s0.vs_alloca_next <= t.vs_alloca_next /\
  wb_frame cenv es mid2 sa s0 t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  (!H. valid_horizon cx st0 H mid2.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid2 t /\ storage_well_formed_on cx mid2 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid2 G tn t /\
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t2,G2,tn2) [] (OK t,G,tn)) /\
  ghost_sites_placed ctx G t /\
  ctor_immutable_kept lo accs cenv cx s0 tn0 t tn /\
  (!ee. (?extra. ee.storage_trace = mid2.storage_trace ++ extra) ==>
    ?tags. LIST_REL (C sb ee G tn t) src tags /\ anc = MAP THE (FILTER IS_SOME tags)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    (bind (extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v))
          (\child. return (child,src ++ [(HashMapRef tr base_slot kt vt,ValueSubscript v)])))
    (mid2,t2,G2,tn2)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
      (?tags. LIST_REL (C sb ee G tn t) src tags /\ ir = MAP THE (FILTER IS_SOME tags)) /\
      target_post H ctx func cenv cx es sa sb s0 ee pv vt
        (slot,SOME (slot_loc tr),SOME (value_type_place vt)) t /\
      t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv (slot,SOME (slot_loc tr),SOME (value_type_place vt)) G tn t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo accs cenv cx s0 tn0 t tn) R
Proof
  strip_tac >>
  Cases_on `extend_place cx (HashMapRef tr base_slot kt vt) (ValueSubscript v) mid2` >>
  rename1 `_ = (z,ee1)` >>
  qabbrev_tac `old = \src ee G tn t. ?tags. LIST_REL (C sb ee G tn t) src tags /\
    anc = MAP THE (FILTER IS_SOME tags) /\
    ghost_sites_placed ctx G t /\
    ctor_immutable_kept lo accs cenv cx s0 tn0 t tn` >>
  `!H child. valid_horizon cx st0 H mid2.storage_trace /\ z = INL child /\
    ee1 = mid2 with storage_trace := ee1.storage_trace /\
    (?extra. ee1.storage_trace = mid2.storage_trace ++ extra) ==> old src ee1 G tn t` by
    simp[Abbr `old`] >>
  drule_all_then assume_tac (BETA_RULE (Q.INST
    [`Q` |-> `\H. old`,`R` |-> `R`] append_mapping_reference_extend_full)) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  qpat_assum `!R. gas_outcome_full_mods F _ _ _ _ _ _ _ R`
    (qspec_then `R` (irule_at Any)) >>
  qexists_tac `R` >> simp[Abbr `old`,PULL_EXISTS] >> rpt strip_tac >>
  irule append_reference_mapping_tag >>
  conj_tac >- (qexists_tac `tags` >> simp[]) >>
  qexistsl_tac [`mid2`,`child`,`cx`] >> simp[] >> first_assum ACCEPT_TAC
QED

(* A successful fixed-array capture can be tied to the declaration rather
   than requiring the same scope entry after the RHS. *)
Theorem append_fixed_capture_declared_path[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et (Fixed cap)
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 (PlaceR (MemoryPlace id path)) v
    base_gas index_gas mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  valid_horizon cx st0 H mid2.storage_trace /\
  extend_place cx (PlaceR (MemoryPlace id path)) (ValueSubscript v) mid2 =
    (INL child,mid2) ==>
  ?ty root_ty etv i. cenv.ce_var_type id = SOME ty /\
    evaluate_type (get_tenv cx) ty = SOME root_ty /\
    subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
    v = IntV i /\ 0 <= i /\ Num i < cap
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac append_array_fixed_capture_typed >> gvs[] >>
  drule_all_then (assume_tac o CONJUNCT1)
    bodyFullTargetArraySuffixTheory.array_tail_packet_source_bounds >>
  `?ty. cenv.ce_var_type id = SOME ty` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _` mp_tac >>
     qpat_assum `lookup_scopes id mid2.scopes = SOME entry` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     simp[expr_sim_inv_mods_def,vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_scopes_consistent_def] >>
     rpt strip_tac >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  drule_all_then assume_tac assignEmptyEntryTypingTheory.assign_empty_entry_type >> metis_tac[]
QED

(* Introduce the new tag before discarding the packet: only at this cut
 * do we have the typed capture and the valid horizon together. *)
Theorem append_reference_array_join_with_declared[local]:
  array_tail_packet mods exps tops DF lo d ctx func cenv cx env bt e es et bd
    st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v base_gas index_gas
    mid1 t1 G1 tn1 mid2 t2 G2 tn2 /\
  compile_target_reference compile_expr cenv bt sa = ((rb,anc),sm) /\
  lower_value compile_expr cenv (expr_type e) e sm = (iop,sn) /\
  compile_target_reference compile_expr cenv (SubscriptTarget bt e) sa = ((r,ir),sb) /\
  target_subscript_suffix cenv e rb iop sn = (r,sb) /\
  ghost_sites_placed ctx G2 t2 /\
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
    cenv cx s0 tn0 t2 tn2 /\
  t2.vs_labels = t1.vs_labels /\ ci_mono sm sb /\
  (?tags. LIST_REL (C sm mid1 G1 tn1 t1) src tags /\ anc = MAP THE (FILTER IS_SOME tags)) /\
  (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
  (!sb ee G tn t pv v child tag et bd bt init seen iop'.
      extend_place cx pv (ValueSubscript v) ee = (INL child,ee) /\
      (case bd of
        Fixed cap => tag = NONE /\ ?i etv. v = IntV i /\ 0 <= i /\ Num i < cap /\
          ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
              lookup_scopes id ee.scopes = SOME entry /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
           (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))
      | Dynamic cap => ?bop b loc i. tag = SOME (bop,iop',loc) /\
          v = IntV i /\ 0 <= i /\ Num i < cap /\
          eval_operand bop t = SOME b /\ eval_operand iop' t = SOME (n2w (Num i)) /\
          place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
          (!x. bop = Var x \/ iop' = Var x ==> not_fresh_at sb x) /\
          local_ptrs_reserved cenv sb /\
          target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
          op_taint tn iop' = {} /\ op_prov G iop' = NONE /\
          ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id ee.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
           (?tr slot etv extra. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
              loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
              eval_base_place cx bt init = (INL pv,seen) /\
              ee.storage_trace = seen.storage_trace ++ extra /\
              Num i < w2n (lookup_storage slot (get_storage cx ee tr))))) /\
      (!id path. pv = PlaceR (MemoryPlace id path) /\ tag = NONE ==>
         ?ty root_ty etv cap i. cenv.ce_var_type id = SOME ty /\
           evaluate_type (get_tenv cx) ty = SOME root_ty /\
           subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
           v = IntV i /\ 0 <= i /\ Num i < cap) ==>
      C sb ee G tn t (pv,ValueSubscript v) tag) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
    (bind (extend_place cx pv (ValueSubscript v))
          (\child. return (child,src ++ [(pv,ValueSubscript v)]))) (mid2,t2,G2,tn2)
    (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
      (?tags. LIST_REL (C sb ee G tn t) src tags /\ ir = MAP THE (FILTER IS_SOME tags)) /\
      target_post H ctx func cenv cx es sa sb s0 ee pv vt r t /\
      t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      ghost_sites_placed ctx G t /\
      s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      target_ptr_ok cenv pv r G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e))) cenv cx s0 tn0 t tn)
    (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
      (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `Old = \src ee G tn t. ?tags. LIST_REL (C sm ee G tn t) src tags /\
    anc = MAP THE (FILTER IS_SOME tags)` >>
  qabbrev_tac `New = \src ee G tn t. ?tags. LIST_REL (C sb ee G tn t) src tags /\
    anc = MAP THE (FILTER IS_SOME tags)` >>
  `Old src mid1 G1 tn1 t1` by simp[Abbr `Old`] >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==> Old src mid1 G1 tn1 t1`
    by simp[] >>
  `!J tj u. Old src mid1 G1 tn1 t1 /\
       (?extra. mid2.storage_trace = mid1.storage_trace ++ extra) /\
       u.vs_labels = t1.vs_labels /\
       (!x w. not_fresh_at sm x /\ lookup_var x t1 = SOME w ==> lookup_var x u = SOME w) /\
       (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP G1 x /\
                            op_taint tj (Var x) = op_taint tn1 (Var x)) ==>
       New src mid2 J tj u` by
    (simp[Abbr `Old`,Abbr `New`] >> rpt gen_tac >> strip_tac >>
     irule append_reference_list_frame >> qexists_tac `C sm mid1 G1 tn1 t1` >>
     conj_tac >- (rpt gen_tac >> disch_tac >> first_x_assum irule >>
       qexistsl_tac [`G1`,`mid1`,`sm`,`t1`,`tn1`] >>
       rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (qexists_tac `extra` >> simp[]))) >>
     first_assum ACCEPT_TAC) >>
  drule_then mp_tac (BETA_RULE (Q.INST [`P` |-> `\H. Old`,`Q` |-> `\H. New`]
    (SPEC_ALL append_array_reference_extend_full))) >>
  disch_then (qspecl_then [`src`,`shadow_ctx`,`ir`,`anc`,`PG`,`Old`,`New`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind _ _) _ _ _` (irule_at Any) >>
  simp[Abbr `New`,PULL_EXISTS] >> rpt strip_tac >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
     cenv cx s0 tn0 t tn'` by (fs[ctor_immutable_kept_def] >> first_assum ACCEPT_TAC) >>
  simp[] >>
  irule append_reference_list_snoc >> qexistsl_tac [`anc`,`tag`] >>
  conj_tac >- (qexists_tac `tags` >> simp[]) >>
  reverse conj_tac >- simp[] >>
  qpat_assum `!a b c d t pv v child tag et bd bt init seen iop. _ ==> C _ _ _ _ _ _ _` irule >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      qpat_x_assum `(case bd of Fixed _ => _ | Dynamic _ => _)` mp_tac >>
      Cases_on `bd` >> simp[] >> strip_tac >>
      drule_all_then strip_assume_tac append_fixed_capture_declared_path >>
      metis_tac[]) >>
  conj_tac >- (qexists_tac `child` >> simp[]) >>
  qexistsl_tac [`bd`,`bt`,`et`,`es with gas_obs := base_gas`,`iop`,`mid1`] >>
  qpat_x_assum `(case bd of Fixed _ => _ | Dynamic _ => _)` mp_tac >>
  Cases_on `bd` >> simp[] >> metis_tac[]
QED

Theorem append_nested_reference_place_project:
  eval_target_reference cx bt st = (INL (pv,src),mid) /\
  target_post H ctx func cenv cx es sa sb s0 mid pv (Type ty) r t ==>
  ?p. pv = PlaceR p /\ get_place pv mid = (INL p,mid) /\
      eval_target_place cx bt st = (INL p,mid)
Proof
  rpt strip_tac >> drule_then strip_assume_tac append_eval_reference_project >>
  Cases_on `pv` >> fs[target_post_def,place_ptr_rel_def,get_place_def,return_def]
QED

Theorem append_reference_tuple_site[local]:
  expr_sim_inv_mods mods cenv cx env ee /\
  evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
  place_ptr_rel cenv cx t pv w loc (Type (TupleT tys)) /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id ee.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v) /\
  extend_place cx pv (ValueSubscript (IntV i)) ee = (INL child,ee) /\
  0 <= i /\ Num i < LENGTH tvs /\ target_ptr_ok cenv pv rb G tn t ==>
  ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
      lookup_scopes id ee.scopes = SOME entry /\
      subscripts_type entry.type path = SOME (TupleTV tvs)) \/
   (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))) /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?ty root_ty. cenv.ce_var_type id = SOME ty /\
       evaluate_type (get_tenv cx) ty = SOME root_ty /\
       subscripts_type root_ty path = SOME (TupleTV tvs)) /\
  target_ptr_ok cenv child rb G tn t
Proof
  strip_tac >> Cases_on `pv` >> fs[place_ptr_rel_def] >>
  rename1 `PlaceR pl` >> Cases_on `pl` >> fs[place_ptr_rel_def] >> gvs[]
  >- (fs[extend_place_def,extend_storage_place_def,check_def,vyperStateTheory.assert_def,
     ignore_bind_def,bind_def,lift_option_type_def,return_def,oEL_THM,
     bodyFullTargetDefsTheory.target_ptr_ok_def] >> gvs[]) >>
  drule_all_then assume_tac assignEmptyEntryTypingTheory.assign_empty_entry_type >> gvs[] >>
  drule_then (assume_tac o CONJUNCT1) exprSimPropsTheory.mem_path_offset_sound >>
  drule_all_then assume_tac targetSubscriptMemoryTheory.extend_place_memory_live_result >>
  Cases_on `evaluate_subscripts (TupleTV tvs) v [ValueSubscript (IntV i)]` >>
  gvs[bodyFullTargetDefsTheory.target_ptr_ok_def] >> metis_tac[]
QED

(* One reference induction for any relation with the three site rules. *)
Triviality append_reference_suffix_kept:
  ctor_immutable_kept lo accs cenv cx s0 tn0 t1 tn1 /\
  ctor_immutable_kept lo [] cenv cx t1 tn1 t2 tn2 ==>
  ctor_immutable_kept lo accs cenv cx s0 tn0 t2 tn2
Proof
  MATCH_ACCEPT_TAC (SIMP_RULE std_ss [APPEND_NIL]
    (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append))
QED

Theorem append_nested_target_reference_core_kept[local]:
    (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
    (!sb ee G tn t tr slot kt vt v before child.
      extend_place cx (HashMapRef tr slot kt vt) (ValueSubscript v) before = (INL child,ee) ==>
      C sb ee G tn t (HashMapRef tr slot kt vt,ValueSubscript v) NONE) /\
    (!sb ee G tn t pv v child tag et bd bt init seen iop'.
      extend_place cx pv (ValueSubscript v) ee = (INL child,ee) /\
      (case bd of
        Fixed cap => tag = NONE /\ ?i etv. v = IntV i /\ 0 <= i /\ Num i < cap /\
          ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
              lookup_scopes id ee.scopes = SOME entry /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
           (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))
      | Dynamic cap => ?bop b loc i. tag = SOME (bop,iop',loc) /\
          v = IntV i /\ 0 <= i /\ Num i < cap /\
          eval_operand bop t = SOME b /\ eval_operand iop' t = SOME (n2w (Num i)) /\
          place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
          (!x. bop = Var x \/ iop' = Var x ==> not_fresh_at sb x) /\
          local_ptrs_reserved cenv sb /\
          target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
          op_taint tn iop' = {} /\ op_prov G iop' = NONE /\
          ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id ee.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
           (?tr slot etv extra. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
              loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
              eval_base_place cx bt init = (INL pv,seen) /\
              ee.storage_trace = seen.storage_trace ++ extra /\
              Num i < w2n (lookup_storage slot (get_storage cx ee tr))))) /\
      (!id path. pv = PlaceR (MemoryPlace id path) /\ tag = NONE ==>
         ?ty root_ty etv cap i. cenv.ce_var_type id = SOME ty /\
           evaluate_type (get_tenv cx) ty = SOME root_ty /\
           subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
           v = IntV i /\ 0 <= i /\ Num i < cap) ==>
      C sb ee G tn t (pv,ValueSubscript v) tag) /\
    (!sb ee G tn t pv i child tvs.
      extend_place cx pv (ValueSubscript (IntV i)) ee = (INL child,ee) /\
      0 <= i /\ Num i < LENGTH tvs /\
      ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
        lookup_scopes id ee.scopes = SOME entry /\
        subscripts_type entry.type path = SOME (TupleTV tvs)) \/
       (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))) /\
      (!id path. pv = PlaceR (MemoryPlace id path) ==>
         ?ty root_ty. cenv.ce_var_type id = SOME ty /\
           evaluate_type (get_tenv cx) ty = SOME root_ty /\
           subscripts_type root_ty path = SOME (TupleTV tvs)) ==>
      C sb ee G tn t (pv,ValueSubscript (IntV i)) NONE) ==>
    (!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt
        sa sb shadow_sa shadow_sb r ir s0 G0 tn0.
      contract_inv cenv.ce_modules exps ctx cenv cx /\
      module_body_inv cenv.ce_modules cenv.ce_module tops cenv cx /\
      shadow_body_inv_mods cenv.ce_modules exps ctx shadow_ctx /\
      body_base_target_full_ok_mods cenv.ce_modules exps cx bt /\
      body_const_cells_agree cenv.ce_modules cx env es /\
      target_pre_mods cenv.ce_modules cenv cx env bt es /\
      type_place_target env bt = SOME vt /\
      compile_target_reference compile_expr cenv bt sa = ((r,ir),sb) /\
      compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
        (gas_shadow_target bt) shadow_sa = (r,shadow_sb) /\
      gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
      gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
      gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
      MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
      fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
      local_ptrs_reserved cenv sa /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      gas_admissible (eval_target_reference cx bt)
        (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
      return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
      ghost_sites_placed ctx G0 s0 /\
      (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
      (!H. valid_horizon cx st0 H es.storage_trace ==>
        stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
        ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
      s0.vs_current_bb = sa.cs_current_bb /\ s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
        (eval_target_reference cx bt) (es,s0,G0,tn0)
        (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
          (?tags. LIST_REL (C sb ee G tn t) src tags /\ ir = MAP THE (FILTER IS_SOME tags)) /\
          target_post H ctx func cenv cx es sa sb s0 ee pv vt r t /\
          t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
          alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
          ghost_sites_placed ctx G t /\
          s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
          target_ptr_ok cenv pv r G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
          ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt)) cenv cx s0 tn0 t tn)
        (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
          (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> irule append_reference_root_join >> simp[] >>
      conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`env`,`cenv.ce_modules`,`shadow_func`,`shadow_sa`,`shadow_sb`] >>
      simp[] >> irule bodyFullTargetRootsTheory.target_name_sim_full >>
      qexists_tac `cenv.ce_modules` >> simp[])
  >- (rpt gen_tac >> strip_tac >> PairCases_on `nsid` >> irule append_reference_root_join >> simp[] >>
      conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`env`,`cenv.ce_modules`,`shadow_func`,`shadow_sa`,`shadow_sb`] >>
      simp[] >> irule bodyFullTargetRootsTheory.target_toplevel_sim_full >>
      qexists_tac `cenv.ce_modules` >> simp[])
  >- suspend "subscript" >> suspend "attribute"
QED

Resume append_nested_target_reference_core_kept[subscript]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `body_base_target_full_ok_mods cenv.ce_modules exps cx bt` by
    fs[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
  `target_pre_mods cenv.ce_modules cenv cx env bt es` by
    metis_tac[targetPlaceSimTheory.target_pre_mods_sub] >>
  `?bvt. type_place_target env bt = SOME bvt` by
    metis_tac[append_reference_subscript_type] >>
  `gas_admissible (eval_target_reference cx bt)
     (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es` by
    (drule (CONJUNCT1 append_reference_child_gas) >> simp[]) >>
  Cases_on `compile_target_reference compile_expr cenv bt sa` >> PairCases_on `q` >>
  rename1 `compile_target_reference _ _ bt sa = ((rb,anc),sm)` >>
  drule_all_then strip_assume_tac append_reference_subscript_codes >>
  `sa.cs_next_var <= sm.cs_next_var` by fs[ci_mono_def] >>
  qpat_x_assum `!DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _` (mp_tac) >>
  disch_then (qspecl_then [`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,`func`,`shadow_func`,
    `env`,`es`,`st0`,`bvt`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`rb`,`anc`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  pure_once_rewrite_tac[evaluate_def] >>
  ho_match_mp_tac (BETA_RULE (Q.INST
    [`R` |-> `\H ee gt q. ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s`]
    (GEN_ALL append_reference_child_bind_ready))) >>
  qexists_tac `\H pv src ee G tn t.
    (?tags. LIST_REL (C sm ee G tn t) src tags /\ anc = MAP THE (FILTER IS_SOME tags)) /\
    target_post H ctx func cenv cx es sa sm s0 ee pv bvt rb t /\
    t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
    alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    ghost_sites_placed ctx G t /\
    s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
    target_ptr_ok cenv pv rb G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
    ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt)) cenv cx s0 tn0 t tn` >>
  BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qx_gen_tac `ref` >> PairCases_on `ref` >> simp[] >>
    rpt (irule storage_trace_frame_bind_all >>
         simp[evaluate_storage_trace_frame,storage_trace_frame_read_result,
              storage_trace_frame_extend_place,storage_trace_frame_return] >> rpt gen_tac)) >>
  qx_genl_tac [`marks`,`pv`,`src`,`mid1`,`G1`,`tn1`,`t1`] >> strip_tac >> simp[] >>
  pure_rewrite_tac[GSYM bind_assoc] >>
  qabbrev_tac `bs = gas_explicit marks s0.vs_gas_readings` >>
  `eval_target_reference cx bt (es with gas_obs := bs) = (INL (pv,src),mid1)` by
    (irule append_reference_empty_gas_cut >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid1.storage_trace) mid1.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> (?tags. _) /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) marks (OK t1,G1,tn1) /\
      target_post H ctx func cenv cx es sa sm s0 mid1 pv bvt rb t1 /\
      ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  qpat_assum `type_place_target _ (SubscriptTarget _ _) = _`
    (strip_assume_tac o MATCH_MP append_reference_subscript_type)
  >- suspend "array" >- suspend "mapping" >> suspend "tuple"
QED

Resume append_nested_target_reference_core_kept[array]:
  `bvt = Type (ArrayT et bd)` by metis_tac[optionTheory.SOME_11] >>
      qpat_x_assum `bvt = _` SUBST_ALL_TAC >>
      drule_then strip_assume_tac append_reference_array_descriptor >>
      `SND (SND rb) = SOME (ValPT (ArrayT et bd))` by
        (qpat_assum `rb = _` (once_rewrite_tac o single) >> simp[]) >>
      qpat_x_assum `(case SND (SND rb) of NONE => _ | SOME _ => _) ==> _` mp_tac >>
      simp[] >> strip_tac >>
      drule_all_then strip_assume_tac append_target_array_capture_code >>
      irule append_reference_index_join >>
      rpt conj_tac >> ASSUM_LIST (PURE_REWRITE_TAC o map EQT_INTRO)
      >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
          simp[storage_trace_frame_extend_place,storage_trace_frame_return])
      >- (qexists_tac `tops` >> simp[]) >>
      qpat_assum `lower_value _ cenv _ _ sm = _` (irule_at Any) >>
      qpat_assum `lower_value _ (gas_shadow_env T cenv) _ _ shadow_sm = _` (irule_at Any) >>
      qpat_assum `gas_shadow_function func shadow_func` (irule_at Any) >>
      qpat_assum `type_place_target env bt = SOME (Type (ArrayT _ _))` (irule_at Any) >>
      qpat_assum `contract_inv _ exps ctx cenv cx` (irule_at Any) >>
      qpat_assum `return_buf_frame d cenv sa s0` (irule_at Any) >>
      qpat_assum `gas_admissible (eval_target_reference cx (SubscriptTarget bt e)) _ es`
        (irule_at Any) >>
      qexistsl_tac [`tn0`,`src`,`rb`,`pv`,`marks`,`G0`] >>
      BETA_TAC >> rpt conj_tac >> ASSUM_LIST (PURE_REWRITE_TAC o map EQT_INTRO)
      >- (qx_genl_tac [`marks2`,`v`,`mid2`,`G2`,`tn2`,`t2`] >> strip_tac >>
          qabbrev_tac `igs = gas_explicit marks2 t1.vs_gas_readings` >>
          `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) mid2.storage_trace` by
            fs[storage_trace_domain_def] >>
          qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
            (qspec_then `storage_trace_horizon mid2.storage_trace` (drule_then strip_assume_tac)) >>
          `array_tail_packet cenv.ce_modules exps tops DF lo d ctx func cenv cx env bt e es et bd
            st0 vt sa sm sn sb rb iop r s0 G0 tn0 pv v bs igs
            mid1 t1 G1 tn1 mid2 t2 G2 tn2` by
            (irule append_array_reference_packet >> rpt conj_tac >> ASSUM_LIST (PURE_REWRITE_TAC o map EQT_INTRO)
             >- (qexists_tac `src` >> first_assum ACCEPT_TAC)
             >- (rpt strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> (?tags. _) /\ _`
                   (drule_then strip_assume_tac) >> simp[])
             >- (rpt strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
                   (drule_then strip_assume_tac) >> simp[])
             >- (qexists_tac `anc` >> first_assum ACCEPT_TAC) >> qexists_tac `ir` >> simp[]) >>
          `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
              cenv cx s0 tn0 t2 tn2` by
            (irule bodyFullTargetSubscriptTheory.target_subscript_ctor_immutable_kept >> qexistsl_tac [`t1`,`tn1`] >> simp[]) >>
          irule append_reference_array_join_with_declared >>
          rpt conj_tac >> ASSUM_LIST (PURE_REWRITE_TAC o map EQT_INTRO) >>
          qhdtm_assum `array_tail_packet` (irule_at Any) >>
          qpat_assum `compile_target_reference _ _ bt sa = ((rb,anc),sm)` (irule_at Any) >>
          rpt conj_tac >> ASSUM_LIST (PURE_REWRITE_TAC o map EQT_INTRO) >>
          simp_tac bool_ss [AND_CLAUSES] >>
          qpat_assum `?tags. LIST_REL (C sm mid1 G1 tn1 t1) src tags /\ _` ACCEPT_TAC) >>
      simp[Abbr `bs`]
QED

Resume append_nested_target_reference_core_kept[mapping]:
  `bvt = HashMapT kt mt` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bvt = _` SUBST_ALL_TAC >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env mid1` by
    (drule_then strip_assume_tac append_eval_reference_project >>
     irule targetLocalLiveTheory.eval_base_place_mods_inv >>
     qexistsl_tac [`INL pv`,`es with gas_obs := bs`,`bt`] >>
     fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def,
        exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func cenv cx es s0` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 mid1 pv (HashMapT kt mt) rb t1 /\
     target_ptr_ok cenv pv rb G1 tn1 t1 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
     ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1` by
    (rpt strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> (?tags. _) /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  Cases_on `is_bytestring_type kt /\ ?h. bytestring_literal_hash e = SOME h`
  >- (fs[] >>
      drule_all_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] strip_assume_tac)
        append_mapping_reference_literal_run >>
      `bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := []) =
        (INL v,mid1 with gas_obs := [])` by simp[] >>
      drule_all_then (fn th => pure_once_rewrite_tac[th]) append_reference_literal_bind >>
      qpat_x_assum `pv = HashMapRef _ _ _ _` SUBST_ALL_TAC >>
      qpat_x_assum `r = (_,_,_)` SUBST_ALL_TAC >> qpat_x_assum `vt = mt` SUBST_ALL_TAC >>
      `gas_admissible (extend_place cx (HashMapRef tr base_slot kt mt) (ValueSubscript v))
        target_res_ok mid1` by
        (irule append_reference_extend_admissible >>
         qpat_assum `gas_admissible (eval_target_reference cx (SubscriptTarget bt e)) _ es`
           (irule_at Any) >>
         qexistsl_tac [`src`,`mid1`,`[]`,`bs`] >> simp[]) >>
      `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
         cenv cx s0 tn0 t1 tn1` by
        (irule bodyFullTargetSubscriptTheory.target_subscript_ctor_immutable_kept >> qexistsl_tac [`t1`,`tn1`] >> simp[ctor_immutable_kept_def]) >>
      `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
         cenv cx s0 tn0 t tn` by
        (irule append_reference_suffix_kept >> qexistsl_tac [`t1`,`tn1`] >> simp[]) >>
      `ghost_sites_placed ctx G t` by
        (qpat_assum `ghost_sites_placed ctx G1 t1 ==> _` irule >> first_assum ACCEPT_TAC) >>
      BETA_TAC >> irule append_reference_mapping_join >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qexistsl_tac [`G`,`anc`,`t`,`tn`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> strip_tac >> qexists_tac `tags` >> simp[] >>
      irule (SIMP_RULE std_ss [listTheory.APPEND_NIL]
        (Q.INST [`mid2` |-> `mid`,`delta` |-> `[]`] append_reference_list_trace_frame)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`G1`,`mid1`,`sm`,`t1`,`tn1`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qexists_tac `extra` >> simp[]) >>
      rpt strip_tac >> qpat_assum `!x. not_fresh_at sm x ==> _`
        (drule_then strip_assume_tac) >> simp[]) >>
  `is_bytestring_type kt ==> bytestring_literal_hash e = NONE` by
    (Cases_on `bytestring_literal_hash e` >> fs[]) >>
  `SND (SND rb) = SOME (MapPT kt mt)` by
    (qpat_x_assum `target_post _ _ _ _ _ _ _ _ _ _ _ (HashMapT _ _) _ _` mp_tac >>
     pure_rewrite_tac[target_post_def,value_type_place_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `(case SND (SND rb) of NONE => _ | SOME _ => _) ==> _` mp_tac >>
  simp[] >> (impl_tac >- metis_tac[]) >> strip_tac >>
  irule append_reference_index_join >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_extend_place,storage_trace_frame_return])
  >- (qexists_tac `tops` >> simp[]) >>
  qpat_assum `lower_value _ cenv _ _ sm = _` (irule_at Any) >>
  qpat_assum `lower_value _ (gas_shadow_env T cenv) _ _ shadow_sm = _` (irule_at Any) >>
  qpat_assum `gas_shadow_function func shadow_func` (irule_at Any) >>
  qpat_assum `type_place_target env bt = SOME (HashMapT _ _)` (irule_at Any) >>
  qpat_assum `contract_inv _ exps ctx cenv cx` (irule_at Any) >>
  qpat_assum `return_buf_frame d cenv sa s0` (irule_at Any) >>
  qpat_assum `gas_admissible (eval_target_reference cx (SubscriptTarget bt e)) _ es`
    (irule_at Any) >>
  qexistsl_tac [`tn0`,`src`,`rb`,`pv`,`marks`,`G0`] >>
  BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qx_genl_tac [`marks2`,`v`,`mid2`,`G2`,`tn2`,`t2`] >> strip_tac >>
      qabbrev_tac `igs = gas_explicit marks2 t1.vs_gas_readings` >>
      `valid_horizon cx st0 (storage_trace_horizon mid2.storage_trace) mid2.storage_trace` by
        fs[storage_trace_domain_def] >>
      qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
        (qspec_then `storage_trace_horizon mid2.storage_trace` (drule_then strip_assume_tac)) >>
      `bind (eval_expr cx e) (read_result cx) (mid1 with gas_obs := igs) = (INL v,mid2)` by
        (irule append_reference_empty_gas_cut >> simp[]) >>
      `!H. valid_horizon cx st0 H mid1.storage_trace ==>
         target_post H ctx func cenv cx es sa sm s0 mid1 pv (HashMapT kt mt) rb t1 /\
         target_ptr_ok cenv pv rb G1 tn1 t1 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
        (rpt strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> (?tags. _) /\ _`
           (drule_then strip_assume_tac) >> simp[]) >>
      `!H. valid_horizon cx st0 H mid2.storage_trace ==>
         expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 /\
         expr_store_bound cx (post_value_type cenv e) v iop t2 /\
         ghost_inv_at (DF H) lo d cenv cx mid2 G2 tn2 t2 /\
         ptr_val_ok cx (post_value_type cenv e) v iop G2 tn2 t2 /\
         (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e iop G2 t2) /\
         ghost_kept_at lo cenv mid1 sm G1 tn1 t1 G2 tn2` by
        (rpt strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid2.storage_trace ==> _`
           (drule_then strip_assume_tac) >> simp[]) >>
      drule_all_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] strip_assume_tac)
        append_mapping_reference_key_run >>
      qpat_x_assum `pv = HashMapRef _ _ _ _` SUBST_ALL_TAC >>
      qpat_x_assum `r = (_,_,_)` SUBST_ALL_TAC >> qpat_x_assum `vt = mt` SUBST_ALL_TAC >>
      `gas_admissible (extend_place cx (HashMapRef tr base_slot kt mt) (ValueSubscript v))
        target_res_ok mid2` by
        (irule append_reference_extend_admissible >>
         qpat_assum `gas_admissible (eval_target_reference cx (SubscriptTarget bt e)) _ es`
           (irule_at Any) >>
         qexistsl_tac [`src`,`mid1`,`igs`,`bs`] >> simp[]) >>
      `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
              cenv cx s0 tn0 t2 tn2` by
            (irule bodyFullTargetSubscriptTheory.target_subscript_ctor_immutable_kept >> qexistsl_tac [`t1`,`tn1`] >> simp[]) >>
      `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
        cenv cx s0 tn0 t tn` by
        (irule append_reference_suffix_kept >> qexistsl_tac [`t2`,`tn2`] >> simp[]) >>
      `ghost_sites_placed ctx G t` by
        (qpat_assum `ghost_sites_placed ctx G2 t2 ==> _` irule >> first_assum ACCEPT_TAC) >>
      irule append_reference_mapping_join >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qexistsl_tac [`G`,`anc`,`t`,`tn`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> disch_tac >>
      qpat_assum `?tags. LIST_REL (C sm mid1 G1 tn1 t1) src tags /\ _` strip_assume_tac >>
      qexists_tac `tags` >> simp[] >>
      irule append_reference_list_trace_frame >>
      qpat_assum `mid2.storage_trace = mid1.storage_trace ++ extra` (irule_at Any) >>
      qpat_assum `LIST_REL (C sm mid1 G1 tn1 t1) src tags` (irule_at Any) >>
      qpat_assum `?extra. ee.storage_trace = _ ++ extra` strip_assume_tac >>
      qexists_tac `extra'` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[Abbr `bs`]
QED

Resume append_nested_target_reference_core_kept[tuple]:
  `bvt = Type (TupleT tys)` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bvt = _` SUBST_ALL_TAC >>
  qpat_assum `type_place_target _ (SubscriptTarget _ _) = _`
    (strip_assume_tac o REWRITE_RULE [vyperTypeEnvTheory.type_place_target_SubscriptTarget]) >>
  gvs[] >>
  drule targetSubscriptSplitTheory.target_subscript_tuple_literal >>
  disch_then (qspec_then `cx` strip_assume_tac) >> gvs[] >>
  qpat_assum `!es. bind (eval_expr cx e) (read_result cx) es = _`
    (fn th =>
      `bind (bind (eval_expr cx e) (read_result cx)) next = next (IntV n)` by
        simp[FUN_EQ_THM,Once bind_def,th]) >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  drule_then strip_assume_tac append_eval_reference_project >>
  `target_pre_mods cenv.ce_modules cenv cx env bt (es with gas_obs := bs)` by
    fs[targetPlaceSimTheory.target_pre_mods_def] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env mid1` by
    (irule targetLocalLiveTheory.eval_base_place_mods_inv >>
     qexistsl_tac [`INL pv`,`es with gas_obs := bs`,`bt`] >>
     fs[targetPlaceSimTheory.target_pre_mods_def,targetPlaceSimTheory.target_indices_pre_mods_def]) >>
  `!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id mid1.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v` by
    (rpt strip_tac >> gvs[] >>
     drule stmtSimForArrayFrameTheory.eval_base_place_memory_root >>
     rewrite_tac[exprSimPopNestedLocalHandoffTheory.place_access_target_root] >> strip_tac >>
     drule_all_then strip_assume_tac targetLocalLiveTheory.local_base_place_live_mods >> gvs[]) >>
  `well_formed_vtype (get_tenv cx) (Type (TupleT tys))` by
    (drule_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
     drule_then assume_tac vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv >>
     drule_all vyperTypeEvalProofsTheory.type_place_target_well_formed_vtype_stmt >>
     simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then strip_assume_tac)) >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [target_post_def]) >>
  drule_all_then strip_assume_tac targetSubscriptSplitTheory.target_subscript_tuple_place_step_mods >>
  qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
  simp[Once compile_target_reference_def,exprLoweringTheory.value_type_place_def,
       comp_bind_def,comp_return_def,LET_THM,compile_tuple_subscript_def,oEL_THM] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  suspend "tuple_add"
QED

Resume append_nested_target_reference_core_kept[tuple_add]:
  qmatch_asmsub_abbrev_tac `emit_op ADD [FST rb; Lit (n2w off)] sm` >>
  rename1 `emit_op ADD _ sm = (dst,sb)` >>
  `op_taint tn1 (FST rb) = {}` by fs[bodyFullTargetDefsTheory.target_ptr_ok_def] >>
  `allocas_from lo t1` by
    (qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `storage_trace_horizon mid1.storage_trace` (drule_then strip_assume_tac)) >>
     qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o cj 7 o REWRITE_RULE [ghost_inv_at_def])) >>
  `?tvs. evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
         LENGTH tvs = LENGTH tys` by
    (qpat_x_assum `well_formed_vtype _ _` mp_tac >>
     simp[well_formed_vtype_def,well_formed_type_def,optionTheory.IS_SOME_EXISTS] >> strip_tac >>
     drule vyperTypeValuesTheory.evaluate_type_TupleT_cases >> strip_tac >> gvs[] >>
     drule listTheory.LIST_REL_LENGTH >> simp[]) >>
  `Num n < LENGTH tvs` by simp[] >>
  drule_all_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) append_reference_tuple_site >>
  `!H. valid_horizon cx st0 H mid1.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 mid1 pv (Type (TupleT tys)) rb t1 /\
     ghost_inv_at (DF H) lo d cenv cx mid1 G1 tn1 t1 /\
     target_ptr_ok cenv pv' rb G1 tn1 t1 /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
    (rpt strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid1.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  qspec_then `pv'` (drule_all_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac))
    append_attribute_suffix_capture_full >>
  disch_then (qx_choose_then `u` (qx_choose_then `J` (qx_choose_then `tj`
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  suspend "tuple_finish"
QED

Resume append_nested_target_reference_core_kept[tuple_finish]:
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qabbrev_tac `sel = ValueSubscript (IntV n)` >>
  qexistsl_tac [`J`,`mid1`,`INL (pv',src ++ [(pv,sel)])`,`u`,`tj`] >>
  conj_tac
  >- simp[Abbr `sel`,bind_def,return_def,targetSubscriptSplitTheory.target_subscript_extend_gas_obs] >>
  `mid1 with gas_obs := [] = mid1` by simp[evaluation_state_component_equality] >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ [] _ /\ _`
    (drule_then strip_assume_tac) >> fs[exprLoweringTheory.value_type_place_def] >>
  `LIST_REL (C sb mid1 J tj u) src tags` by
    (irule (SIMP_RULE std_ss [listTheory.APPEND_NIL]
        (Q.INST [`mid2` |-> `mid`,`delta` |-> `[]`] append_reference_list_trace_frame)) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`G1`,`mid1`,`sm`,`t1`,`tn1`] >> simp[]) >>
  `C sb mid1 J tj u (pv,sel) NONE` by
    (simp[Abbr `sel`] >>
     qpat_assum `!a b c d t pv i child tvs. _ ==> C a b c d t (pv,ValueSubscript (IntV i)) NONE`
       (qspecl_then [`sb`,`mid1`,`J`,`tj`,`u`,`pv`,`n`,`pv'`,`tvs`] mp_tac) >>
     simp[]) >>
  `ctor_immutable_kept lo
      (expr_accesses cenv.ce_modules (target_to_expr (SubscriptTarget bt e)))
      cenv cx s0 tn0 u tj` by
    (irule bodyFullTargetSubscriptTheory.target_subscript_ctor_immutable_kept >>
     qexistsl_tac [`t1`,`tn1`] >> conj_tac
     >- simp[ctor_immutable_kept_def] >>
     first_assum ACCEPT_TAC) >>
  simp[] >> qexists_tac `tags ++ [NONE]` >>
  gvs[rich_listTheory.FILTER_APPEND,listTheory.MAP_APPEND,listTheory.LIST_REL_APPEND_suff]
QED

Resume append_nested_target_reference_core_kept[attribute]:
  qx_genl_tac [`bt`,`fld`] >> strip_tac >> rpt gen_tac >> strip_tac >>
  `body_base_target_full_ok_mods cenv.ce_modules exps cx bt` by
    fs[bodyFullPredsModsTheory.body_base_target_full_ok_mods_def] >>
  `target_pre_mods cenv.ce_modules cenv cx env bt es` by
    metis_tac[targetPlaceSimTheory.target_pre_mods_sub] >>
  `gas_admissible (eval_target_reference cx bt)
     (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es` by
    (drule (CONJUNCT2 append_reference_child_gas) >> simp[]) >>
  qpat_x_assum `type_place_target env (AttributeTarget bt fld) = SOME vt`
    (strip_assume_tac o REWRITE_RULE [vyperTypeEnvTheory.type_place_target_AttributeTarget]) >>
  qpat_x_assum `vt = Type _` SUBST_ALL_TAC >>
  Cases_on `compile_target_reference compile_expr cenv bt sa` >> PairCases_on `q` >>
  rename1 `compile_target_reference _ _ bt sa = ((rb,anc),sm)` >>
  drule_all_then strip_assume_tac append_reference_attribute_code >>
  drule_all_then strip_assume_tac append_reference_child_shadow >>
  drule_all_then assume_tac append_reference_attribute_shadow_code >>
  drule_all_then strip_assume_tac append_reference_compile_prefix >>
  `sa.cs_next_var <= sm.cs_next_var` by fs[ci_mono_def] >>
  qpat_x_assum `!DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _` mp_tac >>
  disch_then (qspecl_then [`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,`func`,`shadow_func`,
    `env`,`es`,`st0`,`Type tgt_ty`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`rb`,`anc`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  irule append_reference_attribute_join >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qhdtm_assum `gas_outcome_full_mods` (irule_at Any) >>
  qpat_assum `attribute_type env.type_defs tgt_ty fld = _` (irule_at Any) >>
  qpat_assum `compile_target_reference compile_expr cenv bt sa = _` (irule_at Any) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise append_nested_target_reference_core_kept[local]

(* Declaration evidence is independent of the current source and machine
 * states. Keep it alongside the observations on the very same tags. *)
Theorem append_nested_target_reference_declared_full_kept:
  !cenv cx. ?C.
    C = (\sb ee G tn t site tag.
      ?pv v before after child extra.
        site = (pv,ValueSubscript v) /\
        extend_place cx pv (ValueSubscript v) before = (INL child,after) /\
        ee.storage_trace = after.storage_trace ++ extra /\
        case tag of
          NONE =>
            (?tr slot kt vt. pv = HashMapRef tr slot kt vt) \/
            (?i etv cap. v = IntV i /\ 0 <= i /\ Num i < cap /\
              ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
                lookup_scopes id before.scopes = SOME entry /\
                subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
               (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))) \/
            (?i tvs. v = IntV i /\ 0 <= i /\ Num i < LENGTH tvs /\
              ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
                lookup_scopes id before.scopes = SOME entry /\
                subscripts_type entry.type path = SOME (TupleTV tvs)) \/
               (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))))
        | SOME (bop,iop,loc) =>
          ?et cap i b. v = IntV i /\ 0 <= i /\ Num i < cap /\
            eval_operand bop t = SOME b /\ eval_operand iop t = SOME (n2w (Num i)) /\
            place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
            (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
            local_ptrs_reserved cenv sb /\
            target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
            op_taint tn iop = {} /\ op_prov G iop = NONE /\
            ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id before.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
             (?tr slot etv bt init seen hist.
               pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
               loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
               eval_base_place cx bt init = (INL pv,seen) /\
               before.storage_trace = seen.storage_trace ++ hist /\
               Num i < w2n (lookup_storage slot (get_storage cx before tr))))) /\
    (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
    (!bt H ctx func es sa sb s0 st mid pv src ty r t.
      eval_target_reference cx bt st = (INL (pv,src),mid) /\
      target_post H ctx func cenv cx es sa sb s0 mid pv (Type ty) r t ==>
      ?p. pv = PlaceR p /\ get_place pv mid = (INL p,mid) /\
          eval_target_place cx bt st = (INL p,mid)) /\
    (!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt
        sa sb shadow_sa shadow_sb r ir s0 G0 tn0.
      contract_inv cenv.ce_modules exps ctx cenv cx /\
      module_body_inv cenv.ce_modules cenv.ce_module tops cenv cx /\
      shadow_body_inv_mods cenv.ce_modules exps ctx shadow_ctx /\
      body_base_target_full_ok_mods cenv.ce_modules exps cx bt /\
      body_const_cells_agree cenv.ce_modules cx env es /\
      target_pre_mods cenv.ce_modules cenv cx env bt es /\
      type_place_target env bt = SOME vt /\
      compile_target_reference compile_expr cenv bt sa = ((r,ir),sb) /\
      compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
        (gas_shadow_target bt) shadow_sa = (r,shadow_sb) /\
      gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
      gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
      gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
      MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
      fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
      local_ptrs_reserved cenv sa /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      gas_admissible (eval_target_reference cx bt)
        (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
      return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
      ghost_sites_placed ctx G0 s0 /\
      (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
      (!H. valid_horizon cx st0 H es.storage_trace ==>
        stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
        ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
      s0.vs_current_bb = sa.cs_current_bb /\ s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
        (eval_target_reference cx bt) (es,s0,G0,tn0)
        (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
          (?tags. LIST_REL (\site tag. C sb ee G tn t site tag /\
            (!id path sel. site = (PlaceR (MemoryPlace id path),sel) /\ tag = NONE ==>
              ?ty root_ty i. cenv.ce_var_type id = SOME ty /\
                evaluate_type (get_tenv cx) ty = SOME root_ty /\
                sel = ValueSubscript (IntV i) /\ 0 <= i /\
                ((?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
                             Num i < cap) \/
                 (?tvs. subscripts_type root_ty path = SOME (TupleTV tvs) /\
                        Num i < LENGTH tvs)))) src tags /\
            ir = MAP THE (FILTER IS_SOME tags)) /\
          target_post H ctx func cenv cx es sa sb s0 ee pv vt r t /\
          t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
          alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
          ghost_sites_placed ctx G t /\
          s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
          target_ptr_ok cenv pv r G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
          ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr bt)) cenv cx s0 tn0 t tn)
        (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
          (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s)))
Proof
  rpt gen_tac >> qspecl_then [`cenv`,`cx`] strip_assume_tac append_reference_capture_model >>
  qexists_tac `C` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `C = _` kall_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (rpt strip_tac >> drule_all_then ACCEPT_TAC append_nested_reference_place_project) >>
  match_mp_tac (BETA_RULE (Q.INST
    [`C` |-> `\sb ee G tn t site tag. C sb ee G tn t site tag /\
      (!id path sel. site = (PlaceR (MemoryPlace id path),sel) /\ tag = NONE ==>
        ?ty root_ty i. cenv.ce_var_type id = SOME ty /\
          evaluate_type (get_tenv cx) ty = SOME root_ty /\
          sel = ValueSubscript (IntV i) /\ 0 <= i /\
          ((?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
                       Num i < cap) \/
           (?tvs. subscripts_type root_ty path = SOME (TupleTV tvs) /\
                  Num i < LENGTH tvs)))`]
    append_nested_target_reference_core_kept)) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      conj_tac >- (qpat_assum `!a b c d G tn t J tj u site tag. _ ==> C _ _ _ _ _ _ _` irule >>
                   qpat_assum `C sa mid G tn t site tag` (irule_at Any) >>
                   simp[]) >>
      first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt gen_tac >> simp[] >> disch_tac >>
      qpat_assum `!sb ee G tn t tr slot kt vt v before child. _ ==> C _ _ _ _ _ _ _` irule >>
      qexistsl_tac [`before`,`child`] >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      conj_tac
      >- (qpat_assum `!a b c d t pv v child tag et bd bt init seen iop. _ ==> C _ _ _ _ _ _ _` irule >>
          conj_tac >- (qexists_tac `child` >> simp[]) >>
          qpat_assum `(case _ of Fixed _ => _ | Dynamic _ => _)` (irule_at Any)) >>
      simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- (qpat_assum `!a b c d t pv i child tvs. _ ==> C a b c d t (pv,ValueSubscript (IntV i)) NONE`
        (qspecl_then [`sb`,`ee`,`G`,`tn`,`t`,`pv`,`i`,`child`,`tvs`] mp_tac) >> simp[]) >>
  simp[] >> metis_tac[]
QED

Theorem append_nested_target_reference_declared_full:
  !cenv cx. ?C.
    C = (\sb ee G tn t site tag.
      ?pv v before after child extra.
        site = (pv,ValueSubscript v) /\
        extend_place cx pv (ValueSubscript v) before = (INL child,after) /\
        ee.storage_trace = after.storage_trace ++ extra /\
        case tag of
          NONE =>
            (?tr slot kt vt. pv = HashMapRef tr slot kt vt) \/
            (?i etv cap. v = IntV i /\ 0 <= i /\ Num i < cap /\
              ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
                lookup_scopes id before.scopes = SOME entry /\
                subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
               (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))) \/
            (?i tvs. v = IntV i /\ 0 <= i /\ Num i < LENGTH tvs /\
              ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
                lookup_scopes id before.scopes = SOME entry /\
                subscripts_type entry.type path = SOME (TupleTV tvs)) \/
               (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))))
        | SOME (bop,iop,loc) =>
          ?et cap i b. v = IntV i /\ 0 <= i /\ Num i < cap /\
            eval_operand bop t = SOME b /\ eval_operand iop t = SOME (n2w (Num i)) /\
            place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
            (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
            local_ptrs_reserved cenv sb /\
            target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
            op_taint tn iop = {} /\ op_prov G iop = NONE /\
            ((?id path entry etv vs.
              pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
              lookup_scopes id before.scopes = SOME entry /\
              evaluate_type (get_tenv cx) et = SOME etv /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
              evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
              Num i < LENGTH vs) \/
             (?tr slot etv bt init seen hist.
               pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
               loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
               eval_base_place cx bt init = (INL pv,seen) /\
               before.storage_trace = seen.storage_trace ++ hist /\
               Num i < w2n (lookup_storage slot (get_storage cx before tr))))) /\
    (!sa sb mid ee G tn t J tj u site tag.
      ci_mono sa sb /\ C sa mid G tn t site tag /\
      (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
      u.vs_labels = t.vs_labels /\
      (!x w. not_fresh_at sa x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
      (!x. not_fresh_at sa x ==> FLOOKUP J x = FLOOKUP G x /\
          op_taint tj (Var x) = op_taint tn (Var x)) ==>
      C sb ee J tj u site tag) /\
    (!bt H ctx func es sa sb s0 st mid pv src ty r t.
      eval_target_reference cx bt st = (INL (pv,src),mid) /\
      target_post H ctx func cenv cx es sa sb s0 mid pv (Type ty) r t ==>
      ?p. pv = PlaceR p /\ get_place pv mid = (INL p,mid) /\
          eval_target_place cx bt st = (INL p,mid)) /\
    (!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt
        sa sb shadow_sa shadow_sb r ir s0 G0 tn0.
      contract_inv cenv.ce_modules exps ctx cenv cx /\
      module_body_inv cenv.ce_modules cenv.ce_module tops cenv cx /\
      shadow_body_inv_mods cenv.ce_modules exps ctx shadow_ctx /\
      body_base_target_full_ok_mods cenv.ce_modules exps cx bt /\
      body_const_cells_agree cenv.ce_modules cx env es /\
      target_pre_mods cenv.ce_modules cenv cx env bt es /\
      type_place_target env bt = SOME vt /\
      compile_target_reference compile_expr cenv bt sa = ((r,ir),sb) /\
      compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
        (gas_shadow_target bt) shadow_sa = (r,shadow_sb) /\
      gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
      gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
      gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
      MEM shadow_func shadow_ctx.ctx_functions /\ fn_has_code sa sb func /\
      fn_has_code shadow_sa shadow_sb shadow_func /\ fn_inst_ids_distinct func /\
      local_ptrs_reserved cenv sa /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      gas_admissible (eval_target_reference cx bt)
        (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR exc => INR exc)) es /\
      return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
      ghost_sites_placed ctx G0 s0 /\
      (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
      (!H. valid_horizon cx st0 H es.storage_trace ==>
        stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
        ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\ ~s0.vs_halted /\
      s0.vs_current_bb = sa.cs_current_bb /\ s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
        (eval_target_reference cx bt) (es,s0,G0,tn0)
        (\H res ee G tn t. ?pv src. res = INL (pv,src) /\
          (?tags. LIST_REL (\site tag. C sb ee G tn t site tag /\
            (!id path sel. site = (PlaceR (MemoryPlace id path),sel) /\ tag = NONE ==>
              ?ty root_ty i. cenv.ce_var_type id = SOME ty /\
                evaluate_type (get_tenv cx) ty = SOME root_ty /\
                sel = ValueSubscript (IntV i) /\ 0 <= i /\
                ((?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
                             Num i < cap) \/
                 (?tvs. subscripts_type root_ty path = SOME (TupleTV tvs) /\
                        Num i < LENGTH tvs)))) src tags /\
            ir = MAP THE (FILTER IS_SOME tags)) /\
          target_post H ctx func cenv cx es sa sb s0 ee pv vt r t /\
          t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
          alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
          ghost_sites_placed ctx G t /\
          s0.vs_alloca_next <= t.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
          target_ptr_ok cenv pv r G tn t /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G tn)
        (\H res ee gt q. expr_exit res q /\ halt_exit H cx ee res q /\
          (ctx_has_dalloca ctx ==> !s. q = Halt s ==> allocas_below_fmp s)))
Proof
  rpt gen_tac >>
  qspecl_then [`cenv`,`cx`]
    (qx_choose_then `C` (map_every assume_tac o CONJUNCTS))
    append_nested_target_reference_declared_full_kept >>
  qexists_tac `C` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >>
  disch_then (fn pre =>
    qpat_assum `!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt
        sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _`
      (assume_tac o C MATCH_MP pre o Q.SPECL [`bt`,`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,`func`,
        `shadow_func`,`env`,`es`,`st0`,`vt`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`r`,`ir`,`s0`,`G0`,`tn0`])) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  qhdtm_assum `gas_outcome_full_mods` (irule_at Any) >>
  BETA_TAC >> conj_tac
  >- (rpt gen_tac >>
      disch_then (qx_choosel_then [`pv`,`src`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`pv`,`src`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[NoAsms]
QED

Theorem append_recheck_reference_memory_prefix[local]:
  eval_target_reference cx bt st =
    (INL (pv,pre ++ (PlaceR (MemoryPlace id path),sel)::rest),mid) /\
  path = p ++ ValueSubscript v::q ==>
  MEM (PlaceR (MemoryPlace id p),ValueSubscript v) pre
Proof
  strip_tac >> drule append_recheck_reference_memory_order >> metis_tac[]
QED

Theorem append_nested_memory_rhs_view_mods:
  expr_body_pre_mods mods cenv cx env e (mid with gas_obs := gs) /\
  (0 < sz ==> lo <= w2n basew) /\
  bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) =
    (INL v,fin) /\
  expr_post H ctx func cenv cx e mid sp sm s fin v vop u /\
  ghost_inv_at D lo d cenv cx fin Gf tf u /\
  eval_target_reference cx t start = (INL (PlaceR (MemoryPlace id path),sites),mid) /\
  (if target_argument_rechecks cx t e then recheck_target_indices cx sites else return ()) fin =
    (INL (),fin) /\
  local_ptrs_reserved cenv sp /\
  lookup_scopes id mid.scopes = SOME initial /\
  evaluate_subscripts initial.type initial.value path = INL v0 /\
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var root) sz) /\
  lookup_var root s = SOME basew /\
  mem_path_offset initial.type path = SOME (k,ArrayTV tv (Dynamic cap)) /\
  bp = basew + n2w k ==>
  ?entry vs.
    lookup_scopes id fin.scopes = SOME entry /\ entry.type = initial.type /\
    subscripts_type entry.type path = SOME (ArrayTV tv (Dynamic cap)) /\
    evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
    value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
    lo <= w2n bp /\ w2n bp + 32+cap*type_memory_size tv <= u.vs_alloca_next /\
    !mem. mem_agree_outside tf.t_mem u.vs_memory mem ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n bp) mem
Proof
  strip_tac >>
  `lookup_scopes id (mid with gas_obs := gs).scopes = SOME initial` by simp[] >>
  `?entry'. lookup_scopes id fin.scopes = SOME entry' /\ entry'.type = initial.type` by
    (drule_all_then ACCEPT_TAC aug_place_rhs_entry_type) >>
  drule_then strip_assume_tac exprSimPropsTheory.mem_path_offset_sound >>
  `state_well_typed fin` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
     simp[expr_sim_inv_mods_def]) >>
  `value_has_type entry'.type entry'.value /\ well_formed_type_value entry'.type` by
    metis_tac[vyperTypeEnvTheory.scope_well_typed_lookup_scopes,
      vyperTypeInvariantsTheory.state_well_typed_def] >>
  `subscripts_type entry'.type path = SOME (ArrayTV tv (Dynamic cap)) /\
    mem_path_offset entry'.type path = SOME (k,ArrayTV tv (Dynamic cap))` by simp[] >>
  `?live. evaluate_subscripts entry'.type entry'.value path = INL live` by
    (drule_all_then strip_assume_tac target_memory_path_after_argument >> metis_tac[]) >>
  `value_has_type (ArrayTV tv (Dynamic cap)) live` by
    metis_tac[vyperPlaceStatePreservationTheory.evaluate_subscripts_type] >>
  `?values. live = ArrayV (DynArrayV values)` by
    (qpat_assum `value_has_type (ArrayTV tv (Dynamic cap)) live` mp_tac >>
     Cases_on `live` >> simp[NoAsms,vyperTypingTheory.value_has_type_def] >>
     rename1 `ArrayV arr` >> Cases_on `arr` >>
     simp[NoAsms,vyperTypingTheory.value_has_type_def]) >>
  qpat_x_assum `live = ArrayV (DynArrayV values)` SUBST_ALL_TAC >>
  qpat_assum `expr_post H ctx func cenv cx e mid sp sm s fin v vop u`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
  `not_fresh_at sp root` by metis_tac[local_ptrs_reserved_def] >>
  `lookup_var root u = SOME basew` by
    (qpat_assum `!x w. not_fresh_at sp x /\ lookup_var x s = SOME w ==> _`
      (qspecl_then [`root`,`basew`] mp_tac) >> simp[]) >>
  `w2n basew + sz <= u.vs_alloca_next /\ type_memory_size entry'.type <= sz` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx fin u`
       (strip_assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >>
     drule_all_then mp_tac nameLoweringPropsTheory.local_ptrs_rel_value >>
     simp[venomStateTheory.eval_operand_def]) >>
  `u.vs_alloca_next < dimword (:256)` by
    metis_tac[stateRelProjTheory.stmt_state_rel_alloca_room,
      exprLoweringPropsTheory.alloca_room_next_lt] >>
  `type_memory_size initial.type <= sz` by metis_tac[] >>
  `k + (32 + cap * type_memory_size tv) <= sz` by
    (fs[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  `0 < sz` by decide_tac >>
  `w2n basew + sz < dimword (:256) /\ k <= sz` by decide_tac >>
  `w2n bp = w2n basew + k` by metis_tac[exprSimPropsTheory.buffer_offset_no_wrap] >>
  `lo <= w2n bp /\ w2n bp + 32 + cap * type_memory_size tv <= u.vs_alloca_next` by
    (fs[] >> decide_tac) >>
  `!mem. mem_agree_outside tf.t_mem u.vs_memory mem ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV values)) (w2n bp) mem` by
    (rpt strip_tac >>
     irule bodyFullSubscriptCurrentRowTheory.subscript_current_row_robust_path >>
     qpat_assum `ghost_inv_at D lo d cenv cx fin Gf tf u` (irule_at Any) >>
     qpat_assum `lookup_scopes id fin.scopes = SOME entry'` (irule_at Any) >>
     qpat_assum `FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var root) sz)` (irule_at Any) >>
     qpat_assum `mem_path_offset entry'.type path = SOME (k,ArrayTV tv (Dynamic cap))`
       (irule_at Any) >>
     qpat_assum `lookup_var root u = SOME basew` (irule_at Any) >> simp[]) >>
  qexistsl_tac [`entry'`,`values`] >> simp[]
QED

(* A typed attribute needs no recorded recheck. *)
local
  open bodyFullExtendBoundsTheory exprSimCopyTheory bodyMemoryDefsTheory gasShadowStateTheory
  open fragExecTheory fragGasOriginPtrTheory venomStateTheory venomMemDefsTheory
  open ptrDisciplineTheory contextTheory freshWritesTheory bodyFullTargetRootsTheory
  open targetPlaceSimCasesBaseTheory augAssignLinkedLoadResourcesTheory targetSubscriptMemoryTheory exprSimPropsTheory
  open vyperBareGlobalNameTheory vyperStoragePlaceProvenanceTheory vyperTypeEnvTheory vyperTypeInvariantsTheory
  open vyperPlaceResultTypingTheory vyperPlaceStatePreservationTheory vyperValueOperationTheory vyperArrayTheory
  open valueEncodingTheory valueEncodingPropsTheory bodyPtrBopInMemoryContentsTheory pairTheory
  open wordsTheory arithmeticTheory
in

Theorem extend_recheck_code_head:
  compile_recheck_target cenv ((bop,iop,LocCode)::rest) a = ((),sf) /\
  compile_recheck_target (gas_shadow_env sd cenv) ((bop,iop,LocCode)::rest) shadow_a =
    ((),shadow_sf) /\
  gas_shadow_state a shadow_a /\ fn_has_code a sf func /\
  fn_has_code shadow_a shadow_sf shadow_func /\
  cenv.ce_is_ctor /\ eval_operand bop s = SOME w /\ copy_old_operand a bop /\
  op_taint tn bop = {} /\ op_prov G bop = NONE /\
  w2n w+32 <= lo /\ lo <= s.vs_alloca_next /\
  mload (w2n w) s = n2w n /\ mem_word_taint tn.t_mem (w2n w) = {} /\
  (!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region s = SOME 0w /\
    copy_old_operand a region /\ op_taint tn region = {} /\ op_prov G region = NONE) /\
  (!x. iop = Var x ==> not_fresh_at a x) /\
  eval_operand iop s = SOME iw /\ op_taint tn iop = {} /\ op_prov G iop = NONE /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\
  local_ptrs_reserved cenv a /\ ret_pc_ok cenv a s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x) ==>
  ?q shadow_q.
    compile_recheck_target cenv [(bop,iop,LocCode)] a = ((),q) /\
    compile_recheck_target (gas_shadow_env sd cenv) [(bop,iop,LocCode)] shadow_a =
      ((),shadow_q) /\
    compile_recheck_target cenv rest q = ((),sf) /\
    compile_recheck_target (gas_shadow_env sd cenv) rest shadow_q = ((),shadow_sf) /\
    gas_shadow_state q shadow_q /\ ci_mono a q /\ ci_mono shadow_a shadow_q /\
    fn_has_code q sf func /\ fn_has_code shadow_q shadow_sf shadow_func /\
    (if w2n iw < w2n (n2w n : bytes32) then
       ?t Gf tf.
         (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
         ~t.vs_halted /\ t.vs_current_bb = q.cs_current_bb /\
         t.vs_inst_idx = LENGTH q.cs_current_insts /\
         typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
         t.vs_alloca_next = s.vs_alloca_next /\ allocas_from lo t /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
         tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
         tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
         (!x. not_fresh_at a x ==> not_fresh_at q x /\ lookup_var x t = lookup_var x s /\
             FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
         local_ptrs_reserved cenv q /\ ret_pc_ok cenv q t /\
         (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at q x) /\
         (return_buf_frame d cenv a s ==> return_buf_frame d cenv q t) /\
         (fn_inst_ids_distinct func /\ alloca_inv s /\ alloca_history func s ==>
          alloca_history func t) /\
         (!H. stmt_state_rel H ctx func cenv cx es s ==> stmt_state_rel H ctx func cenv cx es t) /\
         (!D. ghost_inv_at D lo d cenv cx es G tn s ==> ghost_inv_at D lo d cenv cx es Gf tf t)
     else ?u Gf tf. !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
                            (Abort Revert_abort u,Gf,tf))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`loc` |-> `LocCode`,`len` |-> `n2w n : bytes32`] target_recheck_head_run) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >>
    mp_tac (Q.INST [`arg` |-> `bop`, `imm` |-> `cenv.ce_imm_alloca`]
      extend_guard_code_length) >> asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED


Theorem extend_immutable_recheck_index:
  ALOOKUP ee.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
  subscripts_type itv path = SOME (ArrayTV etv bd) /\
  evaluate_subscripts itv iv path = INL (ArrayV av) /\
  value_has_type (ArrayTV etv bd) (ArrayV av) /\ 0 <= i ==>
  ?msg. recheck_target_index cx (PlaceR (ImmutablePlace owner id path)) (ValueSubscript (IntV i)) ee =
    (if Num i < array_length (ArrayTV etv bd) av
     then INL () else INR (Error (RuntimeError msg)),ee)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `bd` >> Cases_on `av` >>
  gvs[value_has_type_def, recheck_target_index_def, extend_place_def,
      place_type_value_def, read_place_def, get_immutables_def, get_address_immutables_def,
      array_length_def, evaluate_subscripts_def, array_index_sarray, array_index_dyn, oEL_THM,
      bind_def, ignore_bind_def, lift_option_type_def, lift_sum_def, return_def, raise_def] >>
  rpt (CASE_TAC >> gvs[bind_def, ignore_bind_def, lift_sum_def, return_def, raise_def])
QED

Theorem extend_immutable_recheck_path:
  !path tv.
    (!p v q. path = p ++ ValueSubscript v::q ==>
      MEM (PlaceR (ImmutablePlace owner id p),ValueSubscript v) pre) /\
    recheck_target_indices cx pre ee = (INL (),ee) /\
    ALOOKUP ee.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
    value_has_type itv iv /\ well_formed_type_value itv /\
    subscripts_type itv path = SOME tv ==>
    ?v. evaluate_subscripts itv iv path = INL v
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[evaluate_subscripts_def] >>
  rewrite_tac[SNOC_APPEND] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `subscripts_type itv (path ++ [sb]) = SOME tv` >>
  `?ptv. subscripts_type itv path = SOME ptv /\ subscript_type ptv sb = SOME tv` by
    (qpat_x_assum `subscripts_type _ (_ ++ [_]) = SOME _` mp_tac >>
     simp[subscripts_type_append, subscripts_type_def, AllCaseEqs()]) >>
  `?v. evaluate_subscripts itv iv path = INL v` by
    (first_x_assum irule >> simp[] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  Cases_on `sb`
  >- (rename1 `subscript_type ptv (ValueSubscript i) = SOME tv` >>
      `MEM (PlaceR (ImmutablePlace owner id path),ValueSubscript i) pre` by metis_tac[] >>
      drule_all_then mp_tac append_recheck_prefix_member >>
      simp[recheck_target_index_def] >>
      Cases_on `evaluate_subscripts ptv v [ValueSubscript i]` >>
      simp[extend_place_def, place_type_value_def, read_place_def,
           get_immutables_def, get_address_immutables_def, bind_def, ignore_bind_def,
           lift_option_type_def, lift_sum_def, return_def, raise_def] >>
      metis_tac[evaluate_subscripts_append]) >>
  `value_has_type ptv v` by metis_tac[evaluate_subscripts_type] >>
  drule_all_then strip_assume_tac evaluate_subscripts_attribute_ready >>
  metis_tac[evaluate_subscripts_append]
QED

Theorem extend_immutable_array_view:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env ee /\
  cenv.ce_is_ctor /\ dead_lo_ok H D lo cenv cx /\
  stmt_state_rel H ctx func cenv cx ee s /\ ghost_inv_at D lo d cenv cx ee G tn s /\
  FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ALOOKUP ee.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
  mem_path_offset itv path = SOME (k,ArrayTV etv (Dynamic cap)) /\
  evaluate_subscripts itv iv path = INL v ==>
  ?xs. v = ArrayV (DynArrayV xs) /\
    value_has_type (ArrayTV etv (Dynamic cap)) v /\
    off+k+type_memory_size (ArrayTV etv (Dynamic cap)) <= lo /\
    w2n (n2w (off+k) : bytes32) = off+k /\
    mload (off+k) s = n2w (LENGTH xs) /\ mem_word_taint tn.t_mem (off+k) = {} /\
    (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV etv (Dynamic cap)) v (off+k) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `state_well_typed ee` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  `value_has_type (ArrayTV etv (Dynamic cap)) v` by
    (drule_all evaluate_subscripts_type >> simp[]) >>
  `?xs. v = ArrayV (DynArrayV xs)` by
    (Cases_on `v` >> gvs[value_has_type_def] >> rename1 `ArrayV av` >>
     Cases_on `av` >> gvs[value_has_type_def]) >>
  drule_all_then strip_assume_tac augassign_immutable_root_frame_mods >>
  `off+k < dimword (:256)` by
    (drule_then assume_tac stmt_state_rel_alloca_room >> drule alloca_room_next_lt >>
     fs[ghost_inv_at_def] >> decide_tac) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV etv (Dynamic cap)) v (off+k) m` by
    (rpt strip_tac >> irule mem_path_offset_current_value >>
     qexistsl_tac [`iv`,`path`,`itv`] >> simp[]) >>
  `val_in_memory (ArrayTV etv (Dynamic cap)) v (off+k) s.vs_memory` by
    simp[mem_agree_outside_def] >>
  `mload (off+k) s = n2w (LENGTH xs)` by
    (qpat_assum `v = ArrayV (DynArrayV xs)` (fn eq =>
       qpat_assum `val_in_memory (ArrayTV _ (Dynamic _)) v (off+k) s.vs_memory`
         (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [eq,val_in_memory_dynarray,mem_word_at_eq_mload]))) >>
  `mem_word_taint tn.t_mem (off+k) = {}` by
    (qpat_assum `v = ArrayV (DynArrayV xs)` (fn eq =>
       qpat_assum `!m. _ ==> val_in_memory (ArrayTV _ (Dynamic _)) v (off+k) m`
         (ACCEPT_TAC o MATCH_MP
           (Q.SPECL [`etv`,`cap`,`xs`,`off+k`,`s.vs_memory`,`tn`] dynarray_memory_header_clean)
           o PURE_REWRITE_RULE [eq]))) >>
  qexists_tac `xs` >> simp[w2n_n2w]
QED

(* Each value selector is guarded at the path reached by earlier selectors. *)
Theorem extend_immutable_reference_order:
  !bt st owner id path sites mid.
    eval_target_reference cx bt st =
      (INL (PlaceR (ImmutablePlace owner id path),sites),mid) ==>
    (!p v rest. path = p ++ ValueSubscript v::rest ==>
       MEM (PlaceR (ImmutablePlace owner id p),ValueSubscript v) sites) /\
    (!pre pv sel rest. sites = pre ++ (pv,sel)::rest ==>
       ?p tail. pv = PlaceR (ImmutablePlace owner id p) /\
         path = p ++ sel::tail /\
         !q v qs. p = q ++ ValueSubscript v::qs ==>
           MEM (PlaceR (ImmutablePlace owner id q),ValueSubscript v) pre)
Proof
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  rpt conj_tac
  >- simp[evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
          type_check_def, assert_def, return_def, raise_def, AllCaseEqs()]
  >- (gen_tac >> PairCases_on `nsid` >>
      simp[evaluate_def, bind_def, return_def, AllCaseEqs()] >>
      rpt strip_tac >> drule_then strip_assume_tac lookup_global_immutable_root >> gvs[APPEND_eq_NIL])
  >- suspend "subscript"
  >> suspend "attribute"
QED

Resume extend_immutable_reference_order[subscript]:
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def, bind_def, UNCURRY, return_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[] >>
  drule_then strip_assume_tac extend_place_immutable_root >> gvs[] >>
  qpat_x_assum `!st owner id path sites mid. _` (drule_then strip_assume_tac) >>
  rename1 `extend_place _ _ (ValueSubscript ix) _ = _` >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `_ ++ [_] = _ ++ [ValueSubscript _] ++ _` mp_tac >>
      rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      disch_then (strip_assume_tac o MATCH_MP append_recheck_snoc_split) >>
      gvs[MEM_APPEND] >> disj1_tac >>
      qpat_assum `!a v rest. _ ==> MEM _ r` (drule_then ACCEPT_TAC)) >>
  rpt strip_tac >>
  qpat_x_assum `_ ++ [_] = _ ++ [_] ++ _` mp_tac >>
  rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  disch_tac >> drule_then strip_assume_tac append_recheck_snoc_split >> gvs[]
  >- (qpat_assum `!pre' pv' sel' rest'. _ ==> ?p tail. _`
        (qspecl_then [`pre'`,`pv`,`sel`,`tail`]
          (qx_choosel_then [`prefix`,`path_tail`] strip_assume_tac
           o (fn th => MATCH_MP th (REFL (lhs (fst (dest_imp (concl th)))))))) >>
      qexistsl_tac [`prefix`,`path_tail ++ [ValueSubscript ix]`] >> simp[APPEND_ASSOC]) >>
  qexistsl_tac [`pre`,`[]`] >> simp[]
QED

Resume extend_immutable_reference_order[attribute]:
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def, bind_def, UNCURRY, return_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[] >>
  drule_then strip_assume_tac extend_place_immutable_root >> gvs[] >>
  qpat_x_assum `!st owner id path sites mid. _` (drule_then strip_assume_tac) >>
  rename1 `extend_place _ _ (AttrSubscript fld) _ = _` >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `_ ++ [_] = _ ++ [ValueSubscript _] ++ _` mp_tac >>
      rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      disch_then (strip_assume_tac o MATCH_MP append_recheck_snoc_split) >>
      gvs[] >>
      qpat_assum `!a v rest. _ ==> MEM _ r` (drule_then ACCEPT_TAC)) >>
  rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  qexistsl_tac [`p`,`tail ++ [AttrSubscript fld]`] >> simp[APPEND_ASSOC]
QED

Finalise extend_immutable_reference_order

end

Theorem append_recheck_memory_prefix_read[local]:
  (!p v q. path = p ++ ValueSubscript v::q ==>
    MEM (PlaceR (MemoryPlace id p),ValueSubscript v) pre) /\
  recheck_target_indices cx pre ee = (INL (),ee) /\
  lookup_scopes id ee.scopes = SOME entry /\
  value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
  subscripts_type entry.type path = SOME tv ==>
  ?a. evaluate_subscripts entry.type entry.value path = INL a /\ value_has_type tv a
Proof
  strip_tac >> drule_all_then strip_assume_tac append_recheck_memory_prefix_live >>
  qexists_tac `a` >> simp[] >>
  metis_tac[vyperPlaceStatePreservationTheory.evaluate_subscripts_type]
QED

(* Replaying an already successful prefix does not change the source state. *)
Theorem append_recheck_prefix_snoc[local]:
  !pre pv sel ee.
    recheck_target_indices cx pre ee = (INL (),ee) /\
    recheck_target_index cx pv sel ee = (INL (),ee) ==>
    recheck_target_indices cx (pre ++ [(pv,sel)]) ee = (INL (),ee)
Proof
  Induct >> simp[recheck_target_indices_def,return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[recheck_target_indices_def,AllCaseEqs()] >> strip_tac >>
  `st' = ee` by
    metis_tac[vyperEvalFrameTheory.recheck_target_indices_state,pairTheory.SND] >>
  gvs[] >> first_x_assum irule >> simp[]
QED

(* The induction runs over source entries, not over the emitted guards.
 * In particular, NONE advances the successful source prefix at the same PC. *)
Theorem append_recheck_list_run:
  (!a s G tn. P a s G tn ==> ~s.vs_halted) /\
  (!pre pv sel src.
     pre ++ (pv,sel)::src = whole /\
     recheck_target_indices cx pre ee = (INL (),ee) /\ C (pv,sel) NONE ==>
     recheck_target_index cx pv sel ee = (INL (),ee)) /\
  (!pre pv sel src h rest a ah s G tn.
     pre ++ (pv,sel)::src = whole /\
     recheck_target_indices cx pre ee = (INL (),ee) /\ C (pv,sel) (SOME h) /\
     compile_recheck_target cenv (h::rest) a = ((),sf) /\
     compile_recheck_target (gas_shadow_env sd cenv) (h::rest) ah = ((),sh) /\
     gas_shadow_state a ah /\ fn_has_code a sf func /\ fn_has_code ah sh shadow_func /\
     P a s G tn ==>
     (?b bh t J tf.
        recheck_target_index cx pv sel ee = (INL (),ee) /\
        compile_recheck_target cenv rest b = ((),sf) /\
        compile_recheck_target (gas_shadow_env sd cenv) rest bh = ((),sh) /\
        gas_shadow_state b bh /\ fn_has_code b sf func /\ fn_has_code bh sh shadow_func /\
        P b t J tf /\
        (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,J,tf))) \/
     (?msg u J tf.
        recheck_target_index cx pv sel ee = (INR (Error (RuntimeError msg)),ee) /\
        (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
          (Abort Revert_abort u,J,tf)))) ==>
  !src tags pre a ah s G tn.
     LIST_REL C src tags /\ pre ++ src = whole /\
     recheck_target_indices cx pre ee = (INL (),ee) /\
     compile_recheck_target cenv (MAP THE (FILTER IS_SOME tags)) a = ((),sf) /\
     compile_recheck_target (gas_shadow_env sd cenv) (MAP THE (FILTER IS_SOME tags)) ah = ((),sh) /\
     gas_shadow_state a ah /\ fn_has_code a sf func /\ fn_has_code ah sh shadow_func /\
     P a s G tn ==>
     (case FST (recheck_target_indices cx src ee) of
        INL _ => ?t J tf. P sf t J tf /\
          !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,J,tf)
      | INR ex => ?msg u J tf. ex = Error (RuntimeError msg) /\
          !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
            (Abort Revert_abort u,J,tf))
Proof
  strip_tac >> Induct
  >- (simp[recheck_target_indices_def,return_def,compile_recheck_target_def,comp_return_def] >>
      rpt strip_tac >> gvs[] >> qexistsl_tac [`s`,`G`,`tn`] >>
      `~s.vs_halted` by metis_tac[] >> simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules]) >>
  gen_tac >> PairCases_on `h` >> qx_genl_tac [`tags`,`pre`,`a`,`ah`,`s`,`G`,`tn`] >>
  Cases_on `tags` >> simp[] >>
  rename1 `C (pv,sel) tag` >> rename1 `LIST_REL C src tags` >>
  Cases_on `tag` >> simp[] >> strip_tac >>
  `((pre ++ [(pv,sel)]) ++ src) = whole` by simp[listTheory.APPEND_ASSOC]
  >- (qpat_assum `!pre pv sel src. _ ==> recheck_target_index _ pv sel _ = _`
        (qspecl_then [`pre`,`pv`,`sel`,`src`] mp_tac) >>
      (impl_tac >- simp[listTheory.APPEND_ASSOC]) >> disch_tac >>
      drule_all_then assume_tac append_recheck_prefix_snoc >>
      qpat_assum `!tags pre a ah s G tn. LIST_REL _ _ tags /\ _ ==> _`
        (qspecl_then [`tags`,`pre ++ [(pv,sel)]`,`a`,`ah`,`s`,`G`,`tn`] mp_tac) >>
      simp[recheck_target_indices_def]) >>
  `pre ++ (pv,sel)::src = whole` by simp[listTheory.APPEND_ASSOC] >>
  qpat_assum `!pre pv sel src h rest a ah s G tn. _` (drule_all_then strip_assume_tac)
  >- (drule_all_then assume_tac append_recheck_prefix_snoc >>
      simp[recheck_target_indices_def] >>
      rename1 `P b t J tf` >> rename1 `gas_shadow_state b bh` >>
      qpat_assum `!tags pre a ah s G tn. LIST_REL _ _ tags /\ _ ==> _`
        (qspecl_then [`tags`,`pre ++ [(pv,sel)]`,`b`,`bh`,`t`,`J`,`tf`] mp_tac) >>
      Cases_on `recheck_target_indices cx src ee` >> Cases_on `q` >> simp[] >>
      strip_tac >> metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]) >>
  simp[recheck_target_indices_def] >> metis_tac[]
QED

(* Compose the read-only frame relative to the original post-RHS cut. *)
Theorem append_recheck_frame_trans:
  ci_mono a b /\ ci_mono b c /\
  typed_copy_state_frame a 0 0 s t /\ typed_copy_state_frame b 0 0 t u /\
  (!x. not_fresh_at a x ==> FLOOKUP G1 x = FLOOKUP G0 x /\
    op_taint tn1 (Var x) = op_taint tn0 (Var x)) /\
  (!x. not_fresh_at b x ==> FLOOKUP G2 x = FLOOKUP G1 x /\
    op_taint tn2 (Var x) = op_taint tn1 (Var x)) ==>
  ci_mono a c /\ typed_copy_state_frame a 0 0 s u /\
  (!x. not_fresh_at a x ==> FLOOKUP G2 x = FLOOKUP G0 x /\
    op_taint tn2 (Var x) = op_taint tn0 (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >>
  conj_tac >- metis_tac[ci_mono_trans] >>
  conj_tac >- metis_tac[typed_copy_state_frame_mono,typed_copy_state_frame_trans] >>
  rpt strip_tac >> metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

(* Previous guards only write fresh scalar temporaries.  The head's two
 * operands and its live header are still the ones observed after the RHS. *)
Theorem append_recheck_head_transport:
  ci_mono a q /\ typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
  tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
  (!x. not_fresh_at a x ==> FLOOKUP J x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)) /\
  (!x. bop = Var x \/ iop = Var x ==> not_fresh_at a x) /\
  eval_operand bop s = SOME p /\ eval_operand iop s = SOME iw /\
  op_taint tn iop = {} /\ op_prov G iop = NONE /\
  ((loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers G tn x s 32) /\
    (!i. w2n p <= i /\ i < w2n p + 32 ==> i NOTIN tn.t_mem) /\
    w2n p + 32 <= s.vs_alloca_next /\ len = mload (w2n p) s) \/
   (?tr. loc = (if tr then LocTransient else LocStorage) /\
    op_taint tn bop = {} /\ key_taint (if tr then tn.t_trans else tn.t_stor) p = {} /\
    len = (if tr then tload p s else sload p s))) ==>
  (!x. iop = Var x ==> not_fresh_at q x) /\
  eval_operand bop t = SOME p /\ eval_operand iop t = SOME iw /\
  op_taint tf iop = {} /\ op_prov J iop = NONE /\
  ((loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers J tf x t 32) /\
    (!i. w2n p <= i /\ i < w2n p + 32 ==> i NOTIN tf.t_mem) /\
    w2n p + 32 <= t.vs_alloca_next /\ len = mload (w2n p) t) \/
   (?tr. loc = (if tr then LocTransient else LocStorage) /\
    op_taint tf bop = {} /\ key_taint (if tr then tf.t_trans else tf.t_stor) p = {} /\
    len = (if tr then tload p t else sload p t)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s` by
    fs[typed_copy_state_frame_def] >>
  `eval_operand bop t = eval_operand bop s /\ eval_operand iop t = eval_operand iop s` by
    (conj_tac >> irule typed_copy_state_frame_operand >> metis_tac[]) >>
  `op_taint tf iop = op_taint tn iop /\ op_prov J iop = op_prov G iop` by
    (Cases_on `iop` >> fs[ptrDisciplineTheory.op_taint_def,ptrDisciplineTheory.op_prov_def]) >>
  `op_taint tf bop = op_taint tn bop` by
    (Cases_on `bop` >> fs[ptrDisciplineTheory.op_taint_def]) >>
  `t.vs_alloca_next = s.vs_alloca_next /\ sload p t = sload p s /\ tload p t = tload p s` by
    fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality,
       venomStateTheory.sload_def,venomStateTheory.tload_def,
       venomStateTheory.contract_storage_def,venomStateTheory.contract_transient_def] >>
  `mload (w2n p) t = mload (w2n p) s` by simp[venomStateTheory.mload_def] >>
  simp[] >> conj_tac >- metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  qpat_x_assum `(loc = LocMemory /\ _) \/ _` (strip_assume_tac)
  >- (disj1_tac >> simp[] >> irule appendStorageGhostPtrTheory.ptr_covers_old_transport >>
      qexistsl_tac [`G`,`s`,`a`,`tn`] >> simp[]) >>
  disj2_tac >> qexists_tac `tr` >> simp[]
QED

(* Rebase the target capture relation at the actual RHS endpoint.  The
 * supplied pointwise rule is the frame clause of the reference simulation.
 * It carries the read witnesses to the enlarged source trace without
 * claiming the post-RHS lengths equal the lengths at capture. *)
Theorem append_recheck_sites_transport:
  (!a b mid ee G tn t J tf u site tag.
     ci_mono a b /\ C a mid G tn t site tag /\
     (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
     u.vs_labels = t.vs_labels /\
     (!x w. not_fresh_at a x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
     (!x. not_fresh_at a x ==> FLOOKUP J x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x)) ==>
     C b ee J tf u site tag) /\
  LIST_REL (C sp mid G tn t) src tags /\ ci_mono sp sm /\
  (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
  u.vs_labels = t.vs_labels /\
  (!x w. not_fresh_at sp x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  (!x. not_fresh_at sp x ==> FLOOKUP J x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)) ==>
  LIST_REL (C sm ee J tf u) src tags
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule listTheory.LIST_REL_mono >>
  qpat_assum `LIST_REL _ src tags` (irule_at Any) >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >>
  qexistsl_tac [`G`,`sp`,`mid`,`t`,`tn`] >> simp[]
QED

Theorem append_recheck_rhs_transport:
  (!a b mid ee G tn t J tf u site tag.
     ci_mono a b /\ C a mid G tn t site tag /\
     (?extra. ee.storage_trace = mid.storage_trace ++ extra) /\
     u.vs_labels = t.vs_labels /\
     (!x w. not_fresh_at a x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
     (!x. not_fresh_at a x ==> FLOOKUP J x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x)) ==>
     C b ee J tf u site tag) /\
  LIST_REL (C sp mid G tn t) src tags /\ ci_mono sp sm /\
  bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) = (INL v,ee) /\
  expr_post H ctx func cenv cx e mid sp sm t ee v vop u /\
  ghost_kept_at lo cenv mid sp G tn t J tf /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t,G,tn) marks (OK u,J,tf) ==>
  LIST_REL (C sm ee J tf u) src tags
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?delta. ee.storage_trace = mid.storage_trace ++ delta` by
    (`storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
       (irule storage_trace_frame_bind_all >>
        simp[evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
     drule_all_then mp_tac storage_trace_frame_prefix >> simp[]) >>
  drule_then assume_tac gasOriginPtrLabelsTheory.gas_origin_ptr_path_preserves_labels >>
  irule append_recheck_sites_transport >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G`,`mid`,`sp`,`t`,`tn`] >>
  fs[expr_post_def,ghost_kept_at_def]
QED

(* The reached storage header is live in the source bank.  Sparse agreement
 * transfers the bank's dead-byte predicate, not its entire contents. *)
Theorem append_recheck_live_storage_key_clean:
  stmt_state_rel (H : (bool # bytes32 # type_value) list # num list) ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\ dead_lo_ok H D lo cenv cx /\
  storage_read_live H tr (get_storage cx ee tr) slot tv /\
  0 < type_slot_size tv ==>
  key_taint (if tr then tn.t_trans else tn.t_stor) slot = {}
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then (qspec_then `tr` mp_tac)
    stmtSimAssignStorageCopyTheory.storage_copy_initial_agree >>
  disch_then (assume_tac o MATCH_MP accountsRelPropsTheory.storage_agree_storage_dead) >>
  `s.vs_call_ctx.cc_address = cx.txn.target` by
    (drule stateRelProjTheory.stmt_state_rel_state_rel >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.state_rel_call_ctx_rel) >>
     simp[loweringStateRelDefsTheory.call_ctx_rel_def]) >>
  irule (INST_TYPE [alpha |-> ``:256``] storage_dead_key_taint_empty) >>
  qexistsl_tac [`H`,`get_storage cx ee tr`,`tr`,`tv`] >> simp[] >>
  Cases_on `tr` >>
  fs[bodyPtrDefsTheory.ghost_inv_at_def,bodyPtrDefsTheory.stor_taint_ok_at_def,
     bodyPtrDefsTheory.dead_lo_ok_def,sourceUnitExecutionTheory.cx_dead_def,
     venomStateTheory.contract_storage_def,venomStateTheory.contract_transient_def,
     vfmStateTheory.lookup_account_def]
QED

(* The recorded observation is sufficient for the storage bank relation even
 * if an outer array has shrunk.  The runner supplies prefix success before
 * using the head result; the storage read itself does not need it. *)
Theorem append_recheck_storage_head_ready[local]:
  eval_base_place cx bt init =
    (INL (PlaceR (StoragePlace tr slot (ArrayTV tv (Dynamic cap)))),seen) /\
  before.storage_trace = seen.storage_trace ++ hist /\
  extend_place cx (PlaceR (StoragePlace tr slot (ArrayTV tv (Dynamic cap))))
    (ValueSubscript (IntV i)) before = (INL child,after) /\
  ee.storage_trace = after.storage_trace ++ extra /\
  valid_horizon cx st0 H ee.storage_trace /\ storage_well_formed_on cx ee (FST H) /\
  stmt_state_rel H ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\ dead_lo_ok H D lo cenv cx /\
  0 <= i /\ Num i < cap /\
  Num i < w2n (lookup_storage slot (get_storage cx before tr)) /\
  eval_operand bop s = SOME b /\ eval_operand iop s = SOME (n2w (Num i)) /\
  place_ptr_rel cenv cx s (PlaceR (StoragePlace tr slot (ArrayTV tv (Dynamic cap))))
    b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
  (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sm x) /\
  target_ptr_ok cenv (PlaceR (StoragePlace tr slot (ArrayTV tv (Dynamic cap))))
    (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn s /\
  op_taint tn iop = {} /\ op_prov G iop = NONE ==>
  ?p iw len msg.
    (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sm x) /\
    eval_operand bop s = SOME p /\ eval_operand iop s = SOME iw /\
    op_taint tn iop = {} /\ op_prov G iop = NONE /\
    loc = (if tr then LocTransient else LocStorage) /\
    op_taint tn bop = {} /\ key_taint (if tr then tn.t_trans else tn.t_stor) p = {} /\
    len = (if tr then tload p s else sload p s) /\
    recheck_target_index cx (PlaceR (StoragePlace tr slot (ArrayTV tv (Dynamic cap))))
      (ValueSubscript (IntV i)) ee =
      (if w2n iw < w2n len then INL () else INR (Error (RuntimeError msg)),ee)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then SUBST_ALL_TAC vyperPlaceFramesTheory.extend_place_PlaceR_state >>
  `ee.storage_trace = seen.storage_trace ++ (hist ++ extra)` by
    simp[listTheory.APPEND_ASSOC] >>
  drule_all_then strip_assume_tac append_capture_storage_at_horizon >>
  gvs[place_ptr_rel_def,bodyFullTargetDefsTheory.target_ptr_ok_def] >>
  rename1 `eval_operand bop s = SOME slot` >>
  `(if tr then tload slot s else sload slot s) =
    lookup_storage slot (get_storage cx ee tr)` by
    (irule (INST_TYPE [alpha |-> ``:256``]
       (cj 2 targetSubscriptStorageTheory.target_storage_array_len_ok)) >>
     conj_tac >- (qexists_tac `bop` >> simp[]) >>
     qexistsl_tac [`H`,`cenv`,`ctx`,`func`,`cap`,`tv`] >>
     metis_tac[arithmeticTheory.ADD_COMM]) >>
  `0 < type_slot_size (ArrayTV tv (Dynamic cap))` by simp[type_slot_size_def] >>
  drule_all_then assume_tac append_recheck_live_storage_key_clean >>
  `Num i < dimword (:256)` by metis_tac[wordsTheory.w2n_lt,arithmeticTheory.LESS_TRANS] >>
  qexists_tac `"array dynamic length oob"` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[slot_loc_def,wordsTheory.w2n_n2w,arithmeticTheory.LESS_MOD] >>
  simp[recheck_target_index_def,ignore_bind_def,bind_def,return_def,
       targetSubscriptStorageTheory.extend_place_storage_array_index] >>
  IF_CASES_TAC >> simp[]
QED

Theorem append_recheck_storage_head_none[local]:
  (!tr slot tv cap i. 0 <= i /\ Num i < cap ==>
    recheck_target_index cx (PlaceR (StoragePlace tr slot (ArrayTV tv (Fixed cap))))
      (ValueSubscript (IntV i)) ee = (INL (),ee)) /\
  (!tr slot kt vt sel.
    recheck_target_index cx (HashMapRef tr slot kt vt) sel ee = (INL (),ee))
Proof
  simp[recheck_target_index_def,ignore_bind_def,bind_def,return_def,
       targetSubscriptStorageTheory.extend_place_storage_array_index]
QED

Theorem append_recheck_memory_path_type[local]:
  expr_sim_inv_mods mods cenv cx env ee /\
  lookup_scopes id ee.scopes = SOME entry /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) p loc (Type ty) /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  subscripts_type entry.type path = SOME tv
Proof
  simp[place_ptr_rel_def] >> rpt strip_tac >>
  drule_all_then assume_tac assignEmptyEntryTypingTheory.assign_empty_entry_type >> gvs[] >>
  metis_tac[exprSimPropsTheory.mem_path_offset_sound]
QED

(* Coverage comes from the current root pointer and the saved operand's
 * provenance. In particular this argument also works for a root site. *)
Theorem append_recheck_memory_span:
  FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var root) sz) /\
  lookup_var root s = SOME b /\ w2n p = w2n b + k /\ k + n <= sz /\
  ptr_covers G tn root s sz /\ eval_operand bop s = SOME p /\
  target_ptr_ok cenv (PlaceR (MemoryPlace id path)) (bop,loc,tag) G tn s ==>
  ?x. bop = Var x /\ ptr_covers G tn x s n
Proof
  simp[bodyFullTargetDefsTheory.target_ptr_ok_def,ptr_covers_def] >>
  rpt strip_tac >> gvs[] >> Cases_on `bop` >>
  gvs[ptrDisciplineTheory.op_prov_def,venomStateTheory.eval_operand_def] >>
  rename1 `lookup_var x s = SOME p` >>
  qexistsl_tac [`b'`,`sz'`] >> simp[] >> decide_tac
QED

Theorem append_recheck_memory_live_row[local]:
  expr_sim_inv_mods mods cenv cx env ee /\
  stmt_state_rel H ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\
  lookup_scopes id ee.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL v /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) p loc (Type ty) /\
  eval_operand bop s = SOME p /\
  target_ptr_ok cenv (PlaceR (MemoryPlace id path)) (bop,loc,tag) G tn s ==>
  loc = SOME LocMemory /\ value_has_type tv v /\
  (?x. bop = Var x /\ ptr_covers G tn x s (type_memory_size tv)) /\
  w2n p + type_memory_size tv <= s.vs_alloca_next /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory tv v (w2n p) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `value_has_type entry.type entry.value /\ well_formed_type_value entry.type` by
    (fs[expr_sim_inv_mods_def,vyperTypeInvariantsTheory.state_well_typed_def] >>
     metis_tac[vyperTypeEnvTheory.scope_well_typed_lookup_scopes]) >>
  gvs[place_ptr_rel_def] >>
  drule_all_then assume_tac assignEmptyEntryTypingTheory.assign_empty_entry_type >> gvs[] >>
  drule_then strip_assume_tac exprSimPropsTheory.mem_path_offset_sound >>
  `local_ptrs_rel func cenv ee.scopes s /\ s.vs_alloca_next < dimword (:256)` by
    metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca,
      stateRelProjTheory.stmt_state_rel_alloca_room,exprLoweringPropsTheory.alloca_room_next_lt] >>
  drule_all_then strip_assume_tac nameLoweringPropsTheory.local_ptrs_rel_value >>
  gvs[venomStateTheory.eval_operand_def] >>
  rename1 `FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var root) sz)` >>
  `k + type_memory_size tv <= sz` by decide_tac >>
  `w2n (b + n2w k) = w2n b + k` by
    (irule exprSimPropsTheory.buffer_offset_no_wrap >> qexists_tac `sz` >> decide_tac) >>
  `ptr_covers G tn root s sz /\
   (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
        val_in_memory entry.type entry.value (w2n b) m)` by
    (qpat_assum `ghost_inv_at D lo d cenv cx ee G tn s`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [ghost_inv_at_def]) >>
     disch_then (drule_all_then mp_tac) >> simp[]) >>
  simp[] >>
  conj_tac >- metis_tac[vyperPlaceStatePreservationTheory.evaluate_subscripts_type] >>
  conj_tac >- (irule append_recheck_memory_span >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
  irule targetSubscriptMemoryTheory.mem_path_offset_current_value >>
  qexistsl_tac [`entry.value`,`path`,`entry.type`] >> simp[]
QED

Theorem append_recheck_memory_head_ready[local]:
  expr_sim_inv_mods mods cenv cx env ee /\
  stmt_state_rel H ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\
  lookup_scopes id ee.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL v /\
  evaluate_type (get_tenv cx) et = SOME tv /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) b (SOME loc)
    (Type (ArrayT et (Dynamic cap))) /\
  target_ptr_ok cenv (PlaceR (MemoryPlace id path))
    (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn s /\
  0 <= i /\ Num i < cap /\
  (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sm x) /\
  eval_operand bop s = SOME b /\ eval_operand iop s = SOME (n2w (Num i)) /\
  op_taint tn iop = {} /\ op_prov G iop = NONE ==>
  ?p iw len msg.
    (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sm x) /\
    eval_operand bop s = SOME p /\ eval_operand iop s = SOME iw /\
    op_taint tn iop = {} /\ op_prov G iop = NONE /\
    loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers G tn x s 32) /\
    (!j. w2n p <= j /\ j < w2n p + 32 ==> j NOTIN tn.t_mem) /\
    w2n p + 32 <= s.vs_alloca_next /\ len = mload (w2n p) s /\
    recheck_target_index cx (PlaceR (MemoryPlace id path)) (ValueSubscript (IntV i)) ee =
      (if w2n iw < w2n len then INL () else INR (Error (RuntimeError msg)),ee)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `evaluate_type (get_tenv cx) (ArrayT et (Dynamic cap)) = SOME (ArrayTV tv (Dynamic cap))` by
    (qpat_assum `place_ptr_rel _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [place_ptr_rel_def]) >>
     strip_tac >> gvs[evaluate_type_def,AllCaseEqs()]) >>
  drule_all_then assume_tac append_recheck_memory_path_type >>
  drule_all_then strip_assume_tac append_recheck_memory_live_row >> gvs[] >>
  `?vs. v = ArrayV (DynArrayV vs) /\ LENGTH vs <= cap` by
    (qpat_assum `value_has_type (ArrayTV tv (Dynamic cap)) v` mp_tac >>
     Cases_on `v` >> simp[NoAsms,vyperTypingTheory.value_has_type_def] >>
     rename1 `ArrayV av` >> Cases_on `av` >> simp[NoAsms,vyperTypingTheory.value_has_type_def]) >>
  gvs[] >>
  `cap < dimword (:256)` by
    (qpat_assum `evaluate_type _ (ArrayT _ _) = SOME _`
       (mp_tac o MATCH_MP (cj 1 vyperTypingTheory.evaluate_type_well_formed)) >>
     simp[vyperTypingTheory.well_formed_type_value_def]) >>
  `mload (w2n b) s = n2w (LENGTH vs)` by
    (rewrite_tac[GSYM valueEncodingPropsTheory.mem_word_at_eq_mload] >>
     drule_then irule typedCopyLayoutPtrTheory.dynarray_in_memory_robust_length >>
     simp[mem_agree_outside_def]) >>
  drule_then assume_tac bodyPtrBopInMemoryContentsTheory.dynarray_memory_header_clean >>
  `!j. w2n b <= j /\ j < w2n b + 32 ==> j NOTIN tn.t_mem` by
    (rpt strip_tac >>
     qpat_assum `mem_word_taint _ _ = {}` (mp_tac o REWRITE_RULE
       [ptrDisciplineTheory.mem_word_taint_def,pred_setTheory.EXTENSION,pred_setTheory.GSPECIFICATION]) >>
     disch_then (qspec_then `j - w2n b` mp_tac) >> simp[] >> decide_tac) >>
  `32 <= type_memory_size (ArrayTV tv (Dynamic cap))` by
    simp[valueEncodingTheory.type_memory_size_def] >>
  `ptr_covers G tn x s 32` by
    (irule reasonCopySourcePtrTheory.ptr_covers_mono >> goal_assum (drule_at Any) >> simp[]) >>
  `w2n b + 32 <= s.vs_alloca_next` by decide_tac >>
  qexists_tac `"evaluate_subscripts array_index"` >>
  `Num i < dimword (:256) /\ LENGTH vs < dimword (:256)` by decide_tac >>
  simp[wordsTheory.w2n_n2w,arithmeticTheory.LESS_MOD] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_scopes_def,ignore_bind_def,bind_def,return_def,
       lift_option_type_def,lift_sum_def,evaluate_subscripts_def,
       vyperValueOperationTheory.array_index_def,listTheory.oEL_THM,raise_def] >>
  IF_CASES_TAC >> simp[return_def,raise_def]
QED

Theorem append_recheck_memory_head_none[local]:
  lookup_scopes id ee.scopes = SOME entry /\
  subscripts_type entry.type path = SOME (ArrayTV tv (Fixed cap)) /\
  evaluate_subscripts entry.type entry.value path = INL v /\ value_has_type (ArrayTV tv (Fixed cap)) v /\
  0 <= i /\ Num i < cap ==>
  recheck_target_index cx (PlaceR (MemoryPlace id path)) (ValueSubscript (IntV i)) ee =
    (INL (),ee)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?xs. v = ArrayV (SArrayV xs)` by
    (qpat_assum `value_has_type (ArrayTV tv (Fixed cap)) v` mp_tac >>
     Cases_on `v` >> simp[NoAsms,vyperTypingTheory.value_has_type_def] >>
     rename1 `ArrayV av` >> Cases_on `av` >> simp[NoAsms,vyperTypingTheory.value_has_type_def]) >>
  Cases_on `ALOOKUP xs (Num i)` >>
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_scopes_def,ignore_bind_def,bind_def,return_def,lift_option_type_def,
       lift_sum_def,evaluate_subscripts_def,vyperArrayTheory.array_index_sarray]
QED

(* A fixed memory ancestor has no saved pointer triple: the declaration
   witness, not a pointer relation, identifies its type at the current cut. *)
Theorem append_recheck_fixed_type_transfer[local]:
  cenv.ce_var_type id = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME root_ty /\
  subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
  expr_sim_inv_mods mods cenv cx env ee /\
  lookup_scopes id ee.scopes = SOME entry ==>
  subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac assignEmptyEntryTypingTheory.assign_empty_entry_type >> gvs[]
QED

(* The step contract converts the transported reference observation into the
 * source result and a ready load at sm.  It is used only after its prefix
 * has passed.  In particular, it does not assert that every deeper path
 * is readable at the start of the guard interval. *)
Theorem target_recheck_run:
  LIST_REL C src tags /\ ancestors = MAP THE (FILTER IS_SOME tags) /\
  compile_recheck_target cenv ancestors sm = ((),sr) /\
  compile_recheck_target (gas_shadow_env sd cenv) ancestors shadow_sm = ((),shadow_sr) /\
  gas_shadow_state sm shadow_sm /\ fn_has_code sm sr func /\
  fn_has_code shadow_sm shadow_sr shadow_func /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  local_ptrs_reserved cenv sm /\ ret_pc_ok cenv sm s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
  P = (\b t J tf. ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\ ci_mono sm b /\
    typed_copy_state_frame sm 0 0 s t /\ t.vs_memory = s.vs_memory /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x))) /\
  (!pre pv sel suffix.
     pre ++ (pv,sel)::suffix = src /\
     recheck_target_indices cx pre ee = (INL (),ee) /\ C (pv,sel) NONE ==>
     recheck_target_index cx pv sel ee = (INL (),ee)) /\
  (!pre pv sel suffix h rest a shadow_a t J tf.
     pre ++ (pv,sel)::suffix = src /\
     recheck_target_indices cx pre ee = (INL (),ee) /\ C (pv,sel) (SOME h) /\
     compile_recheck_target cenv (h::rest) a = ((),sr) /\
     compile_recheck_target (gas_shadow_env sd cenv) (h::rest) shadow_a = ((),shadow_sr) /\
     gas_shadow_state a shadow_a /\ fn_has_code a sr func /\ fn_has_code shadow_a shadow_sr shadow_func /\
     P a t J tf ==>
     (?b bh u Gn tk.
        recheck_target_index cx pv sel ee = (INL (),ee) /\
        compile_recheck_target cenv rest b = ((),sr) /\
        compile_recheck_target (gas_shadow_env sd cenv) rest bh = ((),shadow_sr) /\
        gas_shadow_state b bh /\ fn_has_code b sr func /\ fn_has_code bh shadow_sr shadow_func /\
        P b u Gn tk /\
        (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t,J,tf) [] (OK u,Gn,tk))) \/
     (?msg u Gn tk.
        recheck_target_index cx pv sel ee = (INR (Error (RuntimeError msg)),ee) /\
        (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (t,J,tf) []
          (Abort Revert_abort u,Gn,tk)))) ==>
  SND (recheck_target_indices cx src ee) = ee /\
  (case FST (recheck_target_indices cx src ee) of
     INL _ => ?t J tf.
       (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,J,tf)) /\
       ~t.vs_halted /\ t.vs_current_bb = sr.cs_current_bb /\
       t.vs_inst_idx = LENGTH sr.cs_current_insts /\ ci_mono sm sr /\
       typed_copy_state_frame sm 0 0 s t /\ t.vs_memory = s.vs_memory /\
       t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
       t.vs_labels = s.vs_labels /\ allocas_from lo t /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
       tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
       tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
       (!x. not_fresh_at sm x ==> not_fresh_at sr x /\ lookup_var x t = lookup_var x s /\
          FLOOKUP J x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
       local_ptrs_reserved cenv sr /\ ret_pc_ok cenv sr t /\
       (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sr x) /\
       (return_buf_frame d cenv sm s ==> return_buf_frame d cenv sr t) /\
       (fn_inst_ids_distinct func /\ alloca_inv s /\ alloca_history func s ==> alloca_history func t) /\
       (!H. stmt_state_rel H ctx func cenv cx ee s ==> stmt_state_rel H ctx func cenv cx ee t) /\
       (!D. ghost_inv_at D lo d cenv cx ee G tn s ==> ghost_inv_at D lo d cenv cx ee J tf t)
   | INR ex => ?u J tf.
       (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
         (Abort Revert_abort u,J,tf)) /\
       create_size_exit_ok ctx (INR ex : unit + exception) (Abort Revert_abort u) /\
       (!H tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) (J,tf)
          (Abort Revert_abort u) /\ halt_exit H cx ee (INR ex : unit + exception) (Abort Revert_abort u)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- simp[vyperEvalFrameTheory.recheck_target_indices_state] >>
  qpat_x_assum `ancestors = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`whole` |-> `src`,`sf` |-> `sr`,`sh` |-> `shadow_sr`] append_recheck_list_run) >>
  (impl_tac >- (conj_tac >- simp[] >> conj_tac >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then [`src`,`tags`,`[]`,`sm`,`shadow_sm`,`s`,`G`,`tn`] mp_tac) >>
  (impl_tac >- simp[recheck_target_indices_def,return_def,ci_mono_refl]) >>
  Cases_on `FST (recheck_target_indices cx src ee)` >> simp[] >> strip_tac
  >- suspend "pass" >>
  qexistsl_tac [`u`,`J`,`tf`] >>
  simp[bodyPtrDefsTheory.stmt_exit_ptr_def,exprSimDefsTheory.halt_exit_def,
       exprSimDefsTheory.expr_exit_def,createSizeExitTheory.create_size_exit_ok_def,
       createSizeExitTheory.oversized_create_abort_def]
QED

Resume target_recheck_run[pass]:
  drule_all_then (map_every assume_tac o CONJUNCTS)
    (Q.INST [`a` |-> `sm`,`q` |-> `sr`,`Gf` |-> `J`,`es` |-> `ee`] append_recheck_rebase) >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
   t.vs_labels = s.vs_labels /\
   (!x. not_fresh_at sm x ==> lookup_var x t = lookup_var x s)` by
    fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality] >>
  `allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (drule append_recheck_allocas_frame >> simp[]) >>
  `!x. not_fresh_at sm x ==> not_fresh_at sr x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  qexistsl_tac [`t`,`J`,`tf`] >> simp[] >> strip_tac >>
  qpat_assum `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) _ [] (OK t,J,tf)`
    (qspec_then `ARB` mp_tac) >>
  qpat_assum `alloca_inv s` mp_tac >>
  qpat_assum `alloca_history func s` mp_tac >>
  qpat_assum `fn_inst_ids_distinct func` mp_tac >>
  POP_ASSUM_LIST kall_tac >>
  metis_tac[bodyFullPathHistoryTheory.body_full_path_alloca_history]
QED

Finalise target_recheck_run

Theorem append_nested_recheck_run:
  LIST_REL C src tags /\ ancestors = MAP THE (FILTER IS_SOME tags) /\
  compile_recheck_target cenv ancestors sm = ((),sr) /\
  compile_recheck_target (gas_shadow_env sd cenv) ancestors shadow_sm = ((),shadow_sr) /\
  gas_shadow_state sm shadow_sm /\ fn_has_code sm sr func /\
  fn_has_code shadow_sm shadow_sr shadow_func /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  local_ptrs_reserved cenv sm /\ ret_pc_ok cenv sm s /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
  (!pre pv sel rest tag.
     pre ++ (pv,sel)::rest = src /\
     recheck_target_indices cx pre ee = (INL (),ee) /\ C (pv,sel) tag ==>
     case tag of
       NONE => recheck_target_index cx pv sel ee = (INL (),ee)
     | SOME (bop,iop,loc) =>
       ?p iw len msg.
         (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sm x) /\
         eval_operand bop s = SOME p /\ eval_operand iop s = SOME iw /\
         op_taint tn iop = {} /\ op_prov G iop = NONE /\
         ((loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers G tn x s 32) /\
           (!i. w2n p <= i /\ i < w2n p + 32 ==> i NOTIN tn.t_mem) /\
           w2n p + 32 <= s.vs_alloca_next /\ len = mload (w2n p) s) \/
          (?tr. loc = (if tr then LocTransient else LocStorage) /\
           op_taint tn bop = {} /\ key_taint (if tr then tn.t_trans else tn.t_stor) p = {} /\
           len = (if tr then tload p s else sload p s))) /\
         recheck_target_index cx pv sel ee =
           (if w2n iw < w2n len then INL () else INR (Error (RuntimeError msg)),ee)) ==>
  SND (recheck_target_indices cx src ee) = ee /\
  (case FST (recheck_target_indices cx src ee) of
     INL _ => ?t J tf.
       (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,J,tf)) /\
       ~t.vs_halted /\ t.vs_current_bb = sr.cs_current_bb /\
       t.vs_inst_idx = LENGTH sr.cs_current_insts /\ ci_mono sm sr /\
       typed_copy_state_frame sm 0 0 s t /\ t.vs_memory = s.vs_memory /\
       t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
       t.vs_labels = s.vs_labels /\ allocas_from lo t /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
       tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
       tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
       (!x. not_fresh_at sm x ==> not_fresh_at sr x /\ lookup_var x t = lookup_var x s /\
          FLOOKUP J x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
       local_ptrs_reserved cenv sr /\ ret_pc_ok cenv sr t /\
       (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sr x) /\
       (return_buf_frame d cenv sm s ==> return_buf_frame d cenv sr t) /\
       (fn_inst_ids_distinct func /\ alloca_inv s /\ alloca_history func s ==> alloca_history func t) /\
       (!H. stmt_state_rel H ctx func cenv cx ee s ==> stmt_state_rel H ctx func cenv cx ee t) /\
       (!D. ghost_inv_at D lo d cenv cx ee G tn s ==> ghost_inv_at D lo d cenv cx ee J tf t)
   | INR ex => ?u J tf.
       (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
         (Abort Revert_abort u,J,tf)) /\
       create_size_exit_ok ctx (INR ex : unit + exception) (Abort Revert_abort u) /\
       (!H tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) (J,tf)
          (Abort Revert_abort u) /\ halt_exit H cx ee (INR ex : unit + exception) (Abort Revert_abort u)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `P = \b t J tf. ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\ ci_mono sm b /\
    typed_copy_state_frame sm 0 0 s t /\ t.vs_memory = s.vs_memory /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP G x /\
       op_taint tf (Var x) = op_taint tn (Var x))` >>
  mp_tac target_recheck_run >>
  (impl_tac >- (asm_rewrite_tac[] >>
    conj_tac >- simp[Abbr `P`] >>
    conj_tac >- (rpt strip_tac >> first_x_assum (drule_all_then mp_tac) >> simp[]) >>
    suspend "head")) >>
  disch_then ACCEPT_TAC
QED

Resume append_nested_recheck_run[head]:
  qx_genl_tac [`pre`,`pv`,`sel`,`suffix`,`h`,`rest`,`a`,`shadow_a`,`t`,`J`,`tf`] >>
  PairCases_on `h` >> rename1 `C (pv,sel) (SOME (bop,iop,loc))` >>
  simp[Abbr `P`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!pre pv sel rest tag. _`
    (qspecl_then [`pre`,`pv`,`sel`,`suffix`,`SOME (bop,iop,loc)`] mp_tac) >>
  (impl_tac >- simp[listTheory.APPEND_ASSOC]) >> simp[] >>
  disch_then (qx_choosel_then [`p`,`iw`,`len`,`msg`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all_then (map_every assume_tac o CONJUNCTS) append_recheck_head_transport >>
  `allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (drule append_recheck_allocas_frame >> simp[]) >>
  `local_ptrs_reserved cenv a /\ ret_pc_ok cenv a t` by
    (drule_all append_recheck_rebase >> simp[]) >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  mp_tac (Q.INST [`s` |-> `t`,`G` |-> `J`,`tn` |-> `tf`,
    `sf` |-> `sr`,`shadow_sf` |-> `shadow_sr`] append_nested_recheck_head_run) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`q`,`shadow_q`] (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `w2n iw < w2n len` >> simp[] >>
  qpat_x_assum `if w2n iw < w2n len then _ else _` mp_tac >> simp[]
  >- (disch_then (qx_choosel_then [`u`,`Gn`,`tk`] (map_every assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`q`,`shadow_q`,`u`,`Gn`,`tk`] >> simp[] >>
      `!x. not_fresh_at a x ==> FLOOKUP Gn x = FLOOKUP J x /\
         op_taint tk (Var x) = op_taint tf (Var x)` by metis_tac[] >>
      drule_all_then (map_every assume_tac o CONJUNCTS) append_recheck_frame_trans >> simp[]) >>
  strip_tac >> metis_tac[]
QED

Finalise append_nested_recheck_run

Theorem append_reference_stmt_admissible[local]:
  gas_admissible (eval_stmt cx (Append t e)) (stmt_res_ok lctx) es ==>
  gas_admissible (eval_target_reference cx t)
    (\res. target_res_ok (case res of INL _ => INL (Value NoneV) | INR ex => INR ex)) es
Proof
  disch_tac >> rw[gasContextTheory.gas_admissible_def] >> Cases_on `res`
  >- simp[targetPlaceSimDefsTheory.target_res_ok_def] >>
  rename1 `eval_target_reference cx t (es with gas_obs := gs) = (INR ex,ee)` >>
  `eval_stmt cx (Append t e) (es with gas_obs := gs) = (INR ex,ee)` by
    simp[cj 1 append_nested_reference_splice,bind_def] >>
  `stmt_res_ok lctx (INR ex)` by metis_tac[gasContextTheory.gas_admissible_def] >>
  `no_control_exc ex` by
    (`eval_target_place cx t (es with gas_obs := gs) = (INR ex,ee)` by
       (dxrule_then assume_tac (iffRL (cj 2 eval_base_place_reference_bridge)) >>
        simp[eval_target_place_eq,bind_def]) >>
     metis_tac[vyperExprNoControlTheory.eval_target_place_no_control]) >>
  gvs[stmtSimDefsTheory.stmt_res_ok_def,targetPlaceSimDefsTheory.target_res_ok_def,
      no_control_exc_def]
QED

Theorem append_conditional_cont_frame[local]:
  storage_trace_frame
    (ignore_bind (if target_argument_rechecks cx t e then recheck_target_indices cx src
                  else return ()) (append_place cx p v))
Proof
  Cases_on `target_argument_rechecks cx t e` >> simp[]
  >- (Induct_on `src`
      >- (`ignore_bind (recheck_target_indices cx []) (append_place cx p v) =
            append_place cx p v` by
            simp[FUN_EQ_THM,recheck_target_indices_def,ignore_bind_def,bind_def,return_def] >>
          simp[storage_trace_frame_append_place]) >>
      gen_tac >> PairCases_on `h` >>
      `ignore_bind (recheck_target_indices cx ((h0,h1)::src)) (append_place cx p v) =
       ignore_bind (recheck_target_index cx h0 h1)
         (ignore_bind (recheck_target_indices cx src) (append_place cx p v))` by
        (simp[FUN_EQ_THM,recheck_target_indices_def,ignore_bind_def,bind_def] >>
         gen_tac >> Cases_on `recheck_target_index cx h0 h1 x` >> Cases_on `q` >> simp[]) >>
      pop_assum (once_rewrite_tac o single) >>
      irule storage_trace_frame_ignore_bind >> simp[] >>
      Cases_on `h0` >> simp[recheck_target_index_def,storage_trace_frame_return,
        storage_trace_frame_ignore_bind,storage_trace_frame_extend_place]) >>
  simp[ignore_bind_def,bind_return,storage_trace_frame_append_place]
QED

Theorem append_reference_stmt_tail_frame[local]:
  !ref. storage_trace_frame
    ((\(pv,src). bind (get_place pv) (\p.
      bind (bind (eval_expr cx e) (read_result cx)) (\v.
        ignore_bind (if target_argument_rechecks cx t e then recheck_target_indices cx src
                     else return ()) (append_place cx p v)))) ref)
Proof
  Cases >> simp[] >>
  irule storage_trace_frame_bind_all >> simp[storage_trace_frame_get_place] >>
  gen_tac >> irule storage_trace_frame_bind_all >>
  simp[evaluate_storage_trace_frame,storage_trace_frame_read_result,
       storage_trace_frame_bind] >>
  gen_tac >> irule append_conditional_cont_frame
QED

Theorem append_reference_memory_lineage[local]:
  !bt st pv sites mid id path sel.
    eval_target_reference cx bt st = (INL (pv,sites),mid) /\
    MEM (PlaceR (MemoryPlace id path),sel) sites ==>
    ?tail. pv = PlaceR (MemoryPlace id (path ++ sel::tail))
Proof
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  rpt conj_tac
  >- simp[evaluate_def,bind_def,ignore_bind_def,get_scopes_def,type_check_def,
          assert_def,return_def,raise_def,AllCaseEqs()]
  >- (gen_tac >> PairCases_on `nsid` >>
      simp[evaluate_def,bind_def,return_def,AllCaseEqs()] >> rpt strip_tac >> gvs[])
  >- (rpt gen_tac >> strip_tac >>
      simp[Once evaluate_def,bind_def,pairTheory.UNCURRY,return_def,AllCaseEqs()] >>
      (rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[listTheory.MEM_APPEND])
      >- (first_x_assum (drule_all_then strip_assume_tac) >> gvs[] >>
          drule_then SUBST1_TAC targetPlaceSimTheory.aug_place_extend_name_memory >>
          simp[GSYM listTheory.APPEND_ASSOC]) >>
      gvs[] >> drule_then SUBST1_TAC targetPlaceSimTheory.aug_place_extend_name_memory >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def,bind_def,pairTheory.UNCURRY,return_def,AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> Cases_on `x` >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >> gvs[] >>
  drule_then SUBST1_TAC targetPlaceSimTheory.aug_place_extend_name_memory >> simp[GSYM listTheory.APPEND_ASSOC]
QED

Theorem append_recheck_memory_lookup[local]:
  eval_target_reference cx bt st = (INL (pv,sites),mid) /\
  MEM (PlaceR (MemoryPlace id path),sel) sites /\
  place_readable cx mid pv /\ MAP FDOM mid.scopes = MAP FDOM ee.scopes ==>
  ?entry. lookup_scopes id ee.scopes = SOME entry
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac append_reference_memory_lineage >>
  `IS_SOME (lookup_scopes id mid.scopes)` by
    (Cases_on `lookup_scopes id mid.scopes` >>
     gvs[place_readable_def,read_place_def,get_scopes_def,bind_def,return_def,
         lift_option_type_def,raise_def]) >>
  drule vyperTypeEnvPreservationTheory.lookup_scopes_is_some_same_fdoms >>
  disch_then (qspec_then `id` mp_tac) >>
  simp[GSYM optionTheory.IS_SOME_EXISTS]
QED

Theorem append_recheck_memory_cut[local]:
  eval_target_reference cx bt st = (INL (pv,src),mid) /\
  pre ++ (PlaceR (MemoryPlace id path),sel)::rest = src /\
  place_readable cx mid pv /\ MAP FDOM mid.scopes = MAP FDOM ee.scopes /\
  expr_sim_inv_mods mods cenv cx env ee ==>
  ?entry. lookup_scopes id ee.scopes = SOME entry /\
    value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
    (!p v q. path = p ++ ValueSubscript v::q ==>
      MEM (PlaceR (MemoryPlace id p),ValueSubscript v) pre)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM (PlaceR (MemoryPlace id path),sel) src` by
    (qpat_assum `pre ++ _::_ = src` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     simp[listTheory.MEM_APPEND]) >>
  drule_all_then strip_assume_tac append_recheck_memory_lookup >>
  `EVERY scope_well_typed ee.scopes` by
    fs[expr_sim_inv_mods_def,vyperTypeInvariantsTheory.state_well_typed_def] >>
  drule_all_then strip_assume_tac vyperTypeEnvTheory.scope_well_typed_lookup_scopes >>
  qexists_tac `entry` >> simp[] >>
  qpat_assum `eval_target_reference _ _ _ = _` mp_tac >>
  qpat_assum `pre ++ _::_ = src` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,listTheory.APPEND] >>
  metis_tac[append_recheck_reference_memory_prefix]
QED

Theorem append_recheck_index_gas:
  (!tr slot kt vt sel.
    recheck_target_index cx (HashMapRef tr slot kt vt) sel (ee with gas_obs := tail) =
    (FST (recheck_target_index cx (HashMapRef tr slot kt vt) sel ee),ee with gas_obs := tail)) /\
  (!tr slot et bd i.
    recheck_target_index cx (PlaceR (StoragePlace tr slot (ArrayTV et bd)))
      (ValueSubscript (IntV i)) (ee with gas_obs := tail) =
    (FST (recheck_target_index cx (PlaceR (StoragePlace tr slot (ArrayTV et bd)))
      (ValueSubscript (IntV i)) ee),ee with gas_obs := tail)) /\
  (!id path sel.
    recheck_target_index cx (PlaceR (MemoryPlace id path)) sel (ee with gas_obs := tail) =
    (FST (recheck_target_index cx (PlaceR (MemoryPlace id path)) sel ee),ee with gas_obs := tail))
Proof
  conj_tac >- simp[recheck_target_index_def,return_def] >>
  conj_tac
  >- (rpt gen_tac >> Cases_on `tr` >> Cases_on `bd` >>
      simp[recheck_target_index_def,ignore_bind_def,bind_def,return_def,
           targetSubscriptStorageTheory.extend_place_storage_array_index,
           vyperStorageBackendTheory.get_storage_def] >> rpt IF_CASES_TAC >> simp[]) >>
  rpt gen_tac >>
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_scopes_def,ignore_bind_def,bind_def,return_def,lift_option_type_def,lift_sum_def] >>
  Cases_on `lookup_scopes id ee.scopes` >> simp[bind_def,return_def,raise_def] >>
  rename1 `lookup_scopes id ee.scopes = SOME entry` >>
  Cases_on `subscripts_type entry.type path` >> simp[bind_def,return_def,raise_def] >>
  Cases_on `evaluate_subscripts entry.type entry.value path` >> simp[bind_def,return_def,raise_def] >>
  rename1 `subscripts_type entry.type path = SOME ty` >>
  rename1 `evaluate_subscripts entry.type entry.value path = INL v` >>
  Cases_on `evaluate_subscripts ty v [sel]` >> simp[bind_def,return_def,raise_def]
QED

Theorem append_recheck_list_gas:
  !src. (!pv sel. MEM (pv,sel) src ==> !tail.
    recheck_target_index cx pv sel (ee with gas_obs := tail) =
    (FST (recheck_target_index cx pv sel ee),ee with gas_obs := tail)) ==>
  !tail. recheck_target_indices cx src (ee with gas_obs := tail) =
    (FST (recheck_target_indices cx src ee),ee with gas_obs := tail)
Proof
  Induct >- simp[recheck_target_indices_def,return_def] >>
  gen_tac >> PairCases_on `h` >> simp[recheck_target_indices_def] >> strip_tac >>
  `recheck_target_index cx h0 h1 (ee with gas_obs := ee.gas_obs) =
   (FST (recheck_target_index cx h0 h1 ee),ee with gas_obs := ee.gas_obs)` by metis_tac[] >>
  fs[evaluation_state_component_equality] >>
  Cases_on `FST (recheck_target_index cx h0 h1 ee)` >> simp[]
QED

Theorem append_place_ptr_ghost_frame[local]:
  target_ptr_ok cenv (PlaceR p) (Var x,loc,tag) G tn s /\
  op_taint tf (Var x) = {} /\ not_fresh_at a x /\ local_ptrs_reserved cenv a /\
  (!y. not_fresh_at a y ==> FLOOKUP J y = FLOOKUP G y) ==>
  target_ptr_ok cenv (PlaceR p) (Var x,loc,tag) J tf q
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule targetPtrFactsTheory.target_ptr_ok_operand_transport >> simp[] >>
  qexistsl_tac [`G`,`(Var x,loc,tag)`,`s`,`tn`] >> simp[ptrDisciplineTheory.op_prov_def] >>
  fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >> metis_tac[]
QED

Theorem append_expr_val_at_recheck_frame[local]:
  expr_val_at cenv cx sty sp sm es v (Var xs) u /\
  local_ptrs_reserved cenv sm /\ not_fresh_at sm xs /\ ci_mono sm sr /\
  gu.vs_allocas = u.vs_allocas /\
  (!p. not_fresh_at sm p ==> lookup_var p gu = lookup_var p u) ==>
  expr_val_at cenv cx sty sp sr es v (Var xs) gu
Proof
  strip_tac >>
  `!id k sz. local_region cenv es.scopes gu id k sz <=>
             local_region cenv es.scopes u id k sz` by
    (fs[local_ptrs_reserved_def,local_region_def] >> metis_tac[]) >>
  fs[loweringPostsTheory.expr_val_at_def,venomStateTheory.eval_operand_def,ci_mono_def] >>
  qx_gen_tac `tv` >> strip_tac >>
  qpat_x_assum `!tv. evaluate_type _ _ = SOME tv /\ _ ==> _`
    (qspec_then `tv` mp_tac) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `w` strip_assume_tac)) >>
  qexists_tac `w` >> simp[]
  >- (`aid < sr.cs_next_id` by decide_tac >>
      disj1_tac >> qexistsl_tac [`aid`,`b`,`sz`] >> simp[] >>
      first_assum ACCEPT_TAC) >>
  disj2_tac >> disj1_tac >> qexistsl_tac [`n`,`b`,`sz`] >> simp[]
QED

Triviality append_immutable_source:
  ALOOKUP ee.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
  subscripts_type itv path = SOME (ArrayTV tv (Dynamic cap)) /\
  evaluate_subscripts itv iv path = INL (ArrayV (DynArrayV vs)) /\
  value_has_type tv v ==>
  !tail. append_place cx (ImmutablePlace owner id path) v (ee with gas_obs := tail) =
    if LENGTH vs < cap then
      write_place cx (ImmutablePlace owner id path) (ArrayV (DynArrayV (vs ++ [v])))
        (ee with gas_obs := tail)
    else (INR (Error (RuntimeError "append overflow")),ee with gas_obs := tail)
Proof
  strip_tac >> gen_tac >>
  `safe_cast tv v = SOME v` by simp[vyperTypingTheory.safe_cast_well_typed] >>
  simp[append_place_def, place_type_value_def, read_place_def, get_immutables_def,
       get_address_immutables_def, lift_option_type_def, lift_sum_def, bind_def,
       ignore_bind_def, return_def, raise_def, vyperValueOperationTheory.append_element_def,
       vyperValueTheory.compatible_bound_def, SNOC_APPEND, arithmeticTheory.ADD1] >>
  Cases_on `LENGTH vs < cap` >>
  simp[return_def,raise_def,DECIDE ``n+1 <= m <=> n < m:num``]
QED

Triviality append_immutable_code_parts:
  cenv.ce_is_ctor /\ fn_has_code a0 a9 func /\
  compile_dynarray_append cenv bop src 32 stride elem sty cap prim LocCode a0 = ((),a9) ==>
  ?len valid data off dst next a1 a2 a3 a4 a5 a6 a7 a8.
    compile_ptr_load T cenv.ce_imm_alloca LocCode bop a0 = (len,a1) /\
    emit_op LT [len; Lit (n2w cap)] a1 = (valid,a2) /\
    emit_void ASSERT [valid] a2 = ((),a3) /\
    emit_op ADD [bop; Lit 32w] a3 = (data,a4) /\
    emit_op MUL [len; Lit (n2w stride)] a4 = (off,a5) /\
    emit_op ADD [data; off] a5 = (dst,a6) /\
    (if prim then compile_imm_store_word cenv.ce_imm_alloca dst src
             else compile_imm_store_words cenv.ce_imm_alloca src dst (stride DIV 32) 0)
      a6 = ((),a7) /\
    emit_op ADD [len; Lit 1w] a7 = (next,a8) /\
    compile_imm_store_word cenv.ce_imm_alloca bop next a8 = ((),a9) /\
    ci_mono a0 a3 /\ ci_mono a3 a6 /\ ci_mono a6 a7 /\
    ci_mono a7 a8 /\ ci_mono a8 a9 /\
    fn_has_code a0 a3 func /\ fn_has_code a3 a6 func /\
    fn_has_code a6 a7 func /\ fn_has_code a7 a8 func /\ fn_has_code a8 a9 func
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_dynarray_append_def,contextTheory.compile_ptr_store_def,
    comp_ignore_bind_def,comp_bind_def,comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  rename1 `compile_ptr_load T _ LocCode bop a0 = (len,a1)` >>
  rename1 `emit_op LT [len; Lit (n2w cap)] a1 = (valid,a2)` >>
  rename1 `emit_void ASSERT [valid] a2 = ((),a3)` >>
  rename1 `emit_op ADD [bop; Lit 32w] a3 = (data,a4)` >>
  rename1 `emit_op MUL [len; Lit (n2w stride)] a4 = (off,a5)` >>
  rename1 `emit_op ADD [data; off] a5 = (dst,a6)` >>
  rename1 `emit_op ADD [len; Lit 1w] a7 = (next,a8)` >>
  `ci_mono a0 a1 /\ ci_mono a1 a2 /\ ci_mono a2 a3` by
    metis_tac[ci_mono_compile_ptr_load,typed_copy_emit_op_mono,ci_mono_emit_void,pairTheory.SND] >>
  `ci_mono a3 a4 /\ ci_mono a4 a5 /\ ci_mono a5 a6 /\ ci_mono a7 a8` by
    metis_tac[typed_copy_emit_op_mono] >>
  `ci_mono a6 a7` by
    (Cases_on `prim` >> fs[] >>
     metis_tac[ci_mono_compile_imm_store_word,ci_mono_compile_imm_store_words,pairTheory.SND]) >>
  `ci_mono a8 a9` by metis_tac[ci_mono_compile_imm_store_word,pairTheory.SND] >>
  `ci_mono a0 a3 /\ ci_mono a3 a6` by metis_tac[ci_mono_trans] >>
  simp[] >>
  `cs_extends a0 a3 /\ cs_extends a3 a6 /\ cs_extends a6 a7 /\
   cs_extends a7 a8 /\ cs_extends a8 a9` by fs[ci_mono_def] >>
  map_every (fn fact => qpat_assum fact mp_tac)
    [`fn_has_code a0 a9 func`,`cs_extends a0 a3`,`cs_extends a3 a6`,
     `cs_extends a6 a7`,`cs_extends a7 a8`,`cs_extends a8 a9`] >>
  POP_ASSUM_LIST kall_tac >>
  metis_tac[fragExecTheory.fn_has_code_split,compileEnvTheory.cs_extends_trans]
QED

Triviality append_accesses_include:
  (!key. MEM (WriteAcc (StateRef key)) writes ==>
         target_root t = TopLevelNameTarget key) ==>
  !src id. MEM (WriteAcc (StateRef (src,id)))
    (expr_accesses mods (target_to_expr t) ++ expr_accesses mods e ++ writes) ==>
    MEM (WriteAcc (StateRef (src,id))) (stmts_accesses mods [Append t e])
Proof
  strip_tac >>
  assume_tac targetPlaceSimCasesBaseTheory.pop_target_accesses >>
  `!t key. target_root t = TopLevelNameTarget key ==>
           MEM (WriteAcc (StateRef key)) (accesses_target t)` by
    (recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
     simp[targetPlaceSimTheory.target_root_def,accesses_expr_def]) >>
  simp[expr_accesses_def,stmts_accesses_def,accesses_stmt_def,
       int_calls_stmt_def,reached_functions_def,MAP_APPEND,FLAT_APPEND,MEM_APPEND,
       MEM_MAP,MEM_FLAT] >> metis_tac[]
QED

Theorem immutable_recheck_index_gas:
  recheck_target_index cx (PlaceR (ImmutablePlace owner id path)) sel (ee with gas_obs := tail) =
  (FST (recheck_target_index cx (PlaceR (ImmutablePlace owner id path)) sel ee),
   ee with gas_obs := tail)
Proof
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_immutables_def,get_address_immutables_def,ignore_bind_def,bind_def,
       return_def,lift_option_type_def,lift_sum_def] >>
  Cases_on `ALOOKUP ee.immutables cx.txn.target` >> simp[bind_def,return_def,raise_def] >>
  rename1 `ALOOKUP ee.immutables cx.txn.target = SOME imms` >>
  Cases_on `FLOOKUP (get_source_immutables owner imms) id` >>
  simp[bind_def,return_def,raise_def] >>
  rename1 `FLOOKUP (get_source_immutables owner imms) id = SOME entry` >>
  Cases_on `subscripts_type (FST entry) path` >> simp[bind_def,return_def,raise_def] >>
  Cases_on `evaluate_subscripts (FST entry) (SND entry) path` >>
  simp[bind_def,return_def,raise_def] >>
  rename1 `subscripts_type (FST entry) path = SOME ty` >>
  rename1 `evaluate_subscripts (FST entry) (SND entry) path = INL v` >>
  Cases_on `evaluate_subscripts ty v [sel]` >> simp[bind_def,return_def,raise_def]
QED

val append_immutable_site_prefix_tac =
  qpat_assum `!pre pv sel rest. pre ++ (pv,sel)::rest = sites ==> _`
    (qspecl_then [`pre`,`pv`,`sel`,`suffix`] (fn rule =>
      qpat_assum `pre ++ [(pv,sel)] ++ suffix = sites`
        (qx_choosel_then [`prefix`,`path_tail`] (map_every assume_tac o CONJUNCTS) o
         MATCH_MP rule o PURE_REWRITE_RULE [GSYM APPEND_ASSOC,APPEND])))

val append_immutable_site_descriptor_tac =
  disch_then (qx_choosel_then
    [`site_owner`,`site_id`,`site_path`,`site_ty`,`itv`,`etv`,`bd`,`i`,
     `pre_capture`,`post_capture`,`child`]
    (map_every assume_tac o CONJUNCTS))

val append_immutable_site_root_tac =
  `site_owner = place_src /\ site_id = place_id /\ site_path = prefix` by
    (qpat_assum `(pv,sel) = (PlaceR (ImmutablePlace site_owner site_id site_path),_)`
       mp_tac >>
     qpat_assum `pv = PlaceR (ImmutablePlace place_src place_id prefix)`
       (fn eq => simp[NoAsms,eq])) >>
  qpat_x_assum `site_owner = place_src` SUBST_ALL_TAC >>
  qpat_x_assum `site_id = place_id` SUBST_ALL_TAC >>
  qpat_x_assum `site_path = prefix` SUBST_ALL_TAC >>
  qpat_x_assum `place_src = owner` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `place_id = root_id` (SUBST_ALL_TAC o SYM)

val append_immutable_site_value_tac =
  `env_consistent env cx rhs_state` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
       (ACCEPT_TAC o MATCH_MP exprBodyPrePropsTheory.expr_sim_inv_mods_env)) >>
  `site_ty = root_ty` by
    (`cenv.ce_module_var_type (place_src,place_id) = SOME root_ty` by
       (match_mp_tac (Q.INST [`mods` |-> `cenv.ce_modules`, `exps` |-> `exps`,
          `active` |-> `cenv.ce_module`, `tops` |-> `tops`, `ctx` |-> `ctx`,
          `es` |-> `rhs_state`, `env` |-> `env`, `cx` |-> `cx`]
          bodySimEntryTheory.body_inv_bare_global_type_mods) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `cenv.ce_module_var_type (place_src,place_id) = SOME root_ty` mp_tac >>
     qpat_assum `cenv.ce_module_var_type (place_src,place_id) = SOME site_ty`
       (fn eq => simp[NoAsms,eq])) >>
  qpat_x_assum `site_ty = root_ty` SUBST_ALL_TAC

val append_immutable_site_lookup_tac =
  drule_all_then (qx_choosel_then [`imms`,`iv`] (map_every assume_tac o CONJUNCTS))
    tupleImmutableCursorSourceTheory.tuple_immutable_source_lookup >>
  `state_well_typed rhs_state` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
       (ACCEPT_TAC o cj 2 o REWRITE_RULE [expr_sim_inv_mods_def])) >>
  drule_all_then assume_tac vyperTypeEnvTheory.state_well_typed_immutables_ALOOKUP >>
  drule_all_then (map_every assume_tac o CONJUNCTS)
    vyperTypeEnvTheory.imms_well_typed_get_source_immutables

val append_immutable_site_read_tac =
  `?av. evaluate_subscripts itv iv prefix = INL (ArrayV av) /\
        value_has_type (ArrayTV etv bd) (ArrayV av)` by
    (`?current_value. evaluate_subscripts itv iv prefix = INL current_value` by
       (match_mp_tac (Q.INST [`cx` |-> `cx`, `ee` |-> `rhs_state`, `owner` |-> `place_src`,
          `id` |-> `place_id`, `imms` |-> `imms`, `pre` |-> `pre`]
          (Q.SPECL [`prefix`, `ArrayTV etv bd`] extend_immutable_recheck_path)) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `value_has_type (ArrayTV etv bd) current_value` by
       (match_mp_tac (Q.SPECL [`prefix`,`itv`,`iv`,`ArrayTV etv bd`,`current_value`]
           vyperPlaceStatePreservationTheory.evaluate_subscripts_type) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `value_has_type (ArrayTV etv bd) current_value` mp_tac >>
     Cases_on `current_value` >> simp[NoAsms,Once value_has_type_def] >>
     strip_tac >>
     rename1 `evaluate_subscripts itv iv prefix = INL (ArrayV array_contents)` >>
     qexists_tac `array_contents` >> rpt conj_tac >> first_assum ACCEPT_TAC)

val append_immutable_site_subst_tac =
  `(pv,sel) = (PlaceR (ImmutablePlace place_src place_id prefix),ValueSubscript (IntV i))` by
    first_assum ACCEPT_TAC >>
  qpat_x_assum `(pv,sel) = (PlaceR (ImmutablePlace place_src place_id prefix),ValueSubscript _)`
    (CONJUNCTS_THEN SUBST_ALL_TAC o PURE_REWRITE_RULE [pairTheory.PAIR_EQ])

val append_linked_rhs_exit_tac =
  simp[Abbr `rhsR`,NoAsms] >> rpt gen_tac >> disch_tac >>
  pop_assum mp_tac >> POP_ASSUM_LIST kall_tac >> strip_tac >>
  Cases_on `res` >> Cases_on `r` >> gvs[exprSimDefsTheory.expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[exprSimDefsTheory.expr_exit_def,stmt_exit_ptr_def,exprSimDefsTheory.halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  gvs[exprSimDefsTheory.expr_exit_def,stmt_exit_ptr_def];

fun append_linked_rhs_success_tac success =
  qx_genl_tac [`marks`,`res`,`rhs_state`,`Gr`,`trhs`,`u`] >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon rhs_state.storage_trace)
     rhs_state.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==> (?v. _) /\ _`
    (qspec_then `storage_trace_horizon rhs_state.storage_trace` (drule_then mp_tac)) >>
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `v` (CONJUNCTS_THEN2 SUBST_ALL_TAC
       (map_every assume_tac o CONJUNCTS))) (map_every assume_tac o CONJUNCTS)) >>
  disj1_tac >> qexists_tac `v` >> simp[] >>
  qabbrev_tac `gas_in = mid with gas_obs :=
    gas_explicit marks target_state.vs_gas_readings ++ rhs_state.gas_obs` >>
  `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,rhs_state)` by
    (qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
       (qspec_then `rhs_state.gas_obs` mp_tac) >> simp[Abbr `gas_in`]) >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e gas_in` by
    simp[Abbr `gas_in`,exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state /\
   value_runtime_typed env (expr_type e) v` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  `!H. valid_horizon cx st0 H rhs_state.storage_trace ==>
     expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u /\
     ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> fs[]) >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    simp[storage_trace_frame_bind,evaluate_storage_trace_frame,storage_trace_frame_read_result] >>
  `?trace. rhs_state.storage_trace = mid.storage_trace ++ trace` by
    (drule_all_then mp_tac storage_trace_frame_prefix >> simp[Abbr `gas_in`]) >>
  `!H. valid_horizon cx st0 H rhs_state.storage_trace ==>
       valid_horizon cx st0 H mid.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  `gas_admissible (ignore_bind (if target_argument_overlap cenv.ce_modules t e then
         recheck_target_indices cx src else return ()) (append_place cx p v))
     (stmt_res_ok lctx) rhs_state` by
    (qunabbrev_tac `gas_in` >>
     drule_all (SRULE [SF ETA_ss] stmtSimForRoundsTheory.gas_admissible_bind_tail) >>
     simp[evaluation_state_component_equality]) >>
  `expr_post (storage_trace_horizon rhs_state.storage_trace) ctx func cenv cx e
    gas_in sp sm target_state rhs_state v vop u` by
    (qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==>
       expr_post H _ _ _ _ _ mid _ _ _ rhs_state _ _ _ /\ _`
       (qspec_then `storage_trace_horizon rhs_state.storage_trace`
         (drule_then strip_assume_tac)) >>
     simp[Abbr `gas_in`,exprSimExtract32PostTheory.extract32_expr_post_start_gas_obs]) >>
  success;

Theorem body_append_nested_frag_full[local]:
  !cx t e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv
    env env' ret_ty lctx RetQ es elem cap.
  (!s p mid. eval_target_place cx t s = (INL p,mid) ==>
     body_expr_full_ok_mods mods exps cx e) /\
  body_base_target_full_ok_mods mods exps cx t /\
  ((?base key. t = SubscriptTarget base key) \/
   (?base fld. t = AttributeTarget base fld)) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Append t e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append t e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Append t e) = SOME env' /\
  type_place_target env t = SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append t e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append t e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (Append t e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (Append t e)) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Append t e]) (stmt_env cenv lctx ret_ty (Append t e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Append t e)))
    (eval_stmt cx (Append t e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!raw cs ce. compile_get_target_ptr compile_expr cenv t cs = (raw,ce) ==>
      ?x. FST raw = Var x` by
    (rpt strip_tac >> irule append_nested_target_operand_var >>
     goal_assum (drule_at (Pat `compile_get_target_ptr _ _ _ _ = _`)) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `(?bt idx. t = SubscriptTarget bt idx) \/
    (?bt fld. t = AttributeTarget bt fld)` kall_tac >>
  drule_all_then strip_assume_tac append_main_target_pre >>
  `!mid. expr_sim_inv_mods mods cenv cx env mid ==> expr_body_pre_mods mods cenv cx env e mid` by
    (rpt strip_tac >> irule append_main_rhs_pre >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
     qpat_assum `supported_stmt _ _ _` (irule_at Any) >> simp[]) >>
  `type_widens_to env.type_defs (expr_type e) elem` by
    (drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >> gvs[]) >>
  drule_then (SUBST_ALL_TAC o SYM) bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  `target_argument_rechecks cx t e = target_argument_overlap cenv.ce_modules t e` by
    fs[target_argument_rechecks_def,cj 1 bodyInvSplitTheory.contract_inv_def] >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all stmtSimAppendResolvedTheory.append_resolved_target_prefix >>
  strip_tac >> gvs[] >>
  rename1 `compile_get_target_ptr compile_expr cenv t sa = (r,sp)` >>
  `?x. FST r = Var x` by metis_tac[] >>
  `?ancestors. compile_target_reference compile_expr cenv t sa = ((r,ancestors),sp)` by
    (Cases_on `compile_target_reference compile_expr cenv t sa` >> PairCases_on `q` >>
     drule_then assume_tac append_compile_reference_project >> gvs[]) >>
  irule gasOutcomeInitialDomainModsTheory.gas_outcome_full_mods_initial_domain >>
  simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >> disch_tac >>
  irule_at (Pos last) gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pos hd) append_local_copy_return_sep >>
  qexistsl_tac [`sb`,`sa`,`lctx`,`d`,`cenv`,
    `\H res ee gt r. (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
       (!ir u. r = IntRet ir u ==>
          ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append t e])
            cenv cx s0 tn0 u (SND gt)) /\
       halt_exit H cx ee res r /\ (ctx_has_dalloca ctx ==>
       !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==> allocas_below_fmp s)`] >>
  qexists_tac `\H res ee G tn u. ?cf.
    ~u.vs_halted /\
    (res = INL () ==> ~block_is_terminated sb /\ cf = cenv) /\
    cenv_top_ext cenv cf ee.scopes /\ stmt_state_rel H ctx func cf cx ee u /\
    storage_well_formed_on cx ee (FST H) /\ return_buf_frame d cf sb u /\
    alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    ghost_sites_placed ctx G u /\ s0.vs_alloca_next <= u.vs_alloca_next /\ ghost_inv_at (DF H) lo d cf cx ee G tn u /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
    (!x. not_fresh_at sa x ==> FLOOKUP G x = FLOOKUP G0 x /\
      op_taint tn (Var x) = op_taint tn0 (Var x)) /\
    alloca_frame cenv es sa s0 cf ee u /\
    (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
      (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
        off + sz <= b \/ b + sz' <= off) /\
      off <= i /\ i < off + sz /\ i IN tn.t_mem ==> i IN tn0.t_mem) /\
    ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append t e]) cenv cx s0 tn0 u tn` >>
  simp[] >>
  reverse conj_tac >- (rpt strip_tac >> gvs[] >> qexists_tac `cenv` >> simp[]) >>
  `compile_get_target_ptr compile_expr (gas_shadow_env T cenv) (gas_shadow_target t) shadow_sa =
      (r,SND (compile_get_target_ptr compile_expr (gas_shadow_env T cenv) (gas_shadow_target t) shadow_sa)) /\
   gas_shadow_state sp
     (SND (compile_get_target_ptr compile_expr (gas_shadow_env T cenv) (gas_shadow_target t) shadow_sa))` by
    (Cases_on `compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
                (gas_shadow_target t) shadow_sa` >> simp[] >>
     irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `compile_get_target_ptr _ _ t sa = _` (irule_at Any) >>
     qpat_assum `compile_get_target_ptr _ _ (gas_shadow_target t) shadow_sa = _`
       (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_get_target_ptr_env) >>
  qmatch_asmsub_abbrev_tac `gas_shadow_state sp shadow_sp` >>
  `ci_mono shadow_sa shadow_sp /\ ci_mono shadow_sp shadow_sb /\
   fn_has_code shadow_sa shadow_sp shadow_func /\
   fn_has_code shadow_sp shadow_sb shadow_func` by
    (qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) shadow_sa = _` mp_tac >>
     rewrite_tac[gasShadowTheory.gas_shadow_stmt_def] >> strip_tac >>
     drule_all stmtSimAppendResolvedTheory.append_resolved_target_prefix >>
     simp[] >> metis_tac[]) >>
  drule_then assume_tac append_reference_stmt_admissible >>
  Cases_on `immutable_root cx t` >- suspend "immutable_capture" >>
  `target_pre_mods cenv.ce_modules cenv cx env t es` by
    simp[targetPlaceSimTheory.target_pre_mods_def] >>
  qspecl_then [`cenv`,`cx`] (qx_choose_then `C`
    (CONJUNCTS_THEN2 (assume_tac o GSYM) (map_every assume_tac o CONJUNCTS)))
    append_nested_target_reference_declared_full_kept >>
  qpat_x_assum `!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt
      sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _` mp_tac >>
  disch_then (qspecl_then [`t`,`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,`func`,
    `shadow_func`,`env`,`es`,`st0`,`Type (ArrayT elem (Dynamic cap))`,`sa`,`sp`,
    `shadow_sa`,`shadow_sp`,`r`,`ancestors`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> fs[loweringPostsTheory.ret_pc_ok_def] >>
    rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` >>
  pure_once_rewrite_tac[cj 1 append_nested_reference_splice] >>
  irule append_reference_bind_full >>
  conj_tac >- (gen_tac >> irule append_reference_stmt_tail_frame) >>
  qexists_tac `\H res ee G tn u. Q1 H res ee G tn u /\ ~u.vs_halted /\ ee.gas_obs = []` >>
  reverse (rpt conj_tac)
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` (irule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >> suspend "linked_target_exit")
  >- simp[Abbr `Q1`,PULL_EXISTS] >>
  suspend "linked_target_success"
QED

Resume body_append_nested_frag_full[immutable_capture]:
  `IS_SOME (type_place_target env t)` by simp[] >>
  drule_all_then (qx_choosel_then [`owner`,`root_id`,`root_ty`]
    (map_every assume_tac o CONJUNCTS)) bodyFullTargetRootsTheory.typed_immutable_target_root >>
  `IS_SOME (FLOOKUP cenv.ce_module_vars (owner,root_id))` by
    (qpat_assum `immutable_root cx t ==> _` (drule_then strip_assume_tac) >> gvs[]) >>
  `gas_admissible (eval_target_place cx t) target_place_res_ok es` by
    (rw[gasContextTheory.gas_admissible_def] >> Cases_on `res` >- simp[target_place_res_ok_def] >>
     rename1 `eval_target_place cx t (es with gas_obs := gs) = (INR ex,ee)` >>
     `no_control_exc ex` by drule_then ACCEPT_TAC eval_target_place_no_control >>
     `stmt_res_ok lctx (INR ex)` by
       (irule (INST_TYPE [beta |-> ``:evaluation_state``] gasContextTheory.gas_admissible_result) >>
        qexistsl_tac [`ee`,`es`,`gs`,`eval_stmt cx (Append t e)`] >> simp[] >>
        irule (cj 3 append_nested_reference_splice) >> first_assum ACCEPT_TAC) >>
     gvs[stmtSimDefsTheory.stmt_res_ok_def,target_place_res_ok_def,no_control_exc_def]) >>
  qspecl_then [`cenv`,`cx`] (qx_choose_then `C`
    (CONJUNCTS_THEN2 (assume_tac o GSYM) (map_every assume_tac o CONJUNCTS)))
    (Q.INST [`mods` |-> `cenv.ce_modules`]
      bodyFullExtendImmutableReferenceTheory.body_imm_target_reference_sim_full) >>
  qpat_x_assum `!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es owner root_id st0 ty
      sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _` mp_tac >>
  disch_then (qspecl_then [`t`,`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,
      `func`,`shadow_func`,`env`,`es`,`owner`,`root_id`,`st0`,`ArrayT elem (Dynamic cap)`,
      `sa`,`sp`,`shadow_sa`,`shadow_sp`,`r`,`ancestors`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >-
    (drule_then assume_tac targetIndexPreProjectionTheory.target_indices_pre_mods_index >>
     simp[] >> fs[ret_pc_ok_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` >>
  pure_once_rewrite_tac[cj 1 append_nested_reference_splice] >>
  irule append_reference_bind_full >>
  conj_tac >- (gen_tac >> irule append_reference_stmt_tail_frame) >>
  qexists_tac `\H res ee G tn u. Q1 H res ee G tn u /\ ~u.vs_halted /\ ee.gas_obs = []` >>
  reverse (rpt conj_tac)
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` (irule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >> suspend "immutable_capture_exit")
  >- simp[Abbr `Q1`,PULL_EXISTS] >>
  suspend "immutable_capture_success"
QED

Resume body_append_nested_frag_full[immutable_capture_exit]:
  simp[Abbr `R1`,NoAsms] >> rpt gen_tac >> disch_tac >>
  pop_assum mp_tac >> POP_ASSUM_LIST kall_tac >> strip_tac >>
  Cases_on `res` >> Cases_on `r'` >> gvs[exprSimDefsTheory.expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[exprSimDefsTheory.expr_exit_def,stmt_exit_ptr_def,exprSimDefsTheory.halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  gvs[exprSimDefsTheory.expr_exit_def,stmt_exit_ptr_def]
QED

Resume body_append_nested_frag_full[immutable_capture_success]:
  qx_genl_tac [`target_marks`,`ref`,`mid`,`Gm`,`tm`,`target_state`] >>
  PairCases_on `ref` >> rename1 `INL (pv,src)` >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `!fn inst state. frag_reachable ctx func target_state fn inst state ==>
    dalloca_fmp_headroom inst state` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       (rpt strip_tac >> irule bodyFullIfExpReachTheory.body_inv_no_phi_mods >>
        goal_assum (drule_at (Pat `contract_inv _ _ _ _ _`)) >> qexists `func` >> simp[]) >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ _ target_marks (OK target_state,_,_)`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
     qpat_assum `!bb. MEM bb func.fn_blocks ==> _` mp_tac >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom]) >>
  qunabbrev_tac `Q1` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?owner id path sites tags. _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qabbrev_tac `gas_target = es with gas_obs := gas_explicit target_marks s0.vs_gas_readings` >>
  `eval_target_reference cx t gas_target = (INL (pv,src),mid)` by
    (`mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
     qpat_assum `!tail. eval_target_reference cx t _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC[APPEND_NIL] >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th => REWRITE_TAC[th]) >>
     simp[Abbr `gas_target`]) >>
  qpat_x_assum `pv = PlaceR (ImmutablePlace _ _ _)` SUBST_ALL_TAC >>
  qabbrev_tac `p = ImmutablePlace place_src place_id path` >>
  `eval_target_place cx t gas_target = (INL p,mid)` by
    (qpat_assum `eval_target_reference cx t gas_target = (INL (PlaceR p,_),mid)`
       (mp_tac o MATCH_MP (SPEC_ALL (cj 2 append_nested_reference_splice))) >>
     simp[get_place_def,return_def,Abbr `p`]) >>
  simp[get_place_def,bind_return] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env mid` by
    (irule bodySimAugPlaceLoadTheory.aug_place_target_inv_mods >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     fs[Abbr `gas_target`,exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e mid` by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  `body_const_cells_agree cenv.ce_modules cx env mid` by
    (irule body_const_cells_agree_target >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     simp[body_const_cells_agree_state_updates,Abbr `gas_target`]) >>
  `?trace. mid.storage_trace = es.storage_trace ++ trace` by
    (`storage_trace_frame (eval_target_reference cx t)` by simp[append_reference_trace_frame] >>
     drule_all_then mp_tac storage_trace_frame_prefix >> simp[Abbr `gas_target`]) >>
  `MAP FDOM mid.scopes = MAP FDOM es.scopes` by
    (qpat_assum `eval_target_place cx t gas_target = _`
       (mp_tac o MATCH_MP vyperEvalExprPreservesScopesDomTheory.eval_target_place_preserves_scopes_dom) >>
     simp[Abbr `gas_target`]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) es.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx es s0` by
    metis_tac[] >>
  qpat_assum `imm_target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
      es sa sp s0 mid _ _ _ (ArrayT elem (Dynamic cap)) r target_state`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [bodyFullTargetDefsTheory.imm_target_post_def]) >>
  qpat_x_assum `?off itv iv k ptv v. FLOOKUP cenv.ce_module_vars _ = _ /\ _`
    (qx_choosel_then [`capture_off`,`capture_tv`,`capture_value`,`capture_offset`,`capture_leaf`,`capture_head`]
      (map_every assume_tac o CONJUNCTS)) >>
  `alloca_frame cenv es sa s0 cenv mid target_state` by
    (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.alloca_frame_of_mem_frame) >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`storage_trace_horizon mid.storage_trace`,`ctx`,`cx`,`func`] >>
     simp[]) >>
  PairCases_on `r` >> fs[] >>
  qpat_x_assum `r0 = Var _` SUBST_ALL_TAC >>
  qpat_x_assum `r1 = SOME LocCode` SUBST_ALL_TAC >>
  qpat_x_assum `r2 = SOME (ValPT _)` SUBST_ALL_TAC >>
  `body_expr_full_ok_mods cenv.ce_modules exps cx e` by metis_tac[] >>
  drule_all_then strip_assume_tac append_nested_recheck_code_pair >>
  `ancestors' = MAP THE (FILTER IS_SOME tags)` by
    (qpat_assum `compile_target_reference _ _ t sa = ((_,MAP THE _),sp)` mp_tac >> simp[]) >>
  `gas_admissible (bind (bind (eval_expr cx e) (read_result cx)) (\v.
      ignore_bind (if target_argument_overlap cenv.ce_modules t e then
        recheck_target_indices cx src else return ()) (append_place cx p v)))
     (stmt_res_ok lctx) mid` by
    (qpat_assum `gas_admissible (eval_stmt _ _) _ _`
       (mp_tac o REWRITE_RULE [cj 1 append_nested_reference_splice]) >>
     strip_tac >> drule_all (SRULE [Abbr `gas_target`] stmtSimForRoundsTheory.gas_admissible_bind_tail) >>
     simp[get_place_def,bind_return,evaluation_state_component_equality]) >>
  suspend "immutable_rhs"
QED

Resume body_append_nested_frag_full[immutable_rhs]:
  `local_ptrs_reserved cenv sp` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x)` by
    metis_tac[loweringPostsTheory.ret_pc_ok_def] >>
  `return_buf_frame d cenv sp target_state` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> fs[ci_mono_def]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx elem e mid` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`elem`,`mid`] mp_tac) >>
     simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid target_state /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid Gm tm target_state` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> ?path tags. _` (qspec_then `H` mp_tac) >>
     impl_tac >- (qpat_assum `mid.storage_trace = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
                  first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `imm_target_post H ctx func cenv cx es sa sp s0 mid _ _ _ _ _ target_state`
       (strip_assume_tac o REWRITE_RULE [bodyFullTargetDefsTheory.imm_target_post_def]) >> simp[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sp`,`sm`,`shadow_sp`,`shadow_sm`,`vop`,
    `target_state`,`Gm`,`tm`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e) (read_result cx)) _ rhsQ rhsR` >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all_path >> BETA_TAC >> rpt conj_tac
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[storage_trace_frame_bind,evaluate_storage_trace_frame,storage_trace_frame_read_result]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >>
      qpat_assum `target_argument_rechecks _ _ _ <=> _`
        (once_rewrite_tac o single o SYM) >>
      irule append_conditional_cont_frame)
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee G tn t. rhsQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ rhsQ rhsR` (irule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >> suspend "immutable_rhs_exit") >>
  simp_tac (srw_ss()) [Abbr `rhsQ`] >> suspend "immutable_rhs_success"
QED

Resume body_append_nested_frag_full[immutable_rhs_exit]:
  append_linked_rhs_exit_tac
QED

Resume body_append_nested_frag_full[immutable_rhs_success]:
  qx_genl_tac [`marks`,`res`,`rhs_state`,`Gr`,`trhs`,`u`] >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon rhs_state.storage_trace)
     rhs_state.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==> (?v. _) /\ _`
    (qspec_then `storage_trace_horizon rhs_state.storage_trace` (drule_then mp_tac)) >>
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `v` (CONJUNCTS_THEN2 SUBST_ALL_TAC
       (map_every assume_tac o CONJUNCTS))) (map_every assume_tac o CONJUNCTS)) >>
  disj1_tac >> qexists_tac `v` >> simp[] >>
  qabbrev_tac `gas_in = mid with gas_obs :=
    gas_explicit marks target_state.vs_gas_readings ++ rhs_state.gas_obs` >>
  `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,rhs_state)` by
    (qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
       (qspec_then `rhs_state.gas_obs` mp_tac) >> simp[Abbr `gas_in`]) >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e gas_in` by
    simp[Abbr `gas_in`,exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state /\
   value_runtime_typed env (expr_type e) v` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  `!H. valid_horizon cx st0 H rhs_state.storage_trace ==>
     expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u /\
     ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> fs[]) >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    simp[storage_trace_frame_bind,evaluate_storage_trace_frame,storage_trace_frame_read_result] >>
  `?trace. rhs_state.storage_trace = mid.storage_trace ++ trace` by
    (drule_all_then mp_tac storage_trace_frame_prefix >> simp[Abbr `gas_in`]) >>
  `!H. valid_horizon cx st0 H rhs_state.storage_trace ==>
       valid_horizon cx st0 H mid.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  `gas_admissible (ignore_bind (if target_argument_overlap cenv.ce_modules t e then
         recheck_target_indices cx src else return ()) (append_place cx p v))
     (stmt_res_ok lctx) rhs_state` by
    (qunabbrev_tac `gas_in` >>
     drule_all (SRULE [SF ETA_ss] stmtSimForRoundsTheory.gas_admissible_bind_tail) >>
     simp[evaluation_state_component_equality]) >>
  `expr_post (storage_trace_horizon rhs_state.storage_trace) ctx func cenv cx e
    gas_in sp sm target_state rhs_state v vop u` by
    (qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==>
       expr_post H _ _ _ _ _ mid _ _ _ rhs_state _ _ _ /\ _`
       (qspec_then `storage_trace_horizon rhs_state.storage_trace`
         (drule_then strip_assume_tac)) >>
     simp[Abbr `gas_in`,exprSimExtract32PostTheory.extract32_expr_post_start_gas_obs]) >>
  suspend "immutable_rhs_ready"
QED

Resume body_append_nested_frag_full[immutable_rhs_ready]:
  qabbrev_tac `H = storage_trace_horizon rhs_state.storage_trace` >>
  `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u /\
   ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u` by simp[] >>
  `!x w. not_fresh_at sp x /\ lookup_var x target_state = SOME w ==> lookup_var x u = SOME w` by
    (qpat_assum `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u`
       (ACCEPT_TAC o cj 6 o REWRITE_RULE [expr_post_def])) >>
  `LIST_REL (C sm Gr trhs u) src tags` by
    (irule LIST_REL_mono >>
     qpat_assum `LIST_REL (C sp Gm tm target_state) src tags` (irule_at Any) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (assume_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!a b G tn t J tf u site tag. _ ==> C _ _ _ _ _ _`
       (drule_all_then ACCEPT_TAC)) >>
  suspend "immutable_recheck_setup"
QED

Resume body_append_nested_frag_full[immutable_recheck_setup]:
  `MAP FDOM rhs_state.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,rhs_state)`
       (mp_tac o MATCH_MP stmtSimDefsTheory.eval_read_preserves_scopes_dom) >>
     simp[Abbr `gas_in`]) >>
  `!K. valid_horizon cx st0 K rhs_state.storage_trace ==>
    stmt_state_rel K ctx func cenv cx rhs_state u /\
    storage_well_formed_on cx rhs_state (FST K) /\
    ghost_inv_at (DF K) lo d cenv cx rhs_state Gr trhs u` by
    (qpat_assum `!K. valid_horizon _ _ K rhs_state.storage_trace ==>
       expr_post K ctx func cenv cx e mid sp sm target_state rhs_state v vop u /\ _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[expr_post_def]) >>
  `stmt_state_rel H ctx func cenv cx rhs_state u /\
   storage_well_formed_on cx rhs_state (FST H) /\ dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sp x ==> not_fresh_at sm x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x` by metis_tac[] >>
  `(!x z. not_fresh_at sp x /\ lookup_var x target_state = SOME z ==> lookup_var x u = SOME z) /\
   (!aid b. FLOOKUP target_state.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b)` by
    (qpat_assum `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[expr_post_def]) >>
  `ret_pc_ok cenv sm u` by
    (simp[ret_pc_ok_def] >> rpt strip_tac >>
     qpat_assum `ret_pc_ok cenv sa s0`
       (drule_then strip_assume_tac o REWRITE_RULE [ret_pc_ok_def]) >>
     qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> _`
       (drule_all_then assume_tac) >>
     rename1 `cenv.ce_return_pc = SOME (PtrVar (Var pc) _)` >>
     `not_fresh_at sp pc` by simp[] >>
     qpat_assum `!x z. not_fresh_at sp x /\ lookup_var x target_state = SOME z ==> lookup_var x u = SOME z`
       (qspec_then `pc` (drule_all_then (irule_at Any)))) >>
  `allocas_from lo u` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u`
      (ACCEPT_TAC o cj 7 o REWRITE_RULE [ghost_inv_at_def])) >>
  `return_buf_frame d cenv sm u` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`target_state`,`sp`] >> fs[ci_mono_def]) >>
  suspend "immutable_recheck"
QED

Resume body_append_nested_frag_full[immutable_recheck]:
  qabbrev_tac `overlap = target_argument_overlap cenv.ce_modules t e` >>
  qabbrev_tac `sites = if overlap then src else []` >>
  qabbrev_tac `guard_tags = if overlap then tags else []` >>
  qabbrev_tac `guard_rel = C sm Gr trhs u` >>
  `LIST_REL guard_rel sites guard_tags` by
    (Cases_on `overlap` >> simp[Abbr `sites`,Abbr `guard_tags`,Abbr `guard_rel`]) >>
  `compile_recheck_target cenv (MAP THE (FILTER IS_SOME guard_tags)) sm = ((),sr) /\
   compile_recheck_target (gas_shadow_env T cenv) (MAP THE (FILTER IS_SOME guard_tags)) shadow_sm =
     ((),shadow_sr)` by
    (qpat_assum `(if _ then compile_recheck_target cenv ancestors' else comp_return ()) sm = ((),sr)` mp_tac >>
     qpat_assum `(if _ then compile_recheck_target (gas_shadow_env T cenv) ancestors' else comp_return ())
        shadow_sm = ((),shadow_sr)` mp_tac >>
     qpat_assum `ancestors' = _` (fn eq => PURE_REWRITE_TAC[eq]) >>
     qpat_assum `Abbrev (overlap = _)` (fn th =>
       PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qunabbrev_tac `guard_tags` >> POP_ASSUM_LIST kall_tac >>
     Cases_on `overlap` >> simp[compile_recheck_target_def,comp_return_def]) >>
  `!st. (if overlap then recheck_target_indices cx src else return ()) st =
    recheck_target_indices cx sites st` by
    (Cases_on `overlap` >> simp[Abbr `sites`,recheck_target_indices_def]) >>
  qabbrev_tac `guard_frame = \b t J tf. ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\ ci_mono sm b /\
    typed_copy_state_frame sm 0 0 u t /\ t.vs_memory = u.vs_memory /\
    tf.t_mem = trhs.t_mem /\ tf.t_stor = trhs.t_stor /\
    tf.t_trans = trhs.t_trans /\ tf.t_imm = trhs.t_imm /\
    (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP Gr x /\
       op_taint tf (Var x) = op_taint trhs (Var x))` >>
  mp_tac (Q.INST [`s` |-> `u`,`G` |-> `Gr`,`tn` |-> `trhs`,`ee` |-> `rhs_state`,
    `src` |-> `sites`,`tags` |-> `guard_tags`,`C` |-> `guard_rel`,`P` |-> `guard_frame`,
    `ancestors` |-> `MAP THE (FILTER IS_SOME guard_tags)`,`sd` |-> `T`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] target_recheck_run)) >>
  impl_tac
  >- (simp[Abbr `guard_frame`] >> suspend "immutable_guard_callbacks") >>
  strip_tac >> suspend "immutable_recheck_source"
QED

Resume body_append_nested_frag_full[immutable_recheck_source]:
  `!tail. recheck_target_indices cx sites (rhs_state with gas_obs := tail) =
    (FST (recheck_target_indices cx sites rhs_state),rhs_state with gas_obs := tail)` by
    (irule append_recheck_list_gas >> qx_genl_tac [`pv`,`sel`] >> strip_tac >>
     drule_all_then (qx_choose_then `tag` (mp_tac o cj 2)) listTheory.LIST_REL_MEM_IMP >>
     simp[NoAsms,Abbr `guard_rel`] >>
     qpat_assum `(\sb G tn t site tag. _) = C`
       (fn th => PURE_REWRITE_TAC[GSYM th]) >> BETA_TAC >>
     POP_ASSUM_LIST kall_tac >>
     strip_tac >> gvs[immutable_recheck_index_gas]) >>
  suspend "immutable_recheck_result"
QED

Resume body_append_nested_frag_full[immutable_recheck_result]:
  qpat_x_assum `case FST (recheck_target_indices cx sites rhs_state) of
    INL _ => _ | INR _ => _` mp_tac >>
  Cases_on `FST (recheck_target_indices cx sites rhs_state)` >> simp[NoAsms]
  >- (disch_then (qx_choosel_then [`gu`,`Gg`,`tg`] (map_every assume_tac o CONJUNCTS)) >>
      suspend "immutable_recheck_pass") >>
  disch_then (qx_choosel_then [`aborted`,`Gg`,`tg`] (map_every assume_tac o CONJUNCTS)) >>
  rename1 `FST (recheck_target_indices cx sites rhs_state) = INR ex` >>
  `ex <> HaltException` by
    (qpat_assum `!K tail. stmt_exit_ptr (RetQ K) _ _ _ _ /\ halt_exit K _ _ _ _`
       (qspecl_then [`H`,`[]`] (mp_tac o cj 2)) >>
     simp[NoAsms,exprSimDefsTheory.halt_exit_def,exprSimDefsTheory.expr_exit_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gg`,`rhs_state`,`Abort Revert_abort aborted`,`INR ex`,`tg`] >>
  simp[ignore_bind_def,bind_def,fragExecTheory.exit_result_def,
       vyperStateTheory.evaluation_state_fupdfupds_comp,
       exprSimDefsTheory.halt_exit_def,exprSimDefsTheory.expr_exit_def]
QED

Resume body_append_nested_frag_full[immutable_recheck_pass]:
  `!tail. (if overlap then recheck_target_indices cx src else return ())
      (rhs_state with gas_obs := tail) = (INL (),rhs_state with gas_obs := tail)` by simp[] >>
  `gas_admissible (append_place cx p v) (stmt_res_ok lctx) rhs_state` by
    (qpat_x_assum `gas_admissible (ignore_bind _ _) _ _` (mp_tac o REWRITE_RULE [ignore_bind_def]) >>
     disch_tac >>
     drule_all_then mp_tac (SIMP_RULE (srw_ss()) [SF ETA_ss]
       (Q.INST [`xs` |-> `[]`] stmtSimForRoundsTheory.gas_admissible_bind_tail)) >> simp[]) >>
  irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >>
  qexists_tac `append_place cx p v` >>
  conj_tac >- simp[ignore_bind_def,bind_def] >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`Gg`,`gu`,`tg`] >>
  conj_tac >- simp[] >>
  suspend "immutable_append_suffix"
QED

Resume body_append_nested_frag_full[immutable_append_suffix]:
  qpat_x_assum `place_src = owner` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `place_id = root_id` (SUBST_ALL_TAC o SYM) >>
  `?tv. evaluate_type (get_tenv cx) elem = SOME tv /\
        capture_leaf = ArrayTV tv (Dynamic cap)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME capture_leaf`
       (mp_tac o MATCH_MP vyperTypeValuesTheory.evaluate_type_ArrayT_cases) >>
     simp[NoAsms,CONJ_COMM]) >>
  qpat_x_assum `capture_leaf = ArrayTV tv (Dynamic cap)` SUBST_ALL_TAC >>
  `stmt_state_rel H ctx func cenv cx rhs_state gu /\
   ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu` by simp[] >>
  `lo <= gu.vs_alloca_next /\ allocas_from lo gu` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu` mp_tac >>
     simp[NoAsms,ghost_inv_at_def]) >>
  `cenv.ce_module_var_type (place_src,place_id) = SOME root_ty` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
       (assume_tac o MATCH_MP exprBodyPrePropsTheory.expr_sim_inv_mods_env) >>
     match_mp_tac (Q.INST [`mods` |-> `cenv.ce_modules`, `exps` |-> `exps`,
       `active` |-> `cenv.ce_module`, `tops` |-> `tops`,
       `ctx` |-> `ctx`, `es` |-> `rhs_state`, `env` |-> `env`, `cx` |-> `cx`]
       bodySimEntryTheory.body_inv_bare_global_type_mods) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `evaluate_type (get_tenv cx) root_ty = SOME capture_tv` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ e mid`
       (strip_assume_tac o REWRITE_RULE [expr_body_pre_mods_def,expr_sim_inv_mods_def,
         vyperTypeInvariantsTheory.env_consistent_def,vyperTypeInvariantsTheory.env_immutables_consistent_def]) >>
     qpat_assum `!src id ty tv v. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
       (qspecl_then [`place_src`,`place_id`,`root_ty`,`capture_tv`,`capture_value`] MATCH_MP_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `FLOOKUP (case ALOOKUP mid.immutables cx.txn.target of _ => _ | _ => _) place_id =
       SOME (capture_tv,capture_value)` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     Cases_on `ALOOKUP mid.immutables cx.txn.target` >> simp[get_source_immutables_def]) >>
  `eval_target_reference cx t gas_target =
      (INL (PlaceR (ImmutablePlace place_src place_id path),src),mid)` by
    (qpat_assum `eval_target_reference cx t gas_target = _` mp_tac >>
     simp[NoAsms,Abbr `p`]) >>
  qpat_assum `eval_target_reference cx t gas_target =
      (INL (PlaceR (ImmutablePlace place_src place_id path),src),mid)`
    (assume_tac o cj 1 o MATCH_MP extend_immutable_reference_order) >>
  suspend "immutable_append_live"
QED

Resume body_append_nested_frag_full[immutable_append_live]:
  `?imms iv live. ALOOKUP rhs_state.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables place_src imms) place_id = SOME (capture_tv,iv) /\
    evaluate_subscripts capture_tv iv path = INL live` by
    (Cases_on `overlap`
     >- (drule_all_then (qx_choosel_then [`imms`,`iv`] (map_every assume_tac o CONJUNCTS))
           (Q.INST [`es` |-> `rhs_state`, `src` |-> `place_src`, `id` |-> `place_id`]
             tupleImmutableCursorSourceTheory.tuple_immutable_source_lookup) >>
         `state_well_typed rhs_state` by
           (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
              (ACCEPT_TAC o cj 2 o REWRITE_RULE [expr_sim_inv_mods_def])) >>
         drule_all_then assume_tac vyperTypeEnvTheory.state_well_typed_immutables_ALOOKUP >>
         drule_all_then (map_every assume_tac o CONJUNCTS)
           vyperTypeEnvTheory.imms_well_typed_get_source_immutables >>
         `recheck_target_indices cx src rhs_state = (INL (),rhs_state)` by
           (qpat_assum `!tail. (if T then recheck_target_indices cx src else return ()) _ = _`
              (qspec_then `rhs_state.gas_obs`
                (ACCEPT_TAC o SIMP_RULE (srw_ss()) [evaluation_state_component_equality]))) >>
         qexistsl_tac [`imms`,`iv`] >> asm_rewrite_tac[] >>
         match_mp_tac (Q.INST [`cx` |-> `cx`, `ee` |-> `rhs_state`,
           `owner` |-> `place_src`, `id` |-> `place_id`, `imms` |-> `imms`, `pre` |-> `src`]
           (Q.SPECL [`path`,`ArrayTV tv (Dynamic cap)`] extend_immutable_recheck_path)) >>
         drule_then (assume_tac o cj 1) exprSimPropsTheory.mem_path_offset_sound >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `~target_subscript_overlap cenv t e` by
       (qpat_assum `Abbrev (F = target_argument_overlap _ _ _)`
          (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        POP_ASSUM_LIST kall_tac >>
        simp[target_argument_overlap_def,allocLimitsTheory.target_subscript_overlap_def,
             LET_THM] >> metis_tac[]) >>
     `expr_body_pre_mods cenv.ce_modules cenv cx env e gas_in` by
       simp[Abbr `gas_in`,expr_body_pre_mods_def,expr_sim_inv_mods_gas_obs] >>
     `?raw. eval_expr cx e gas_in = (INL raw,rhs_state)` by
       (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = _` mp_tac >>
        POP_ASSUM_LIST kall_tac >>
        Cases_on `eval_expr cx e gas_in` >> Cases_on `q` >> simp[bind_def] >>
        metis_tac[read_result_state]) >>
     pop_assum strip_assume_tac >>
     `FLOOKUP (case ALOOKUP gas_in.immutables cx.txn.target of NONE => FEMPTY
                 | SOME imms => get_source_immutables place_src imms) place_id = SOME (capture_tv,capture_value)` by
       simp[Abbr `gas_in`] >>
     drule_all_then (qx_choosel_then [`iv`,`live`] (map_every assume_tac o CONJUNCTS) o cj 2)
       (Q.INST [`es` |-> `gas_in`, `ee` |-> `rhs_state`, `bt` |-> `t`,
         `idx` |-> `e`, `path` |-> `path`, `old` |-> `capture_value`, `v` |-> `capture_head`]
         bodyFullSubscriptLiveImmSelectTheory.immutable_target_path_after_index) >>
     qpat_assum `FLOOKUP (case ALOOKUP rhs_state.immutables cx.txn.target of
         NONE => FEMPTY | SOME imms => _) place_id = SOME (capture_tv,iv)` mp_tac >>
     Cases_on `ALOOKUP rhs_state.immutables cx.txn.target` >>
     simp[NoAsms] >> strip_tac >>
     qexists_tac `live` >> asm_rewrite_tac[]) >>
  suspend "immutable_append_view"
QED

Resume body_append_nested_frag_full[immutable_append_view]:
  drule_all_then (qx_choose_then `xs` (map_every assume_tac o CONJUNCTS))
    (Q.INST [`s` |-> `gu`, `G` |-> `Gg`, `tn` |-> `tg`, `ee` |-> `rhs_state`,
       `path` |-> `path`, `id` |-> `place_id`, `v` |-> `live`, `off` |-> `capture_off`,
       `lo` |-> `lo`] extend_immutable_array_view) >>
  qpat_x_assum `live = ArrayV (DynArrayV xs)` SUBST_ALL_TAC >>
  `val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs))` by
    drule_then ACCEPT_TAC (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >>
  `LENGTH xs <= cap /\ EVERY (val_wf tv) xs` by
    (qpat_assum `val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs))` mp_tac >>
     simp[NoAsms,val_wf_def,memoryValueFrameTheory.elems_val_wf_every]) >>
  `subscripts_type capture_tv path = SOME (ArrayTV tv (Dynamic cap))` by
    drule_then (ACCEPT_TAC o cj 1) exprSimPropsTheory.mem_path_offset_sound >>
  suspend "immutable_append_compile"
QED

val append_endpoint_rebase_tac =
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append t e]) cenv cx s0 tn0 gu tg` by
    (irule ctor_immutable_kept_extend_frame >>
     qexistsl_tac [`u`,`trhs`] >> simp[] >>
     irule ctor_immutable_kept_accesses_mono >>
     qexists_tac `expr_accesses cenv.ce_modules (target_to_expr t) ++
                  expr_accesses cenv.ce_modules e` >>
     conj_tac
     >- (mp_tac (Q.INST [`writes` |-> `[]`,`mods` |-> `cenv.ce_modules`,
                         `t` |-> `t`,`e` |-> `e`] append_accesses_include) >> simp[]) >>
     irule ctor_immutable_kept_append >> qexistsl_tac [`target_state`,`tm`] >> simp[]) >>
  `valid_horizon cx st0 H mid.storage_trace` by simp[] >>
  `stmt_state_rel H ctx func cenv cx mid target_state` by simp[] >>
  `cs_extends sa sr /\ cs_extends sa sm /\ cs_extends sp sr /\ cs_extends sm sr` by
    (qpat_assum `ci_mono sa sp` mp_tac >> qpat_assum `ci_mono sp sm` mp_tac >>
     qpat_assum `ci_mono sm sr` mp_tac >> POP_ASSUM_LIST kall_tac >>
     simp[ci_mono_def] >> metis_tac[compileEnvTheory.cs_extends_trans]) >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_var <= sr.cs_next_var /\
   sp.cs_next_id <= sm.cs_next_id /\ sa.cs_next_id <= sp.cs_next_id /\
   sa.cs_next_id <= sr.cs_next_id` by fs[ci_mono_def,compileEnvTheory.cs_extends_def] >>
  `!q. not_fresh_at sa q ==> not_fresh_at sm q /\ not_fresh_at sr q` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  `!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at sa q` by
    (qpat_assum `ret_pc_ok cenv sa s0` mp_tac >> simp[NoAsms,ret_pc_ok_def] >>
     POP_ASSUM_LIST kall_tac >> metis_tac[]) >>
  `!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at sr q` by
    (qx_genl_tac [`q`,`sz`] >> strip_tac >>
     `not_fresh_at sa q` by (first_x_assum irule >> qexists_tac `sz` >> simp[]) >> simp[]) >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    stmt_state_rel hh ctx func cenv cx rhs_state gu /\
    storage_well_formed_on cx rhs_state (FST hh) /\
    ghost_inv_at (DF hh) lo d cenv cx rhs_state Gg tg gu` by
    (qx_gen_tac `hh` >> strip_tac >>
     qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==>
       stmt_state_rel hh _ _ _ _ _ u /\ _`
       (qspec_then `hh` (drule_then strip_assume_tac)) >> simp[]) >>
  `alloca_inv u` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state u`
       (ACCEPT_TAC o cj 2 o REWRITE_RULE [stmt_state_rel_def])) >>
  `alloca_history func gu /\ return_buf_frame d cenv sr gu` by simp[];

val append_endpoint_allocas_tac =
  `!q z. not_fresh_at sa q /\ lookup_var q s0 = SOME z ==> lookup_var q gu = SOME z` by
    (qx_genl_tac [`q`,`z`] >> strip_tac >>
     `not_fresh_at sp q /\ not_fresh_at sm q` by simp[] >>
     `lookup_var q target_state = SOME z` by (first_x_assum irule >> simp[]) >>
     simp[]) >>
  `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP gu.vs_allocas aid = SOME b` by
    (qx_genl_tac [`aid`,`b`] >> strip_tac >>
     `FLOOKUP target_state.vs_allocas aid = SOME b` by simp[] >> simp[]) >>
  `!q. not_fresh_at sa q ==> FLOOKUP Gg q = FLOOKUP G0 q /\
    op_taint tg (Var q) = op_taint tn0 (Var q)` by
    (qx_gen_tac `q` >> strip_tac >>
     `not_fresh_at sp q /\ not_fresh_at sm q` by simp[] >>
     qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >> simp[]) >>
  `s0.vs_alloca_next <= gu.vs_alloca_next` by
    (qpat_assum `gu.vs_alloca_next = u.vs_alloca_next` SUBST1_TAC >>
     qpat_assum `s0.vs_alloca_next <= target_state.vs_alloca_next` mp_tac >>
     qpat_assum `target_state.vs_alloca_next <= u.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac);

val append_endpoint_memory_frame_tac =
  `alloca_frame cenv mid sp target_state cenv rhs_state u` by
    (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.expr_post_alloca_frame) >>
     qpat_assum `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u`
       (irule_at Any) >> simp[]) >>
  `alloca_frame cenv rhs_state sm u cenv rhs_state gu` by
    (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.alloca_frame_of_mem_frame) >>
     simp[] >> qexistsl_tac [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
  `alloca_frame cenv es sa s0 cenv rhs_state u` by
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`mid`,`target_state`,`sp`] >> simp[]) >>
  `alloca_frame cenv es sa s0 cenv rhs_state gu` by
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`u`,`sm`] >> simp[]) >>
  `!aid off sz i.
     FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
     (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
       off + sz <= b \/ b + sz' <= off) /\
     off <= i /\ i < off + sz /\ i IN tg.t_mem ==> i IN tn0.t_mem` by
    (qpat_assum `tg.t_mem = trhs.t_mem` SUBST1_TAC >>
     match_mp_tac (Q.INST [`c1` |-> `cenv`, `e1` |-> `mid`,
       `s1` |-> `target_state`, `sa1` |-> `sp`, `tn1` |-> `tm`, `tn2` |-> `trhs`]
       alloca_taint_kept_trans) >>
     qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     simp[] >> conj_tac >> first_assum ACCEPT_TAC);

val append_endpoint_placement_tac =
  `ghost_sites_placed ctx Gg gu` by
    (`EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sr)` by
       (qpat_assum `compile_recheck_target cenv _ sm = ((),sr)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM state_inst_suffix_def] >>
        irule (append_no_param ctorCallFreeStmtAssignTheory.outcomes_free_recheck_target) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `!D. gas_origin_ptr_path F _ (u,Gr,trhs) [] (OK gu,Gg,tg)`
       (qspec_then `DF H` (append_compiled_placement `sm` `sr`)));

Resume body_append_nested_frag_full[immutable_append_compile]:
  append_endpoint_rebase_tac >>
  append_endpoint_placement_tac >>
  append_endpoint_allocas_tac >>
  append_endpoint_memory_frame_tac >>
  `well_formed_type_value (ArrayTV tv (Dynamic cap))` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME _`
       (ACCEPT_TAC o MATCH_MP vyperTypeValuesTheory.evaluate_type_well_formed_type_value)) >>
  `cap < dimword (:256)` by
    (qpat_assum `well_formed_type_value (ArrayTV tv (Dynamic cap))` mp_tac >>
     simp[NoAsms,well_formed_type_value_def]) >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
       (mp_tac o MATCH_MP exprBodyPrePropsTheory.expr_sim_inv_mods_env) >>
     simp[NoAsms,vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `value_has_type tv v` by
    (qpat_assum `type_widens_to env.type_defs (expr_type e) elem` mp_tac >>
     qpat_assum `evaluate_type (get_tenv cx) elem = SOME tv` mp_tac >>
     qpat_assum `value_runtime_typed env (expr_type e) v` mp_tac >>
     qpat_assum `env.type_defs = get_tenv cx` (fn tenv =>
       POP_ASSUM_LIST kall_tac >>
       rewrite_tac[vyperTypeExprSoundnessTheory.value_runtime_typed_def,tenv]) >>
     metis_tac[vyperTypeArgFitsTheory.type_widens_to_value_has_type,optionTheory.SOME_11]) >>
  `type_memory_bytes cenv elem = type_memory_size tv` by
    (qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
       (strip_assume_tac o MATCH_MP internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout) >>
     first_assum drule >> simp[]) >>
  `elem_size_in_location cenv LocCode elem = type_memory_size tv /\ word_scale LocCode = 32` by
    simp[word_scale_def,elem_size_in_location_def,is_slot_addressed_def] >>
  `eval_operand (Var x) gu = SOME (n2w (capture_off+capture_offset)) /\
   op_taint tg (Var x) = {} /\ op_prov Gg (Var x) = NONE /\ copy_old_operand sr (Var x)` by
    (`not_fresh_at sp x` by simp[] >> `not_fresh_at sm x` by simp[] >>
     qpat_assum `target_ptr_ok _ (PlaceR p) _ Gm tm target_state`
       (assume_tac o cj 1 o SIMP_RULE (srw_ss()) [bodyFullTargetDefsTheory.target_ptr_ok_def]) >>
     fs[exprSimCopyTheory.copy_old_operand_def,venomStateTheory.eval_operand_def,
        ptrDisciplineTheory.op_prov_def] >>
     `op_taint trhs (Var x) = {} /\ FLOOKUP Gr x = NONE` by
       (qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
          (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >> simp[]) >>
     simp[]) >>
  `capture_off+capture_offset+32 <= lo /\ lo < dimword (:256)` by
    (conj_tac >-
       (qpat_assum `capture_off+capture_offset+type_memory_size (ArrayTV tv (Dynamic cap)) <= lo` mp_tac >>
        POP_ASSUM_LIST kall_tac >> simp[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
     qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
       (mp_tac o MATCH_MP exprLoweringPropsTheory.alloca_room_next_lt o
        MATCH_MP stateRelProjTheory.stmt_state_rel_alloca_room) >>
     qpat_assum `lo <= gu.vs_alloca_next` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region gu = SOME 0w /\
    copy_old_operand sr region /\ op_taint tg region = {} /\ op_prov Gg region = NONE` by
    (`lo <> 0` by
       (qpat_assum `capture_off+capture_offset+32 <= lo` mp_tac >>
        POP_ASSUM_LIST kall_tac >> decide_tac) >>
     match_mp_tac (Q.INST [`ce` |-> `cenv`,`sa` |-> `sr`,`s` |-> `gu`,
       `ee` |-> `rhs_state`,`G` |-> `Gg`,`tn` |-> `tg`,`lo` |-> `lo`,`d` |-> `d`,
       `H` |-> `H`,`D` |-> `DF H`,`ctx` |-> `ctx`,`func` |-> `func`,`cx` |-> `cx`]
       (INST_TYPE [alpha |-> ``:256``] bodyFullImmutablePathStoreTheory.immutable_path_store_base_operand)) >>
     asm_rewrite_tac[]) >>
  `!tail. append_place cx p v (rhs_state with gas_obs := tail) =
    if LENGTH xs < cap then
      write_place cx p (ArrayV (DynArrayV (xs ++ [v]))) (rhs_state with gas_obs := tail)
    else (INR (Error (RuntimeError "append overflow")),rhs_state with gas_obs := tail)` by
    (qpat_assum `Abbrev (p = _) ` (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     drule_all_then ACCEPT_TAC append_immutable_source) >>
  `val_wf tv v` by drule_then ACCEPT_TAC (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >>
  `assignable_type (get_tenv cx) elem` by
    (qpat_assum `type_stmt env ret_ty (Append t e) = SOME env'`
       (mp_tac o ONCE_REWRITE_RULE [type_stmt_def]) >> fs[]) >>
  `0 < type_memory_size tv` by
    (`0 < type_slot_size tv` by drule_all_then ACCEPT_TAC vyperTypeSystemTheory.assignable_type_slot_size_pos >>
     simp[valueEncodingPropsTheory.type_memory_size_slots]) >>
  `?ast sv sty ready Js ts.
    compile_dynarray_append cenv (Var x) sv 32 (type_memory_size tv)
      elem sty cap (is_word_type elem) LocCode ast = ((),sb) /\
    fn_has_code ast sb func /\ ci_mono ast sb /\
    (!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (gu,Gg,tg) [] (OK ready,Js,ts)) /\
    ~ready.vs_halted /\ ready.vs_current_bb = ast.cs_current_bb /\
    ready.vs_inst_idx = LENGTH ast.cs_current_insts /\
    allocas_from lo ready /\ lo <= ready.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp ready) /\
    ghost_sites_placed ctx Js ready /\
    eval_operand (Var x) ready = SOME (n2w (capture_off+capture_offset)) /\
    op_taint ts (Var x) = {} /\ op_prov Js (Var x) = NONE /\ copy_old_operand ast (Var x) /\
    (!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region ready = SOME 0w /\
      copy_old_operand ast region /\ op_taint ts region = {} /\ op_prov Js region = NONE) /\
    mload (capture_off+capture_offset) ready = n2w (LENGTH xs) /\
    mem_word_taint ts.t_mem (capture_off+capture_offset) = {} /\
    (!m. mem_agree_outside ts.t_mem ready.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) (capture_off+capture_offset) m) /\
    local_ptrs_reserved cenv ast /\
    (!q sz. cenv.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at ast q) /\
    (!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at ast q) /\
    sa.cs_next_var <= ast.cs_next_var /\ sa.cs_next_id <= ast.cs_next_id /\
    alloca_history func ready /\ return_buf_frame d cenv ast ready /\
    (!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
       stmt_state_rel hh ctx func cenv cx rhs_state ready /\
       storage_well_formed_on cx rhs_state (FST hh) /\
       ghost_inv_at (DF hh) lo d cenv cx rhs_state Js ts ready) /\
    s0.vs_alloca_next <= ready.vs_alloca_next /\
    (!q w. not_fresh_at sa q /\ lookup_var q s0 = SOME w ==> lookup_var q ready = SOME w) /\
    (!aid ent. FLOOKUP s0.vs_allocas aid = SOME ent ==> FLOOKUP ready.vs_allocas aid = SOME ent) /\
    (!q. not_fresh_at sa q ==> FLOOKUP Js q = FLOOKUP G0 q /\
       op_taint ts (Var q) = op_taint tn0 (Var q)) /\
    alloca_frame cenv es sa s0 cenv rhs_state ready /\
    (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
       (!n a len. local_region cenv es.scopes s0 n a len ==> off+sz <= a \/ a+len <= off) /\
       off <= i /\ i < off+sz /\ i IN ts.t_mem ==> i IN tn0.t_mem) /\
    ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append t e]) cenv cx s0 tn0 ready ts /\
    (if is_word_type elem then type_memory_size tv = 32 /\
       eval_operand sv ready = SOME (typed_val_to_w256 tv v) /\
       op_taint ts sv = {} /\ copy_old_operand ast sv
     else ?scratch b. sv = Var scratch /\ not_fresh_at ast scratch /\
       lookup_var scratch ready = SOME (n2w b) /\ ptr_covers Js ts scratch ready (type_memory_size tv) /\
       lo <= b /\ b+type_memory_size tv < dimword (:256) /\ b+type_memory_size tv <= ready.vs_alloca_next /\
       !m. mem_agree_outside ts.t_mem ready.vs_memory m ==> val_in_memory tv v b m)`
  by suspend "immutable_append_prepare" >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`Js`,`ready`,`ts`] >>
  conj_tac >-
    (qx_gen_tac `hf` >>
     qpat_assum `!D. gas_origin_ptr_path F (D,lo,_,ctx,func,PG) (gu,Gg,tg) [] (OK ready,Js,ts)`
       (qspec_then `DF hf` ACCEPT_TAC)) >>
  suspend "immutable_append_guard"
QED

Resume body_append_nested_frag_full[immutable_append_prepare]:
  Cases_on `is_word_type elem`
  >- suspend "immutable_append_word" >>
  suspend "immutable_append_stage"
QED

Resume body_append_nested_frag_full[immutable_append_word]:
  drule_all_then (map_every assume_tac o CONJUNCTS)
    (INST_TYPE [alpha |-> ``:256``] append_nested_word_input) >>
  `eval_operand vop gu = SOME (typed_val_to_w256 tv v) /\ op_taint tg vop = {} /\
    (!q. vop = Var q ==> not_fresh_at sr q)` by
    (mp_tac (Q.INST [`op` |-> `vop`,`w` |-> `typed_val_to_w256 tv v`,
       `sn` |-> `sm`,`sb` |-> `sr`,`t2` |-> `u`,
       `u` |-> `gu`,`G` |-> `Gr`,`G'` |-> `Gg`,`tn` |-> `trhs`,`tn'` |-> `tg`]
       append_capture_operand_suffix) >>
     (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >> first_assum ACCEPT_TAC) >>
  `compile_dynarray_append cenv (Var x) vop 32 (type_memory_size tv)
    elem (lowered_value_type cenv e) cap T LocCode sr = ((),sb)` by
    (map_every (fn fact => qpat_assum fact (fn th => PURE_REWRITE_TAC[GSYM th]))
       [`word_scale LocCode = 32`,`elem_size_in_location cenv LocCode elem = type_memory_size tv`] >>
     qpat_assum `if is_word_type elem then
       compile_dynarray_append cenv (Var x) vop _ _ _ _ _ T LocCode sr = _ else _` mp_tac >>
     qpat_assum `is_word_type elem` (fn word => simp[NoAsms,word])) >>
  qexistsl_tac [`sr`,`vop`,`lowered_value_type cenv e`,`gu`,`Gg`,`tg`] >>
  simp[Once (ASSUME ``is_word_type elem``)] >>
  conj_tac >-
    (qpat_assum `type_memory_size tv = 32` (fn size =>
       qpat_assum `compile_dynarray_append cenv (Var x) vop 32 (type_memory_size tv) _ _ _ T LocCode sr = _`
         (ACCEPT_TAC o PURE_REWRITE_RULE [size]))) >>
  asm_rewrite_tac[] >> simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules,
     exprSimCopyTheory.copy_old_operand_def] >>
  qpat_assum `tg.t_mem = trhs.t_mem` (fn eq =>
    qpat_assum `!aid off sz i. _ ==> i IN tn0.t_mem` (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))
QED

Resume body_append_nested_frag_full[immutable_append_guard]:
  drule_all append_immutable_code_parts >>
  disch_then (qx_choosel_then [`lenop`,`valid`,`data`,`delta`,`dst`,`next`,
      `a1`,`a2`,`a3`,`a4`,`a5`,`a6`,`a7`,`a8`]
    (map_every assume_tac o CONJUNCTS)) >>
  `!lop. copy_old_operand ast lop ==> copy_old_operand a3 lop` by
    (Cases >> simp[exprSimCopyTheory.copy_old_operand_def] >>
     metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]) >>
  mp_tac (Q.INST [`ctor` |-> `T`,`imm` |-> `cenv.ce_imm_alloca`,`loc` |-> `LocCode`,
     `a` |-> `ast`,`b` |-> `a1`,`c` |-> `a2`,`d` |-> `a3`,
     `bop` |-> `Var x`,`lop` |-> `lenop`,`valid` |-> `valid`,
     `bp` |-> `n2w (capture_off+capture_offset):bytes32`,`len` |-> `LENGTH (xs:value list)`,
     `s` |-> `ready`,`G` |-> `Js`,`tn` |-> `ts`,`cap` |-> `cap`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,`ctx` |-> `ctx`,`func` |-> `func`,
     `PG` |-> `PG`,`lo` |-> `lo`] append_memory_guard_path) >>
  (impl_tac >- (asm_rewrite_tac[])) >>
  Cases_on `LENGTH xs < cap` >> simp[] >>
  disch_then strip_assume_tac
  >- suspend "immutable_append_write" >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  conj_tac
  >- (qexistsl_tac [`Gf`,`rhs_state`,`Abort Revert_abort r`,
      `INR (Error (RuntimeError "append overflow"))`,`tf`] >>
      simp[fragExecTheory.exit_result_def,bodyPtrDefsTheory.stmt_exit_ptr_def,
           exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def]) >>
  simp[]
QED

Resume body_append_nested_frag_full[immutable_append_write]:
  rename1 `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (ready,Js,ts) [] (OK checked,Jc,tc)` >>
  rename1 `lenop = Var lx` >>
  `checked.vs_labels = ready.vs_labels /\ checked.vs_alloca_next = ready.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame ast 0 0 ready checked` mp_tac >>
     simp[NoAsms,typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality]) >>
  `eval_operand (Var x) checked = SOME (n2w (capture_off+capture_offset)) /\
    op_taint tc (Var x) = {} /\ op_prov Jc (Var x) = NONE /\ not_fresh_at a3 x` by
    (`not_fresh_at ast x` by
       (qpat_assum `copy_old_operand ast (Var x)`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [exprSimCopyTheory.copy_old_operand_def])) >>
     qpat_assum `!x. not_fresh_at ast x ==> not_fresh_at a3 x /\ _`
       (qspec_then `x` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `eval_operand (Var x) ready = _`
       (assume_tac o PURE_REWRITE_RULE [venomStateTheory.eval_operand_def]) >>
     qpat_assum `op_prov Js (Var x) = NONE`
       (assume_tac o SIMP_RULE (srw_ss()) [ptrDisciplineTheory.op_prov_def]) >>
     simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_prov_def]) >>
  `eval_operand lenop checked = SOME (n2w (LENGTH xs))` by simp[venomStateTheory.eval_operand_def] >>
  `capture_off+capture_offset + (32 + cap * type_memory_size tv) < dimword (:256)` by
    (qpat_assum `capture_off+capture_offset+type_memory_size (ArrayTV tv (Dynamic cap)) <= lo` mp_tac >>
     qpat_assum `lo < dimword (:256)` mp_tac >> POP_ASSUM_LIST kall_tac >>
     simp[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  `!src. copy_old_operand ast src ==> eval_operand src checked = eval_operand src ready /\
     op_taint tc src = op_taint ts src /\ op_prov Jc src = op_prov Js src` by
    (qx_gen_tac `src'` >> strip_tac >>
     irule decoderArraySetupPtrTheory.old_operand_ghost_frame >>
     simp[GSYM exprSimCopyTheory.copy_old_operand_def] >>
     qexists_tac `ast` >> simp[] >> metis_tac[]) >>
  rename1 `emit_op ADD [Var x; Lit 32w] a3 = (data,a4)` >>
  rename1 `emit_op MUL [lenop; Lit (n2w (type_memory_size tv))] a4 = (delta,a5)` >>
  rename1 `emit_op ADD [data;delta] a5 = (dst,a6)` >>
  qabbrev_tac `head = capture_off+capture_offset` >>
  qabbrev_tac `cell = head+32+LENGTH xs*type_memory_size tv` >>
  `cell + type_memory_size tv <= lo` by
    (`LENGTH xs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv` by
       (irule vyperLookupStorageTheory.array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
     qpat_assum `head+type_memory_size (ArrayTV tv (Dynamic cap)) <= lo` mp_tac >>
     qpat_assum `LENGTH xs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv` mp_tac >>
     qunabbrev_tac `cell` >> POP_ASSUM_LIST kall_tac >>
     simp[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  mp_tac (Q.INST [`a` |-> `a3`,`b` |-> `a4`,`c` |-> `a5`,`d` |-> `a6`,
    `bop` |-> `Var x`,`lop` |-> `lenop`,`dop` |-> `data`,`off` |-> `delta`,`addr` |-> `dst`,
    `s` |-> `checked`,`G` |-> `Jc`,`tn` |-> `tc`,`slot` |-> `n2w head:bytes32`,
    `overhead` |-> `32`,`stride` |-> `type_memory_size tv`,`len` |-> `LENGTH (xs:value list)`,
    `cap` |-> `cap`,`func` |-> `func`,`ctx` |-> `ctx`,`lo` |-> `lo`,
    `PG` |-> `PG`,`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    append_storage_aggregate_address_ready) >>
  (impl_tac >-
    (asm_rewrite_tac[] >> simp[] >> metis_tac[])) >>
  disch_then (qx_choosel_then [`cellx`,`located`,`Jd`,`td`] (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand dst located = SOME (n2w cell) /\ op_taint td dst = {} /\ op_prov Jd dst = NONE` by
    (conj_tac >-
       (qpat_assum `eval_operand dst located = SOME _` mp_tac >>
        SIMP_TAC bool_ss [Abbr `cell`,wordsTheory.word_add_n2w,arithmeticTheory.ADD_ASSOC]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `op_prov Jc (Var x) = NONE /\ op_prov Jc lenop = NONE ==> _` MATCH_MP_TAC >>
     simp[]) >>
  `located.vs_labels = ready.vs_labels /\ located.vs_alloca_next = ready.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame a3 0 0 checked located` mp_tac >>
     simp[NoAsms,typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality] >>
     simp[]) >>
  `!src. copy_old_operand ast src ==> eval_operand src located = eval_operand src ready /\
    op_taint td src = op_taint ts src /\ op_prov Jd src = op_prov Js src` by
    (qx_gen_tac `src'` >> strip_tac >>
     `eval_operand src' located = eval_operand src' checked /\
       op_taint td src' = op_taint tc src' /\ op_prov Jd src' = op_prov Jc src'` by
       (irule decoderArraySetupPtrTheory.old_operand_ghost_frame >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def] >>
        qexists_tac `a3` >> simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  `lo <= located.vs_alloca_next /\ w2n (n2w cell:bytes32) = cell` by
    (simp[] >> fs[wordsTheory.w2n_n2w] >>
     qpat_assum `cell + type_memory_size tv <= lo` mp_tac >>
     qpat_assum `lo < dimword (:256)` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!base. cenv.ce_imm_alloca = SOME base ==> eval_operand base located = SOME 0w /\
    op_taint td base = {} /\ op_prov Jd base = NONE` by metis_tac[] >>
  `located.vs_memory = ready.vs_memory /\ td.t_mem = ts.t_mem` by simp[] >>
  `?stored Je te.
    (!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (located,Jd,td) [] (OK (stored with vs_inst_idx := LENGTH a7.cs_current_insts),Je,te)) /\
    a7.cs_current_bb = a6.cs_current_bb /\
    (stored with <|vs_vars := located.vs_vars; vs_memory := located.vs_memory;
      vs_immutables := located.vs_immutables|>) = located /\
    LENGTH located.vs_memory <= LENGTH stored.vs_memory /\
    te.t_stor = td.t_stor /\ te.t_trans = td.t_trans /\
    (!p. not_fresh_at a6 p ==> lookup_var p stored = lookup_var p located /\
      FLOOKUP Je p = FLOOKUP Jd p /\ op_taint te (Var p) = op_taint td (Var p)) /\
    (!m. mem_agree_outside te.t_mem stored.vs_memory m ==> val_in_memory tv v cell m) /\
    (!a n. a+n <= cell \/ cell+type_memory_size tv <= a ==>
      mem_bytes_at a n stored.vs_memory = mem_bytes_at a n located.vs_memory) /\
    (!i. ~(cell <= i /\ i < cell+type_memory_size tv) ==> (i IN te.t_mem <=> i IN td.t_mem))`
    by suspend "immutable_append_element" >>
  suspend "immutable_append_header"
QED

Resume body_append_nested_frag_full[immutable_append_element]:
  Cases_on `is_word_type elem`
  >- suspend "immutable_append_store_word" >>
  suspend "immutable_append_store_copy"
QED

Resume body_append_nested_frag_full[immutable_append_store_word]:
  qpat_assum `is_word_type elem` (fn word =>
    qpat_x_assum `if is_word_type elem then type_memory_size tv = 32 /\ _ else _`
      (map_every assume_tac o CONJUNCTS o REWRITE_RULE [word])) >>
  `eval_operand sv located = SOME (typed_val_to_w256 tv v) /\ op_taint td sv = {} /\
    (!x. sv = Var x ==> not_fresh_at a6 x)` by
    (`copy_old_operand a6 sv` by
       (match_mp_tac (Q.INST [`st` |-> `ast`] exprSimCopyTheory.copy_old_operand_mono) >>
        qpat_assum `ci_mono ast a3` mp_tac >> qpat_assum `ci_mono a3 a6` mp_tac >>
        qpat_assum `copy_old_operand ast sv` mp_tac >> POP_ASSUM_LIST kall_tac >>
        simp[ci_mono_def] >> decide_tac) >>
     qpat_assum `!src. copy_old_operand ast src ==> eval_operand src located = _ /\ _`
       (qspec_then `sv` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     simp[GSYM exprSimCopyTheory.copy_old_operand_def]) >>
  `compile_imm_store_word cenv.ce_imm_alloca dst sv a6 = ((),a7)` by
    (qpat_assum `is_word_type elem` (fn word =>
       qpat_assum `(if is_word_type elem then _ else _) a6 = ((),a7)`
         (ACCEPT_TAC o REWRITE_RULE [word]))) >>
  `w2n (n2w cell:bytes32)+32 <= lo` by simp[] >>
  mp_tac (Q.INST [`imm` |-> `cenv.ce_imm_alloca`,`dst` |-> `dst`,`operand` |-> `sv`,
    `sa` |-> `a6`,`sb` |-> `a7`,`s` |-> `located`,`G` |-> `Jd`,`tn` |-> `td`,
    `value` |-> `typed_val_to_w256 tv v`,`a` |-> `n2w cell:bytes32`,`lo` |-> `lo`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,`ctx` |-> `ctx`,
    `func` |-> `func`,`PG` |-> `PG`]
    immutableWordStorePathTheory.immutable_word_store_path_clean) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`Je`,`te`,`stored`] (map_every assume_tac o CONJUNCTS)))))) >>
  qexistsl_tac [`stored`,`Je`,`te`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (qpat_assum `stored.vs_memory = _` (PURE_ONCE_REWRITE_TAC o single) >>
      qpat_assum `located.vs_memory = ready.vs_memory` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      MATCH_ACCEPT_TAC venomMemPropsTheory.mstore_memory_nondecreasing)
  >- (rpt strip_tac >> simp[])
  >- (mp_tac (Q.INST [`ty` |-> `elem`,`tenv` |-> `get_tenv cx`,
       `tv` |-> `tv`,`v` |-> `v`,`dirty` |-> `td.t_mem`,`off` |-> `cell`,`s` |-> `located`]
       assignTuplePtrStoreWordTheory.typed_word_store_robust_ptr) >> asm_rewrite_tac[])
  >- (rpt strip_tac >> simp[valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint]) >>
  simp[]
QED

Resume body_append_nested_frag_full[immutable_append_store_copy]:
  qpat_assum `~is_word_type elem` (fn nonword =>
    qpat_assum `if is_word_type elem then _ else ?scratch b. _`
      (qx_choosel_then [`scratch`,`b`] (map_every assume_tac o CONJUNCTS) o REWRITE_RULE [nonword])) >>
  qpat_x_assum `sv = Var scratch` SUBST_ALL_TAC >>
  `compile_imm_store_words cenv.ce_imm_alloca (Var scratch) dst
     (type_memory_size tv DIV 32) 0 a6 = ((),a7)` by
    (qpat_assum `~is_word_type elem` (fn nonword =>
       qpat_assum `(if is_word_type elem then _ else _) a6 = ((),a7)`
         (ACCEPT_TAC o REWRITE_RULE [nonword]))) >>
  `32 * (type_memory_size tv DIV 32) = type_memory_size tv` by
    simp[valueEncodingPropsTheory.type_memory_size_slots] >>
  `copy_old_operand a6 dst /\ not_fresh_at a6 scratch` by
    (simp[exprSimCopyTheory.copy_old_operand_def] >>
     irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `a3` >> simp[] >>
     qpat_assum `ci_mono ast a3` (mp_tac o REWRITE_RULE [ci_mono_def]) >>
     metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `lookup_var scratch located = SOME (n2w b) /\ ptr_covers Jd td scratch located (type_memory_size tv)` by
    (`copy_old_operand ast (Var scratch)` by simp[exprSimCopyTheory.copy_old_operand_def] >>
     qpat_assum `!src. copy_old_operand ast src ==> eval_operand src located = _ /\ _`
       (qspec_then `Var scratch` (drule_then (map_every
         (assume_tac o SIMP_RULE (srw_ss())
           [venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_prov_def]) o CONJUNCTS))) >>
     simp[] >>
     irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qpat_assum `ptr_covers Js ts scratch ready (type_memory_size tv)` (irule_at Any) >> simp[]) >>
  `(!base. cenv.ce_imm_alloca = SOME base ==> eval_operand base located = SOME 0w /\
    copy_old_operand a6 base /\ op_taint td base = {} /\ op_prov Jd base = NONE)` by
    (qx_gen_tac `region_op` >> strip_tac >> simp[] >>
     irule exprSimCopyTheory.copy_old_operand_mono >> qexists_tac `ast` >>
     conj_tac >-
       (qpat_assum `ci_mono ast a3` mp_tac >> qpat_assum `ci_mono a3 a6` mp_tac >>
        POP_ASSUM_LIST kall_tac >> simp[ci_mono_def] >> decide_tac) >>
     qpat_assum `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region ready = _ /\ _`
       (qspec_then `region_op` (drule_then (ACCEPT_TAC o cj 2)))) >>
  mp_tac (Q.INST [`imm` |-> `cenv.ce_imm_alloca`,`root` |-> `scratch`,`dst` |-> `dst`,
    `k` |-> `type_memory_size tv`,`capacity` |-> `type_memory_size tv`,
    `n` |-> `type_memory_size tv DIV 32`,`off` |-> `cell`,`a` |-> `b`,
    `sa` |-> `a6`,`sb` |-> `a7`,`s` |-> `located`,`G` |-> `Jd`,`tn` |-> `td`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,`ctx` |-> `ctx`,`func` |-> `func`,
    `PG` |-> `PG`,`lo` |-> `lo`] immutableCopyWordsPathTheory.immutable_copy_words_path) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  disch_then (qx_choosel_then [`stored`,`Je`,`te`] (map_every assume_tac o CONJUNCTS)) >>
  `!i. i < type_memory_size tv ==> (cell+i IN te.t_mem <=> b+i IN td.t_mem)` by
    (rpt strip_tac >>
     qpat_assum `!x. x IN te.t_mem <=> _` (qspec_then `cell+i` mp_tac) >>
     `cell+i-cell = i` by decide_tac >> simp[]) >>
  `!m. mem_agree_outside te.t_mem stored.vs_memory m ==> val_in_memory tv v cell m` by
    (qspecl_then [`tv`,`v`,`b`,`cell`,`type_memory_size tv`,`td.t_mem`,`te.t_mem`,
       `located.vs_memory`,`stored.vs_memory`] match_mp_tac
       robustCopyTransportPtrTheory.robust_val_in_memory_copy_transport >>
     asm_rewrite_tac[] >>
     qpat_assum `val_wf tv v` (mp_tac o MATCH_MP (SPEC_ALL exprSimPropsTheory.val_footprint_le)) >> simp[]) >>
  qexistsl_tac [`stored`,`Je`,`te`] >>
  `a7.cs_current_bb = a6.cs_current_bb` by
    (qpat_assum `same_blocks a6 a7` mp_tac >> simp[NoAsms,same_blocks_def]) >>
  asm_rewrite_tac[] >> simp[] >>
  qpat_assum `32 * (type_memory_size tv DIV 32) = type_memory_size tv` (fn size =>
    qpat_assum `located.vs_memory = ready.vs_memory` (fn eq =>
      qpat_assum `!a n. _ ==> mem_bytes_at a n stored.vs_memory = _`
        (ACCEPT_TAC o PURE_REWRITE_RULE [size,eq])))
QED

Resume body_append_nested_frag_full[immutable_append_header]:
  qabbrev_tac `stored_end = stored with vs_inst_idx := LENGTH a7.cs_current_insts` >>
  `stored_end.vs_labels = ready.vs_labels /\ stored_end.vs_alloca_next = ready.vs_alloca_next /\
   stored_end.vs_allocas = located.vs_allocas /\ stored_end.vs_fmp = located.vs_fmp /\
   stored_end.vs_initial_fmp = located.vs_initial_fmp /\ ~stored_end.vs_halted /\
   stored_end.vs_current_bb = a7.cs_current_bb /\
   stored_end.vs_inst_idx = LENGTH a7.cs_current_insts` by
    (qpat_assum `(stored with <|vs_vars := _; vs_memory := _; vs_immutables := _|>) = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [venomStateTheory.venom_state_component_equality]) >>
     simp[Abbr `stored_end`]) >>
  `allocas_from lo stored_end /\ (ctx_has_dalloca ctx ==> allocas_below_fmp stored_end)` by
    (conj_tac >-
       (qpat_assum `stored_end.vs_allocas = located.vs_allocas` (fn eq =>
          PURE_REWRITE_TAC [ptrDisciplineTheory.allocas_from_def,eq]) >>
        qpat_assum `allocas_from lo located`
          (ACCEPT_TAC o PURE_REWRITE_RULE [ptrDisciplineTheory.allocas_from_def])) >>
     PURE_REWRITE_TAC [ptrDisciplineTheory.allocas_below_fmp_def] >>
     map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`stored_end.vs_initial_fmp = located.vs_initial_fmp`,
        `stored_end.vs_fmp = located.vs_fmp`, `stored_end.vs_allocas = located.vs_allocas`] >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp located`
       (ACCEPT_TAC o PURE_REWRITE_RULE [ptrDisciplineTheory.allocas_below_fmp_def])) >>
  `!src. copy_old_operand a3 src ==> eval_operand src stored_end = eval_operand src checked /\
    op_taint te src = op_taint tc src /\ op_prov Je src = op_prov Jc src` by
    (qx_gen_tac `src'` >> strip_tac >>
     `copy_old_operand a6 src'` by
       (match_mp_tac (Q.INST [`st` |-> `a3`] exprSimCopyTheory.copy_old_operand_mono) >>
        conj_tac >-
          (qpat_assum `ci_mono a3 a6` (ACCEPT_TAC o cj 2 o REWRITE_RULE [ci_mono_def])) >>
        first_assum ACCEPT_TAC) >>
     `eval_operand src' located = eval_operand src' checked /\
       op_taint td src' = op_taint tc src' /\ op_prov Jd src' = op_prov Jc src'` by
       (irule decoderArraySetupPtrTheory.old_operand_ghost_frame >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def] >>
        qexists_tac `a3` >> simp[] >>
        qpat_assum `!p. not_fresh_at a3 p ==> not_fresh_at a6 p /\ _` mp_tac >>
        POP_ASSUM_LIST kall_tac >> metis_tac[]) >>
     `eval_operand src' stored_end = eval_operand src' located /\
       op_taint te src' = op_taint td src' /\ op_prov Je src' = op_prov Jd src'` by
       (irule decoderArraySetupPtrTheory.old_operand_ghost_frame >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def] >>
        qexists_tac `a6` >> simp[Abbr `stored_end`,blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
        qx_gen_tac `p` >> strip_tac >>
        rpt conj_tac >> first_assum (drule_then (fn th => simp[th])) ) >>
     asm_rewrite_tac[]) >>
  `eval_operand lenop stored_end = SOME (n2w (LENGTH xs)) /\ op_taint te lenop = {}` by
    (`copy_old_operand a3 lenop` by simp[exprSimCopyTheory.copy_old_operand_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `a7`,`b` |-> `a8`,`opc` |-> `ADD`,`left` |-> `lenop`,
    `right` |-> `Lit 1w`,`op` |-> `next`,`s` |-> `stored_end`,`G` |-> `Je`,`tn` |-> `te`,
    `x` |-> `n2w (LENGTH (xs:value list)):bytes32`,`y` |-> `1w:bytes32`,
    `w` |-> `n2w (LENGTH (xs:value list)) + 1w:bytes32`,
    `lo` |-> `lo`,`ctx` |-> `ctx`,`func` |-> `func`,`PG` |-> `PG`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] append_storage_address_binop_uniform) >>
  (impl_tac >- simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def]) >>
  disch_then (qx_choosel_then [`nextx`,`at_store`,`Jh`,`th`] (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand next at_store = SOME (n2w (LENGTH xs+1))` by
    (qpat_assum `eval_operand next at_store = SOME _` mp_tac >>
     SIMP_TAC bool_ss [wordsTheory.word_add_n2w]) >>
  `lo <= at_store.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame a7 0 0 stored_end at_store` mp_tac >>
     simp[NoAsms,typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality] >>
     simp[]) >>
  `!src. copy_old_operand ast src ==> eval_operand src at_store = eval_operand src ready /\
    op_taint th src = op_taint ts src /\ op_prov Jh src = op_prov Js src` by
    (qx_gen_tac `src'` >> strip_tac >>
     `copy_old_operand a7 src'` by
       (match_mp_tac (Q.INST [`st` |-> `ast`] exprSimCopyTheory.copy_old_operand_mono) >>
        conj_tac >-
          (map_every (fn fact => qpat_assum fact mp_tac)
             [`ci_mono ast a3`,`ci_mono a3 a6`,`ci_mono a6 a7`] >>
           POP_ASSUM_LIST kall_tac >> simp[ci_mono_def] >> decide_tac) >>
        first_assum ACCEPT_TAC) >>
     `eval_operand src' at_store = eval_operand src' stored_end /\
       op_taint th src' = op_taint te src' /\ op_prov Jh src' = op_prov Je src'` by
       (irule decoderArraySetupPtrTheory.old_operand_ghost_frame >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def] >>
        qexists_tac `a7` >> simp[]) >>
     metis_tac[]) >>
  `eval_operand (Var x) at_store = SOME (n2w head) /\
   op_taint th (Var x) = {} /\ op_prov Jh (Var x) = NONE` by metis_tac[] >>
  `!base. cenv.ce_imm_alloca = SOME base ==> eval_operand base at_store = SOME 0w /\
    op_taint th base = {} /\ op_prov Jh base = NONE` by metis_tac[] >>
  mp_tac (Q.INST [`imm` |-> `cenv.ce_imm_alloca`,`dst` |-> `Var x`,`operand` |-> `next`,
    `sa` |-> `a8`,`sb` |-> `sb`,`s` |-> `at_store`,`G` |-> `Jh`,`tn` |-> `th`,
    `value` |-> `n2w (LENGTH (xs:value list)+1):bytes32`,`a` |-> `n2w head:bytes32`,`lo` |-> `lo`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,`ctx` |-> `ctx`,
    `func` |-> `func`,`PG` |-> `PG`] immutableWordStorePathTheory.immutable_word_store_path_clean) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`Jf`,`tf`,`finished`] (map_every assume_tac o CONJUNCTS)))))) >>
  suspend "immutable_append_memory"
QED

Resume body_append_nested_frag_full[immutable_append_memory]:
  `head+32 <= cell` by simp[Abbr `cell`] >>
  `at_store.vs_memory = stored.vs_memory /\ located.vs_memory = ready.vs_memory /\
   td.t_mem = ts.t_mem /\ th.t_mem = te.t_mem` by
    (simp[Abbr `stored_end`] >> metis_tac[]) >>
  `mem_bytes_at cell (type_memory_size tv) finished.vs_memory =
    mem_bytes_at cell (type_memory_size tv) stored.vs_memory` by
    (map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`finished.vs_memory = _`,`w2n (n2w head:bytes32) = head`] >>
     qpat_assum `at_store.vs_memory = stored.vs_memory` (SUBST1_TAC o SYM) >>
     irule valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint >> simp[]) >>
  `!i. i < type_memory_size tv ==> (cell+i IN tf.t_mem <=> cell+i IN te.t_mem)` by
    (qx_gen_tac `i` >> strip_tac >>
     `~(head <= cell+i /\ cell+i < head+32)` by
       (qpat_assum `head+32 <= cell` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
     qpat_assum `tf.t_mem = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n (n2w head:bytes32) = head` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[]) >>
  `!m. mem_agree_outside tf.t_mem finished.vs_memory m ==> val_in_memory tv v cell m` by
    (qspecl_then [`tv`,`v`,`cell`,`cell`,`type_memory_size tv`,`te.t_mem`,`tf.t_mem`,
       `stored.vs_memory`,`finished.vs_memory`] match_mp_tac
       robustCopyTransportPtrTheory.robust_val_in_memory_copy_transport >>
     asm_rewrite_tac[] >>
     qpat_assum `val_wf tv v` (mp_tac o MATCH_MP (SPEC_ALL exprSimPropsTheory.val_footprint_le)) >> simp[]) >>
  `mem_word_at head finished.vs_memory = n2w (LENGTH xs+1)` by
    (map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`finished.vs_memory = _`,`w2n (n2w head:bytes32) = head`] >>
     simp[valueEncodingPropsTheory.mstore_mem_word_at_same]) >>
  `DISJOINT {i | head <= i /\ i < head+32} tf.t_mem` by
    (qpat_assum `tf.t_mem = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n (n2w head:bytes32) = head` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[pred_setTheory.DISJOINT_DEF,pred_setTheory.EXTENSION] >> metis_tac[]) >>
  `!a n. (a+n <= head \/ head+32 <= a) /\ (a+n <= cell \/ cell+type_memory_size tv <= a) ==>
    mem_bytes_at a n finished.vs_memory = mem_bytes_at a n ready.vs_memory` by
    (qx_genl_tac [`probe_pos`,`probe_count`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
     map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`finished.vs_memory = _`,`w2n (n2w head:bytes32) = head`] >>
     qpat_assum `probe_pos+probe_count <= head \/ head+32 <= probe_pos`
       (fn bound => REWRITE_TAC [MATCH_MP (SPEC_ALL valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint) bound]) >>
     simp[] >>
     qpat_assum `!a n. _ ==> mem_bytes_at a n stored.vs_memory = _`
       (qspecl_then [`probe_pos`,`probe_count`] (drule_then (fn th => simp[th])))) >>
  `!i. ~(head <= i /\ i < head+32) /\ ~(cell <= i /\ i < cell+type_memory_size tv) ==>
    (i IN tf.t_mem <=> i IN ts.t_mem)` by
    (qx_gen_tac `i` >> disch_then (map_every assume_tac o CONJUNCTS) >>
     map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`tf.t_mem = _`,`w2n (n2w head:bytes32) = head`,`th.t_mem = te.t_mem`] >>
     qpat_assum `!i. ~(cell <= i /\ i < _) ==> _`
       (qspec_then `i` (drule_then (fn th => simp[th])))) >>
  `!m. mem_agree_outside tf.t_mem finished.vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ [v]))) head m` by
    (mp_tac (Q.INST [`tv` |-> `tv`,`v` |-> `v`,`off` |-> `head`,`vs` |-> `xs`,`cap` |-> `cap`,
       `old_taint` |-> `ts.t_mem`,`old_memory` |-> `ready.vs_memory`,
       `new_taint` |-> `tf.t_mem`,`new_memory` |-> `finished.vs_memory`] append_memory_robust_array) >>
     impl_tac >-
       (qpat_assum `Abbrev (cell = _)` (fn eq =>
          PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
        rpt conj_tac
        >- first_assum ACCEPT_TAC
        >- (qpat_assum `EVERY (val_wf tv) xs` mp_tac >> simp[NoAsms,EVERY_EL])
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC >>
        qx_gen_tac `i` >> disch_then (map_every assume_tac o CONJUNCTS) >>
        `head + 32 + (LENGTH xs+1)*type_memory_size tv = cell+type_memory_size tv` by
          simp[Abbr `cell`,arithmeticTheory.RIGHT_ADD_DISTRIB] >>
        `~(cell <= i /\ i < cell+type_memory_size tv)` by
          (qpat_assum `head+32+(LENGTH xs+1)*type_memory_size tv = cell+type_memory_size tv` (fn eq =>
             qpat_assum `~(cell <= i /\ i < head+32+(LENGTH xs+1)*type_memory_size tv)`
               (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
        conj_tac
        >- (qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
               (qspecl_then [`i`,`1`] MATCH_MP_TAC) >>
            qpat_assum `~(head <= i /\ i < head+32)` mp_tac >>
            qpat_assum `~(cell <= i /\ i < cell+type_memory_size tv)` mp_tac >>
            POP_ASSUM_LIST kall_tac >> decide_tac) >>
        qpat_assum `!i. _ ==> (i IN tf.t_mem <=> i IN ts.t_mem)`
          (qspec_then `i` MATCH_MP_TAC) >>
        asm_rewrite_tac[]) >> simp[]) >>
  suspend "immutable_append_finish"
QED

Resume body_append_nested_frag_full[immutable_append_finish]:
  qabbrev_tac `q = finished with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (ready,Js,ts) [] (OK q,Jf,tf)` by
    (gen_tac >>
     map_every (fn fact => qpat_assum fact (qspec_then `D` mp_tac))
      [`!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (ready,Js,ts) [] (OK checked,Jc,tc)`,
       `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (checked,Jc,tc) [] (OK located,Jd,td)`,
       `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (located,Jd,td) [] (OK _,Je,te)`,
       `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (stored_end,Je,te) [] (OK at_store,Jh,th)`,
       `!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (at_store,Jh,th) [] (OK _,Jf,tf)`] >>
     PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (q = finished with vs_inst_idx := LENGTH sb.cs_current_insts)``))] >>
     qpat_assum `Abbrev (stored_end = _)` (fn eq =>
       PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans]) >>
  `(q with <|vs_vars := ready.vs_vars; vs_memory := ready.vs_memory;
     vs_immutables := ready.vs_immutables; vs_prev_bb := ready.vs_prev_bb;
     vs_current_bb := ready.vs_current_bb; vs_inst_idx := ready.vs_inst_idx|>) = ready /\
   ~q.vs_halted /\ q.vs_current_bb = sb.cs_current_bb /\
   q.vs_inst_idx = LENGTH sb.cs_current_insts` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`typed_copy_state_frame ast 0 0 ready checked`,
        `typed_copy_state_frame a3 0 0 checked located`,
        `(stored with <|vs_vars := _; vs_memory := _; vs_immutables := _|>) = located`,
        `typed_copy_state_frame a7 0 0 stored_end at_store`,
        `(finished with <|vs_vars := _; vs_memory := _; vs_immutables := _|>) = at_store`,
        `sb.cs_current_bb = a8.cs_current_bb`,`at_store.vs_current_bb = a8.cs_current_bb`,
        `~ready.vs_halted`] >>
     PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (q = finished with vs_inst_idx := LENGTH sb.cs_current_insts)``),
       REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (stored_end = stored with vs_inst_idx := LENGTH a7.cs_current_insts)``)] >>
     POP_ASSUM_LIST kall_tac >>
     simp[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality] >>
     rpt strip_tac >> simp[]) >>
  `LENGTH ready.vs_memory <= LENGTH q.vs_memory` by
    (`LENGTH at_store.vs_memory <= LENGTH finished.vs_memory` by
       (qpat_assum `finished.vs_memory = _` (PURE_ONCE_REWRITE_TAC o single) >>
        ACCEPT_TAC (Q.SPECL [`w2n (n2w head:bytes32)`,`n2w (LENGTH (xs:value list)+1)`,`at_store`]
          venomMemPropsTheory.mstore_memory_nondecreasing)) >>
     map_every (fn fact => qpat_assum fact mp_tac)
       [`LENGTH located.vs_memory <= LENGTH stored.vs_memory`,
        `LENGTH at_store.vs_memory <= LENGTH finished.vs_memory`,
        `at_store.vs_memory = stored.vs_memory`,`located.vs_memory = ready.vs_memory`] >>
     qunabbrev_tac `q` >> POP_ASSUM_LIST kall_tac >> simp[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `!a n. regions_disjoint a n head (type_memory_size (ArrayTV tv (Dynamic cap))) ==>
    mem_bytes_at a n q.vs_memory = mem_bytes_at a n ready.vs_memory` by
    (qx_genl_tac [`start'`,`width'`] >> strip_tac >>
     simp[NoAsms,Abbr `q`] >>
     qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
       (qspecl_then [`start'`,`width'`] MATCH_MP_TAC) >>
     map_every (fn fact => qpat_assum fact mp_tac)
       [`regions_disjoint start' width' head _`,`cell + type_memory_size tv <= lo`,
        `head+32 <= cell`,`LENGTH xs < cap`] >>
     `LENGTH xs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv` by
       (irule vyperLookupStorageTheory.array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
     qpat_assum `LENGTH xs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv` mp_tac >>
     qunabbrev_tac `cell` >> POP_ASSUM_LIST kall_tac >>
     simp[regions_disjoint_def,valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  `!i. ~(head <= i /\ i < head+type_memory_size (ArrayTV tv (Dynamic cap))) /\
      i IN tf.t_mem ==> i IN ts.t_mem` by
    (qx_gen_tac `i` >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `LENGTH xs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv` by
       (irule vyperLookupStorageTheory.array_index_element_end_bound >> first_assum ACCEPT_TAC) >>
     `~(head <= i /\ i < head+32) /\ ~(cell <= i /\ i < cell+type_memory_size tv)` by
       (map_every (fn fact => qpat_assum fact mp_tac)
          [`~(head <= i /\ i < _)`,`LENGTH xs * type_memory_size tv + type_memory_size tv <= cap * type_memory_size tv`] >>
        qunabbrev_tac `cell` >> POP_ASSUM_LIST kall_tac >>
        simp[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
     qpat_assum `!i. _ ==> (i IN tf.t_mem <=> i IN ts.t_mem)`
       (qspec_then `i` mp_tac) >>
     (impl_tac >- asm_rewrite_tac[]) >>
     disch_then (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  suspend "immutable_append_runtime_frame"
QED

Resume body_append_nested_frag_full[immutable_append_runtime_frame]:
  `ast.cs_next_var <= a8.cs_next_var` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`ci_mono ast a3`,`ci_mono a3 a6`,`ci_mono a6 a7`,`ci_mono a7 a8`] >>
     POP_ASSUM_LIST kall_tac >> simp[ci_mono_def] >> decide_tac) >>
  `!var. not_fresh_at ast var ==> lookup_var var q = lookup_var var ready /\
      FLOOKUP Jf var = FLOOKUP Js var /\ op_taint tf (Var var) = op_taint ts (Var var)` by
    (qx_gen_tac `var'` >> strip_tac >>
     `not_fresh_at a8 var'` by
       (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `ast` >> simp[]) >>
     `copy_old_operand ast (Var var')` by simp[exprSimCopyTheory.copy_old_operand_def] >>
     qpat_assum `!src. copy_old_operand ast src ==> eval_operand src at_store = _ /\ _`
       (qspec_then `Var var'` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `!p. not_fresh_at a8 p ==> FLOOKUP Jf p = _ /\ _`
       (qspec_then `var'` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `!p. not_fresh_at a8 p ==> lookup_var p finished = _`
       (qspec_then `var'` (drule_then assume_tac)) >>
     map_every (fn (term, def) => qpat_assum term (assume_tac o SIMP_RULE (srw_ss()) [def]))
       [(`eval_operand (Var var') at_store = _`,venomStateTheory.eval_operand_def),
        (`op_prov Jh (Var var') = _`,ptrDisciplineTheory.op_prov_def)] >>
     simp[Abbr `q`,blockPrefixEquivTheory.lookup_var_set_inst_idx]) >>
  suspend "immutable_append_source"
QED

Resume body_append_nested_frag_full[immutable_append_source]:
  `ghost_sites_placed ctx Jf q` by
    (`EVERY (\i. i.inst_opcode <> PARAM) (added_insts ast sb)` by
       (qpat_assum `compile_dynarray_append cenv (Var x) sv _ _ _ _ _ _ LocCode ast = ((),sb)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM state_inst_suffix_def] >>
        mp_tac (Q.INST [`prefix_len` |-> `LENGTH (state_insts ast)`]
          (append_no_param ctorCallFreeStmtAssignTheory.outcomes_free_dynarray_append)) >>
        impl_tac
        >- simp[append_no_param ctorCallFreeValuesTheory.opcode_every_store_memory,
                cj 1 (append_no_param ctorCallFreeStmtStorageTheory.opcode_every_store_slots)] >>
        disch_then (qspecl_then
          [`cenv`,`Var x`,`sv`,`32`,`type_memory_size tv`,`elem`,`sty`,`cap`,
           `is_word_type elem`,`LocCode`,`ast`] mp_tac) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     `alloca_inv ready` by
       (qpat_assum `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
           stmt_state_rel hh ctx func cenv cx rhs_state ready /\ _`
          (qspec_then `H` (drule_then (ACCEPT_TAC o cj 2 o
             MATCH_MP stmt_state_rel_local_ptrs_alloca o cj 1)))) >>
     `cs_extends ast sb` by
       (qpat_assum `ci_mono ast sb`
          (ACCEPT_TAC o cj 1 o REWRITE_RULE [ci_mono_def])) >>
     qpat_assum `!D. gas_origin_ptr_path F _ (ready,Js,ts) [] (OK q,Jf,tf)`
       (qspec_then `DF H` (append_compiled_placement `ast` `sb`))) >>
  `allocas_from lo s0` by
    (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
       (qpat_assum `storage_trace_domain cx st0 es.storage_trace`
          (ACCEPT_TAC o PURE_REWRITE_RULE [storage_trace_domain_def])) >>
     disch_then (drule_then (strip_assume_tac o cj 3)) >>
     qpat_assum `ghost_inv_at _ lo d cenv cx es G0 tn0 s0`
       (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >> simp[NoAsms]) >>
  qabbrev_tac `arr = ArrayV (DynArrayV (xs ++ [v]))` >>
  Cases_on `write_place cx p arr rhs_state` >>
  rename1 `write_place cx p arr rhs_state = (res',fin)` >>
  `rhs_state with gas_obs := [] = rhs_state` by simp[evaluation_state_component_equality] >>
  `stmt_res_ok lctx res'` by
    (irule (INST_TYPE [beta |-> ``:evaluation_state``] gasContextTheory.gas_admissible_result) >>
     qexistsl_tac [`fin`,`rhs_state`,`[]`,`append_place cx p v`] >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!tail. append_place cx p v _ = _` (qspec_then `[]` mp_tac) >>
     simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (arr = ArrayV (DynArrayV (xs ++ [v])))``)),
       evaluation_state_component_equality]) >>
  `p = ImmutablePlace place_src place_id path` by simp[Abbr `p`] >>
  qpat_x_assum `p = ImmutablePlace place_src place_id path` SUBST_ALL_TAC >>
  `res' = INL ()` by
    drule_all_then (ACCEPT_TAC o cj 1) bodyImmutableAugAssignStoreTheory.immutable_augassign_path_write_source >>
  qpat_x_assum `res' = INL ()` SUBST_ALL_TAC >>
  `value_has_type (ArrayTV tv (Dynamic cap)) arr` by
    (qpat_assum `value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs))`
      (map_every assume_tac o CONJUNCTS o
       SIMP_RULE (srw_ss()) [Once value_has_type_def,all_have_type_EVERY]) >>
     simp[Abbr `arr`,Once value_has_type_def,all_have_type_EVERY,EVERY_APPEND]) >>
  `!tail. append_place cx (ImmutablePlace place_src place_id path) v (rhs_state with gas_obs := tail) =
   write_place cx (ImmutablePlace place_src place_id path) arr (rhs_state with gas_obs := tail)` by
    (qpat_assum `!tail. append_place cx (ImmutablePlace place_src place_id path) v _ = _` mp_tac >>
     simp[Abbr `arr`]) >>
  irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >>
  qexists_tac `write_place cx (ImmutablePlace place_src place_id path) arr` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`)
    (INST_TYPE [alpha |-> ``:256``] bodyFullImmutablePathStoreTheory.immutable_path_write_outcome_kept) >>
  qpat_assum `write_place cx (ImmutablePlace place_src place_id path) arr rhs_state = (INL (),fin)`
    (irule_at Any) >>
  qpat_assum `mem_path_offset capture_tv path = SOME (capture_offset,ArrayTV tv (Dynamic cap))` (irule_at Any) >>
  qpat_assum `FLOOKUP cenv.ce_module_vars (place_src,place_id) = SOME (ImmutableLoc capture_off)` (irule_at Any) >>
  qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state` (irule_at Any) >>
  qexistsl_tac [`tops`,`tn0`,`tf`,`ast`,`sb`,`sa`,`s0`,`q`,`lctx`,`root_ty`,`exps`,`es`,`d`,
               `\H res ee gt r. F`,`Jf`,`G0`] >>
  suspend "immutable_append_outcome"
QED

Resume body_append_nested_frag_full[immutable_append_outcome]:
  `tf.t_stor = ts.t_stor /\ tf.t_trans = ts.t_trans` by metis_tac[] >>
  `ast.cs_next_var <= sb.cs_next_var` by
    (qpat_assum `ci_mono ast sb` (ACCEPT_TAC o cj 2 o REWRITE_RULE [ci_mono_def])) >>
  qpat_assum `Abbrev (head = _)` (fn eq =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
  `!m. mem_agree_outside tf.t_mem q.vs_memory m ==> val_in_memory (ArrayTV tv (Dynamic cap)) arr head m` by
    (simp[NoAsms,Abbr `q`,Abbr `arr`] >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> asm_rewrite_tac[] >> reverse conj_tac
  >- suspend "immutable_append_keep" >>
  qx_gen_tac `hh` >> strip_tac >>
  qpat_assum `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==> _ /\ _`
    (qspec_then `hh` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  simp[]
QED

Resume body_append_nested_frag_full[immutable_append_keep]:
  qx_genl_tac [`hh`,`res'`,`ef`,`J`,`tt`,`after`] >>
  disch_then (qx_choose_then `cf` (map_every assume_tac o CONJUNCTS)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `cf` >> asm_rewrite_tac[] >>
  irule ctor_immutable_kept_accesses_mono >>
  qexists_tac `stmts_accesses cenv.ce_modules [Append t e] ++ [WriteAcc (StateRef (place_src,place_id))]` >>
  reverse conj_tac
  >- (irule ctor_immutable_kept_append >> qexistsl_tac [`ready`,`ts`] >> asm_rewrite_tac[]) >>
  `MEM (WriteAcc (StateRef (place_src,place_id))) (stmts_accesses cenv.ce_modules [Append t e])` by
    (mp_tac (Q.INST [`writes` |-> `[WriteAcc (StateRef (place_src,place_id))]`,
       `mods` |-> `cenv.ce_modules`,`t` |-> `t`,`e` |-> `e`]
       (SPEC_ALL append_accesses_include)) >> simp[MEM_APPEND]) >>
  simp[MEM_APPEND] >> metis_tac[]
QED

Resume body_append_nested_frag_full[immutable_append_stage]:
  qpat_assum `~is_word_type elem` (fn nonword =>
    qpat_assum `if is_word_type elem then
       compile_dynarray_append cenv (Var x) vop _ _ _ _ _ T LocCode sr = _ else _`
      (qx_choosel_then [`tmp`,`sc`,`sd`] strip_assume_tac o SRULE [nonword])) >>
  drule_all_then (qx_choosel_then [`stv`,`source_var`,`sw`] (map_every assume_tac o CONJUNCTS))
    (INST_TYPE [alpha |-> ``:256``] append_aggregate_input) >>
  qpat_x_assum `vop = Var source_var` SUBST_ALL_TAC >>
  `expr_val_at cenv cx (lowered_value_type cenv e) sp sr rhs_state v (Var source_var) gu` by
    (irule append_expr_val_at_recheck_frame >> simp[] >>
     qexistsl_tac [`sm`,`u`] >> simp[]) >>
  `not_fresh_at sr source_var` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sm` >> fs[ci_mono_def]) >>
  `lookup_var source_var gu = SOME sw /\ ptr_covers Gg tg source_var gu (type_memory_size stv)` by
    (conj_tac >- simp[] >>
     qpat_assum `ptr_covers Gr trhs source_var u _` mp_tac >>
     simp[NoAsms,ptr_covers_def] >> simp[]) >>
  `ci_mono sr sc /\ ci_mono sc sd /\ ci_mono sd sb` by
    (conj_tac >-
       (qpat_assum `compile_alloc_buffer _ sr = _` (fn eq =>
          mp_tac (Q.SPECL [`type_memory_bytes cenv elem`,`sr`] ci_mono_compile_alloc_buffer) >> simp[eq])) >>
     conj_tac >-
       (qpat_assum `compile_store_memory _ _ _ _ _ sc = _` mp_tac >>
        POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_compile_store_memory,pairTheory.SND]) >>
     qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ sd = ((),sb)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_compile_dynarray_append,pairTheory.SND]) >>
  `ci_mono sr sd` by (irule exprLoweringPropsTheory.ci_mono_trans >> qexists_tac `sc` >> simp[]) >>
  `cs_extends sr sc /\ cs_extends sc sd /\ cs_extends sd sb` by fs[ci_mono_def] >>
  `fn_has_code sr sc func /\ fn_has_code sc sd func /\ fn_has_code sd sb func` by
    (qpat_assum `fn_has_code sr sb func` mp_tac >>
     qpat_assum `cs_extends sr sc` mp_tac >> qpat_assum `cs_extends sc sd` mp_tac >>
     qpat_assum `cs_extends sd sb` mp_tac >> POP_ASSUM_LIST kall_tac >>
     metis_tac[fragExecTheory.fn_has_code_split,compileEnvTheory.cs_extends_trans]) >>
  `target_place_type cenv t = SOME (ValPT (ArrayT elem (Dynamic cap)))` by
    (drule_all_then strip_assume_tac (SPEC_ALL bodyFullTargetRootsTheory.immutable_target_place_type) >> fs[]) >>
  `type_memory_size tv + 64 < dimword (:256)` by
    (`type_memory_bytes cenv elem < 2**64` by
       (qpat_assum `target_place_type cenv t = _` (fn ty =>
          qpat_assum `stmt_exprs_ok cenv (Append t e)`
            (mp_tac o SRULE [stmt_exprs_ok_def,allocLimitsTheory.alloc_limits_stmt_def,ty])) >> simp[]) >>
     qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `type_memory_bytes cenv elem < 2**64` (mp_tac o PURE_REWRITE_RULE [size])) >>
     simp[NoAsms,wordsTheory.dimword_def] >> decide_tac) >>
  drule bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >> strip_tac >>
  qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
    (strip_assume_tac o MATCH_MP internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout) >>
  `compile_alloc_buffer (type_memory_size tv) sr = (tmp,sc)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `compile_alloc_buffer (type_memory_bytes cenv elem) sr = _`
         (ACCEPT_TAC o PURE_REWRITE_RULE [size]))) >>
  `compile_dynarray_append cenv (Var x) tmp.buf_operand 32 (type_memory_size tv)
    elem elem cap F LocCode sd = ((),sb)` by
    (qpat_assum `word_scale LocCode = 32` (fn scale =>
      qpat_assum `elem_size_in_location cenv LocCode elem = type_memory_size tv` (fn size =>
        qpat_assum `compile_dynarray_append cenv (Var x) _ (word_scale LocCode) _ _ _ _ F LocCode sd = _`
          (ACCEPT_TAC o PURE_REWRITE_RULE [scale,size])))) >>
  suspend "immutable_append_stage_run"
QED

Resume body_append_nested_frag_full[immutable_append_stage_run]:
  qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
    (mp_then (Pat `stmt_state_rel _ _ _ _ _ _ _`)
      (drule_at_then (Pat `compile_store_memory _ _ _ _ _ _ = _`)
        (drule_at_then (Pat `expr_val_at _ _ _ _ _ _ _ _ _`)
          (drule_at_then (Pat `ptr_covers _ _ _ _ _`) mp_tac)))
      (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] append_storage_aggregate_stage_ready)) >>
  disch_then (qspecl_then [`sw`,`type_memory_size tv`,`lo`,
    `gas_explicit_sites ctx shadow_ctx`,`tv`,`PG`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`staged`,`root`,`b`,`Gs`,`stage_tn`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `tmp.buf_operand = Var root` SUBST_ALL_TAC >>
  suspend "immutable_append_stage_frame"
QED

val append_staged_placement_tac =
  qabbrev_tac `n = LENGTH (state_insts sr)` >>
     `EVERY (\i. i.inst_opcode <> PARAM) (state_inst_suffix n sc)` by
       (qpat_assum `compile_alloc_buffer _ sr = (tmp,sc)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        irule (append_no_param ctorCallFreeValuesTheory.opcode_every_alloc_buffer) >>
        simp[Abbr `n`, state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (state_inst_suffix n sd)` by
       (qpat_assum `compile_store_memory cenv _ (Var root) _ _ sc = ((),sd)`
          (SUBST1_TAC o SYM o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `SND`) >>
        irule (append_no_param ctorCallFreeValuesTheory.opcode_every_store_memory) >>
        first_assum ACCEPT_TAC) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sr sd)` by
       (qpat_assum `EVERY _ (state_inst_suffix n sd)` mp_tac >>
        simp[NoAsms, Abbr `n`, loweringShapeDefsTheory.added_insts_def, state_inst_suffix_def]) >>
     `alloca_inv gu` by
       (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     `cs_extends sr sd` by
       (qpat_assum `ci_mono sr sd` (ACCEPT_TAC o cj 1 o REWRITE_RULE [ci_mono_def])) >>
     `fn_has_code sr sd func` by
       (qpat_assum `fn_has_code sr sb func` mp_tac >>
        qpat_assum `cs_extends sr sd` mp_tac >>
        qpat_assum `cs_extends sd sb` mp_tac >>
        POP_ASSUM_LIST kall_tac >> metis_tac[fragExecTheory.fn_has_code_split]) >>
     `ghost_sites_placed ctx Gs staged` by
       (qpat_assum `!D. gas_origin_ptr_path F _ (gu,Gg,tg) [] (OK staged,Gs,_)`
         (qspec_then `DF H` (append_compiled_placement `sr` `sd`)));

Resume body_append_nested_frag_full[immutable_append_stage_frame]:
  append_staged_placement_tac >>
  `!hf. valid_horizon cx st0 hf rhs_state.storage_trace ==>
    stmt_state_rel hf ctx func cenv cx rhs_state staged /\
    storage_well_formed_on cx rhs_state (FST hf) /\
    ghost_inv_at (DF hf) lo d cenv cx rhs_state Gs stage_tn staged` by
    (qx_gen_tac `hf` >> strip_tac >>
     qpat_assum `!hf. valid_horizon _ _ hf rhs_state.storage_trace ==>
       stmt_state_rel hf ctx func cenv cx rhs_state gu /\ _`
       (qspec_then `hf` (drule_then strip_assume_tac)) >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx rhs_state staged /\
   ghost_inv_at (DF H) lo d cenv cx rhs_state Gs stage_tn staged` by simp[] >>
  `sr.cs_next_var <= sd.cs_next_var /\ sr.cs_next_id <= sd.cs_next_id` by
    (qpat_assum `ci_mono sr sd` (mp_tac o REWRITE_RULE [ci_mono_def]) >> simp[]) >>
  `sa.cs_next_var <= sd.cs_next_var /\ sa.cs_next_id <= sd.cs_next_id` by decide_tac >>
  `local_ptrs_reserved cenv sd` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists_tac `sr` >> simp[]) >>
  `(!q sz. cenv.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at sd q) /\
   (!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at sd q)` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sr` >> simp[] >> goal_assum (drule_at Any)) >>
  `return_buf_frame d cenv sd staged` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`gu`,`sr`] >> simp[] >>
     rpt strip_tac >> qpat_assum `!x. not_fresh_at sr x ==> not_fresh_at sd x /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `eval_operand (Var x) staged = SOME (n2w (capture_off+capture_offset)) /\
    op_taint stage_tn (Var x) = {} /\ op_prov Gs (Var x) = NONE /\ copy_old_operand sd (Var x)` by
    (`not_fresh_at sr x` by
       (qpat_assum `copy_old_operand sr (Var x)` mp_tac >> simp[exprSimCopyTheory.copy_old_operand_def]) >>
     qpat_assum `!x. not_fresh_at sr x ==> not_fresh_at sd x /\ _`
       (qspec_then `x` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     PURE_REWRITE_TAC [exprSimCopyTheory.copy_old_operand_def,venomStateTheory.eval_operand_def,
       ptrDisciplineTheory.op_prov_def] >>
     map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`lookup_var x staged = lookup_var x gu`,`FLOOKUP Gs x = FLOOKUP Gg x`,
        `op_taint stage_tn (Var x) = op_taint tg (Var x)`] >>
     qpat_assum `eval_operand (Var x) gu = _`
       (assume_tac o PURE_REWRITE_RULE [venomStateTheory.eval_operand_def]) >>
     qpat_assum `op_prov Gg (Var x) = NONE`
       (assume_tac o SIMP_RULE (srw_ss()) [ptrDisciplineTheory.op_prov_def]) >>
     SIMP_TAC (srw_ss()) [] >> asm_rewrite_tac[] >> simp[]) >>
  `!region. cenv.ce_imm_alloca = SOME region ==> eval_operand region staged = SOME 0w /\
    copy_old_operand sd region /\ op_taint stage_tn region = {} /\ op_prov Gs region = NONE` by
    (match_mp_tac (Q.INST [`ce` |-> `cenv`,`sa` |-> `sd`,`s` |-> `staged`,
      `ee` |-> `rhs_state`,`G` |-> `Gs`,`tn` |-> `stage_tn`,`lo` |-> `lo`,`d` |-> `d`,
      `H` |-> `H`,`D` |-> `DF H`,`ctx` |-> `ctx`,`func` |-> `func`,`cx` |-> `cx`]
      (INST_TYPE [alpha |-> ``:256``] bodyFullImmutablePathStoreTheory.immutable_path_store_base_operand)) >>
     asm_rewrite_tac[] >> decide_tac) >>
  drule_all_then (qx_choose_then `live_xs` (map_every assume_tac o CONJUNCTS))
    (Q.INST [`s` |-> `staged`, `G` |-> `Gs`, `tn` |-> `stage_tn`, `ee` |-> `rhs_state`,
       `path` |-> `path`, `id` |-> `place_id`, `v` |-> `ArrayV (DynArrayV xs)`, `off` |-> `capture_off`,
       `lo` |-> `lo`] extend_immutable_array_view) >>
  `live_xs = xs` by fs[] >>
  qpat_x_assum `live_xs = xs` SUBST_ALL_TAC >>
  suspend "immutable_append_stage_kept"
QED

Resume body_append_nested_frag_full[immutable_append_stage_kept]:
  `alloca_frame cenv es sa s0 cenv rhs_state staged` by
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`gu`,`sr`] >> simp[]) >>
  `!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
    (!n a len. local_region cenv es.scopes s0 n a len ==> off+sz <= a \/ a+len <= off) /\
    off <= i /\ i < off+sz /\ i IN stage_tn.t_mem ==> i IN tn0.t_mem` by
    (qx_genl_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
     `FLOOKUP gu.vs_allocas aid = SOME (off,sz) /\ aid < sr.cs_next_id` by (simp[] >> decide_tac) >>
     `i IN tg.t_mem` by
       (qpat_assum `!aid off sz. aid < sr.cs_next_id /\ FLOOKUP gu.vs_allocas aid = SOME (off,sz) ==> _`
          (qspecl_then [`aid`,`off`,`sz`] mp_tac) >>
        simp[] >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
     qpat_assum `!aid off sz i. _ ==> i IN tn0.t_mem`
       (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >> simp[] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append t e]) cenv cx s0 tn0 staged stage_tn` by
    (irule ctor_immutable_kept_extend_frame >>
     qexistsl_tac [`gu`,`tg`] >>
     conj_tac
     >- (rpt strip_tac >> irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
         qx_gen_tac `byte` >> strip_tac >>
         qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _`
           (qspec_then `byte` mp_tac) >>
         impl_tac >-
           (qpat_assum `byte < off'+len` mp_tac >> qpat_assum `off'+len <= lo` mp_tac >>
            qpat_assum `lo <= b` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >> simp[]) >>
     conj_tac
     >- (qx_gen_tac `byte` >> strip_tac >>
         qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _`
           (qspec_then `byte` mp_tac) >>
         impl_tac >-
           (qpat_assum `byte < lo` mp_tac >> qpat_assum `lo <= b` mp_tac >>
            POP_ASSUM_LIST kall_tac >> decide_tac) >> simp[]) >>
     first_assum ACCEPT_TAC) >>
  qexistsl_tac [`sd`,`Var root`,`elem`,`staged`,`Gs`,`stage_tn`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (qpat_assum `s0.vs_alloca_next <= gu.vs_alloca_next` mp_tac >>
      qpat_assum `gu.vs_alloca_next <= staged.vs_alloca_next` mp_tac >>
      POP_ASSUM_LIST kall_tac >> decide_tac)
  >- simp[]
  >- simp[]
  >- simp[] >>
  qexistsl_tac [`root`,`b`] >> simp[]
QED

Resume body_append_nested_frag_full[immutable_guard_callbacks]:
  `!pre pv sel suffix. pre ++ (pv,sel)::suffix = sites ==>
     ?prefix path_tail. pv = PlaceR (ImmutablePlace place_src place_id prefix) /\
     path = prefix ++ sel::path_tail /\
     !q v qs. prefix = q ++ ValueSubscript v::qs ==>
       MEM (PlaceR (ImmutablePlace place_src place_id q),ValueSubscript v) pre` by
    (rpt gen_tac >> strip_tac >>
     `sites = src` by
       (qpat_assum `pre ++ (pv,sel)::suffix = sites` mp_tac >>
        simp_tac bool_ss [Abbr `sites`] >>
        Cases_on `overlap` >> simp[NoAsms,APPEND_eq_NIL]) >>
     qpat_assum `Abbrev (p = ImmutablePlace place_src place_id path)` (fn p_eq =>
       qpat_assum `eval_target_reference cx t gas_target = (INL (PlaceR p,src),mid)`
         (mp_tac o cj 2 o MATCH_MP (SPEC_ALL extend_immutable_reference_order) o
          PURE_REWRITE_RULE [PURE_REWRITE_RULE [markerTheory.Abbrev_def] p_eq])) >>
     disch_then (qspecl_then [`pre`,`pv`,`sel`,`suffix`] MATCH_MP_TAC) >>
     qpat_assum `sites = src` (SUBST1_TAC o SYM) >>
     qpat_assum `pre ++ (pv,sel)::suffix = sites` (ACCEPT_TAC o SYM)) >>
  simp_tac (srw_ss()) [] >> rpt conj_tac
  >- suspend "immutable_fixed_guard" >>
  suspend "immutable_dynamic_guard"
QED

Resume body_append_nested_frag_full[immutable_fixed_guard]:
  qx_genl_tac [`pre`,`pv`,`sel`,`suffix`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  append_immutable_site_prefix_tac >>
  qpat_assum `guard_rel (pv,sel) NONE` mp_tac >>
  simp_tac bool_ss [Abbr `guard_rel`] >>
  qpat_assum `(\sb G tn t site tag. _) = C` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  BETA_TAC >> disch_then DISJ_CASES_TAC
  >- suspend "immutable_fixed_array_guard" >> suspend "immutable_tuple_guard"
QED

Resume body_append_nested_frag_full[immutable_fixed_array_guard]:
  qpat_x_assum `?site_owner site_id site_path site_ty itv etv bd i initial final child. _` mp_tac >>
  append_immutable_site_descriptor_tac >>
  append_immutable_site_root_tac >>
  append_immutable_site_value_tac >>
  append_immutable_site_lookup_tac >>
  append_immutable_site_read_tac >>
  append_immutable_site_subst_tac >>
  Cases_on `bd` >>
  qpat_x_assum `case _ of Fixed _ => _ | Dynamic _ => _` (mp_tac) >>
  simp[NoAsms]
  >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (qx_choose_then `msg` mp_tac) extend_immutable_recheck_index >>
  rename1 `value_has_type (ArrayTV etv (Fixed bound)) (ArrayV av)` >>
  qpat_assum `value_has_type (ArrayTV etv (Fixed bound)) (ArrayV av)` mp_tac >>
  qpat_assum `Num i < bound` (fn bound_ok =>
    Cases_on `av` >>
    simp[NoAsms,value_has_type_def,vyperValueOperationTheory.array_length_def,bound_ok])
QED

Resume body_append_nested_frag_full[immutable_tuple_guard]:
  qpat_x_assum `?site_owner site_id site_path site_ty itv tvs i initial final child. _` mp_tac >>
  disch_then (qx_choosel_then
    [`site_owner`,`site_id`,`site_path`,`site_ty`,`itv`,`tvs`,`i`,
     `pre_capture`,`post_capture`,`child`]
    (map_every assume_tac o CONJUNCTS)) >>
  append_immutable_site_root_tac >>
  append_immutable_site_value_tac >>
  append_immutable_site_lookup_tac >>
  append_immutable_site_subst_tac >>
  `?current_value. evaluate_subscripts itv iv prefix = INL current_value` by
    (match_mp_tac (Q.INST [`cx` |-> `cx`, `ee` |-> `rhs_state`, `owner` |-> `place_src`,
       `id` |-> `place_id`, `imms` |-> `imms`, `pre` |-> `pre`]
       (Q.SPECL [`prefix`, `TupleTV tvs`] extend_immutable_recheck_path)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `value_has_type (TupleTV tvs) current_value` by
    (irule vyperPlaceStatePreservationTheory.evaluate_subscripts_type >>
     qexistsl_tac [`iv`,`prefix`,`itv`] >> simp[]) >>
  `?vs. current_value = ArrayV (TupleV vs) /\ LENGTH vs = LENGTH tvs` by
    (qpat_assum `value_has_type (TupleTV tvs) current_value` mp_tac >>
     Cases_on `current_value` >> simp[NoAsms,value_has_type_def] >>
     rename1 `ArrayV av` >> Cases_on `av` >>
     simp[NoAsms,value_has_type_def,values_have_types_length]) >>
  qpat_x_assum `current_value = ArrayV (TupleV vs)` SUBST_ALL_TAC >>
  map_every (fn fact => qpat_assum fact mp_tac)
    [`ALOOKUP rhs_state.immutables cx.txn.target = SOME imms`,
     `FLOOKUP (get_source_immutables place_src imms) place_id = SOME (itv,iv)`,
     `subscripts_type itv prefix = SOME (TupleTV tvs)`,
     `evaluate_subscripts itv iv prefix = INL (ArrayV (TupleV vs))`,
     `LENGTH vs = LENGTH tvs`, `0 <= i`, `Num i < LENGTH tvs`] >>
  POP_ASSUM_LIST kall_tac >> rpt disch_tac >>
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_immutables_def,get_address_immutables_def,ignore_bind_def,bind_def,return_def,
       lift_option_type_def,lift_sum_def,evaluate_subscripts_def,
       vyperValueOperationTheory.array_index_def,oEL_THM]
QED

Resume body_append_nested_frag_full[storage_post_finite]:
  `extend_array_place cx (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))
      (ArrayV (DynArrayV ys)) rhs_state = (INL (),ff)` by
    (qpat_assum `!tail. extend_array_place cx (StoragePlace tr slot _) _ _ = _`
       (qspec_then `[]` mp_tac) >>
     `rhs_state with gas_obs := [] = rhs_state /\ ff with gas_obs := [] = ff` by
       simp[evaluation_state_component_equality] >>
     qpat_assum `rhs_state with gas_obs := [] = rhs_state` SUBST1_TAC >>
     qpat_assum `ff with gas_obs := [] = ff` SUBST1_TAC >>
     simp[NoAsms]) >>
  `storage_well_formed_on cx rhs_state (FST hh)` by
    (qpat_assum `!h. valid_horizon _ _ h rhs_state.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
       (qspec_then `hh` (drule_then (ACCEPT_TAC o cj 2)))) >>
  match_mp_tac (Q.INST [`regions` |-> `FST (hh:(bool # 256 word # type_value) list # num list)`,
    `cx` |-> `cx`, `st` |-> `rhs_state`, `st'` |-> `ff`,
    `b` |-> `tr`, `slot` |-> `slot`, `etv` |-> `dtv`, `n` |-> `cap`,
    `root` |-> `hh_slot`, `tv` |-> `hh_type`, `path` |-> `hh_path`,
    `delta` |-> `hh_offset`, `vs` |-> `ys`, `res` |-> `INL ():unit + exception`]
    extend_subregion_preserves_on) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume body_append_nested_frag_full[immutable_dynamic_guard]:
  qx_genl_tac [`pre`,`pv`,`sel`,`suffix`,`h`,`rest`,`a`,`shadow_a`,`current`,`J`,`tf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  append_immutable_site_prefix_tac >>
  `!x w. not_fresh_at sm x /\ lookup_var x u = SOME w ==> lookup_var x current = SOME w` by
    (qpat_assum `typed_copy_state_frame sm 0 0 u current`
       (mp_tac o cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venomStateTheory.lookup_var_def]) >>
  `C a J tf current (pv,sel) (SOME h)` by
    (qpat_assum `!a b G tn t J tf u site tag. _ ==> C _ _ _ _ _ _`
       (qspecl_then [`sm`,`a`,`Gr`,`trhs`,`u`,`J`,`tf`,`current`,`(pv,sel)`,`SOME h`]
         MATCH_MP_TAC) >>
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (qpat_assum `guard_rel (pv,sel) (SOME h)` mp_tac >>
         simp_tac bool_ss [Abbr `guard_rel`]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `C a J tf current (pv,sel) (SOME h)` mp_tac >>
  qpat_assum `(\sb G tn t site tag. _) = C` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  BETA_TAC >> simp_tac bool_ss [optionTheory.NOT_SOME_NONE] >>
  append_immutable_site_descriptor_tac >>
  append_immutable_site_root_tac >>
  append_immutable_site_value_tac >>
  append_immutable_site_lookup_tac >>
  append_immutable_site_read_tac >>
  append_immutable_site_subst_tac >>
  Cases_on `bd` >>
  qpat_x_assum `case _ of Fixed _ => _ | Dynamic _ => _` mp_tac >>
  simp[NoAsms] >>
  rename1 `subscripts_type itv prefix = SOME (ArrayTV etv (Dynamic bound))` >>
  disch_then (qx_choosel_then [`bop`,`iop`,`off`,`k`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `h = (bop,iop,LocCode)` SUBST_ALL_TAC >>
  suspend "immutable_dynamic_view"
QED

Resume body_append_nested_frag_full[immutable_dynamic_view]:
  mp_tac (Q.INST [`a` |-> `sm`, `q` |-> `a`, `s` |-> `u`, `t` |-> `current`,
    `G` |-> `Gr`, `Gf` |-> `J`, `tn` |-> `trhs`, `tf` |-> `tf`,
    `es` |-> `rhs_state`, `cenv` |-> `cenv`, `cx` |-> `cx`,
    `ctx` |-> `ctx`, `func` |-> `func`, `lo` |-> `lo`, `d` |-> `d`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:num # num``] append_recheck_rebase)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!h. _ ==> stmt_state_rel h ctx func cenv cx rhs_state current`
    (fn step => qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state u`
      (assume_tac o MATCH_MP step)) >>
  qpat_assum `!D. _ ==> ghost_inv_at D lo d cenv cx rhs_state J tf current`
    (fn step => qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u`
      (assume_tac o MATCH_MP step)) >>
  qpat_assum `typed_copy_state_frame sm 0 0 u current`
    (map_every assume_tac o CONJUNCTS o MATCH_MP append_recheck_allocas_frame) >>
  `lo <= current.vs_alloca_next /\ allocas_from lo current` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state J tf current`
       (fn th => let val parts = REWRITE_RULE [ghost_inv_at_def] th
                 in ACCEPT_TAC (CONJ (cj 8 parts) (cj 7 parts)) end)) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp current` by simp[] >>
  drule_all_then (qx_choose_then `xs` (map_every assume_tac o CONJUNCTS))
    (Q.INST [`s` |-> `current`, `G` |-> `J`, `tn` |-> `tf`,
      `path` |-> `prefix`, `v` |-> `ArrayV av`, `lo` |-> `lo`]
      extend_immutable_array_view) >>
  suspend "immutable_dynamic_test"
QED

Resume body_append_nested_frag_full[immutable_dynamic_test]:
  `LENGTH xs <= bound` by
    (qpat_assum `value_has_type (ArrayTV etv (Dynamic bound)) (ArrayV av)` mp_tac >>
     qpat_assum `ArrayV av = ArrayV (DynArrayV xs)` SUBST1_TAC >>
     simp[NoAsms,Once value_has_type_def]) >>
  `well_formed_type_value (ArrayTV etv (Dynamic bound))` by
    (match_mp_tac (Q.SPECL [`prefix`,`itv`,`ArrayTV etv (Dynamic bound)`]
       vyperPlaceStatePreservationTheory.subscripts_type_well_formed) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `bound < dimword (:256)` by
    (qpat_assum `well_formed_type_value (ArrayTV etv (Dynamic bound))` mp_tac >>
     simp[NoAsms,well_formed_type_value_def]) >>
  `LENGTH xs < dimword (:256) /\ Num i < dimword (:256)` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`LENGTH xs <= bound`,`Num i < bound`,`bound < dimword (:256)`] >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `w2n (n2w (Num i):bytes32) = Num i /\
   w2n (n2w (LENGTH xs):bytes32) = LENGTH xs` by simp[wordsTheory.w2n_n2w] >>
  `off+k+32 <= lo` by
    (`32 <= type_memory_size (ArrayTV etv (Dynamic bound))` by
       simp[valueEncodingTheory.type_memory_size_def] >>
     qpat_assum `off+k+type_memory_size (ArrayTV etv (Dynamic bound)) <= lo` mp_tac >>
     qpat_assum `32 <= type_memory_size (ArrayTV etv (Dynamic bound))` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `(lo:num) <> 0` by
    (qpat_assum `off+k+32 <= lo` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `immutable_base_zero cenv current` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state current`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_immutable_base_zero)) >>
  `!region. cenv.ce_imm_alloca = SOME region ==>
     eval_operand region current = SOME 0w /\ copy_old_operand a region /\
     op_taint tf region = {} /\ op_prov J region = NONE` by
    (gen_tac >> strip_tac >>
     match_mp_tac (Q.INST [`lo` |-> `lo`, `D` |-> `DF (H:(bool # 256 word # type_value) list # num list)`, `d` |-> `d`,
       `cx` |-> `cx`, `ee` |-> `rhs_state`, `ce` |-> `cenv`,
       `su` |-> `a`, `tn` |-> `tf`, `G` |-> `J`, `t` |-> `current`]
       (INST_TYPE [alpha |-> ``:num # num``] bodyFullExtCallCtorCopyReplayTheory.saved_ctor_immutable_operand)) >>
     asm_rewrite_tac[]) >>
  `!x. iop = Var x ==> not_fresh_at a x` by
    (qpat_assum `copy_old_operand a iop` mp_tac >>
     Cases_on `iop` >> simp[NoAsms,exprSimCopyTheory.copy_old_operand_def]) >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x` by
    (rpt gen_tac >> strip_tac >>
     match_mp_tac (Q.INST [`sa` |-> `sm`] exprOperandVarTheory.compiler_ci_mono_not_fresh) >>
     simp[]) >>
  suspend "immutable_dynamic_cut"
QED

Resume body_append_nested_frag_full[immutable_dynamic_cut]:
  drule_all_then (qx_choose_then `msg` mp_tac)
    (Q.INST [`ee` |-> `rhs_state`, `owner` |-> `place_src`, `id` |-> `place_id`,
      `path` |-> `prefix`, `av` |-> `av`, `i` |-> `i`]
      extend_immutable_recheck_index) >>
  `av = DynArrayV xs` by
    (qpat_assum `ArrayV av = ArrayV (DynArrayV xs)` mp_tac >> simp[NoAsms]) >>
  qpat_assum `av = DynArrayV xs` (fn av_eq =>
    simp[NoAsms,av_eq,vyperValueOperationTheory.array_length_def]) >>
  disch_tac >>
  mp_tac (Q.INST [`s` |-> `current`, `G` |-> `J`, `tn` |-> `tf`,
    `a` |-> `a`, `shadow_a` |-> `shadow_a`, `sf` |-> `sr`, `shadow_sf` |-> `shadow_sr`,
    `ctx` |-> `ctx`, `cenv` |-> `cenv`, `func` |-> `func`, `shadow_func` |-> `shadow_func`,
    `sd` |-> `T`, `rest` |-> `rest`, `lo` |-> `lo`, `d` |-> `d`, `PG` |-> `PG`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `cx` |-> `cx`, `es` |-> `rhs_state`,
    `bop` |-> `bop`, `iop` |-> `iop`, `w` |-> `n2w (off+k):bytes32`,
    `iw` |-> `n2w (Num i):bytes32`, `n` |-> `LENGTH (xs:value list)`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:num # num``] extend_recheck_code_head)) >>
  (impl_tac >-
    (asm_rewrite_tac[] >> conj_tac >- simp[arithmeticTheory.ADD_COMM] >>
     qpat_assum `tf.t_mem = trhs.t_mem` (fn same =>
       qpat_assum `mem_word_taint tf.t_mem (off+k) = {}`
         (ACCEPT_TAC o PURE_REWRITE_RULE [same])))) >>
  disch_then (qx_choosel_then [`q`,`shadow_q`] (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `Num i < LENGTH xs`
  >- suspend "immutable_dynamic_pass" >>
  suspend "immutable_dynamic_abort"
QED

Resume body_append_nested_frag_full[immutable_dynamic_pass]:
  qpat_assum `Num i < LENGTH xs` (fn cmp =>
    qpat_assum `w2n (n2w (Num i):bytes32) = Num i` (fn idx_eq =>
      qpat_assum `w2n (n2w (LENGTH xs):bytes32) = LENGTH xs` (fn len_eq =>
        qpat_assum `if w2n (n2w (Num i):bytes32) < _ then _ else _`
          (mp_tac o SIMP_RULE (srw_ss()) [idx_eq,len_eq,cmp])))) >>
  disch_then (qx_choosel_then [`checked`,`Gn`,`tk`] (map_every assume_tac o CONJUNCTS)) >>
  DISJ1_TAC >>
  qexistsl_tac [`q`,`shadow_q`,`checked`,`Gn`,`tk`] >>
  `!x. not_fresh_at a x ==> FLOOKUP Gn x = FLOOKUP J x /\
    op_taint tk (Var x) = op_taint tf (Var x)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!x. not_fresh_at a x ==> not_fresh_at q x /\ _`
       (drule_then (fn th => ACCEPT_TAC (CONJ (cj 3 th) (cj 4 th))))) >>
  mp_tac (Q.INST [`a` |-> `sm`, `b` |-> `a`, `c` |-> `q`, `s` |-> `u`,
    `t` |-> `current`, `u` |-> `checked`, `G0` |-> `Gr`, `G1` |-> `J`, `G2` |-> `Gn`,
    `tn0` |-> `trhs`, `tn1` |-> `tf`, `tn2` |-> `tk`]
    (INST_TYPE [alpha |-> ``:num # num``] append_recheck_frame_trans)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >>
  asm_rewrite_tac[] >>
  simp[]
QED

Resume body_append_nested_frag_full[immutable_dynamic_abort]:
  qpat_assum `~(Num i < LENGTH xs)` (fn cmp =>
    qpat_assum `w2n (n2w (Num i):bytes32) = Num i` (fn idx_eq =>
      qpat_assum `w2n (n2w (LENGTH xs):bytes32) = LENGTH xs` (fn len_eq =>
        qpat_assum `if w2n (n2w (Num i):bytes32) < _ then _ else _`
          (mp_tac o SIMP_RULE (srw_ss()) [idx_eq,len_eq,cmp])))) >>
  disch_then (qx_choosel_then [`aborted`,`Gn`,`tk`] assume_tac) >>
  DISJ2_TAC >>
  qexistsl_tac [`aborted`,`Gn`,`tk`] >> simp[]
QED

Resume body_append_nested_frag_full[linked_target_exit]:
  simp[Abbr `R1`,NoAsms] >> rpt gen_tac >> disch_tac >>
  pop_assum mp_tac >> POP_ASSUM_LIST kall_tac >> strip_tac >>
  Cases_on `res` >> Cases_on `r'` >> gvs[exprSimDefsTheory.expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[exprSimDefsTheory.expr_exit_def,stmt_exit_ptr_def,exprSimDefsTheory.halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  gvs[exprSimDefsTheory.expr_exit_def,stmt_exit_ptr_def]
QED

Resume body_append_nested_frag_full[linked_target_success]:
  qx_genl_tac [`target_marks`,`ref`,`mid`,`Gm`,`tm`,`target_state`] >>
  PairCases_on `ref` >> rename1 `INL (pv,src)` >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `!fn inst state. frag_reachable ctx func target_state fn inst state ==>
    dalloca_fmp_headroom inst state` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       (rpt strip_tac >> irule bodyFullIfExpReachTheory.body_inv_no_phi_mods >>
        goal_assum (drule_at (Pat `contract_inv _ _ _ _ _`)) >> qexists `func` >> simp[]) >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ _ target_marks (OK target_state,_,_)`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
     qpat_assum `!bb. MEM bb func.fn_blocks ==> _` mp_tac >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom]) >>
  qunabbrev_tac `Q1` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> (?pv src. _ /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qabbrev_tac `gas_target = es with gas_obs := gas_explicit target_marks s0.vs_gas_readings` >>
  `eval_target_reference cx t gas_target = (INL (pv,src),mid)` by
    (`mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
     qpat_assum `!tail. eval_target_reference cx t _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC[APPEND_NIL] >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th => REWRITE_TAC[th]) >>
     simp[Abbr `gas_target`]) >>
  drule_all_then strip_assume_tac append_nested_reference_place_project >>
  qpat_x_assum `pv = PlaceR p` SUBST_ALL_TAC >>
  simp[get_place_def,bind_return] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env mid` by
    (irule bodySimAugPlaceLoadTheory.aug_place_target_inv_mods >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     fs[targetPlaceSimTheory.target_pre_mods_def,Abbr `gas_target`,
        exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e mid` by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  `body_const_cells_agree cenv.ce_modules cx env mid` by
    (irule body_const_cells_agree_target >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     simp[body_const_cells_agree_state_updates,Abbr `gas_target`]) >>
  `?trace. mid.storage_trace = es.storage_trace ++ trace` by
    (`storage_trace_frame (eval_target_reference cx t)` by simp[append_reference_trace_frame] >>
     drule_all_then mp_tac storage_trace_frame_prefix >> simp[Abbr `gas_target`]) >>
  `MAP FDOM mid.scopes = MAP FDOM es.scopes` by
    (qpat_assum `eval_target_place cx t gas_target = _`
       (mp_tac o MATCH_MP vyperEvalExprPreservesScopesDomTheory.eval_target_place_preserves_scopes_dom) >>
     simp[Abbr `gas_target`]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) es.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx es s0` by
    metis_tac[] >>
  `alloca_frame cenv es sa s0 cenv mid target_state` by
    (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.target_post_alloca_frame) >>
     qpat_assum `target_post (storage_trace_horizon _) ctx func cenv cx es sa sp s0 mid _ _ r target_state`
       (irule_at Any) >> simp[]) >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ mid (PlaceR p) _ r target_state`
    (strip_assume_tac o REWRITE_RULE [loweringPostsTheory.target_post_def]) >>
  PairCases_on `r` >> fs[exprLoweringTheory.value_type_place_def] >>
  `?loc. r1 = SOME loc` by (Cases_on `p` >> fs[place_ptr_rel_def]) >>
  qpat_x_assum `r1 = SOME loc` SUBST_ALL_TAC >>
  qpat_x_assum `r0 = Var _` SUBST_ALL_TAC >>
  `body_expr_full_ok_mods cenv.ce_modules exps cx e` by metis_tac[] >>
  drule_all_then strip_assume_tac append_nested_recheck_code_pair >>
  `ancestors' = MAP THE (FILTER IS_SOME tags)` by
    (qpat_assum `compile_target_reference _ _ t sa = ((_,MAP THE _),sp)` mp_tac >> simp[]) >>
  `gas_admissible (bind (bind (eval_expr cx e) (read_result cx)) (\v.
      ignore_bind (if target_argument_overlap cenv.ce_modules t e then
        recheck_target_indices cx src else return ()) (append_place cx p v)))
     (stmt_res_ok lctx) mid` by
    (qpat_assum `gas_admissible (eval_stmt _ _) _ _`
       (mp_tac o REWRITE_RULE [cj 1 append_nested_reference_splice]) >>
     strip_tac >> drule_all (SRULE [Abbr `gas_target`] stmtSimForRoundsTheory.gas_admissible_bind_tail) >>
     simp[get_place_def,bind_return,evaluation_state_component_equality]) >>
  suspend "linked_rhs"
QED

Resume body_append_nested_frag_full[linked_rhs]:
  `local_ptrs_reserved cenv sp` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x)` by
    metis_tac[loweringPostsTheory.ret_pc_ok_def] >>
  `return_buf_frame d cenv sp target_state` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> fs[ci_mono_def]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok mid` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx elem e mid` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`elem`,`mid`] mp_tac) >>
     simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid target_state /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid Gm tm target_state` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ target_post H _ _ _ _ _ _ _ _ mid _ _ _ target_state /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >-
       (qpat_assum `mid.storage_trace = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
        first_assum ACCEPT_TAC)) >>
     strip_tac >> fs[loweringPostsTheory.target_post_def]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sp`,`sm`,`shadow_sp`,`shadow_sm`,`vop`,
    `target_state`,`Gm`,`tm`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e) (read_result cx)) _ rhsQ rhsR` >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all_path >> BETA_TAC >> rpt conj_tac
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[storage_trace_frame_bind,evaluate_storage_trace_frame,storage_trace_frame_read_result]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >>
      qpat_assum `target_argument_rechecks _ _ _ <=> _`
        (once_rewrite_tac o single o SYM) >>
      irule append_conditional_cont_frame)
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee G tn t. rhsQ H res ee G tn t /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ rhsQ rhsR` (irule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >> suspend "linked_rhs_exit") >>
  simp_tac (srw_ss()) [Abbr `rhsQ`] >> suspend "linked_rhs_success"
QED

Resume body_append_nested_frag_full[linked_rhs_exit]:
  append_linked_rhs_exit_tac
QED

Resume body_append_nested_frag_full[linked_rhs_success]:
  append_linked_rhs_success_tac (suspend "linked_rhs_captures")
QED

Resume body_append_nested_frag_full[linked_rhs_captures]:
  qabbrev_tac `H = storage_trace_horizon rhs_state.storage_trace` >>
  `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u /\
   ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u` by simp[] >>
  `gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (target_state,Gm,tm) marks (OK u,Gr,trhs)` by simp[] >>
  qabbrev_tac `site_decl = \site (tag:(operand # operand # data_location) option). !id path sel.
    site = (PlaceR (MemoryPlace id path),sel) /\ tag = NONE ==>
    ?ty root_ty i. cenv.ce_var_type id = SOME ty /\
      evaluate_type (get_tenv cx) ty = SOME root_ty /\
      sel = ValueSubscript (IntV i) /\ 0 <= i /\
      ((?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
                   Num i < cap) \/
       (?tvs. subscripts_type root_ty path = SOME (TupleTV tvs) /\
              Num i < LENGTH tvs))` >>
  `LIST_REL (\site tag. C sp mid Gm tm target_state site tag /\ site_decl site tag) src tags` by
    simp[Abbr `site_decl`] >>
  `LIST_REL (\site tag. C sm rhs_state Gr trhs u site tag /\ site_decl site tag) src tags` by
    (irule (BETA_RULE (Q.INST [`C` |-> `\sa ee G tn t site tag.
         C sa ee G tn t site tag /\ site_decl site tag`]
       (INST_TYPE [gamma |-> ``:256``] append_recheck_rhs_transport))) >>
     qpat_assum `LIST_REL (\site tag. C sp _ _ _ _ site tag /\ site_decl site tag) _ _`
       (irule_at Any) >>
     qexistsl_tac [`vop`,`v`,`marks`,`lo`,`gas_in.gas_obs`,`func`,
       `gas_explicit_sites ctx shadow_ctx`,`e`,`cx`,`ctx`,`cenv`,`PG`,`H`,`DF H`] >>
     simp[Abbr `gas_in`] >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     simp[] >> qpat_assum `!a b mid ee G tn t J tf u site tag. _ ==> C _ _ _ _ _ _ _`
       (drule_all_then ACCEPT_TAC)) >>
  suspend "linked_recheck_setup"
QED

Resume body_append_nested_frag_full[linked_recheck_setup]:
  `MAP FDOM rhs_state.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL v,rhs_state)`
       (mp_tac o MATCH_MP stmtSimDefsTheory.eval_read_preserves_scopes_dom) >>
     simp[Abbr `gas_in`]) >>
  `!K. valid_horizon cx st0 K rhs_state.storage_trace ==>
    stmt_state_rel K ctx func cenv cx rhs_state u /\
    storage_well_formed_on cx rhs_state (FST K) /\
    ghost_inv_at (DF K) lo d cenv cx rhs_state Gr trhs u` by
    (qpat_assum `!K. valid_horizon _ _ K rhs_state.storage_trace ==>
       expr_post K ctx func cenv cx e mid sp sm target_state rhs_state v vop u /\ _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[expr_post_def]) >>
  `stmt_state_rel H ctx func cenv cx rhs_state u /\
   storage_well_formed_on cx rhs_state (FST H) /\ dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sp x ==> not_fresh_at sm x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x` by metis_tac[] >>
  `(!x z. not_fresh_at sp x /\ lookup_var x target_state = SOME z ==> lookup_var x u = SOME z) /\
   (!aid b. FLOOKUP target_state.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b)` by
    (qpat_assum `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[expr_post_def]) >>
  `ret_pc_ok cenv sm u` by
    (simp[ret_pc_ok_def] >> rpt strip_tac >>
     qpat_assum `ret_pc_ok cenv sa s0`
       (drule_then strip_assume_tac o REWRITE_RULE [ret_pc_ok_def]) >>
     qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> _`
       (drule_all_then assume_tac) >>
     rename1 `cenv.ce_return_pc = SOME (PtrVar (Var pc) _)` >>
     `not_fresh_at sp pc` by simp[] >>
     qpat_assum `!x z. not_fresh_at sp x /\ lookup_var x target_state = SOME z ==> lookup_var x u = SOME z`
       (qspec_then `pc` (drule_all_then (irule_at Any)))) >>
  `allocas_from lo u` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u`
      (ACCEPT_TAC o cj 7 o REWRITE_RULE [ghost_inv_at_def])) >>
  `return_buf_frame d cenv sm u` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`target_state`,`sp`] >> fs[ci_mono_def]) >>
  suspend "linked_recheck_run"
QED

Resume body_append_nested_frag_full[linked_recheck_run]:
  qabbrev_tac `overlap = target_argument_overlap cenv.ce_modules t e` >>
  qabbrev_tac `sites = if overlap then src else []` >>
  qabbrev_tac `guard_tags = if overlap then tags else []` >>
  qabbrev_tac `guard_rel = \site tag. C sm rhs_state Gr trhs u site tag /\ site_decl site tag` >>
  `LIST_REL guard_rel sites guard_tags` by
    (Cases_on `overlap` >> simp[Abbr `sites`,Abbr `guard_tags`,Abbr `guard_rel`]) >>
  `compile_recheck_target cenv (MAP THE (FILTER IS_SOME guard_tags)) sm = ((),sr) /\
   compile_recheck_target (gas_shadow_env T cenv) (MAP THE (FILTER IS_SOME guard_tags)) shadow_sm =
     ((),shadow_sr)` by
    (Cases_on `overlap` >> fs[Abbr `guard_tags`,compile_recheck_target_def]) >>
  `!st. (if overlap then recheck_target_indices cx src else return ()) st =
    recheck_target_indices cx sites st` by
    (Cases_on `overlap` >> simp[Abbr `sites`,recheck_target_indices_def]) >>
  mp_tac (Q.INST [`s` |-> `u`,`G` |-> `Gr`,`tn` |-> `trhs`,`ee` |-> `rhs_state`,
     `src` |-> `sites`,`tags` |-> `guard_tags`, `C` |-> `guard_rel`,
     `ancestors` |-> `MAP THE (FILTER IS_SOME guard_tags)`, `sd` |-> `T`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
     (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] append_nested_recheck_run)) >>
  (impl_tac >- (simp[] >> suspend "linked_recheck_head")) >>
  strip_tac >> suspend "linked_recheck_source"
QED

Theorem append_reference_recheck_head:
  (\sb ee G tn t site tag.
    ?pv v before after child extra.
      site = (pv,ValueSubscript v) /\
      extend_place cx pv (ValueSubscript v) before = (INL child,after) /\
      ee.storage_trace = after.storage_trace ++ extra /\
      case tag of
        NONE =>
          (?tr slot kt vt. pv = HashMapRef tr slot kt vt) \/
          (?i etv cap. v = IntV i /\ 0 <= i /\ Num i < cap /\
            ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
              lookup_scopes id before.scopes = SOME entry /\
              subscripts_type entry.type path = SOME (ArrayTV etv (Fixed cap))) \/
             (?tr slot. pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Fixed cap)))))) \/
          (?i tvs. v = IntV i /\ 0 <= i /\ Num i < LENGTH tvs /\
            ((?id path entry. pv = PlaceR (MemoryPlace id path) /\
              lookup_scopes id before.scopes = SOME entry /\
              subscripts_type entry.type path = SOME (TupleTV tvs)) \/
             (?tr slot. pv = PlaceR (StoragePlace tr slot (TupleTV tvs)))))
      | SOME (bop,iop,loc) =>
        ?et cap i b. v = IntV i /\ 0 <= i /\ Num i < cap /\
          eval_operand bop t = SOME b /\ eval_operand iop t = SOME (n2w (Num i)) /\
          place_ptr_rel cenv cx t pv b (SOME loc) (Type (ArrayT et (Dynamic cap))) /\
          (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sb x) /\
          local_ptrs_reserved cenv sb /\
          target_ptr_ok cenv pv (bop,SOME loc,SOME (ValPT (ArrayT et (Dynamic cap)))) G tn t /\
          op_taint tn iop = {} /\ op_prov G iop = NONE /\
          ((?id path entry etv vs.
            pv = PlaceR (MemoryPlace id path) /\ loc = LocMemory /\
            lookup_scopes id before.scopes = SOME entry /\
            evaluate_type (get_tenv cx) et = SOME etv /\
            subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic cap)) /\
            evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
            Num i < LENGTH vs) \/
           (?tr slot etv bt init seen hist.
             pv = PlaceR (StoragePlace tr slot (ArrayTV etv (Dynamic cap))) /\
             loc = slot_loc tr /\ evaluate_type (get_tenv cx) et = SOME etv /\
             eval_base_place cx bt init = (INL pv,seen) /\
             before.storage_trace = seen.storage_trace ++ hist /\
             Num i < w2n (lookup_storage slot (get_storage cx before tr))))) = C /\
  site_decl = (\site (tag:(operand # operand # data_location) option). !id path sel.
    site = (PlaceR (MemoryPlace id path),sel) /\ tag = NONE ==>
    ?ty root_ty i. cenv.ce_var_type id = SOME ty /\
      evaluate_type (get_tenv cx) ty = SOME root_ty /\
      sel = ValueSubscript (IntV i) /\ 0 <= i /\
      ((?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
                   Num i < cap) \/
       (?tvs. subscripts_type root_ty path = SOME (TupleTV tvs) /\
              Num i < LENGTH tvs))) /\
  eval_target_reference cx bt st = (INL (target_place,src),mid) /\
  place_readable cx mid target_place /\ MAP FDOM mid.scopes = MAP FDOM rhs_state.scopes /\
  expr_sim_inv_mods mods cenv cx env rhs_state /\
  valid_horizon cx st0 H rhs_state.storage_trace /\
  storage_well_formed_on cx rhs_state (FST H) /\ stmt_state_rel H ctx func cenv cx rhs_state u /\
  ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u /\ dead_lo_ok H (DF H) lo cenv cx /\
  pre ++ (pv,sel)::rest = src /\ recheck_target_indices cx pre rhs_state = (INL (),rhs_state) /\
  C sm rhs_state Gr trhs u (pv,sel) tag /\ site_decl (pv,sel) tag ==>
     case tag of
       NONE => recheck_target_index cx pv sel rhs_state = (INL (),rhs_state)
     | SOME (bop,iop,loc) =>
       ?p iw len msg.
         (!x. bop = Var x \/ iop = Var x ==> not_fresh_at sm x) /\
         eval_operand bop u = SOME p /\ eval_operand iop u = SOME iw /\
         op_taint trhs iop = {} /\ op_prov Gr iop = NONE /\
         ((loc = LocMemory /\ (?x. bop = Var x /\ ptr_covers Gr trhs x u 32) /\
           (!i. w2n p <= i /\ i < w2n p + 32 ==> i NOTIN trhs.t_mem) /\
           w2n p + 32 <= u.vs_alloca_next /\ len = mload (w2n p) u) \/
          (?tr. loc = (if tr then LocTransient else LocStorage) /\
           op_taint trhs bop = {} /\ key_taint (if tr then trhs.t_trans else trhs.t_stor) p = {} /\
           len = (if tr then tload p u else sload p u))) /\
         recheck_target_index cx pv sel rhs_state =
           (if w2n iw < w2n len then INL () else INR (Error (RuntimeError msg)),rhs_state)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `C sm rhs_state Gr trhs u (pv,sel) tag` mp_tac >>
  qpat_assum `(\sb ee G tn t site tag. _) = C`
    (fn th => PURE_REWRITE_TAC[GSYM th]) >> BETA_TAC >>
  simp[NoAsms] >>
  disch_then (qx_choosel_then [`keyval`,`before`,`after`,`child`,`extra`]
    (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `tag`
  >- (qpat_x_assum `case NONE of _ => _ | _ => _` mp_tac >> simp[NoAsms] >>
      suspend "recheck_none") >>
  rename1 `site_decl (pv,sel) (SOME triple)` >>
  PairCases_on `triple` >> simp[NoAsms] >>
  rename1 `site_decl (pv,sel) (SOME (bop,iop,where_))` >>
  qpat_x_assum `case SOME (bop,iop,where_) of _ => _ | _ => _` mp_tac >>
  simp[NoAsms] >>
  disch_then (qx_choosel_then [`et`,`site_cap`,`i`,`baseword`]
    (map_every assume_tac o CONJUNCTS)) >>
  suspend "recheck_some"
QED

Resume append_reference_recheck_head[recheck_none]:
  strip_tac
  >- (qpat_x_assum `pv = HashMapRef _ _ _ _` SUBST_ALL_TAC >>
      simp[append_recheck_storage_head_none]) >>
  qpat_x_assum `pv = PlaceR _` SUBST_ALL_TAC >>
  qpat_x_assum `sel = ValueSubscript keyval` SUBST_ALL_TAC >>
  qpat_x_assum `keyval = IntV _` SUBST_ALL_TAC >>
  simp[append_recheck_storage_head_none]
  >~ [`recheck_target_index _ (PlaceR (StoragePlace _ _ (TupleTV _))) _ _`]
  >- simp[recheck_target_index_def,extend_place_def,extend_storage_place_def,check_def,
          vyperStateTheory.assert_def,ignore_bind_def,bind_def,lift_option_type_def,return_def,oEL_THM]
  >- suspend "fixed_memory" >> suspend "tuple_memory"
QED

Resume append_reference_recheck_head[recheck_some]:
  qpat_x_assum `(?id path entry etv vs. _) \/ (?tr slot etv bt init seen hist. _)` mp_tac >>
  strip_tac
  >- suspend "dynamic_memory" >>
  suspend "dynamic_storage"
QED

val recheck_memory_declaration_tac =
  rename1 `pre ++ (PlaceR (MemoryPlace id path),ValueSubscript (IntV i))::rest = src` >>
  `MAP FDOM mid.scopes = MAP FDOM rhs_state.scopes` by fs[] >>
  drule_all_then (qx_choose_then `live` (map_every assume_tac o CONJUNCTS))
    append_recheck_memory_cut >>
  qpat_x_assum `site_decl (PlaceR (MemoryPlace id path),ValueSubscript (IntV i)) NONE` mp_tac >>
  qpat_assum `site_decl = _` (fn th => PURE_REWRITE_TAC[th]) >>
  simp[NoAsms] >>
  disch_then (qx_choosel_then [`ty`,`root_ty`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `(?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\ _) \/ _`
    strip_assume_tac;

val recheck_memory_fixed_tac =
  drule_all_then assume_tac append_recheck_fixed_type_transfer >>
  drule_all_then strip_assume_tac append_recheck_memory_prefix_read >>
  irule append_recheck_memory_head_none >> goal_assum (drule_at Any) >> simp[];

val recheck_memory_tuple_tac =
  rename1 `subscripts_type root_ty path = SOME (TupleTV ts)` >>
  `subscripts_type live.type path = SOME (TupleTV ts)` by
    (drule_all_then assume_tac assignEmptyEntryTypingTheory.assign_empty_entry_type >> gvs[]) >>
  drule_all_then strip_assume_tac append_recheck_memory_prefix_read >>
  `?vs. a = ArrayV (TupleV vs) /\ LENGTH vs = LENGTH ts` by
    (qpat_assum `value_has_type (TupleTV ts) a` mp_tac >>
     Cases_on `a` >> simp[NoAsms,vyperTypingTheory.value_has_type_def] >>
     rename1 `ArrayV av` >> Cases_on `av` >>
     simp[NoAsms,vyperTypingTheory.value_has_type_def,vyperTypingTheory.values_have_types_length]) >>
  gvs[] >>
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_scopes_def,ignore_bind_def,bind_def,return_def,lift_option_type_def,
       lift_sum_def,evaluate_subscripts_def,vyperValueOperationTheory.array_index_def,oEL_THM];

Resume append_reference_recheck_head[fixed_memory]:
  recheck_memory_declaration_tac >- recheck_memory_fixed_tac >> recheck_memory_tuple_tac
QED

Resume append_reference_recheck_head[tuple_memory]:
  recheck_memory_declaration_tac >- recheck_memory_fixed_tac >> recheck_memory_tuple_tac
QED

Resume append_reference_recheck_head[dynamic_memory]:
  qpat_x_assum `pv = PlaceR (MemoryPlace _ _)` SUBST_ALL_TAC >>
  rename1 `pre ++ (PlaceR (MemoryPlace id path),sel)::rest = src` >>
  rename1 `evaluate_type (get_tenv cx) et = SOME tv` >>
  `MAP FDOM mid.scopes = MAP FDOM rhs_state.scopes` by fs[] >>
  drule_all_then (qx_choose_then `live` (map_every assume_tac o CONJUNCTS))
    append_recheck_memory_cut >>
  `evaluate_type (get_tenv cx) (ArrayT et (Dynamic site_cap)) =
   SOME (ArrayTV tv (Dynamic site_cap))` by
    (qpat_assum `place_ptr_rel cenv cx u (PlaceR (MemoryPlace id path)) _ _ _` mp_tac >>
     simp[NoAsms,place_ptr_rel_def] >> strip_tac >>
     qpat_x_assum `evaluate_type _ (ArrayT et (Dynamic site_cap)) = SOME _` mp_tac >>
     simp[evaluate_type_def,AllCaseEqs()]) >>
  drule_all_then assume_tac append_recheck_memory_path_type >>
  drule_all_then strip_assume_tac append_recheck_memory_prefix_live >>
  qpat_x_assum `sel = ValueSubscript keyval` SUBST_ALL_TAC >>
  qpat_x_assum `keyval = IntV i` SUBST_ALL_TAC >>
  drule_all_then (qx_choosel_then [`wp`,`iw`,`len`,`msg`]
    (map_every assume_tac o CONJUNCTS)) append_recheck_memory_head_ready >>
  qexistsl_tac [`wp`,`iw`,`len`,`msg`] >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Resume append_reference_recheck_head[dynamic_storage]:
  qpat_x_assum `pv = PlaceR (StoragePlace _ _ _)` SUBST_ALL_TAC >>
  qpat_x_assum `sel = ValueSubscript keyval` SUBST_ALL_TAC >>
  qpat_x_assum `keyval = IntV i` SUBST_ALL_TAC >>
  drule_all_then (qx_choosel_then [`wp`,`iw`,`len`,`msg`]
    (map_every assume_tac o CONJUNCTS))
    (Q.INST [`H` |-> `H`,`D` |-> `DF H`] append_recheck_storage_head_ready) >>
  qexistsl_tac [`wp`,`iw`,`len`,`msg`] >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[] >>
  disj2_tac >> qexists_tac `tr` >> simp[]
QED

Finalise append_reference_recheck_head

Resume body_append_nested_frag_full[linked_recheck_head]:
  bodyArrayRecheckLib.prepare_head append_reference_recheck_head >>
  simp[Abbr `site_decl`]
QED

Resume body_append_nested_frag_full[linked_recheck_source]:
  bodyArrayRecheckLib.recheck_source append_recheck_list_gas append_recheck_index_gas >>
  suspend "linked_recheck_result"
QED

Resume body_append_nested_frag_full[linked_recheck_result]:
  qpat_x_assum `case FST (recheck_target_indices cx sites rhs_state) of
    INL _ => _ | INR _ => _` mp_tac >>
  Cases_on `FST (recheck_target_indices cx sites rhs_state)` >> simp[NoAsms]
  >- (disch_then (qx_choosel_then [`gu`,`Gg`,`tg`] (map_every assume_tac o CONJUNCTS)) >>
      suspend "linked_recheck_pass") >>
  disch_then (qx_choosel_then [`aborted`,`Gg`,`tg`] (map_every assume_tac o CONJUNCTS)) >>
  rename1 `FST (recheck_target_indices cx sites rhs_state) = INR ex` >>
  `ex <> HaltException` by
    (qpat_assum `!K tail. stmt_exit_ptr (RetQ K) _ _ _ _ /\ halt_exit K _ _ _ _`
       (qspecl_then [`H`,`[]`] (mp_tac o cj 2)) >>
     simp[NoAsms,exprSimDefsTheory.halt_exit_def,exprSimDefsTheory.expr_exit_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gg`,`rhs_state`,`Abort Revert_abort aborted`,`INR ex`,`tg`] >>
  simp[ignore_bind_def,bind_def,fragExecTheory.exit_result_def,
       vyperStateTheory.evaluation_state_fupdfupds_comp,
       exprSimDefsTheory.halt_exit_def,exprSimDefsTheory.expr_exit_def]
QED

Resume body_append_nested_frag_full[linked_recheck_pass]:
  `!tail. (if overlap then recheck_target_indices cx src else return ())
      (rhs_state with gas_obs := tail) = (INL (),rhs_state with gas_obs := tail)` by simp[] >>
  `gas_admissible (append_place cx p v) (stmt_res_ok lctx) rhs_state` by
    (qpat_x_assum `gas_admissible (ignore_bind _ _) _ _` (mp_tac o REWRITE_RULE [ignore_bind_def]) >>
     disch_tac >>
     drule_all_then mp_tac (SIMP_RULE (srw_ss()) [SF ETA_ss]
       (Q.INST [`xs` |-> `[]`] stmtSimForRoundsTheory.gas_admissible_bind_tail)) >> simp[]) >>
  irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >>
  qexists_tac `append_place cx p v` >>
  conj_tac >- simp[ignore_bind_def,bind_def] >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`Gg`,`gu`,`tg`] >>
  conj_tac >- simp[] >>
  suspend "linked_endpoint_rebase"
QED

Resume body_append_nested_frag_full[linked_endpoint_rebase]:
  append_endpoint_rebase_tac >>
  append_endpoint_placement_tac >>
  suspend "linked_endpoint_allocas"
QED

Resume body_append_nested_frag_full[linked_endpoint_allocas]:
  append_endpoint_allocas_tac >>
  suspend "linked_endpoint_memory_frame"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_frame]:
  append_endpoint_memory_frame_tac >>
  suspend "linked_endpoint_pointer"
QED

Resume body_append_nested_frag_full[linked_endpoint_pointer]:
  rename1 `eval_operand (Var x) target_state = SOME addr` >>
  `not_fresh_at sp x` by simp[] >>
  `not_fresh_at sm x /\ not_fresh_at sr x` by simp[] >>
  `lookup_var x u = SOME addr /\ lookup_var x gu = SOME addr` by
    fs[venomStateTheory.eval_operand_def] >>
  `!q z. not_fresh_at sp q /\ lookup_var q target_state = SOME z ==> lookup_var q gu = SOME z` by
    (qx_genl_tac [`q`,`z`] >> strip_tac >> `not_fresh_at sm q` by simp[] >> simp[]) >>
  `place_ptr_rel cenv cx u (PlaceR p) addr (SOME loc) (Type (ArrayT elem (Dynamic cap)))` by
    (irule targetSubscriptMemoryTheory.target_place_ptr_values_frame >>
     qexistsl_tac [`target_state`,`sp`] >> simp[]) >>
  `place_ptr_rel cenv cx gu (PlaceR p) addr (SOME loc) (Type (ArrayT elem (Dynamic cap)))` by
    (irule targetSubscriptMemoryTheory.target_place_ptr_values_frame >>
     qexistsl_tac [`target_state`,`sp`] >> simp[]) >>
  `eval_operand (Var x) u = SOME addr /\ eval_operand (Var x) gu = SOME addr` by
    simp[venomStateTheory.eval_operand_def] >>
  `!q. not_fresh_at sp q ==> FLOOKUP Gr q = FLOOKUP Gm q /\
      op_taint trhs (Var q) = op_taint tm (Var q)` by
    (qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
      (ACCEPT_TAC o cj 1 o REWRITE_RULE [ghost_kept_at_def])) >>
  `!q. not_fresh_at sp q ==> FLOOKUP Gg q = FLOOKUP Gm q /\
      op_taint tg (Var q) = op_taint tm (Var q)` by
    (qx_gen_tac `q` >> strip_tac >> `not_fresh_at sm q` by simp[] >> simp[]) >>
  `op_taint trhs (Var x) = {} /\ op_taint tg (Var x) = {}` by
    (qpat_assum `target_ptr_ok _ (PlaceR p) _ Gm tm target_state`
       (assume_tac o cj 1 o SIMP_RULE (srw_ss()) [bodyFullTargetDefsTheory.target_ptr_ok_def]) >> simp[]) >>
  suspend "linked_endpoint_provenance"
QED

Resume body_append_nested_frag_full[linked_endpoint_provenance]:
  `target_ptr_ok cenv (PlaceR p) (Var x,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap))))
     Gr trhs u` by
    (irule append_place_ptr_ghost_frame >> simp[] >>
     qexistsl_tac [`Gm`,`sp`,`target_state`,`tm`] >> simp[]) >>
  `target_ptr_ok cenv (PlaceR p) (Var x,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap))))
     Gg tg gu` by
    (irule append_place_ptr_ghost_frame >> simp[] >>
     qexistsl_tac [`Gm`,`sp`,`target_state`,`tm`] >> simp[]) >>
  `?tv. evaluate_type (get_tenv cx) elem = SOME tv` by
    (qpat_assum `place_ptr_rel _ _ u (PlaceR p) _ _ _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `p` >> simp[place_ptr_rel_def] >>
     metis_tac[vyperTypeValuesTheory.evaluate_type_ArrayT_cases]) >>
  `well_formed_type_value tv` by
    drule_then ACCEPT_TAC vyperTypeValuesTheory.evaluate_type_well_formed_type_value >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
       (mp_tac o MATCH_MP exprBodyPrePropsTheory.expr_sim_inv_mods_env) >>
     simp[NoAsms,vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `value_has_type tv v` by
    (qpat_assum `type_widens_to env.type_defs (expr_type e) elem` mp_tac >>
     qpat_assum `evaluate_type (get_tenv cx) elem = SOME tv` mp_tac >>
     qpat_assum `value_runtime_typed env (expr_type e) v` mp_tac >>
     qpat_assum `env.type_defs = get_tenv cx` (fn tenv =>
       POP_ASSUM_LIST kall_tac >>
       rewrite_tac[vyperTypeExprSoundnessTheory.value_runtime_typed_def,tenv]) >>
     metis_tac[vyperTypeArgFitsTheory.type_widens_to_value_has_type,optionTheory.SOME_11]) >>
  suspend "linked_endpoint_type"
QED

Resume body_append_nested_frag_full[linked_endpoint_type]:
  `assignable_type (get_tenv cx) elem` by
    (qpat_assum `type_stmt env ret_ty (Append t e) = SOME env'`
       (mp_tac o ONCE_REWRITE_RULE [vyperTypeSystemTheory.type_stmt_def]) >> simp[]) >>
  `val_wf tv v` by drule_then ACCEPT_TAC (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >>
  `?writes. encode_value tv v = SOME writes` by
    (rewrite_tac[GSYM optionTheory.IS_SOME_EXISTS] >>
     irule (cj 1 vyperTypingTheory.value_has_type_equiv) >> simp[]) >>
  `type_memory_bytes cenv elem = type_memory_size tv` by
    (qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
       (strip_assume_tac o MATCH_MP internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout) >>
     first_assum drule >> simp[]) >>
  `~immutable_root cx t` by fs[targetPlaceSimTheory.target_pre_mods_def] >>
  `target_place_type cenv t = SOME (ValPT (ArrayT elem (Dynamic cap)))` by
    (drule_all append_typed_target_place >> simp[exprLoweringTheory.value_type_place_def]) >>
  Cases_on `p`
  >- suspend "linked_endpoint_storage"
  >- suspend "linked_endpoint_memory" >>
  qpat_assum `place_ptr_rel cenv cx u (PlaceR (ImmutablePlace _ _ _)) _ _ _`
    (mp_tac o REWRITE_RULE [place_ptr_rel_def]) >> simp[]
QED

Resume body_append_nested_frag_full[linked_endpoint_storage]:
  rename1 `place_ptr_rel cenv cx gu (PlaceR (StoragePlace tr slot leaf)) addr _ _` >>
  qpat_assum `place_ptr_rel cenv cx gu (PlaceR (StoragePlace tr slot leaf)) addr _ _` mp_tac >>
  simp[NoAsms,place_ptr_rel_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `addr = slot` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `loc = slot_loc tr` SUBST_ALL_TAC >>
  `leaf = ArrayTV tv (Dynamic cap)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME leaf` mp_tac >>
     drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> simp[]) >>
  qpat_x_assum `leaf = ArrayTV tv (Dynamic cap)` SUBST_ALL_TAC >>
  `!hf. valid_horizon cx st0 hf rhs_state.storage_trace ==>
         storage_place_observed hf (StoragePlace tr addr (ArrayTV tv (Dynamic cap)))` by
    (qx_gen_tac `hf` >> strip_tac >>
     `valid_horizon cx st0 hf mid.storage_trace` by simp[] >>
     drule_all_then ACCEPT_TAC stmtSimAugAssignPlaceStorageTheory.aug_place_target_observed) >>
  `0 < type_slot_size tv` by drule_all_then ACCEPT_TAC vyperTypeSystemTheory.assignable_type_slot_size_pos >>
  `cap < dimword (:256)` by suspend "linked_endpoint_storage_cap" >>
  Cases_on `is_word_type elem`
  >- suspend "linked_endpoint_storage_word" >> suspend "linked_endpoint_storage_aggregate"
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_cap]:
  `regions_consistent (FST H)` by fs[vyperStorageFootprintTheory.valid_horizon_def] >>
  qpat_assum `!hf. valid_horizon _ _ hf rhs_state.storage_trace ==> storage_place_observed hf _`
    (qspec_then `H` (drule_then assume_tac)) >>
  drule_all_then strip_assume_tac append_observed_array_bounds >>
  `cap <= cap * type_slot_size tv` by
    (qpat_assum `0 < type_slot_size tv` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `type_slot_size tv` >>
     simp[arithmeticTheory.MULT_CLAUSES]) >>
  qpat_assum `w2n addr + (1+cap*type_slot_size tv) <= dimword (:256)` mp_tac >>
  qpat_assum `cap <= cap * type_slot_size tv` mp_tac >>
  POP_ASSUM_LIST kall_tac >> decide_tac
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_word]:
  drule_all_then (map_every assume_tac o CONJUNCTS)
    (INST_TYPE [alpha |-> ``:256``] append_nested_word_input) >>
  `eval_operand vop gu = SOME (typed_val_to_w256 tv v) /\ op_taint tg vop = {} /\
   (!q. vop = Var q ==> not_fresh_at sr q)` by
    (mp_tac (Q.INST [`op` |-> `vop`,`w` |-> `typed_val_to_w256 tv v`,
       `sn` |-> `sm`,`sb` |-> `sr`,`t2` |-> `u`,
       `u` |-> `gu`,`G` |-> `Gr`,`G'` |-> `Gg`,`tn` |-> `trhs`,`tn'` |-> `tg`]
       append_capture_operand_suffix) >>
     (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >> first_assum ACCEPT_TAC) >>
  `elem_size_in_location cenv (slot_loc tr) elem = 1 /\ word_scale (slot_loc tr) = 1` by
    (Cases_on `tr` >> simp[slot_loc_def,elem_size_in_location_def,word_scale_def,is_slot_addressed_def]) >>
  `compile_dynarray_append cenv (Var x) vop 1 1 elem
    (lowered_value_type cenv e) cap T (if tr then LocTransient else LocStorage) sr = ((),sb)` by
    (qpat_assum `if is_word_type elem then
       compile_dynarray_append cenv (Var x) vop _ _ _ _ _ T _ sr = _ else _` mp_tac >>
     simp[slot_loc_def,Excl "slot_loc_def"] >> fs[slot_loc_def]) >>
  `!q. Var x = Var q \/ vop = Var q ==> not_fresh_at sr q` by
    (rpt strip_tac >> fs[]) >>
  `!hf. valid_horizon cx st0 hf rhs_state.storage_trace ==>
    stmt_state_rel hf ctx func cenv cx rhs_state gu /\
    storage_well_formed_on cx rhs_state (FST hf) /\
    ghost_inv_at (DF hf) lo d cenv cx rhs_state Gg tg gu /\
    storage_place_observed hf (StoragePlace tr addr (ArrayTV tv (Dynamic cap)))` by
    (qx_gen_tac `hf` >> strip_tac >>
     qpat_assum `!hf. valid_horizon _ _ hf _ ==> stmt_state_rel hf _ _ _ _ _ gu /\ _`
       (qspec_then `hf` (drule_then strip_assume_tac)) >> simp[]) >>
  suspend "linked_endpoint_storage_word_apply"
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_word_apply]:
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`) append_nested_storage_cont_framed >>
  qpat_assum `compile_dynarray_append cenv (Var x) vop 1 1 elem _ _ T (if tr then _ else _) sr = _`
    (irule_at Any) >>
  qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state` (irule_at Any) >>
  simp[] >>
  qexistsl_tac [`tops`,`tn0`,`sa`,`s0`,`lctx`,`exps`,`d`,`RetQ`,`G0`] >>
  qpat_assum `mid.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  qpat_assum `rhs_state.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  simp[] >>
  conj_tac >- (rpt strip_tac >> fs[]) >>
  conj_tac >-
    (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [ghost_kept_at_def])) >>
  suspend "linked_endpoint_storage_word_post"
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_word_post]:
  qx_genl_tac [`hf`,`res`,`ee`,`Gf`,`tf`,`uf`] >>
  disch_then (qx_choose_then `cf` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `cf` >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp uf` by
    (qpat_assum `stmt_state_rel hf ctx func cf cx ee uf`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  simp[] >>
  conj_tac >- (irule stmtSimDefsTheory.alloca_frame_trans >>
    qexistsl_tac [`cenv`,`rhs_state`,`gu`,`sr`] >> simp[]) >>
  conj_tac >- (
    qx_genl_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
    `i IN tg.t_mem` by
      (qpat_assum `tf.t_mem SUBSET trhs.t_mem` (mp_tac o REWRITE_RULE [pred_setTheory.SUBSET_DEF]) >> simp[]) >>
    qpat_assum `!aid off sz i. _ ==> i IN tn0.t_mem`
      (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >> simp[] >>
    disch_then irule >> first_assum ACCEPT_TAC) >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
  qexistsl_tac [`gu`,`tg`] >> simp[]
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_aggregate]:
  qpat_assum `~is_word_type elem` (fn nonword =>
    qpat_assum `if is_word_type elem then
       compile_dynarray_append cenv (Var x) vop _ _ _ _ _ T _ sr = _ else _`
      (qx_choosel_then [`tmp`,`sc`,`sd`] strip_assume_tac o SRULE [nonword])) >>
  `0 < type_memory_size tv` by simp[valueEncodingPropsTheory.type_memory_size_slots] >>
  drule_all_then (qx_choosel_then [`stv`,`xs`,`sw`] (map_every assume_tac o CONJUNCTS))
    (INST_TYPE [alpha |-> ``:256``] append_aggregate_input) >>
  qpat_x_assum `vop = Var xs` SUBST_ALL_TAC >>
  `expr_val_at cenv cx (lowered_value_type cenv e) sp sr rhs_state v (Var xs) gu` by
    (irule append_expr_val_at_recheck_frame >> simp[] >>
     qexistsl_tac [`sm`,`u`] >> simp[]) >>
  `not_fresh_at sr xs` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sm` >> fs[ci_mono_def]) >>
  `lookup_var xs gu = SOME sw /\ ptr_covers Gg tg xs gu (type_memory_size stv)` by
    (conj_tac >- simp[] >>
     qpat_assum `ptr_covers Gr trhs xs u _` mp_tac >>
     simp[NoAsms,ptr_covers_def] >> simp[]) >>
  drule bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >> strip_tac >>
  qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
    (strip_assume_tac o MATCH_MP internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout) >>
  `type_memory_bytes cenv elem < 2**64` by
    (qpat_assum `target_place_type cenv t = _` (fn ty =>
       qpat_assum `~is_word_type elem` (fn nonword =>
         qpat_assum `stmt_exprs_ok cenv (Append t e)`
           (mp_tac o SRULE [stmt_exprs_ok_def,
             allocLimitsTheory.alloc_limits_stmt_def,ty,nonword]))) >> simp[]) >>
  `type_memory_size tv+64 < dimword (:256)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `type_memory_bytes cenv elem < 2**64`
         (mp_tac o PURE_REWRITE_RULE [size])) >>
     simp[NoAsms,wordsTheory.dimword_def] >> decide_tac) >>
  `word_scale (slot_loc tr) = 1 /\ elem_size_in_location cenv (slot_loc tr) elem = type_slot_size tv` by
    (Cases_on `tr` >> simp[slot_loc_def,elem_size_in_location_def,
       word_scale_def,is_slot_addressed_def,valueEncodingPropsTheory.type_memory_size_slots,
       arithmeticTheory.ADD_DIV_RWT]) >>
  suspend "linked_endpoint_storage_aggregate_apply"
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_aggregate_apply]:
  `compile_alloc_buffer (type_memory_size tv) sr = (tmp,sc)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `compile_alloc_buffer (type_memory_bytes cenv elem) sr = _`
         (ACCEPT_TAC o PURE_REWRITE_RULE [size]))) >>
  `compile_dynarray_append cenv (Var x) tmp.buf_operand 1 (type_slot_size tv)
    elem elem cap F (if tr then LocTransient else LocStorage) sd = ((),sb)` by
    (qpat_assum `word_scale (slot_loc tr) = 1` (fn scale =>
       qpat_assum `elem_size_in_location cenv (slot_loc tr) elem = type_slot_size tv` (fn size =>
         qpat_assum `compile_dynarray_append cenv (Var x) tmp.buf_operand _ _ elem elem _ F _ sd = _`
           (ACCEPT_TAC o PURE_REWRITE_RULE [scale,size,slot_loc_def])))) >>
  `!hf. valid_horizon cx st0 hf rhs_state.storage_trace ==>
    stmt_state_rel hf ctx func cenv cx rhs_state gu /\
    storage_well_formed_on cx rhs_state (FST hf) /\
    ghost_inv_at (DF hf) lo d cenv cx rhs_state Gg tg gu /\
    storage_place_observed hf (StoragePlace tr addr (ArrayTV tv (Dynamic cap)))` by
    (qx_gen_tac `hf` >> strip_tac >>
     qpat_assum `!hf. valid_horizon _ _ hf _ ==> stmt_state_rel hf _ _ _ _ _ gu /\ _`
       (qspec_then `hf` (drule_then strip_assume_tac)) >> simp[]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`)
    (Q.INST [`mods` |-> `[(NONE,cx_tops cx)]`] (SPEC_ALL
       bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules)) >>
  pure_rewrite_tac [GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  irule_at (Pat `gas_outcome_full F _ _ _ _ _ _ _ _`) append_storage_aggregate_cont_full >>
  qpat_assum `contract_inv _ _ ctx cenv cx` (irule_at Any) >>
  qpat_assum `compile_dynarray_append cenv (Var x) _ 1 _ elem elem _ F (if tr then _ else _) sd = ((),sb)` (irule_at Any) >>
  qpat_assum `compile_alloc_buffer (type_memory_size tv) sr = (tmp,sc)` (irule_at Any) >>
  qpat_assum `compile_store_memory cenv (Var xs) tmp.buf_operand elem _ sc = ((),sd)` (irule_at Any) >>
  qpat_assum `lookup_var xs gu = SOME sw` (irule_at Any) >>
  qpat_assum `encode_value tv v = SOME writes` (irule_at Any) >>
  simp[venomStateTheory.operand_11] >>
  qexistsl_tac [`sp`,`lctx`,`d`,`RetQ`] >>
  qpat_assum `mid.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  qpat_assum `rhs_state.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  suspend "linked_endpoint_storage_aggregate_post"
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_aggregate_post]:
  qx_genl_tac [`hf`,`res`,`ee`,`Gf`,`tf`,`uf`] >>
  disch_then (qx_choose_then `cf` strip_assume_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp uf` by
    (qpat_assum `stmt_state_rel hf ctx func cf cx ee uf`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `s0.vs_alloca_next <= uf.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= gu.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next = u.vs_alloca_next` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `u.vs_alloca_next <= uf.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qx_genl_tac [`reg`,`word`] >> strip_tac >>
     qpat_assum `!x. not_fresh_at sr x ==> lookup_var x uf = _ /\ _`
       (qspec_then `reg` mp_tac) >> simp[]) >>
  qexists_tac `cf` >> simp[] >>
  conj_tac >- suspend "linked_endpoint_storage_aggregate_ghost" >>
  conj_tac >-
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`gu`,`sr`] >> simp[]) >>
  suspend "linked_endpoint_storage_aggregate_taint"
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_aggregate_ghost]:
  `!q. not_fresh_at sa q ==> FLOOKUP Gm q = FLOOKUP G0 q /\
      op_taint tm (Var q) = op_taint tn0 (Var q)` by
    (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [ghost_kept_at_def])) >>
  qx_gen_tac `reg` >> strip_tac >>
  qpat_assum `!x. not_fresh_at sr x ==> lookup_var x uf = _ /\ _`
    (qspec_then `reg` mp_tac) >> simp[]
QED

Resume body_append_nested_frag_full[linked_endpoint_storage_aggregate_taint]:
  conj_tac >- (
    qx_genl_tac [`aid`,`off`,`sz`,`i`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
    `aid < sr.cs_next_id` by
      (qpat_assum `sa.cs_next_id <= sr.cs_next_id` mp_tac >>
       qpat_assum `aid < sa.cs_next_id` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
    `FLOOKUP u.vs_allocas aid = SOME (off,sz)` by
      (qpat_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP gu.vs_allocas aid = SOME b`
         (qspecl_then [`aid`,`(off,sz)`] mp_tac) >> simp[]) >>
    `i IN tg.t_mem` by
      (qpat_assum `!aid off sz. aid < sr.cs_next_id /\ _ ==> !i. _`
         (qspecl_then [`aid`,`off`,`sz`] mp_tac) >> simp[] >>
       disch_then (qspec_then `i` mp_tac) >> simp[]) >>
    qpat_assum `!aid off sz i. _ ==> i IN tn0.t_mem`
      (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >> simp[] >>
    disch_then irule >> first_assum ACCEPT_TAC) >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
  qexistsl_tac [`gu`,`tg`] >> simp[]
QED

Resume body_append_nested_frag_full[linked_endpoint_memory]:
  rename1 `place_ptr_rel cenv cx target_state (PlaceR (MemoryPlace id path)) addr _ _` >>
  qpat_assum `place_ptr_rel cenv cx target_state (PlaceR (MemoryPlace id path)) addr _ _` mp_tac >>
  simp[NoAsms,place_ptr_rel_def] >>
  disch_then (qx_choosel_then [`root_var`,`root_size`,`root_word`,`root_ty`,`root_tv`,
    `delta`,`leaf`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `loc = LocMemory` SUBST_ALL_TAC >>
  `leaf = ArrayTV tv (Dynamic cap)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME leaf` mp_tac >>
     drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> simp[]) >>
  qpat_x_assum `leaf = ArrayTV _ _` SUBST_ALL_TAC >>
  `eval_base_place cx t gas_target = (INL (PlaceR (MemoryPlace id path)),mid)` by
    (simp[eval_base_place_reference_bridge] >> qexists_tac `src` >> simp[]) >>
  `target_pre_mods cenv.ce_modules cenv cx env t gas_target` by
    fs[targetPlaceSimTheory.target_pre_mods_def,Abbr `gas_target`,
       exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs] >>
  `?initial old. lookup_scopes id mid.scopes = SOME initial /\
      evaluate_subscripts initial.type initial.value path = INL old` by
    (drule_then assume_tac targetPlaceSimTheory.target_base_memory_root_ptr >>
     drule_all_then strip_assume_tac targetLocalLiveTheory.local_base_place_live_mods >>
     qpat_assum `PlaceR (MemoryPlace id path) = PlaceR (MemoryPlace id _)` mp_tac >>
     simp[NoAsms] >> strip_tac >> qexistsl_tac [`entry`,`v'`] >> simp[]) >>
  `initial.type = root_tv` by
    (drule_all_then (mp_tac) assignEmptyEntryTypingTheory.assign_empty_entry_type >> simp[]) >>
  `not_fresh_at sp root_var` by
    (qpat_assum `local_ptrs_reserved cenv sp`
       (mp_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
     strip_tac >> qpat_assum `!n1 n2 p sz1 sz2. _`
       (qspecl_then [`id`,`id`,`root_var`,`root_size`,`root_size`] mp_tac) >> simp[]) >>
  `local_region cenv mid.scopes target_state id (w2n root_word) root_size` by
    simp[local_region_def] >>
  suspend "linked_endpoint_memory_view"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_view]:
  `ghost_inv_at (DF H) lo d cenv cx mid Gm tm target_state` by simp[] >>
  `0 < root_size ==> lo <= w2n root_word` by
    (disch_tac >>
     `dead_lo_ok_mods H (DF H) lo cenv cx` by
       fs[bodyFullShadowBodyInvTheory.dead_lo_ok_mods_def,dead_lo_ok_def] >>
     `immutable_decl_sep_mods cenv cx mid.scopes target_state.vs_vars
        target_state.vs_allocas target_state.vs_alloca_next` by
       (rw[bodyInvSplitTheory.immutable_decl_sep_mods_def] >>
        `immutable_alloca_sep func (cenv with ce_module := src') cx mid target_state` by
          (irule (INST_TYPE [alpha |-> ``:256``]
             placeMemoryProtectedFrameTheory.stmt_state_rel_immutable_alloca_sep_source) >>
           simp[] >> qexistsl_tac [`H`,`ctx`] >> simp[]) >>
        qpat_assum `immutable_alloca_sep func (cenv with ce_module := src') cx mid target_state`
          (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [immutable_alloca_sep_def])) >>
     irule (INST_TYPE [alpha |-> ``:256``]
       bodyFullMemoryFramesTheory.body_full_local_region_lower_bound_mods) >>
     qpat_assum `local_region cenv mid.scopes target_state id (w2n root_word) root_size` (irule_at Any) >>
     qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env mid` (irule_at Any) >>
     simp[] >> qexistsl_tac [`exps`,`ctx`,`H`,`DF H`] >> simp[]) >>
  `mid with gas_obs := gas_in.gas_obs = gas_in` by simp[Abbr `gas_in`] >>
  `?entry vs.
      lookup_scopes id rhs_state.scopes = SOME entry /\
      entry.type = initial.type /\
      subscripts_type entry.type path = SOME (ArrayTV tv (Dynamic cap)) /\
      evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs)) /\
      value_has_type (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
      lo <= w2n addr /\ w2n addr + 32 + cap * type_memory_size tv <= u.vs_alloca_next /\
      (!mem. mem_agree_outside trhs.t_mem u.vs_memory mem ==>
        val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n addr) mem)` by
    suspend "linked_endpoint_memory_view_obtain" >>
  suspend "linked_endpoint_memory_bounds"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_view_obtain]:
  `eval_target_reference cx t gas_target = (INL (PlaceR (MemoryPlace id path),src),mid)` by simp[] >>
  `(if target_argument_rechecks cx t e then recheck_target_indices cx src else return ()) rhs_state =
      (INL (),rhs_state)` by
    (`(rhs_state with gas_obs := rhs_state.gas_obs) = rhs_state` by
       simp[evaluation_state_component_equality] >>
     qpat_assum `!tail. (if _ then recheck_target_indices cx src else return ())
                         (rhs_state with gas_obs := tail) = _`
       (qspec_then `rhs_state.gas_obs` mp_tac) >>
     qpat_assum `(rhs_state with gas_obs := rhs_state.gas_obs) = rhs_state`
       (fn same => PURE_REWRITE_TAC [same]) >>
     qpat_assum `target_argument_rechecks cx t e <=> _`
       (fn guard => simp[NoAsms, guard])) >>
  irule (INST_TYPE [alpha |-> ``:256``] append_nested_memory_rhs_view_mods) >>
  qpat_assum `expr_post H ctx func cenv cx e mid sp sm target_state rhs_state v vop u` (irule_at Any) >>
  qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u` (irule_at Any) >>
  qpat_assum `eval_target_reference cx t gas_target = (INL (PlaceR (MemoryPlace id path),src),mid)`
    (irule_at Any) >>
  qpat_assum `(if target_argument_rechecks cx t e then _ else _) rhs_state = _` (irule_at Any) >>
  qpat_assum `lookup_scopes id mid.scopes = SOME initial` (irule_at Any) >>
  simp[] >> qexistsl_tac [`cenv.ce_modules`,`gas_in.gas_obs`,`env`] >> simp[]
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_bounds]:
  `!t0. cenv.ce_var_type id = SOME t0 ==>
     evaluate_type (get_tenv cx) t0 = SOME entry.type` by simp[] >>
  `lookup_var root_var u = SOME root_word` by
    (qpat_assum `!x w. not_fresh_at sp x /\ lookup_var x target_state = SOME w ==> _`
       (qspecl_then [`root_var`,`root_word`] mp_tac) >> simp[]) >>
  `not_fresh_at sm root_var` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sp` >> fs[ci_mono_def]) >>
  `lookup_var root_var gu = SOME root_word` by simp[] >>
  `lookup_var x gu = SOME addr` by
    (qpat_assum `eval_operand (Var x) gu = SOME addr`
       (ACCEPT_TAC o REWRITE_RULE [venomStateTheory.eval_operand_def])) >>
  `stmt_state_rel H ctx func cenv cx rhs_state gu /\
   ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu` by simp[] >>
  `w2n root_word + root_size <= gu.vs_alloca_next /\ type_memory_size entry.type <= root_size` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
       (strip_assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >>
     drule_all_then mp_tac nameLoweringPropsTheory.local_ptrs_rel_value >>
     simp[venomStateTheory.eval_operand_def]) >>
  `ptr_covers Gg tg root_var gu root_size` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu`
      (mp_tac o CONJUNCT1 o REWRITE_RULE [ghost_inv_at_def]) >>
     disch_then (qspecl_then [`id`,`entry`,`root_var`,`root_size`] mp_tac) >> simp[]) >>
  `gu.vs_alloca_next < dimword (:256)` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
       (ACCEPT_TAC o MATCH_MP exprLoweringPropsTheory.alloca_room_next_lt o
        MATCH_MP stateRelProjTheory.stmt_state_rel_alloca_room)) >>
  `delta + (32 + cap * type_memory_size tv) <= root_size` by
    (qpat_assum `mem_path_offset root_tv path = SOME _`
       (mp_tac o MATCH_MP exprSimPropsTheory.mem_path_offset_sound) >>
     simp[valueEncodingTheory.type_memory_size_def] >>
     strip_tac >> irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `type_memory_size root_tv` >> simp[] >>
     qpat_assum `initial.type = root_tv` (fn ty =>
       qpat_assum `entry.type = initial.type` (fn ty' =>
         qpat_assum `type_memory_size entry.type <= root_size`
           (ACCEPT_TAC o PURE_REWRITE_RULE [ty,ty']))) ) >>
  `w2n addr = w2n root_word + delta` by
    (qpat_assum `addr = root_word + n2w delta` (fn eq => PURE_REWRITE_TAC[eq]) >>
     irule exprSimPropsTheory.buffer_offset_no_wrap >> qexists_tac `root_size` >>
     qpat_assum `delta + _ <= root_size` mp_tac >>
     qpat_assum `w2n root_word + root_size <= gu.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `ptr_covers Gg tg x gu (32 + cap*type_memory_size tv)` by
    (drule_all_then mp_tac (INST_TYPE [alpha |-> ``:256``] append_recheck_memory_span) >> simp[]) >>
  suspend "linked_endpoint_memory_compile"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_compile]:
  `type_memory_bytes cenv elem < 2**64` by
    (qpat_assum `target_place_type cenv t = _` (fn ty =>
       qpat_assum `stmt_exprs_ok cenv (Append t e)`
         (mp_tac o SRULE [stmt_exprs_ok_def,allocLimitsTheory.alloc_limits_stmt_def,ty])) >>
     Cases_on `is_word_type elem` >> simp[] >>
     drule_all_then (fn size => simp[size]) entryDecodeStaticPropsTheory.word_type_memory_size) >>
  `type_memory_size tv + 64 < dimword (:256)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `type_memory_bytes cenv elem < 2**64`
         (mp_tac o PURE_REWRITE_RULE [size])) >>
     simp[NoAsms,wordsTheory.dimword_def] >> decide_tac) >>
  `0 < type_slot_size tv` by
    drule_all_then ACCEPT_TAC vyperTypeSystemTheory.assignable_type_slot_size_pos >>
  `0 < type_memory_size tv` by simp[valueEncodingPropsTheory.type_memory_size_slots] >>
  `cap < dimword (:256)` by
    (`cap <= cap*type_memory_size tv` by
       (qpat_assum `0 < type_memory_size tv` mp_tac >>
        POP_ASSUM_LIST kall_tac >>
        Cases_on `type_memory_size tv` >> simp[arithmeticTheory.MULT_CLAUSES]) >>
     qpat_assum `w2n addr + 32 + cap * type_memory_size tv <= u.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next < dimword (:256)` mp_tac >>
     qpat_assum `gu.vs_alloca_next = u.vs_alloca_next` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `cap <= cap*type_memory_size tv` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `elem_size_in_location cenv LocMemory elem = type_memory_size tv /\ word_scale LocMemory = 32` by
    simp[word_scale_def,elem_size_in_location_def,is_slot_addressed_def] >>
  Cases_on `is_word_type elem`
  >- suspend "linked_endpoint_memory_word" >> suspend "linked_endpoint_memory_aggregate"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_word]:
  drule_all_then (map_every assume_tac o CONJUNCTS)
    (INST_TYPE [alpha |-> ``:256``] append_nested_word_input) >>
  `eval_operand vop gu = SOME (typed_val_to_w256 tv v) /\ op_taint tg vop = {} /\
   (!q. vop = Var q ==> not_fresh_at sr q)` by
    (mp_tac (Q.INST [`op` |-> `vop`,`w` |-> `typed_val_to_w256 tv v`,
       `sn` |-> `sm`,`sb` |-> `sr`,`t2` |-> `u`,
       `u` |-> `gu`,`G` |-> `Gr`,`G'` |-> `Gg`,`tn` |-> `trhs`,`tn'` |-> `tg`]
       append_capture_operand_suffix) >>
     (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >> first_assum ACCEPT_TAC) >>
  `compile_dynarray_append cenv (Var x) vop 32 (type_memory_size tv)
    elem elem cap F LocMemory sr = ((),sb)` by
    (qpat_assum `is_word_type elem` (fn word =>
       qpat_assum `word_scale LocMemory = 32` (fn scale =>
         qpat_assum `elem_size_in_location cenv LocMemory elem = type_memory_size tv` (fn stride =>
           qpat_assum `if is_word_type elem then
             compile_dynarray_append cenv (Var x) vop _ _ _ _ _ T _ sr = _ else _`
             (mp_tac o SRULE [word,scale,stride])))) >>
     simp[append_memory_word_uses_store]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`) append_nested_memory_cont_full >>
  qpat_assum `compile_dynarray_append cenv (Var x) vop 32 _ _ _ _ F LocMemory sr = _`
    (irule_at Any) >>
  qpat_assum `lookup_scopes id rhs_state.scopes = SOME entry` (irule_at Any) >>
  qpat_assum `evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs))` (irule_at Any) >>
  qpat_assum `lookup_var x gu = SOME addr` (irule_at Any) >>
  qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state` (irule_at Any) >>
  simp[] >>
  qexistsl_tac [`tops`,`lctx`,`exps`,`d`,`RetQ`] >>
  qpat_assum `mid.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  qpat_assum `rhs_state.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  simp[] >>
  conj_tac >-
    (qpat_assum `w2n addr + 32 + cap * type_memory_size tv <= u.vs_alloca_next` mp_tac >>
     qpat_assum `w2n addr = w2n root_word + delta` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `type_memory_size tv = 32` (fn eq => rewrite_tac[eq]) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  suspend "linked_endpoint_memory_word_post"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_word_post]:
  qx_genl_tac [`hf`,`res`,`ee`,`Gf`,`tf`,`uf`] >>
  disch_then (qx_choose_then `cf` strip_assume_tac) >>
  `s0.vs_alloca_next <= uf.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= gu.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next = u.vs_alloca_next` (fn eq => rewrite_tac[eq]) >>
     qpat_assum `u.vs_alloca_next <= uf.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!q. not_fresh_at sa q ==> FLOOKUP Gm q = FLOOKUP G0 q /\
      op_taint tm (Var q) = op_taint tn0 (Var q)` by
    (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [ghost_kept_at_def])) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qx_genl_tac [`reg`,`word`] >> strip_tac >>
     qpat_assum `!x. not_fresh_at sr x ==> lookup_var x uf = _ /\ _`
       (qspec_then `reg` mp_tac) >> simp[]) >>
  qexists_tac `cf` >> simp[] >>
  conj_tac >-
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`gu`,`sr`] >> simp[]) >>
  conj_tac >- (
    match_mp_tac (Q.INST [`c1` |-> `cenv`,`e1` |-> `rhs_state`,
      `s1` |-> `gu`,`sa1` |-> `sr`,`tn1` |-> `tg`]
      (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] alloca_taint_kept_trans)) >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    qpat_assum `gu.vs_allocas = u.vs_allocas` (fn eq => PURE_REWRITE_TAC[eq]) >>
    qpat_assum `tg.t_mem = trhs.t_mem` (fn eq => PURE_REWRITE_TAC[eq]) >>
    qx_genl_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
    qpat_assum `!aid off sz i. FLOOKUP u.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN trhs.t_mem`
      (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >>
    (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
    disch_then ACCEPT_TAC) >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
  qexistsl_tac [`gu`,`tg`] >> simp[]
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_aggregate]:
  qpat_assum `~is_word_type elem` (fn nonword =>
    qpat_assum `if is_word_type elem then
       compile_dynarray_append cenv (Var x) vop _ _ _ _ _ T _ sr = _ else _`
      (qx_choosel_then [`tmp`,`sc`,`sd`] strip_assume_tac o SRULE [nonword])) >>
  drule_all_then (qx_choosel_then [`stv`,`xs`,`sw`] (map_every assume_tac o CONJUNCTS))
    (INST_TYPE [alpha |-> ``:256``] append_aggregate_input) >>
  qpat_x_assum `vop = Var xs` SUBST_ALL_TAC >>
  `expr_val_at cenv cx (lowered_value_type cenv e) sp sr rhs_state v (Var xs) gu` by
    (irule append_expr_val_at_recheck_frame >> simp[] >>
     qexistsl_tac [`sm`,`u`] >> simp[]) >>
  `not_fresh_at sr xs` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sm` >> fs[ci_mono_def]) >>
  `lookup_var xs gu = SOME sw /\ ptr_covers Gg tg xs gu (type_memory_size stv)` by
    (conj_tac >- simp[] >>
     qpat_assum `ptr_covers Gr trhs xs u _` mp_tac >>
     simp[NoAsms,ptr_covers_def] >> simp[]) >>
  `ci_mono sr sc /\ ci_mono sc sd /\ ci_mono sd sb` by
    (conj_tac >-
       (qpat_assum `compile_alloc_buffer _ sr = _` (fn eq =>
          mp_tac (Q.SPECL [`type_memory_bytes cenv elem`,`sr`] ci_mono_compile_alloc_buffer) >> simp[eq])) >>
     conj_tac >-
       (qpat_assum `compile_store_memory _ _ _ _ _ sc = _` mp_tac >>
        POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_compile_store_memory,pairTheory.SND]) >>
     qpat_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ sd = ((),sb)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_compile_dynarray_append,pairTheory.SND]) >>
  `ci_mono sr sd` by (irule exprLoweringPropsTheory.ci_mono_trans >> qexists_tac `sc` >> simp[]) >>
  `cs_extends sr sc /\ cs_extends sc sd /\ cs_extends sd sb` by fs[ci_mono_def] >>
  `fn_has_code sr sc func /\ fn_has_code sc sd func /\ fn_has_code sd sb func` by
    (qpat_assum `fn_has_code sr sb func` mp_tac >>
     qpat_assum `cs_extends sr sc` mp_tac >> qpat_assum `cs_extends sc sd` mp_tac >>
     qpat_assum `cs_extends sd sb` mp_tac >> POP_ASSUM_LIST kall_tac >>
     metis_tac[fragExecTheory.fn_has_code_split,compileEnvTheory.cs_extends_trans]) >>
  `allocas_from lo gu /\ lo <= gu.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu` mp_tac >>
     simp[NoAsms,ghost_inv_at_def]) >>
  drule bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata >> strip_tac >>
  qpat_assum `expr_sim_inv_mods _ cenv cx env rhs_state`
    (strip_assume_tac o MATCH_MP internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout) >>
  `compile_alloc_buffer (type_memory_size tv) sr = (tmp,sc)` by
    (qpat_assum `type_memory_bytes cenv elem = type_memory_size tv` (fn size =>
       qpat_assum `compile_alloc_buffer (type_memory_bytes cenv elem) sr = _`
         (ACCEPT_TAC o PURE_REWRITE_RULE [size]))) >>
  `compile_dynarray_append cenv (Var x) tmp.buf_operand 32 (type_memory_size tv)
    elem elem cap F LocMemory sd = ((),sb)` by
    (qpat_assum `word_scale LocMemory = 32` (fn scale =>
      qpat_assum `elem_size_in_location cenv LocMemory elem = type_memory_size tv` (fn size =>
        qpat_assum `compile_dynarray_append cenv (Var x) _ (word_scale LocMemory) _ _ _ _ F LocMemory sd = _`
          (ACCEPT_TAC o PURE_REWRITE_RULE [scale,size])))) >>
  suspend "linked_endpoint_memory_stage"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage]:
  qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
    (mp_then (Pat `stmt_state_rel _ _ _ _ _ _ _`)
      (drule_at_then (Pat `compile_store_memory _ _ _ _ _ _ = _`)
        (drule_at_then (Pat `expr_val_at _ _ _ _ _ _ _ _ _`)
          (drule_at_then (Pat `ptr_covers _ _ _ _ _`) mp_tac)))
      (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] append_storage_aggregate_stage_ready)) >>
  disch_then (qspecl_then [`sw`,`type_memory_size tv`,`lo`,
    `gas_explicit_sites ctx shadow_ctx`,`tv`,`PG`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`staged`,`root`,`b`,`Gs`,`ts`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `tmp.buf_operand = Var root` SUBST_ALL_TAC >>
  suspend "linked_endpoint_memory_stage_frame"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage_frame]:
  append_staged_placement_tac >>
  `!hf. valid_horizon cx st0 hf rhs_state.storage_trace ==>
    stmt_state_rel hf ctx func cenv cx rhs_state staged /\
    storage_well_formed_on cx rhs_state (FST hf) /\
    ghost_inv_at (DF hf) lo d cenv cx rhs_state Gs ts staged` by
    (qx_gen_tac `hf` >> strip_tac >>
     qpat_assum `!hf. valid_horizon _ _ hf rhs_state.storage_trace ==>
       stmt_state_rel hf ctx func cenv cx rhs_state gu /\ _`
       (qspec_then `hf` (drule_then strip_assume_tac)) >> simp[]) >>
  `sr.cs_next_var <= sd.cs_next_var /\ sr.cs_next_id <= sd.cs_next_id` by
    (qpat_assum `ci_mono sr sd` (mp_tac o REWRITE_RULE [ci_mono_def]) >> simp[]) >>
  `local_ptrs_reserved cenv sd` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists_tac `sr` >> simp[]) >>
  `(!q sz. cenv.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at sd q) /\
   (!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at sd q)` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sr` >> simp[] >> goal_assum (drule_at Any)) >>
  `return_buf_frame d cenv sd staged` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`gu`,`sr`] >> simp[] >>
     rpt strip_tac >> qpat_assum `!x. not_fresh_at sr x ==> not_fresh_at sd x /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `not_fresh_at sr root_var` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sm` >> fs[ci_mono_def]) >>
  `lookup_var x staged = SOME addr /\ lookup_var root_var staged = SOME root_word /\
    not_fresh_at sd x` by simp[] >>
  `place_ptr_rel cenv cx staged (PlaceR (MemoryPlace id path)) addr (SOME LocMemory)
    (Type (ArrayT elem (Dynamic cap)))` by
    (simp[place_ptr_rel_def] >>
     qexistsl_tac [`root_var`,`root_size`,`root_word`,`root_ty`,`root_tv`,
       `delta`,`ArrayTV tv (Dynamic cap)`] >> simp[]) >>
  `local_region cenv rhs_state.scopes staged id (w2n root_word) root_size` by
    simp[local_region_def] >>
  `regions_disjoint b (type_memory_size tv) (w2n root_word) root_size` by
    (qpat_assum `!name a len. local_region cenv rhs_state.scopes staged name a len ==> _`
       (qspecl_then [`id`,`w2n root_word`,`root_size`] (drule_then ACCEPT_TAC))) >>
  `ptr_covers Gs ts x staged (32 + cap * type_memory_size tv)` by
    (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qpat_assum `ptr_covers Gg tg x gu _` (irule_at Any) >> simp[]) >>
  suspend "linked_endpoint_memory_stage_view"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage_view]:
  `w2n addr + 32 + cap * type_memory_size tv <= staged.vs_alloca_next` by
    (qpat_assum `w2n addr + 32 + cap * type_memory_size tv <= u.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next <= staged.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next = u.vs_alloca_next` (fn eq => rewrite_tac[eq]) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `b < dimword (:256)` by
    (qpat_assum `b + type_memory_size tv < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `w2n ((n2w b):bytes32) = b` by simp[] >>
  `w2n ((n2w b):bytes32) + val_store_size tv v <= staged.vs_alloca_next` by
    (qpat_assum `val_wf tv v` (mp_tac o MATCH_MP exprSimPropsTheory.val_store_size_le) >>
     qpat_assum `b + type_memory_size tv <= staged.vs_alloca_next` mp_tac >>
     qpat_assum `w2n ((n2w b):bytes32) = b` SUBST1_TAC >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!m. mem_agree_outside ts.t_mem staged.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n addr) m` by
    suspend "linked_endpoint_memory_stage_read" >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`Gs`,`staged`,`ts`] >>
  conj_tac >-
    (qx_gen_tac `hf` >>
     qpat_assum `!D. gas_origin_ptr_path F (D,lo,_,ctx,func,PG) (gu,Gg,tg) [] (OK staged,Gs,ts)`
       (qspec_then `DF hf` ACCEPT_TAC)) >>
  suspend "linked_endpoint_memory_stage_cont"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage_read]:
  match_mp_tac robustCopyTransportPtrTheory.robust_val_in_memory_exterior_frame >>
  qexistsl_tac [`tg.t_mem`,`gu.vs_memory`,`{i | b <= i /\ i < b+type_memory_size tv}`] >>
  `val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs))` by
    (irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> simp[]) >>
  simp[] >>
  qx_gen_tac `i` >> strip_tac >>
  qpat_assum `val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs))`
    (mp_tac o MATCH_MP exprSimPropsTheory.val_footprint_le) >>
  qpat_assum `regions_disjoint b (type_memory_size tv) (w2n root_word) root_size` mp_tac >>
  qpat_assum `delta + w2n root_word <= i` mp_tac >>
  qpat_assum `i < delta + (w2n root_word + val_footprint _ _)` mp_tac >>
  qpat_assum `delta + (32 + cap * type_memory_size tv) <= root_size` mp_tac >>
  POP_ASSUM_LIST kall_tac >>
  simp[regions_disjoint_def,valueEncodingTheory.type_memory_size_def] >> decide_tac
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage_cont]:
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`) append_nested_memory_cont_full >>
  qpat_assum `compile_dynarray_append cenv (Var x) (Var root) 32 _ _ _ _ F LocMemory sd = _`
    (irule_at Any) >>
  qpat_assum `lookup_scopes id rhs_state.scopes = SOME entry` (irule_at Any) >>
  qpat_assum `evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs))` (irule_at Any) >>
  qpat_assum `lookup_var x staged = SOME addr` (irule_at Any) >>
  qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state` (irule_at Any) >>
  asm_rewrite_tac [] >> simp[NoAsms] >>
  qexistsl_tac [`tops`,`lctx`,`exps`,`d`,`RetQ`] >>
  qpat_assum `mid.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  qpat_assum `rhs_state.storage_trace = _` (fn eq => pure_once_rewrite_tac [GSYM eq]) >>
  simp[] >>
  suspend "linked_endpoint_memory_stage_post"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage_post]:
  qx_genl_tac [`hf`,`res`,`ee`,`Gf`,`tf`,`uf`] >>
  disch_then (qx_choose_then `cf` strip_assume_tac) >>
  `s0.vs_alloca_next <= uf.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= gu.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next <= staged.vs_alloca_next` mp_tac >>
     qpat_assum `staged.vs_alloca_next <= uf.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!q. not_fresh_at sa q ==> FLOOKUP Gm q = FLOOKUP G0 q /\
      op_taint tm (Var q) = op_taint tn0 (Var q)` by
    (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [ghost_kept_at_def])) >>
  `!q. not_fresh_at sa q ==> lookup_var q uf = lookup_var q gu /\
     FLOOKUP Gf q = FLOOKUP G0 q /\ op_taint tf (Var q) = op_taint tn0 (Var q)` by
    (qx_gen_tac `reg` >> strip_tac >>
     qpat_assum `!q. not_fresh_at sa q ==> not_fresh_at sm q /\ not_fresh_at sr q`
       (qspec_then `reg` (drule_then strip_assume_tac)) >>
     qpat_assum `!q. not_fresh_at sr q ==> not_fresh_at sd q /\ _`
       (qspec_then `reg` (drule_then strip_assume_tac)) >>
     qpat_assum `!q. not_fresh_at sd q ==> lookup_var q uf = _ /\ _`
       (qspec_then `reg` (drule_then strip_assume_tac)) >> simp[]) >>
  `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP staged.vs_allocas aid = SOME b` by
    (qx_genl_tac [`aid`,`ab`] >> strip_tac >>
     qpat_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP gu.vs_allocas aid = SOME b`
       (qspecl_then [`aid`,`ab`] (drule_then assume_tac)) >>
     qpat_assum `!aid b. FLOOKUP gu.vs_allocas aid = SOME b ==> FLOOKUP staged.vs_allocas aid = SOME b`
       (qspecl_then [`aid`,`ab`] (drule_then ACCEPT_TAC))) >>
  `alloca_frame cenv es sa s0 cenv rhs_state staged` by
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`gu`,`sr`] >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qx_genl_tac [`reg`,`word`] >> strip_tac >>
     qpat_assum `!q. not_fresh_at sa q ==> lookup_var q uf = lookup_var q gu /\ _`
       (qspec_then `reg` mp_tac) >> simp[]) >>
  qexists_tac `cf` >> simp[] >>
  suspend "linked_endpoint_memory_stage_final_frame"
QED

Resume body_append_nested_frag_full[linked_endpoint_memory_stage_final_frame]:
  `sa.cs_next_id <= sd.cs_next_id` by
    (qpat_assum `sa.cs_next_id <= sr.cs_next_id` mp_tac >>
     qpat_assum `sr.cs_next_id <= sd.cs_next_id` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  conj_tac >-
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`staged`,`sd`] >> simp[]) >>
  `!aid off sz i. FLOOKUP gu.vs_allocas aid = SOME (off,sz) /\ aid < sr.cs_next_id /\
     (!n a len. local_region cenv rhs_state.scopes gu n a len ==> off+sz <= a \/ a+len <= off) /\
     off <= i /\ i < off+sz /\ i IN ts.t_mem ==> i IN tg.t_mem` by
    (qx_genl_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
     qpat_assum `!aid off sz. aid < sr.cs_next_id /\ FLOOKUP gu.vs_allocas aid = SOME (off,sz) ==> _`
       (qspecl_then [`aid`,`off`,`sz`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
    (!n a len. local_region cenv es.scopes s0 n a len ==> off+sz <= a \/ a+len <= off) /\
    off <= i /\ i < off+sz /\ i IN ts.t_mem ==> i IN tn0.t_mem` by
    (match_mp_tac (Q.INST [`c1` |-> `cenv`,`e1` |-> `rhs_state`,
       `s1` |-> `gu`,`sa1` |-> `sr`,`tn1` |-> `tg`]
       (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] alloca_taint_kept_trans)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (
    match_mp_tac (Q.INST [`c1` |-> `cenv`,`e1` |-> `rhs_state`,
      `s1` |-> `staged`,`sa1` |-> `sd`,`tn1` |-> `ts`]
         (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] alloca_taint_kept_trans)) >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    qx_genl_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
    qpat_assum `!aid off sz i. FLOOKUP staged.vs_allocas aid = SOME (off,sz) /\ _ ==> i IN ts.t_mem`
      (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >>
    (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
    disch_then ACCEPT_TAC) >>
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Append t e]) cenv cx s0 tn0 staged ts` by
    (irule ctor_immutable_kept_extend_frame >>
     qexistsl_tac [`gu`,`tg`] >>
     conj_tac
     >- (rpt strip_tac >> irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
         qx_gen_tac `byte` >> strip_tac >>
         qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _`
           (qspec_then `byte` mp_tac) >>
         impl_tac >- decide_tac >> simp[]) >>
     conj_tac
     >- (qx_gen_tac `byte` >> strip_tac >>
         qpat_assum `!i. _ ==> mem_bytes_at i 1 staged.vs_memory = _ /\ _`
           (qspec_then `byte` mp_tac) >>
         impl_tac >- decide_tac >> simp[]) >>
     first_assum ACCEPT_TAC) >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
  qexistsl_tac [`staged`,`ts`] >> simp[]
QED

Finalise body_append_nested_frag_full[local]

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
  irule_at (Pos hd) append_local_copy_return_sep >>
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
        qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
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
  irule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`) append_nested_storage_cont_framed >>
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

Theorem body_append_storage_aggregate_frag_full[local]:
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
       cenv cx s0 tn0 t tn`] append_return_buf_sep)) >> asm_simp_tac bool_ss [] >>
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
     pure_rewrite_tac[bodyPtrDefsTheory.ghost_inv_at_def] >>
     qpat_assum `mid.scopes = es.scopes` SUBST1_TAC >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0`
       (ACCEPT_TAC o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def])) >>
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

fun append_copy_ci_mono_tac alloc store append =
  let
    fun from_eq mono eq =
      REWRITE_RULE [eq, pairTheory.SND]
        (PART_MATCH (rand o rand) mono (lhs (concl eq)))
    fun compose a b = MATCH_MP ci_mono_trans (CONJ a b)
  in
    qpat_assum alloc (fn alloc_eq =>
      qpat_assum store (fn store_eq =>
        qpat_assum append (fn append_eq =>
          ACCEPT_TAC (compose (from_eq ci_mono_compile_alloc_buffer alloc_eq)
            (compose (from_eq ci_mono_compile_store_memory store_eq)
                     (from_eq ci_mono_compile_dynarray_append append_eq))))))
  end

Resume body_append_storage_aggregate_frag_full[rhs_code]:
  qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC >>
  qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (assume_tac o SRULE [gasShadowTheory.gas_shadow_stmt_def,
       gasShadowTheory.gas_shadow_expr_def]) >>
  `?vop raw_shadow sm shadow_sm. lower_value compile_expr cenv elem e sa = (vop,sm) /\
     lower_value compile_expr (gas_shadow_env T cenv) elem (gas_shadow_expr e) shadow_sa = (raw_shadow,shadow_sm) /\
     ci_mono sm sb /\ ci_mono shadow_sm shadow_sb` by
    (every_drule stmtSimAppendStorageComposeTheory.append_storage_copy_code_parts >>
     simp[] >>
     ntac 2 (disch_then (qspecl_then [`tr`,`n2w rslot`] mp_tac) >>
       (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac) >>
     rename [`lower_value _ _ _ e sa = (vop,sm)`,
             `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (raw_shadow,shadow_sm)`] >>
     qexistsl_tac [`vop`,`raw_shadow`,`sm`,`shadow_sm`] >> simp[] >>
     conj_tac
     >- append_copy_ci_mono_tac `compile_alloc_buffer _ sm = _`
          `compile_store_memory _ _ _ _ _ sc = _`
          `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ sd = _` >>
     append_copy_ci_mono_tac `compile_alloc_buffer _ shadow_sm = _`
       `compile_store_memory _ _ _ _ _ sc' = _`
       `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ sd' = _`) >>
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
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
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
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >>
  disch_then (mp_tac o MATCH_MP bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules) >>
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
  `valid_horizon cx st0 (storage_trace_horizon mid'.storage_trace) mid'.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid'.storage_trace ==> (?v. _) /\ _`
    (qspec_then `storage_trace_horizon mid'.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `v` STRIP_ASSUME_TAC) assume_tac) >>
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
  `expr_post (storage_trace_horizon mid'.storage_trace) ctx func cenv cx e
     gas_in sa sm s0 mid' v vop t` by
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
  drule_all_then (qx_choosel_then [`stv`,`src`,`sw`] strip_assume_tac) append_aggregate_input >>
  `valid_horizon cx st0 (storage_trace_horizon mid'.storage_trace) mid.storage_trace` by
    (irule gasOutcomeFullTheory.valid_horizon_append >> qexists_tac `xs` >> metis_tac[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid'.storage_trace` (drule_then strip_assume_tac)) >>
  `MAP FDOM mid'.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = _`
       (mp_tac o MATCH_MP (REWRITE_RULE [ETA_AX]
         exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom)) >>
     simp[Abbr `gas_in`]) >>
  `alloca_frame cenv es sa s0 cenv mid' t` by
    (`alloca_frame cenv mid sa s0 cenv mid' t` by
       (irule (INST_TYPE [alpha |-> ``:256``] stmtSimDefsTheory.expr_post_alloca_frame) >>
        conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`storage_trace_horizon mid'.storage_trace`,`ctx`,`cx`,`e`,`func`,`vop`,`sm`,`v`] >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `alloca_frame cenv mid sa s0 cenv mid' t` mp_tac >>
     qpat_assum `mid.scopes = es.scopes` (fn th =>
       rewrite_tac[stmtSimDefsTheory.alloca_frame_def,th])) >>
  qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ mid sa _ _ _ _ _ _`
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
  `(type_memory_bytes cenv elem + 31) DIV 32 = type_slot_size tv` by
    simp[valueEncodingPropsTheory.type_memory_size_slots,arithmeticTheory.ADD_DIV_RWT] >>
  qpat_assum `stmt_env _ _ _ (Append _ e) sa = _`
    (mp_then (Pos hd) mp_tac stmtSimAppendStorageComposeTheory.append_storage_copy_code_parts) >>
  disch_then (qspecl_then [`tr`,`n2w rslot`] mp_tac) >> simp[] >> strip_tac >>
  `?writes. encode_value tv v = SOME writes` by
    (rewrite_tac[GSYM optionTheory.IS_SOME_EXISTS] >>
     irule (cj 1 vyperTypingTheory.value_has_type_equiv) >> simp[]) >>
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
  suspend "suffix_cont"
QED

Resume body_append_storage_aggregate_frag_full[suffix_cont]:
  irule gasOutcomeFullTheory.gas_outcome_full_post_mono >>
  irule_at (Pat `gas_outcome_full F _ _ _ _ _ _ _ _`) append_storage_aggregate_cont_full >>
  qpat_assum `contract_inv _ _ ctx cenv cx` (irule_at Any) >>
  qpat_assum `compile_dynarray_append cenv (Lit _) _ 1 _ elem elem _ F _ sd = ((),sb)`
    (irule_at Any) >>
  qpat_assum `compile_alloc_buffer (type_memory_size tv) sm = (tmp,sc)` (irule_at Any) >>
  qpat_assum `compile_store_memory cenv (Var src) tmp.buf_operand elem _ sc = ((),sd)` (irule_at Any) >>
  qpat_assum `lookup_var src t = SOME sw` (irule_at Any) >>
  qpat_assum `encode_value tv v = SOME writes` (irule_at Any) >>
  simp[venomStateTheory.eval_operand_def,ptrDisciplineTheory.op_taint_def] >>
  qexistsl_tac [`sa`,`lctx`,`d`,`RetQ`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `vop = Var src` (fn eq =>
       qpat_assum `expr_val_at cenv cx (lowered_value_type cenv e) sa sm mid' v vop t`
         (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  conj_tac >-
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H mid'.storage_trace ==> _ /\ _ /\ _ /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  simp[] >>
  rpt gen_tac >> disch_then (qx_choose_then `cenvf` strip_assume_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
    (qpat_assum `stmt_state_rel H ctx func cenvf cx ee t'`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `s0.vs_alloca_next <= t'.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= t.vs_alloca_next` mp_tac >>
     qpat_assum `t.vs_alloca_next <= t'.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  qexists_tac `cenvf` >> simp[] >>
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
     qpat_assum `!x. not_fresh_at sm x ==> _` (qspec_then `x` mp_tac) >> simp[]) >>
  conj_tac >-
    (qx_gen_tac `x` >> strip_tac >>
     `not_fresh_at sm x` by simp[] >>
     qpat_assum `not_fresh_at sa x` (fn fresh =>
       qpat_assum `!x. not_fresh_at sa x ==> FLOOKUP G1 x = _ /\ _`
         (qspec_then `x` (strip_assume_tac o C MP fresh))) >>
     qpat_assum `not_fresh_at sm x` (fn fresh =>
       qpat_assum `!x. not_fresh_at sm x ==> lookup_var x t' = _ /\ _`
         (qspec_then `x` (strip_assume_tac o C MP fresh))) >>
     fs[ptrDisciplineTheory.op_taint_def]) >>
  conj_tac >-
    (irule stmtSimDefsTheory.alloca_frame_trans >>
     goal_assum (drule_at Any) >> simp[]) >>
  conj_tac >-
    (map_every qx_gen_tac [`aid`,`off`,`sz`,`i`] >> strip_tac >>
     `aid < sm.cs_next_id` by
       (irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `sa.cs_next_id` >> simp[]) >>
     `FLOOKUP t.vs_allocas aid = SOME (off,sz)` by
       (qpat_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _`
          (qspecl_then [`aid`,`(off,sz)`] mp_tac) >> simp[]) >>
     qpat_assum `!aid off sz. aid < sm.cs_next_id /\ _ ==> !i. _`
       (qspecl_then [`aid`,`off`,`sz`] (drule_then (qspec_then `i` mp_tac))) >>
     simp[] >> strip_tac >>
     qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ _ ==> _`
       (qspecl_then [`aid`,`off`,`sz`,`i`] mp_tac) >> simp[] >> metis_tac[]) >>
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

Finalise body_append_storage_aggregate_frag_full[local]

Theorem body_append_local_full:
  !cx id e.
    (!s'' p t'.
       eval_target_place cx (NameTarget id) s'' = (INL p,t') ==>
       body_expr_full_ok_mods mods exps cx e) ==>
    body_stmt_full_ok_mods mods exps cx (Append (NameTarget id) e)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `is_word_type (expr_type e)`
  >- (irule body_append_local_primitive_full >> simp[] >> first_assum ACCEPT_TAC) >>
  rw[bodyFullPredsModsTheory.body_stmt_full_ok_mods_def] >>
  drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >>
  rename1 `type_place_target env (NameTarget id) = SOME (Type (ArrayT elem (Dynamic cap)))` >>
  `~is_word_type elem` by metis_tac[bodyAppendStorageFactsTheory.type_widens_to_word] >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  qpat_x_assum `src = cenv.ce_module` SUBST_ALL_TAC >>
  rewrite_tac[bodyFullPostsModsTheory.stmt_frag_full_mods_widened] >>
  qpat_assum `contract_inv _ _ _ _ _`
    (rewrite_tac o single o SYM o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  irule body_append_local_nonword_frag_full >> simp[] >>
  qexistsl_tac [`bindings`, `cap`, `elem`, `env`, `env'`, `exps`, `mods`, `tops`] >>
  simp[] >> first_assum ACCEPT_TAC
QED

Theorem body_append_nested_full:
  !cx t e.
    (!id. t <> NameTarget id) /\ (!nid. t <> TopLevelNameTarget nid) /\
    (!s'' p t'.
       eval_target_place cx t s'' = (INL p,t') ==> body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t ==>
    body_stmt_full_ok_mods mods exps cx (Append t e)
Proof
  rpt gen_tac >> strip_tac >>
  rw[bodyFullPredsModsTheory.body_stmt_full_ok_mods_def,
     bodyFullPostsModsTheory.stmt_frag_full_mods_widened] >>
  qpat_assum `contract_inv _ _ _ _ _`
    (rewrite_tac o single o SYM o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by
    fs[bodyInvSplitTheory.module_body_inv_def] >>
  irule body_append_nested_frag_full >>
  qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
  qpat_assum `type_place_target _ _ = SOME (Type (ArrayT _ (Dynamic _)))` (irule_at Any) >>
  qpat_assum `supported_stmt _ _ _` (irule_at Any) >>
  qpat_assum `module_body_inv _ cenv.ce_module _ _ _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  simp[] >> Cases_on `t` >> gvs[] >> first_assum ACCEPT_TAC
QED

Theorem body_append_storage_full:
  !cx nid e.
    (!s'' p t'.
       eval_target_place cx (TopLevelNameTarget nid) s'' = (INL p,t') ==>
       body_expr_full_ok_mods mods exps cx e) ==>
    body_stmt_full_ok_mods mods exps cx (Append (TopLevelNameTarget nid) e)
Proof
  rpt gen_tac >> strip_tac >>
  rw[bodyFullPredsModsTheory.body_stmt_full_ok_mods_def] >>
  drule_then strip_assume_tac bodyAppendStorageFactsTheory.append_typing_target >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by
    fs[bodyInvSplitTheory.module_body_inv_def] >>
  rewrite_tac[bodyFullPostsModsTheory.stmt_frag_full_mods_widened] >>
  qpat_assum `contract_inv _ _ _ _ _`
    (rewrite_tac o single o SYM o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  rename1 `type_place_target env (TopLevelNameTarget nid) =
           SOME (Type (ArrayT elem (Dynamic cap)))` >>
  Cases_on `is_word_type elem`
  >- (irule body_append_storage_word_frag_full >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`bindings`,`cap`,`elem`,`env`,`env'`,`exps`,`mods`,`tops`] >>
      simp[] >> first_assum ACCEPT_TAC) >>
  irule body_append_storage_aggregate_frag_full >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`bindings`,`cap`,`elem`,`env`,`env'`,`exps`,`mods`,`tops`] >>
  simp[] >> first_assum ACCEPT_TAC
QED
