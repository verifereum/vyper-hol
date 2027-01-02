Theory o2DsePair
Ancestors
  loadElimBPWriteHistory[qualified,ignore_grammar]
  o2DseArmB o2DseFirstSteps ptrTaintMonotonicity o2FrameFmpFloor
  o2DseKeptStepTaint o2DseFreeSet o2PtrRow o2PtrRunDriver
  o2HistoryTraceBridge loadElimDynRooted loadElimDynArith
  o1LowerDloadClosure frameExecutionHistory frameAllocationHistory ptrSafeRun ptrDiscipline
  o2PtrProvenance frameHistoryDefinitions venomWfProps
  o2DseAccessSupplier venomExecProofs
  taintAgree taintAgreeReadWindow[qualified] taintAgreeInternalReturn
  decodeStopReach passSimulationDefs o1LowerDloadStackFrontier
  concretizeMemLocDefs concretizePtrKillProbe concretizePtrProtectedPrefix
  o2StaleRunCarry
  o1LowerDloadShared dftGasRequestObservation venomExecSemantics
  deadStoreElimProofs deadStoreElimStoreSteps deadStoreElimCopySteps
  deadStoreElimDefs deadStoreElimRefDefs deadStoreElimStructure passTransform
  o1ContractCfgNorm frameRelocationCleanOperands
  o2DseSyntax o2PassContract o2UnitShapeDefs unitShapeDefs o1PassContract dretDesugarDefs
  simplifyCfgStruct[qualified]
  dftGasFromListTraceDefs o2DynRootsDefs basePtrDefs memLocDefs
  contextCodegenRel codegenRel extCallOracle rich_list venomInst venomState venomWf venomFnInstsProofs
  ptrForwardRevertTaintProps[qualified] fmpStageOpFrameForwardAbort[qualified]
  decodeAbortBlock[qualified]
  o1ContractSue[qualified] o2DataLabelRefs[qualified]
  fmpAlignment[qualified]
  finite_map pred_set list words arithmetic
Libs
  stepInstBaseLib

Theorem dse_history_read_dynamic_event[local]:
    frame_history vs0 ctx stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 ctx /\ vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted /\
    wf_ssa fn /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel ctx fn s0))) /\
    k < LENGTH h /\ EL k h = (use,u) /\
    use.inst_opcode <> PHI /\ MEM (Var v) use.inst_operands /\
    bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v) =
      SOME (Ptr (Allocation aid) off) /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    lookup_var v u = SOME w /\ dse_latest_events fn h k events ==>
    ?i b z. i < k /\ (FST (EL i h)).inst_id = aid /\
      dyn_alloc_site (FST (EL i h)) (SND (EL i h)) = SOME (b,z) /\
      events aid = SOME i /\
      (!j. i < j /\ j < k ==> (FST (EL j h)).inst_id <> aid) /\
      !d. off = SOME d ==> w = n2w (b + d)
Proof
  strip_tac >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all_then strip_assume_tac frame_history_trace_prefix >>
  `!j. j < LENGTH h ==>
       j < LENGTH (prefix ++ suffix) /\
       ?e. EL j (prefix ++ suffix) = (e,fn,FST (EL j h),SND (EL j h))` by
    (rpt strip_tac >>
     drule_all frame_history_trace_prefix_index >> simp[]) >>
  `k < LENGTH (prefix ++ suffix) /\
   ?e. EL k (prefix ++ suffix) = (e,fn,use,u)` by
    (first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
  pop_assum strip_assume_tac >>
  `le_dyn_arith_ok fn (frame_visits [] (trace_function fuel ctx fn s0))` by
    metis_tac[] >>
  qpat_x_assum `frame_visits [] (trace_function fuel ctx fn s0) = _`
    (assume_tac o SYM) >>
  drule_all_then strip_assume_tac dyn_root_event_value >>
  qpat_x_assum `use.inst_opcode <> PHI /\ MEM (Var v) use.inst_operands ==> _` mp_tac >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `(FST (EL i h)).inst_id = aid /\
   dyn_alloc_site (FST (EL i h)) (SND (EL i h)) = SOME (b,z)` by
    (`i < LENGTH h` by decide_tac >>
     qpat_x_assum `!j. j < LENGTH h ==> _` drule >> simp[] >>
     strip_tac >>
     qpat_x_assum `(ia,sa) = EL i h` (SUBST1_TAC o SYM) >> simp[]) >>
  `!j. i < j /\ j < k ==> (FST (EL j h)).inst_id <> aid` by
    (rpt strip_tac >>
     `j < LENGTH h` by decide_tac >>
     qpat_x_assum `!j. j < LENGTH h ==> _` drule >> strip_tac >>
     `IS_SOME (dyn_alloc_site ia sa)` by simp[] >>
     drule_all dyn_root_event_no_visit >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`i`, `b`, `z`] >> simp[] >>
  qpat_x_assum `dse_latest_events _ _ _ _` mp_tac >>
  simp[dse_latest_events_def] >>
  disch_then (qspec_then `aid` mp_tac) >>
  Cases_on `events aid` >> simp[]
  >- (qexists_tac `i` >> simp[]) >>
  strip_tac >> rename1 `events aid = SOME j` >>
  `j < i \/ j = i \/ i < j` by decide_tac >> metis_tac[]
QED

Theorem dse_frame_history_dyn_arith_ok[local]:
    frame_history vs ctx stk PG G tn fn inst s hs h /\
    ptr_discipline_of F o2_ptr_ok lo ctx vs /\ fn_inst_wf fn ==>
    !fuel s0.
      le_dyn_arith_ok fn (frame_visits [] (trace_function fuel ctx fn s0))
Proof
  strip_tac >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  fs[ptr_discipline_of_run_ok, EVERY_MEM] >>
  `o2_ptr_ok P fn` by metis_tac[] >>
  irule le_dyn_arith_ok_from_affine >>
  qexists_tac `ptr_roots P fn` >>
  simp[FINITE_ptr_roots] >>
  qpat_x_assum `o2_ptr_ok P fn` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  simp[] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rename1 `alloc.inst_outputs = out::rest` >>
  `alloc.inst_opcode = DALLOCA` by metis_tac[] >>
  `inst_wf alloc` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
  `rest = []` by
    (qpat_x_assum `inst_wf alloc` mp_tac >> simp[inst_wf_def] >>
     Cases_on `rest` >> simp[]) >>
  simp[ptr_roots_def] >> disj1_tac >> disj2_tac >>
  qexists_tac `alloc` >> simp[inst_output_def]
QED

Theorem dse_pair_barrier_empty[local]:
    frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    inst.inst_id NOTIN dead_ids /\ EVERY (\(loc,(a,n)). 0 < n) P /\
    bp_get_read_location (dfg_build_function fn) bp inst AddrSp_Memory =
      ml_undefined /\
    dse_free_fresh fn dead_ids h s P Fr /\ (R D Fr tn s t : bool) ==>
    P = [] /\ Fr = {} /\ R D {} tn s t
Proof
  strip_tac >>
  drule_all_then assume_tac dse_pending_hist_empty_mask >>
  drule_then assume_tac dse_free_fresh_mask >>
  `Fr = {}` by metis_tac[SUBSET_EMPTY] >> pop_assum SUBST_ALL_TAC >>
  `P = []` suffices_by simp[] >>
  Cases_on `P` >> simp[] >>
  rename1 `entry::entries` >> PairCases_on `entry` >> fs[] >>
  rename1 `dse_pending_hist _ _ _ _ _ _ ((loc,a0,n0)::entries)` >>
  qpat_x_assum `_ = ({}:num set)` (mp_tac o Q.AP_TERM `(IN) a0`) >>
  simp[] >>
  qexistsl_tac [`loc`, `a0`, `n0`] >> simp[]
QED

Triviality op_taint_widen_memory:
  op_taint (tn with t_mem := m) operand = op_taint tn operand
Proof
  Cases_on `operand` >> simp[op_taint_def]
QED

Triviality dse_widen_free_out_taint:
  dse_reads_none Fr inst s ==>
  out_taint (tn with t_mem := tn.t_mem UNION Fr) inst s = out_taint tn inst s
Proof
  strip_tac >>
  simp[out_taint_def] >> rpt CASE_TAC >> rw[op_taint_widen_memory] >>
  simp[mem_word_taint_def, EXTENSION] >>
  rpt strip_tac >>
  fs[source_memory_read_ranges_def] >>
  rename1 `eval_operand op s = SOME addr` >>
  rename1 `byte < 32 /\ _ <=> _` >>
  Cases_on `byte < 32` >> simp[] >>
  `byte + w2n addr NOTIN Fr` by (first_x_assum irule >> decide_tac) >>
  simp[]
QED

Triviality dse_widen_free_written_taint:
  dse_reads_none Fr inst s ==>
  written_taint (tn with t_mem := tn.t_mem UNION Fr) inst s =
  written_taint tn inst s
Proof
  strip_tac >>
  simp[written_taint_def] >> rpt CASE_TAC >> rw[op_taint_widen_memory] >>
  fs[source_memory_read_ranges_def, EXTENSION] >>
  rename1 `!i. w2n src <= i /\ i < w2n src + w2n sz ==> i NOTIN Fr` >>
  `!i. i < w2n sz ==> i + w2n src NOTIN Fr` by
    (rpt strip_tac >> first_x_assum (qspec_then `i + w2n src` mp_tac) >>
     simp[] >> decide_tac) >>
  metis_tac[]
QED

Triviality dse_widen_free_step_taint:
    dse_reads_none Fr inst s ==>
    step_taint inst s s' (tn with t_mem := tn.t_mem UNION Fr) =
      (step_taint inst s s' tn) with t_mem :=
        (step_taint inst s s' tn).t_mem UNION (Fr DIFF range_bytes (step_writes inst s s'))
Proof
  strip_tac >>
  drule_then (qspec_then `tn` assume_tac) dse_widen_free_out_taint >>
  drule_then (qspec_then `tn` assume_tac) dse_widen_free_written_taint >>
  simp[step_taint_def, mem_taint_def, dse_widen_free_out_taint,
       dse_widen_free_written_taint, store_taint_def, imm_taint_def] >>
  rpt CASE_TAC >> simp[op_taint_widen_memory, EXTENSION] >> metis_tac[]
QED

Triviality dse_taint_agree_mask_union:
    X UNION tn.t_mem = Y UNION M ==>
    (taint_agree dyn D X tn s t <=>
     taint_agree dyn D Y (tn with t_mem := M) s t)
Proof
  strip_tac >>
  `!i. (i NOTIN X /\ i NOTIN tn.t_mem) <=> (i NOTIN Y /\ i NOTIN M)` by
    (gen_tac >> pop_assum (mp_tac o Q.AP_TERM `(IN) (i:num)`) >> simp[] >>
     metis_tac[]) >>
  simp[taint_agree_def, ld_shared_agree_def, op_taint_widen_memory] >>
  metis_tac[]
QED

Triviality dse_taint_agree_kept_unwiden:
    dse_reads_none Fr inst s /\
    taint_agree dyn D {} (step_taint inst s s' (tn with t_mem := tn.t_mem UNION Fr)) s' t' ==>
    taint_agree dyn D
      ((Fr DIFF range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem)
      (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  qabbrev_tac `post = step_taint inst s s' tn` >>
  qabbrev_tac `unwritten = Fr DIFF range_bytes (step_writes inst s s')` >>
  `step_taint inst s s' (tn with t_mem := tn.t_mem UNION Fr) =
      post with t_mem := post.t_mem UNION unwritten` by
    (simp[Abbr `post`, Abbr `unwritten`] >>
     irule dse_widen_free_step_taint >> first_assum ACCEPT_TAC) >>
  `taint_agree dyn D (unwritten DIFF post.t_mem) post s' t' <=>
   taint_agree dyn D {} (post with t_mem := post.t_mem UNION unwritten) s' t'` by
    (irule dse_taint_agree_mask_union >> pred_setLib.SET_TAC[]) >>
  fs[]
QED

Theorem dse_pair_kept_store_copy[local]:
    MEM inst.inst_opcode
      [MSTORE; ISTORE; MSTORE8; CALLDATACOPY; CODECOPY; DLOADBYTES;
       RETURNDATACOPY; EXTCODECOPY] /\
    inst_wf inst /\ taint_ok fn tn inst s /\ dse_reads_none Fr inst s /\
    taint_agree dyn D Fr tn s t /\ step_inst_base inst s = OK s' ==>
    ?t'. step_inst_base inst t = OK t' /\
         taint_agree dyn D
           ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
             (step_taint inst s s' tn).t_mem)
           (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  qabbrev_tac `wide = tn with t_mem := tn.t_mem UNION Fr` >>
  `taint_agree dyn D {} wide s t` by
    (`taint_agree dyn D Fr tn s t <=> taint_agree dyn D {} wide s t` by
       (qunabbrev_tac `wide` >> irule dse_taint_agree_mask_union >> simp[UNION_COMM]) >>
     fs[]) >>
  `taint_ok fn wide inst s` by
    (qunabbrev_tac `wide` >>
     qpat_x_assum `taint_ok _ _ _ _` mp_tac >>
     simp[taint_ok_def, op_taint_widen_memory] >> metis_tac[ADD_COMM]) >>
  `inst.inst_outputs = []` by (fs[MEM] >> gvs[inst_wf_def]) >>
  `?t'. step_inst_base inst t = OK t' /\
          taint_agree dyn D {} (step_taint inst s s' wide) s' t'` by
    (Cases_on `MEM inst.inst_opcode [MSTORE; ISTORE]`
     >- (irule taint_agree_word_store_step >> metis_tac[]) >>
     Cases_on `inst.inst_opcode = MSTORE8`
     >- (irule taint_agree_byte_store_step >> metis_tac[]) >>
     irule taint_agree_source_copy_step >> fs[MEM] >> metis_tac[]) >>
  qexists_tac `t'` >> simp[] >>
  irule dse_taint_agree_kept_unwiden >> gvs[Abbr `wide`] >> metis_tac[ADD_COMM]
QED

Theorem dse_pair_kept_mcopy[local]:
    frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ inst.inst_opcode = MCOPY /\
    dse_reads_none Fr inst s /\ taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    step_inst_base inst s = OK s' ==>
    ?t'. step_inst_base inst t = OK t' /\
         taint_agree (ctx_has_dalloca C) D
           ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
             (step_taint inst s s' tn).t_mem)
           (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  drule_then assume_tac frame_history_erasure >>
  drule_then assume_tac frame_history_active >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  `inst.inst_outputs = []` by
    (`inst_wf inst` by
       (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
     gvs[inst_wf_def]) >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1PassContractTheory.o1_run_state_ok_def,
       unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `~in_revert_forward fn s` by
    (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
     fs[in_revert_forward_def] >> strip_tac >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (drule frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >> metis_tac[]) >>
  `!a n i. MEM (a,n) (source_memory_read_ranges inst s) /\
       a <= i /\ i < a+n ==>
       i < s.vs_alloca_next \/ (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= i)` by
    (rpt strip_tac >>
     irule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`]
       taintAgreeReadWindowTheory.ld_frame_reachable_read_byte_window) >>
     metis_tac[]) >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> irule taint_agree_operand_clean >>
     gvs[taint_ok_def] >> metis_tac[]) >>
  `taint_agree (ctx_has_dalloca C) D {} (tn with t_mem := tn.t_mem UNION Fr) s t` by
    (`taint_agree (ctx_has_dalloca C) D Fr tn s t <=>
      taint_agree (ctx_has_dalloca C) D {} (tn with t_mem := tn.t_mem UNION Fr) s t` by
       (irule dse_taint_agree_mask_union >> simp[UNION_COMM]) >>
     fs[]) >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  rename1 `inst.inst_operands = [dop; rop; lop]` >>
  rename1 `eval_operand dop t = SOME d` >>
  rename1 `eval_operand rop t = SOME a` >>
  rename1 `eval_operand lop t = SOME n` >>
  `eval_operand dop s = SOME d /\ eval_operand rop s = SOME a /\
   eval_operand lop s = SOME n` by metis_tac[] >>
  irule dse_taint_agree_kept_unwiden >> conj_tac
  >- (simp[] >> metis_tac[ADD_COMM]) >>
  drule_all_then
    (qspec_then `tn with t_mem := tn.t_mem UNION Fr` SUBST1_TAC)
    step_taint_mcopy >>
  match_mp_tac taint_agree_mcopy >> conj_tac
  >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >> simp[] >>
  qpat_x_assum `!a n i. MEM (a,n) (source_memory_read_ranges inst s) /\ _ ==> _`
    (qspecl_then [`w2n a`, `w2n n`, `w2n a + k`] mp_tac) >>
  simp[source_memory_read_ranges_def] >> decide_tac
QED

Theorem dse_kept_taint_on_source[local]:
    taint_below_free Fr tn' tn /\ dse_reads_none Fr inst s ==>
    taint_below_free
      ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
       (step_taint inst s s' tn).t_mem)
      (step_taint inst s s' tn') (step_taint inst s s' tn)
Proof
  strip_tac >>
  `taint_below tn' (tn with t_mem := tn.t_mem UNION Fr)` by
    simp[op_taint_widen_memory] >>
  `step_taint inst s s' (tn with t_mem := tn.t_mem UNION Fr) =
     (step_taint inst s s' tn) with t_mem :=
       (step_taint inst s s' tn).t_mem UNION (Fr DIFF range_bytes (step_writes inst s s'))` by
    (irule dse_widen_free_step_taint >> first_assum ACCEPT_TAC) >>
  drule_then (qspecl_then [`s'`, `s`, `inst`] mp_tac) step_taint_mono >>
  simp[op_taint_widen_memory, SUBSET_DEF] >> metis_tac[]
QED

val dse_pair_kept_call_statement =
  ``MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL] /\
    taint_ok fn tn inst s /\ taint_agree dyn D Fr tn s t /\
    step_inst_base inst s = OK s' /\ step_inst_base inst t = OK t' /\
    taint_agree dyn D Fr (step_taint inst s s' tn) s' t' ==>
    taint_agree dyn D
      ((Fr DIFF range_bytes (step_writes inst s s')) DIFF
        (step_taint inst s s' tn).t_mem)
      (step_taint inst s s' tn) s' t'``

Theorem dse_pair_kept_call[local]:
    ^dse_pair_kept_call_statement
Proof
  strip_tac >>
  `inst.inst_opcode <> DRET` by fs[MEM] >>
  drule_all_then assume_tac taint_agree_write_ranges >>
  `s'.vs_returndata = t'.vs_returndata` by
    (qpat_assum `taint_agree _ _ _ _ s' t'`
       (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `!u v a n. step_inst_base inst u = OK v /\
     MEM (a,n) (source_memory_write_ranges inst u) ==>
     v.vs_memory =
       (write_memory_with_expansion a (TAKE n v.vs_returndata) u).vs_memory` by
    (rpt strip_tac >>
     qpat_x_assum `step_inst_base inst u = OK v` mp_tac >>
     qpat_x_assum `MEM (a,n) (source_memory_write_ranges inst u)` mp_tac >>
     qpat_x_assum `MEM inst.inst_opcode _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[MEM] >> disch_then strip_assume_tac >> rpt strip_tac >>
     gvs[step_inst_base_opcode_eqs, source_memory_write_ranges_def,
         memory_range_of_operands_def, AllCaseEqs()] >>
     gvs[exec_ext_call_def, exec_delegatecall_def,
         venomCallOracleDefsTheory.consume_call_outcome_eq, AllCaseEqs(), update_var_def]) >>
  `!i. i IN range_bytes (step_writes inst s s') ==>
       read_byte i s'.vs_memory = read_byte i t'.vs_memory` by
    (gen_tac >>
     `inst.inst_opcode = CALL \/ inst.inst_opcode = STATICCALL \/
      inst.inst_opcode = DELEGATECALL` by fs[MEM] >>
     simp[step_writes_def, range_bytes_def, MEM_MAP, pairTheory.EXISTS_PROD] >>
     rpt strip_tac >>
     rename1 `MEM (a,n) (source_memory_write_ranges inst s)` >>
     `MEM (a,n) (source_memory_write_ranges inst t)` by metis_tac[] >>
     `s'.vs_memory =
       (write_memory_with_expansion a (TAKE n s'.vs_returndata) s).vs_memory /\
      t'.vs_memory =
       (write_memory_with_expansion a (TAKE n s'.vs_returndata) t).vs_memory` by
       metis_tac[] >>
     `i < a + LENGTH (TAKE n t'.vs_returndata)` by
       fs[LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF, ADD_COMM] >>
     asm_simp_tac bool_ss
       [regularCallEmitSimTheory.read_byte_write_memory_with_expansion]) >>
  qpat_x_assum `taint_agree _ _ _ _ s' t'` mp_tac >>
  simp[taint_agree_def] >> rpt strip_tac >>
  Cases_on `i IN Fr` >> metis_tac[]
QED

Triviality dse_taint_operand_agreement:
    taint_ok fn tn inst s /\ MEM arg inst.inst_operands /\
    (!arg. MEM arg inst.inst_operands /\ op_taint tn arg = {} ==>
      eval_operand arg t = eval_operand arg s) ==>
    eval_operand arg t = eval_operand arg s \/
    inst.inst_opcode = ASSIGN \/
    (inst.inst_opcode = MUL /\
      ?b. (inst.inst_operands = [arg;b] \/ inst.inst_operands = [b;arg]) /\
        op_taint tn b = {}) \/
    ((inst.inst_opcode = SHL \/ inst.inst_opcode = SHR \/ inst.inst_opcode = SAR) /\
      ?n. inst.inst_operands = [n;arg] /\ op_taint tn n = {}) \/
    ((inst.inst_opcode = MSTORE \/ inst.inst_opcode = SSTORE \/
      inst.inst_opcode = TSTORE \/ inst.inst_opcode = ISTORE) /\
      ?a. inst.inst_operands = [a;arg] /\ op_taint tn a = {})
Proof
  strip_tac >> Cases_on `op_taint tn arg = {}` >> simp[] >>
  fs[taint_ok_def] >>
  qpat_x_assum `!op. MEM op _ /\ op_taint _ op <> {} ==> _` (qspec_then `arg` mp_tac) >>
  simp[] >> rpt strip_tac >> metis_tac[]
QED

Triviality dse_out_taint_state_agree:
    (!arg. MEM arg inst.inst_operands ==>
      (eval_operand arg t = NONE <=> eval_operand arg s = NONE)) /\
    (!arg. MEM arg inst.inst_operands /\ op_taint tn arg = {} ==>
      eval_operand arg t = eval_operand arg s) /\
    taint_ok fn tn inst s /\
    (!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)) ==>
    out_taint tg inst t = out_taint tg inst s
Proof
  strip_tac >>
  `!arg. op_taint tn arg = {} ==> op_taint tg arg = {}` by
    metis_tac[op_taint_mono, SUBSET_EMPTY] >>
  imp_res_tac dse_taint_operand_agreement >>
  Cases_on `inst.inst_operands` >> simp[out_taint_def] >>
  rename1 `inst.inst_operands = a::args` >>
  Cases_on `args` >> simp[]
  >- (res_tac >>
      Cases_on `eval_operand a s` >> Cases_on `eval_operand a t` >> gvs[] >>
      Cases_on `inst.inst_opcode = ASSIGN` >> gvs[] >> metis_tac[]) >>
  rename1 `inst.inst_operands = a::b::args` >>
  Cases_on `args` >> simp[] >>
  Cases_on `inst.inst_opcode = MUL`
  >- (simp[] >>
      `(if eval_operand a t = SOME 1w then op_taint tg b else {}) =
       (if eval_operand a s = SOME 1w then op_taint tg b else {})` by
        (res_tac >> gvs[] >> metis_tac[]) >>
      `(if eval_operand b t = SOME 1w then op_taint tg a else {}) =
       (if eval_operand b s = SOME 1w then op_taint tg a else {})` by
        (res_tac >> gvs[] >> metis_tac[]) >>
      simp[]) >>
  Cases_on `MEM inst.inst_opcode [SHL;SHR;SAR]`
  >- (`eval_operand a t = eval_operand a s` by (res_tac >> gvs[] >> metis_tac[]) >>
      simp[]) >>
  Cases_on `eval_operand a s` >> Cases_on `eval_operand a t` >> fs[]
QED

Theorem dse_entry_dead_insert_step[local]:
    frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\
    LAST h = (inst,s) /\ t.vs_current_bb = s.vs_current_bb /\
    t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    inst.inst_id IN dead_ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    (!m. loc.ml_size = SOME m ==> n = m) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    dse_latest_events fn h (PRE (LENGTH h)) events /\
    dse_region_matches_history h events loc s a n /\ 0 < n ==>
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t
      (loc,(a,n))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `j = PRE (LENGTH h)` >>
  `LENGTH h <> 0` by simp[] >>
  `j < LENGTH h` by (simp[Abbr`j`] >> decide_tac) >>
  `EL j h = (inst,s)` by metis_tac[LAST_EL] >>
  `j < LENGTH (h ++ [(next,t)])` by simp[] >>
  `EL j (h ++ [(next,t)]) = (inst,s)` by simp[EL_APPEND1] >>
  drule_all_then strip_assume_tac frame_history_prefix >>
  `active_inst fn inst s /\ active_inst fn next t` by
    metis_tac[frame_history_active] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    inst = EL s.vs_inst_idx bb.bb_instructions /\
    t.vs_inst_idx < LENGTH bb.bb_instructions /\
    next = EL t.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >>
     imp_res_tac lookup_block_MEM >>
     imp_res_tac lookup_block_label >>
     metis_tac[same_label_same_block]) >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  mp_tac (Q.INST [`rest` |-> `[(next,t)]`] dse_saved_entry_append) >>
  impl_tac >- simp[] >>
  strip_tac >>
  simp[dse_entry_dead_def] >>
  qpat_x_assum `ml_is_fixed loc \/ IS_SOME loc.ml_alloca` kall_tac >>
  qexistsl_tac [`j`, `bb`, `events`] >>
  gvs[EL_APPEND1] >>
  Cases_on `dse_dynamic_root fn loc =
    SOME (EL (SUC s.vs_inst_idx) bb.bb_instructions).inst_id`
  >- (disj2_tac >> qexistsl_tac [`LENGTH h`, `bb`] >>
      simp[EL_APPEND2] >>
      `!k. ~(j < k /\ k < LENGTH h)` by (simp[Abbr`j`] >> decide_tac) >>
      simp[] >> strip_tac >>
      `dse_reaches_clobber_free (cfg_analyze fn) bp loc AddrSp_Memory
         fn bb s.vs_inst_idx bb (SUC s.vs_inst_idx)` by
        (simp[dse_reaches_clobber_free_def] >> disj1_tac >> decide_tac) >>
      fs[dse_mem_def_live_with_rerun_def] >> metis_tac[]) >>
  disj1_tac >>
  (conj_tac >- (simp[Abbr`j`] >> decide_tac)) >>
  (conj_tac >- (gen_tac >> strip_tac >> CCONTR_TAC >> fs[] >>
    `k = LENGTH h` by (fs[Abbr`j`] >> decide_tac) >>
    gvs[EL_APPEND2])) >>
  metis_tac[dse_suffix_dead_except_after_store]
QED

Theorem step_taint_state_agree:
    (!op. MEM op inst.inst_operands ==>
          (eval_operand op t = NONE <=> eval_operand op s = NONE)) /\
    (!op. MEM op inst.inst_operands /\ op_taint tn op = {} ==>
          eval_operand op t = eval_operand op s) /\
    taint_ok fn tn inst s /\
    (!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
    source_memory_write_ranges inst t = source_memory_write_ranges inst s /\
    LENGTH t'.vs_returndata = LENGTH s'.vs_returndata /\
    FDOM t.vs_allocas = FDOM s.vs_allocas /\ t'.vs_allocas = s'.vs_allocas /\
    t.vs_fmp = s.vs_fmp /\ t'.vs_fmp = s'.vs_fmp /\
    t.vs_call_ctx.cc_static = s.vs_call_ctx.cc_static /\
    t.vs_outcomes = s.vs_outcomes /\ t'.vs_outcomes = s'.vs_outcomes /\
    (t'.vs_requests = t.vs_requests <=> s'.vs_requests = s.vs_requests) /\
    (s'.vs_requests <> s.vs_requests ==>
     (computed_precompile (LAST t'.vs_requests) <=>
      computed_precompile (LAST s'.vs_requests))) ==>
    step_taint inst t t' tg = step_taint inst s s' tg
Proof
  strip_tac >>
  `out_taint tg inst t = out_taint tg inst s` by metis_tac[dse_out_taint_state_agree] >>
  `!a v. inst.inst_operands = [a;v] /\
      MEM inst.inst_opcode [MSTORE;SSTORE;TSTORE;ISTORE] ==>
      eval_operand a t = eval_operand a s` by
    (rpt gen_tac >> strip_tac >>
     `MEM a inst.inst_operands` by simp[] >>
     drule_all dse_taint_operand_agreement >> fs[] >> metis_tac[]) >>
  `!a. inst.inst_opcode = MCOPY /\ MEM a inst.inst_operands ==>
       eval_operand a t = eval_operand a s` by
    (gen_tac >> strip_tac >> drule_all dse_taint_operand_agreement >> simp[]) >>
  `written_taint tg inst t = written_taint tg inst s` by
    (simp[written_taint_def] >>
     Cases_on `inst.inst_operands` >> simp[] >>
     rename1 `inst.inst_operands = a::args` >>
     Cases_on `args` >> simp[] >>
     rename1 `inst.inst_operands = a::b::args` >>
     Cases_on `args` >> simp[]
     >- (Cases_on `MEM inst.inst_opcode [MSTORE;ISTORE]` >> fs[] >> metis_tac[]) >>
     rename1 `inst.inst_operands = a::b::c::args` >>
     Cases_on `args` >> simp[] >>
     Cases_on `inst.inst_opcode = MCOPY` >> simp[] >>
     `eval_operand a t = eval_operand a s /\
      eval_operand b t = eval_operand b s /\ eval_operand c t = eval_operand c s` by
        (rpt conj_tac >> first_x_assum irule >> simp[]) >>
     simp[]) >>
  `!opc T. MEM opc [SSTORE;TSTORE] ==>
    store_taint opc tg inst t T = store_taint opc tg inst s T` by
    (rpt gen_tac >> strip_tac >> simp[store_taint_def] >>
     Cases_on `inst.inst_opcode = opc` >> simp[] >>
     Cases_on `inst.inst_operands` >> simp[] >>
     rename1 `inst.inst_operands = a::args` >>
     Cases_on `args` >> simp[] >>
     rename1 `inst.inst_operands = a::b::args` >>
     Cases_on `args` >> simp[] >> fs[] >> metis_tac[]) >>
  `imm_taint tg inst t = imm_taint tg inst s` by
    (simp[imm_taint_def] >> Cases_on `inst.inst_opcode = ISTORE` >> simp[] >>
     Cases_on `inst.inst_operands` >> simp[] >>
     rename1 `inst.inst_operands = a::args` >>
     Cases_on `args` >> simp[] >>
     rename1 `inst.inst_operands = a::b::args` >>
     Cases_on `args` >> simp[] >> metis_tac[]) >>
  `mem_taint tg inst t t' = mem_taint tg inst s s'` by
    simp[mem_taint_def, new_site_bytes_def, step_writes_def] >>
  simp[step_taint_def] >>
  Cases_on `s'.vs_requests = s.vs_requests` >> fs[] >>
  simp[]
QED

Triviality dse_kept_target_taint:
    taint_agree dyn D Fr tn s t /\
    step_inst_base inst s = OK s' /\ step_inst_base inst t = OK t' /\
    taint_agree dyn D Fr (step_taint inst s s' tn) s' t' /\
    taint_ok fn tn inst s /\
    (!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)) ==>
    step_taint inst t t' tg = step_taint inst s s' tg
Proof
  strip_tac >>
  `inst.inst_opcode <> DRET` by
    (strip_tac >>
     qpat_x_assum `step_inst_base inst s = OK s'` mp_tac >>
     simp[step_inst_base_DRET, AllCaseEqs()] >> rpt strip_tac >>
     rename1 `pair_dret_words _ = SOME pairs` >>
     qabbrev_tac `packed = pack_dret_dynamic s.vs_call_entry_fmp pairs s` >>
     PairCases_on `packed` >> gvs[]) >>
  drule_all_then assume_tac taint_agree_write_ranges >>
  `!op. eval_operand op t = NONE <=> eval_operand op s = NONE` by
    (gen_tac >>
     `IS_SOME (eval_operand op s) <=> IS_SOME (eval_operand op t)` by
       metis_tac[taint_agree_operand_defined] >>
     Cases_on `eval_operand op s` >> Cases_on `eval_operand op t` >> gvs[]) >>
  `!op. op_taint tn op = {} ==> eval_operand op t = eval_operand op s` by
    metis_tac[taint_agree_operand_clean] >>
  `LIST_REL (request_agree_except D) s.vs_requests t.vs_requests /\
    LIST_REL (request_agree_except D) s'.vs_requests t'.vs_requests /\
    s.vs_outcomes = t.vs_outcomes /\ s'.vs_outcomes = t'.vs_outcomes` by
    fs[taint_agree_def, ld_shared_agree_def] >>
  imp_res_tac step_inst_base_requests_prefix >>
  imp_res_tac LIST_REL_LENGTH >>
  `t'.vs_requests = t.vs_requests <=> s'.vs_requests = s.vs_requests` by
    metis_tac[IS_PREFIX_LENGTH_ANTI] >>
  `s'.vs_requests <> s.vs_requests ==>
     (computed_precompile (LAST t'.vs_requests) <=>
      computed_precompile (LAST s'.vs_requests))` by
    (strip_tac >>
     `s'.vs_requests <> [] /\ t'.vs_requests <> []` by
       metis_tac[isPREFIX_NILR, LENGTH_NIL] >>
     `PRE (LENGTH s'.vs_requests) < LENGTH s'.vs_requests` by
       (`LENGTH s'.vs_requests <> 0` by simp[] >> decide_tac) >>
     `request_agree_except D (LAST s'.vs_requests) (LAST t'.vs_requests)` by
       fs[LIST_REL_EL_EQN, LAST_EL] >>
     fs[request_agree_except_def, call_request_component_equality,
        computed_precompile_def]) >>
  imp_res_tac taint_agree_frame >>
  irule step_taint_state_agree >>
  fs[venom_state_component_equality] >>
  qexistsl_tac [`fn`, `tn`] >>
  simp[]
QED

Theorem dse_pair_kept_base[local]:
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\
    inst.inst_opcode <> INVOKE /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    dse_reads_none Fr inst s /\ step_inst_base inst s = r /\ terminates r ==>
    (!s'. r = OK s' ==>
          ?t'. step_inst_base inst t = OK t' /\
               taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s s' tn) s' t') /\
    (!ret s'. r = IntRet ret s' ==>
          ?t'. step_inst_base inst t = IntRet ret t' /\
               taint_agree (ctx_has_dalloca C) D Fr tn s' t') /\
    (!s'. r = Halt s' ==>
          ?t'. step_inst_base inst t = Halt t' /\
               dead_result_rel D (Halt s') (Halt t')) /\
    (!a s'. r = Abort a s' ==>
          ?t'. step_inst_base inst t = Abort a t')
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1PassContractTheory.o1_run_state_ok_def,
       unitTransformDefsTheory.o1_initial_state_ok_def] >>
  fs[src_inv_of_def] >>
  `taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >> metis_tac[]) >>
  `taint_agree_ptr_policy o2_ptr_ok` by
    (rw[taintAgreeReadWindowTheory.taint_agree_ptr_policy_def] >>
     fs[o2_ptr_ok_def] >> metis_tac[]) >>
  irule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`] taint_agree_step_base) >>
  simp[] >>
  conj_tac >- metis_tac[ADD_COMM] >>
  qexistsl_tac [`G`, `o2_ptr_ok`, `PG`, `fn`, `lo`, `stk`, `vs`] >>
  asm_rewrite_tac[]
QED

Theorem dse_pair_kept_step_ghost:
    taint_agree dyn D Fr tn s t /\
    step_inst_base inst s = OK s' /\ step_inst_base inst t = OK t' /\
    taint_agree dyn D Fr (step_taint inst s s' tn) s' t' /\
    inst.inst_opcode <> INVOKE /\
    taint_ok fn tn inst s /\
    taint_below_free Fr tn' tn /\
    dse_reads_none Fr inst s ==>
    taint_below_free Fr (step_taint inst t t' tn') (step_taint inst s s' tn)
Proof
  strip_tac >>
  `step_taint inst t t' tn' = step_taint inst s s' tn'` by
    (irule dse_kept_target_taint >> simp[] >>
     qexistsl_tac [`D`, `Fr`, `dyn`, `fn`, `tn`] >>
     simp[]) >>
  drule_all dse_kept_taint_on_source >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem dse_skipped_store_ghost[local]:
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ taint_below_free Fr tg tn /\
    tn1 = step_taint inst s s' tn ==>
    taint_below_free
      ((Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem)
      tg tn1
Proof
  strip_tac >>
  drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
  gvs[inst_wf_def, step_taint_def, set_var_taint_def, DRESTRICT_UNIV,
      store_taint_def, imm_taint_def, adopt_reset_def, mem_taint_def] >>
  fs[SUBSET_DEF, op_taint_def] >> metis_tac[]
QED

Theorem dse_candidate_write_span[local]:
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    MEM (a,n) (source_memory_write_ranges inst s) ==>
    step_writes inst s s' = [(a,n)] /\
    (!m. (bp_get_write_location dfg bp inst AddrSp_Memory).ml_size = SOME m ==>
         n = m)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
  qpat_x_assum `MEM (a,n) (source_memory_write_ranges inst s)` mp_tac >>
  simp[step_writes_def, source_memory_write_ranges_def] >>
  rpt (CASE_TAC >> simp[fixed_source_write_range_def, sized_source_write_range_def]) >>
  rpt strip_tac >> gvs[] >>
  qpat_assum `inst.inst_opcode = _` (fn opc =>
    assume_tac (GEN_ALL (SIMP_RULE (srw_ss()) [opc] (SPEC_ALL dse_mstore_write_size)))) >>
  metis_tac[SIMP_RULE (srw_ss()) [] dse_copy_write_size]
QED

Theorem dse_pair_kept_step_free[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    step_inst_base inst s = OK s' /\ step_inst_base inst t = OK t' /\
    taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s s' tn) s' t' /\
    inst.inst_opcode <> INVOKE /\
    taint_ok fn tn inst s /\
    taint_below_free Fr tn' tn /\
    dse_reads_none Fr inst s /\
    inst.inst_id NOTIN dead_ids /\
    dse_free_fresh fn dead_ids h s P Fr /\
    (!e. MEM e P' ==> MEM e P) /\
    (!loc a n i. MEM (loc,(a,n)) P /\ ~MEM (loc,(a,n)) P' /\
                 a <= i /\ i < a + n ==>
                 i IN range_bytes (step_writes inst s s')) /\
    Fr' = (Fr DIFF range_bytes (step_writes inst s s')) DIFF
          (step_taint inst s s' tn).t_mem /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
    taint_below_free Fr' (step_taint inst t t' tn') (step_taint inst s s' tn) /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr'
Proof
  strip_tac >>
  conj_tac
  >- (
    `step_taint inst t t' tn' = step_taint inst s s' tn'` by
      (irule (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_kept_target_taint) >> simp[] >>
       qexistsl_tac [`D`, `Fr`, `(ctx_has_dalloca C)`, `fn`, `tn`] >> simp[]) >>
    pop_assum SUBST1_TAC >>
    qpat_x_assum `Fr' = _` SUBST1_TAC >>
    irule dse_kept_taint_on_source >> asm_rewrite_tac[]) >>
  drule frame_history_current_endpoint >> strip_tac >>
  sg `inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = ALLOCA /\ inst.inst_id NOTIN FDOM s.vs_allocas ==>
      dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P Fr'`
  >- (strip_tac >>
      metis_tac[dse_free_fresh_dalloca_step, dse_free_fresh_alloca_first_step]) >>
  Cases_on `inst.inst_opcode = DALLOCA \/
      inst.inst_opcode = ALLOCA /\ inst.inst_id NOTIN FDOM s.vs_allocas`
  >- (
    qpat_x_assum `s1 = _` SUBST_ALL_TAC >>
    `step_writes inst s s' = []` by
      gvs[step_writes_def, source_memory_write_ranges_def] >>
    qpat_x_assum `_ ==> dse_free_fresh _ _ _ _ P Fr'`
      (drule_then (assume_tac o REWRITE_RULE [dse_free_fresh_def])) >>
    REWRITE_TAC [dse_free_fresh_def] >> rpt strip_tac >>
    qpat_x_assum `!i. i IN Fr' ==> _` drule >> strip_tac >>
    `MEM (loc,(a,n)) P'` by
      (qpat_x_assum `!loc a n i. _`
         (qspecl_then [`loc`, `a`, `n`, `i`] mp_tac) >>
       simp[range_bytes_def]) >>
    qexistsl_tac [`loc`, `a`, `n`, `j`] >> asm_rewrite_tac[] >>
    qexists_tac `events` >> asm_rewrite_tac[]) >>
  `inst.inst_opcode <> BUMP` by
    (`MEM fn C.ctx_functions` by
       metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
     `MEM inst (fn_insts fn)` by
       metis_tac[frame_history_active, contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
     fs[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[o2_ptr_ok_def]) >>
  `s'.vs_allocas = s.vs_allocas` by
    (Cases_on `inst.inst_opcode = ALLOCA`
     >- gvs[step_inst_base_def, AllCaseEqs(), exec_alloca_def, update_var_def,
            FLOOKUP_DEF] >>
     metis_tac[venomMemPropsTheory.step_inst_base_preserves_allocas]) >>
  qpat_x_assum `Fr' = _` SUBST_ALL_TAC >>
  irule dse_free_fresh_step >>
  conj_tac >- asm_rewrite_tac[] >>
  qexistsl_tac [`P`, `inst`, `s`] >>
  gvs[dyn_alloc_site_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> res_tac
QED

Theorem dse_pair_skipped_store_free[local]:
    h <> [] /\ LAST h = (inst,s) /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ inst.inst_id IN dead_ids /\
    MEM (a,n) (source_memory_write_ranges inst s) /\
    step_inst_base inst s = OK s' /\
    dse_latest_events fn h (PRE (LENGTH h)) events /\
    dse_region_matches_history h events loc s a n /\
    (!aid. dse_dynamic_root fn loc = SOME aid ==>
      ?ops v w. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
        bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v =
          [Ptr (Allocation aid) loc.ml_offset] /\
        ~bp_may_include_untracked_root (dfg_build_function fn)
          (bp_analyze (cfg_analyze fn) fn) [] v /\
        lookup_var v s = SOME w /\ a = w2n w) /\
    taint_below_free Fr tg tn /\ dse_free_fresh fn dead_ids h s P Fr /\
    tn1 = step_taint inst s s' tn /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    P' = (if n = 0 then P
          else (loc,(a,n)) ::
            FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P) /\
    Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem ==>
    taint_below_free Fr' tg tn1 /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr'
Proof
  strip_tac >>
  conj_tac >- metis_tac[dse_skipped_store_ghost] >>
  `step_writes inst s s' = [(a,n)]` by metis_tac[dse_candidate_write_span] >>
  `s1.vs_allocas = s.vs_allocas /\ dse_site_run s1 (inst,s) = NONE` by
    (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     `s'.vs_allocas = s.vs_allocas` by
       (qspecl_then [`inst`, `s`, `s'`] mp_tac
          venomMemPropsTheory.step_inst_base_preserves_allocas >> simp[]) >>
     gvs[dyn_alloc_site_def]) >>
  qpat_x_assum `s1 = _` kall_tac >>
  qpat_x_assum `tn1 = _` kall_tac >>
  `dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P (Fr DIFF tn1.t_mem)` by
    (mp_tac (Q.INST [`Wr` |-> `{} : num set`, `Tm` |-> `tn1.t_mem`,
                     `P'` |-> `P`] dse_free_fresh_step) >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `j = PRE (LENGTH h)` >>
  `LENGTH h <> 0` by simp[] >>
  `j < LENGTH h` by simp[Abbr `j`] >>
  `EL j h = (inst,s)` by metis_tac[LAST_EL] >>
  `EL j (h ++ [(inst1,s1)]) = (inst,s)` by simp[EL_APPEND1] >>
  mp_tac (Q.INST [`rest` |-> `[(inst1,s1)]`] dse_saved_entry_append) >>
  impl_tac >- simp[Abbr `j`] >>
  strip_tac >>
  REWRITE_TAC [dse_free_fresh_def] >> rpt strip_tac >>
  Cases_on `a <= i /\ i < a + n`
  >- (
    `n <> 0 /\ SUC j < LENGTH (h ++ [(inst1,s1)])` by
      (simp[Abbr `j`] >> decide_tac) >>
    qexistsl_tac [`loc`, `a`, `n`, `j`] >>
    conj_tac >- simp[] >>
    asm_rewrite_tac [pairTheory.FST,pairTheory.SND] >>
    conj_tac >- (
      qexists_tac `events` >>
      qpat_x_assum `dse_region_matches_history (h ++ _) _ _ _ _ _` mp_tac >>
      asm_rewrite_tac [pairTheory.SND]) >>
    rpt strip_tac >>
    `k < LENGTH h` by (fs[LENGTH_APPEND] >> decide_tac) >>
    `k <> j` by metis_tac[optionTheory.NOT_SOME_NONE] >>
    gvs[Abbr `j`] >> decide_tac) >>
  `i IN Fr DIFF tn1.t_mem` by
    (qpat_x_assum `i IN Fr'` mp_tac >> simp[range_bytes_def]) >>
  qpat_x_assum `dse_free_fresh _ _ (h ++ _) _ P _`
    (drule_then strip_assume_tac o REWRITE_RULE [dse_free_fresh_def]) >>
  rename1 `MEM (oldloc,(b,z)) P` >>
  rename1 `SUC oldj < LENGTH (h ++ [(inst1,s1)])` >>
  `MEM (oldloc,(b,z)) P'` by
    (qpat_x_assum `P' = _` SUBST1_TAC >>
     Cases_on `n = 0` >> simp[MEM_FILTER] >>
     disj2_tac >> decide_tac) >>
  qexistsl_tac [`oldloc`, `b`, `z`, `oldj`] >>
  asm_rewrite_tac[] >>
  metis_tac[]
QED

Theorem dse_latest_events_exists[local]:
    j <= LENGTH h ==> ?events. dse_latest_events fn h j events
Proof
  Induct_on `j`
  >- (simp[] >> qexists_tac `K NONE` >> simp[dse_latest_events_def]) >>
  rpt strip_tac >>
  `j <= LENGTH h` by decide_tac >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `\aid.
    if allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
       (FST (EL j h)).inst_id = aid then SOME j else events aid` >>
  simp[dse_latest_events_def] >> gen_tac >> IF_CASES_TAC
  >- (rpt strip_tac >> simp[] >> decide_tac) >>
  qpat_x_assum `dse_latest_events _ _ _ _`
    (qspec_then `aid` mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
  Cases_on `events aid` >> simp[] >>
  rpt strip_tac >> Cases_on `k = j` >> gvs[] >>
  `k < j` by decide_tac >>
  res_tac
QED

val dse_arm_a_latest_event_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_run_state_ok vs /\ fn_inst_ids_distinct fn /\ j < LENGTH h /\
    is_memory_def_opcode AddrSp_Memory (FST (EL j h)).inst_opcode /\
    loc.ml_alloca = SOME (Allocation aid) /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    dse_latest_events fn h j events /\
    dse_region_matches_history h events loc (SND (EL j h)) a n /\ 0 < n /\
    (!k. j < k /\ k < LENGTH h ==> (FST (EL k h)).inst_id <> aid) ==>
    ?i. events aid = SOME i /\ bp_latest_dynamic_root_event h aid = SOME i /\
        dse_region_matches_history h (K (SOME i)) loc (SND (EL j h)) a n``

Theorem dse_arm_a_latest_event[local]:
    ^dse_arm_a_latest_event_statement
Proof
  strip_tac >>
  qabbrev_tac `saved = SND (EL j h)` >>
  qpat_x_assum `dse_region_matches_history _ _ _ _ _ _` mp_tac >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def] >>
  strip_tac >>
  qpat_x_assum `dse_latest_events _ _ _ _`
    (qspec_then `aid` mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
  Cases_on `events aid`
  >- (
    gvs[o2DseOneStoreTheory.dse_root_region_def,
        basePtrProofsTheory.bp_root_base_def] >>
    `vs.vs_allocas = FEMPTY` by
      fs[o1PassContractTheory.o1_run_state_ok_def,
         unitTransformDefsTheory.o1_initial_state_ok_def] >>
    `EL j h = (FST (EL j h),saved)` by simp[Abbr `saved`] >>
    drule_all_then strip_assume_tac frame_history_observation_reachable >>
    drule_all_then strip_assume_tac
      frameAllocationHistoryTheory.frame_reachable_current_allocation_syntax >>
    drule_then strip_assume_tac bp_dynamic_root_instruction >>
    `ai = root` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj] >>
    gvs[]) >>
  rename1 `events aid = SOME i` >>
  simp[] >> strip_tac >>
  `bp_dynamic_root_event h i aid b` by
    fs[o2DseOneStoreTheory.dse_root_region_def,
       basePtrProofsTheory.bp_root_base_def] >>
  `SUC i < LENGTH h` by decide_tac >>
  drule_all_then strip_assume_tac bp_latest_dynamic_root_event_exists >>
  rename1 `bp_latest_dynamic_root_event h aid = SOME latest` >>
  drule_then strip_assume_tac bp_latest_dynamic_root_event_spec >>
  `latest = i` by
    (`i <= latest` by metis_tac[] >>
     Cases_on `latest = i` >> simp[] >>
     `(FST (EL latest h)).inst_id = aid /\
      MEM (FST (EL latest h)).inst_opcode [DALLOCA; BUMP]` by
       (qpat_assum `bp_dynamic_root_event h latest aid _`
          (strip_assume_tac o REWRITE_RULE [basePtrProofsTheory.bp_dynamic_root_event_def]) >>
        qpat_x_assum `EL latest h = _` SUBST1_TAC >>
        asm_rewrite_tac[pairTheory.FST]) >>
     Cases_on `latest = j`
     >- (qpat_x_assum `latest = j` SUBST_ALL_TAC >>
         qpat_x_assum `is_memory_def_opcode _ _` mp_tac >>
         fs[MEM] >> simp[is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
                          venomEffectsTheory.empty_effects_def]) >>
     `i < latest /\ latest < LENGTH h /\ (latest < j \/ j < latest)` by decide_tac >>
     metis_tac[]) >>
  qpat_x_assum `latest = i` SUBST_ALL_TAC >>
  simp[] >> qexistsl_tac [`b`, `sz`] >> simp[]
QED

val dse_arm_a_dynamic_clobber_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    j < LENGTH h /\ is_memory_def_opcode AddrSp_Memory (FST (EL j h)).inst_opcode /\
    loc.ml_alloca = SOME (Allocation aid) /\ dse_dynamic_root fn loc = SOME aid /\
    dse_latest_events fn h j events /\
    dse_region_matches_history h events loc (SND (EL j h)) a n /\ 0 < n /\
    (!k. j < k /\ k < LENGTH h ==> (FST (EL k h)).inst_id <> aid) /\
    (!m. loc.ml_size = SOME m ==> n = m) /\
    dse_inst_clobbers (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      AddrSp_Memory loc inst /\
    step_inst_base inst s = OK post /\ access_ok lo G fn inst s /\
    ~in_revert_forward fn s ==>
    ?off len. MEM (off,len) (source_memory_write_ranges inst s) /\
              off <= a /\ a + n <= off + len``

Theorem dse_arm_a_dynamic_clobber[local]:
    ^dse_arm_a_dynamic_clobber_statement
Proof
  strip_tac >>
  `allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` by
    (qpat_assum `dse_dynamic_root _ _ = _` (mp_tac o REWRITE_RULE [dse_dynamic_root_def]) >>
     simp[]) >>
  drule_all_then strip_assume_tac dse_arm_a_latest_event >>
  `IS_SOME loc.ml_offset /\ loc.ml_size = SOME n` by
    (qpat_x_assum `dse_inst_clobbers _ _ _ _ _` mp_tac >>
     simp[dse_inst_clobbers_def, completely_contains_def] >>
     Cases_on `loc.ml_size` >> gvs[] >> metis_tac[NOT_ZERO_LT_ZERO]) >>
  pop_assum strip_assume_tac >>
  Cases_on `loc.ml_offset` >> fs[] >>
  fs[ptr_discipline_of_run_ok, EVERY_MEM] >>
  rename1 `!f. MEM f C.ctx_functions ==>
    o2_ptr_ok ptrs f /\ o2_ptr_ok ptrs (reachable_fn f)` >>
  `EVERY (o2_ptr_ok ptrs) C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all_then strip_assume_tac (SIMP_RULE list_ss []
    (Q.INST [`old_h` |-> `h`, `suffix` |-> `[]`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`]
      dse_dynamic_clobber_covers_pending_span)) >>
  rename1 `MEM (off,len) (source_memory_write_ranges inst s)` >>
  qexistsl_tac [`off`, `len`] >> simp[ADD_COMM]
QED

val dse_candidate_allocated_address_statement =
  ``is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    MEM (a,n) (source_memory_write_ranges inst s) /\
    loc = bp_get_write_location (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory /\
    loc.ml_alloca = SOME (Allocation aid) ==>
    ?ops v w. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
      bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) loc.ml_offset] /\
      ~bp_may_include_untracked_root (dfg_build_function fn)
        (bp_analyze (cfg_analyze fn) fn) [] v /\
      lookup_var v s = SOME w /\ a = w2n w``

Theorem dse_candidate_allocated_address[local]:
    ^dse_candidate_allocated_address_statement
Proof
  strip_tac >>
  drule_all_then assume_tac is_memory_def_opcode_memory_effects_in_space >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  `?ops v. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
     bp_get_ptrs bp v = [Ptr (Allocation aid) loc.ml_offset] /\
     ~bp_may_include_untracked_root dfg bp [] v` by
    (qpat_x_assum `loc = _` SUBST_ALL_TAC >>
     qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     Cases_on `mem_write_ops inst` >>
     gvs[bp_get_write_location_def, is_raw_fmp_opcode_def,
         venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def,
         bp_segment_from_ops_def, ml_empty_def, ml_undefined_def] >>
     rename1 `mem_write_ops inst = SOME wr` >> Cases_on `wr.iao_ofst` >>
     gvs[bp_segment_from_ops_def, bp_ptr_from_op_def] >>
     rename1 `wr.iao_ofst = Var address` >>
     namedCases_on `bp_get_ptrs bp address` ["", "p0 ps"] >> gvs[] >>
     Cases_on `ps` >> gvs[] >> Cases_on `p0` >>
     Cases_on `bp_may_include_untracked_root dfg bp [] address` >> gvs[]) >>
  pop_assum strip_assume_tac >>
  `?w. lookup_var v s = SOME w /\ a = w2n w` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     qpat_x_assum `MEM (a,n) _` mp_tac >>
     simp[source_memory_write_ranges_def, mem_write_ops_def, AllCaseEqs(),
          fixed_source_write_range_def, sized_source_write_range_def] >>
     rpt strip_tac >> gvs[mem_write_ops_def, eval_operand_def, AllCaseEqs()] >>
     Cases_on `lookup_var v s` >> fs[] >>
     qpat_x_assum `MEM (a,n) _` mp_tac >> rpt (CASE_TAC >> simp[])) >>
  pop_assum strip_assume_tac >>
  qexistsl_tac [`ops`, `v`, `w`] >> simp[Abbr `bp`, Abbr `dfg`]
QED

val dse_candidate_dynamic_write_geometry_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    MEM (a,n) (source_memory_write_ranges inst s) /\ 0 < n /\
    loc = bp_get_write_location (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory /\
    dse_dynamic_root fn loc = SOME aid /\
    dse_latest_events fn h (PRE (LENGTH h)) events ==>
    dse_region_matches_history h events loc s a n``

Theorem dse_candidate_dynamic_write_geometry[local]:
    ^dse_candidate_dynamic_write_geometry_statement
Proof
  strip_tac >>
  drule_all_then assume_tac is_memory_def_opcode_memory_effects_in_space >>
  `loc.ml_alloca = SOME (Allocation aid) /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` by
    (qpat_x_assum `dse_dynamic_root _ _ = _` mp_tac >>
     Cases_on `loc.ml_alloca` >> simp[dse_dynamic_root_def] >>
     rename1 `loc.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
     simp[AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac dse_candidate_allocated_address >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  `MEM (Var v) inst.inst_operands /\ inst.inst_opcode <> PHI` by
    metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand, MEM] >>
  pop_assum strip_assume_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1PassContractTheory.o1_run_state_ok_def,
       unitTransformDefsTheory.o1_initial_state_ok_def] >>
  pop_assum strip_assume_tac >>
  drule_then assume_tac frame_history_erasure >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `fn_inst_wf fn /\ wf_function fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  pop_assum strip_assume_tac >>
  `!fuel s0. le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))` by
    metis_tac[dse_frame_history_dyn_arith_ok] >>
  drule frame_history_current_endpoint >> strip_tac >>
  `PRE (LENGTH h) < LENGTH h /\ EL (PRE (LENGTH h)) h = (inst,s)` by
    (Cases_on `h` >> fs[LAST_EL]) >>
  pop_assum strip_assume_tac >>
  `?k. k < PRE (LENGTH h) /\ (FST (EL k h)).inst_id = aid /\
    events aid = SOME k /\
    (!q. k < q /\ q < PRE (LENGTH h) ==> (FST (EL q h)).inst_id <> aid)` by
    (`bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) loc.ml_offset)` by
       simp[bp_ptr_from_op_def] >>
     unabbrev_all_tac >>
     `!fuel s0. fn_entry_state fn s0 ==>
          le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))` by simp[] >>
     drule_all_then strip_assume_tac
       (Q.INST [`k` |-> `PRE (LENGTH h)`]
         (SPEC_ALL dse_history_read_dynamic_event)) >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `?ptrs. EVERY (o2_ptr_ok ptrs) C.ctx_functions` by
    (fs[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`P` |-> `ptrs`] bp_latest_dalloca_provenance_at_tracked_use) >>
  impl_tac >- simp[Abbr `bp`, Abbr `dfg`] >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `loc.ml_offset`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_then strip_assume_tac bp_latest_dynamic_root_event_spec >>
  `(FST (EL i h)).inst_id = aid` by fs[basePtrProofsTheory.bp_dynamic_root_event_def] >>
  `i <= k` by
    (Cases_on `i <= k` >> simp[] >>
     `k < i /\ i < PRE (LENGTH h)` by decide_tac >> metis_tac[]) >>
  `i = k` by
    (Cases_on `i = k` >> simp[] >>
     `i < k /\ SUC k < LENGTH h` by decide_tac >>
     `MEM (FST (EL k h)) (fn_insts fn) /\ MEM root (fn_insts fn)` by
       (conj_tac
        >- (`k < LENGTH h` by decide_tac >>
            `EL k h = (FST (EL k h),SND (EL k h))` by simp[] >>
            drule_all_then strip_assume_tac frame_history_observation_reachable >>
            irule contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
            qexists_tac `SND (EL k h)` >>
            qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ (SND (EL k h))` mp_tac >>
            simp[Once frame_reachable_cases] >> metis_tac[]) >>
        `i < LENGTH h` by decide_tac >>
        drule_all_then strip_assume_tac frame_history_observation_reachable >>
        irule contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
        qexists_tac `pre` >>
        qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ root pre` mp_tac >>
        simp[Once frame_reachable_cases] >> metis_tac[]) >>
     `FST (EL k h) = root` by
       metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj, pairTheory.FST] >>
     `EL k h = (root,SND (EL k h))` by metis_tac[pairTheory.PAIR] >>
     drule_all_then strip_assume_tac frame_history_completed_dalloca_event >>
     `k <= i` by metis_tac[] >> decide_tac) >>
  `~in_revert_forward fn s` by
    (drule_then assume_tac frame_history_active >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
     fs[in_revert_forward_def] >> strip_tac >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  `access_ok lo G fn inst s` by
    (`frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
       (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
        drule frame_reachable_while_not_decode_stop >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
     fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `n <> 0` by decide_tac >>
  drule_all_then strip_assume_tac access_ok_write_site_bounds >>
  `!off. loc.ml_offset = SOME off ==> a = b + off` by
    (rpt strip_tac >>
     `ssa_form fn` by fs[wf_ssa_def] >>
     `MEM (Ptr (Allocation aid) (SOME off)) (bp_get_ptrs bp v)` by simp[] >>
     `off < dimword (:256)` by metis_tac[loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word, Abbr `bp`] >>
     metis_tac[dse_mstore_address_nat]) >>
  `!m. loc.ml_size = SOME m ==> n = m` by
    metis_tac[dse_candidate_write_span, Abbr `bp`, Abbr `dfg`] >>
  qpat_x_assum `loc = _` kall_tac >>
  qpat_x_assum `a = w2n w` kall_tac >>
  `!m. loc.ml_size = SOME m ==> n <= m` by metis_tac[LESS_EQ_REFL] >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def] >>
  qexistsl_tac [`b`, `venomLayout$ceil32 (w2n size_word)`] >>
  simp[o2DseOneStoreTheory.dse_root_region_def,
       basePtrProofsTheory.bp_root_base_def, ADD_COMM] >>
  metis_tac[]
QED

Theorem dse_literal_write_geometry[local]:
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    mem_write_ops inst = SOME ops /\ ops.iao_ofst = Lit w /\
    MEM (a,n) (source_memory_write_ranges inst s) /\
    loc = bp_get_write_location dfg bp inst AddrSp_Memory ==>
    loc.ml_alloca = NONE /\ loc.ml_offset = SOME a /\
    dse_region_matches_history h events loc s a n
Proof
  strip_tac >>
  `!m. loc.ml_size = SOME m ==> n = m` by metis_tac[dse_candidate_write_span] >>
  `loc.ml_alloca = NONE /\ loc.ml_offset = SOME a` by
    (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     gvs[bp_get_write_location_def, is_raw_fmp_opcode_def, venomEffectsTheory.write_effects_def,
         bp_segment_from_ops_def, mem_write_ops_def, source_memory_write_ranges_def] >>
     gvs[AllCaseEqs(), fixed_source_write_range_def, sized_source_write_range_def,
         eval_operand_def] >>
     qpat_x_assum `MEM (a,_) _` mp_tac >>
     rpt (CASE_TAC >> gvs[])) >>
  qpat_x_assum `loc = bp_get_write_location _ _ _ _` kall_tac >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def] >>
  metis_tac[LESS_EQ_REFL]
QED

Theorem dse_literal_write_discharges_clobber[local]:
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    mem_write_ops inst = SOME ops /\ ops.iao_ofst = Lit w /\
    MEM (a,n) (source_memory_write_ranges inst s) /\
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (inner,(b,z)) /\
    0 < z /\
    dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory inner inst ==>
    a <= b /\ b + z <= a + n
Proof
  strip_tac >>
  qabbrev_tac `outer = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory` >>
  `outer.ml_alloca = NONE /\ outer.ml_offset = SOME a` by
    metis_tac[dse_literal_write_geometry, Abbr `outer`] >>
  `!m. outer.ml_size = SOME m ==> n = m` by
    metis_tac[dse_candidate_write_span, Abbr `outer`] >>
  `completely_contains outer inner` by fs[dse_inst_clobbers_def, Abbr `outer`] >>
  qpat_x_assum `dse_entry_dead _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [dse_entry_dead_def, LET_THM]) >>
  `inner.ml_size <> SOME 0` by metis_tac[NOT_ZERO_LT_ZERO] >>
  qpat_x_assum `completely_contains _ _` mp_tac >>
  simp[completely_contains_def] >>
  Cases_on `outer.ml_size` >> Cases_on `inner.ml_size` >>
  Cases_on `inner.ml_offset` >> gvs[] >>
  rpt strip_tac >>
  fs[o2DseOneStoreTheory.dse_region_matches_history_def] >>
  metis_tac[NOT_ZERO_LT_ZERO]
QED

Theorem dse_literal_new_entry[local]:
    frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\ LAST h = (inst,s) /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    inst.inst_id IN dead_ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    mem_write_ops inst = SOME ops /\ ops.iao_ofst = Lit w /\
    MEM (a,n) (source_memory_write_ranges inst s) /\ 0 < n /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    ml_is_fixed loc /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx ==>
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t
      (loc,(a,n))
Proof
  strip_tac >>
  `PRE (LENGTH h) <= LENGTH h` by decide_tac >>
  drule_then strip_assume_tac dse_latest_events_exists >>
  irule dse_entry_dead_insert_step >>
  simp[] >>
  metis_tac[dse_literal_write_geometry, dse_candidate_write_span]
QED

Theorem dse_pending_hist_discharge_step[local]:
    frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\ LAST h = (inst,s) /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    (!loc b z. MEM (loc,(b,z)) P /\
       dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst ==>
       a <= b /\ b + z <= a + n) /\
    P' = FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t P' /\
    EVERY (\(_,(_,z)). 0 < z) P'
Proof
  strip_tac >>
  qpat_x_assum `P' = _` SUBST_ALL_TAC >>
  conj_tac
  >- (
    simp[dse_pending_hist_def, EVERY_MEM, MEM_FILTER] >>
    Q.X_GEN_TAC `entry` >> PairCases_on `entry` >>
    rpt strip_tac >>
    rename1 `MEM (oldloc,(b,z)) P` >>
    `0 < z` by
      (qpat_x_assum `EVERY _ P` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
    fs[dse_pending_hist_def, EVERY_MEM] >>
    irule dse_entry_dead_snoc >> metis_tac[]) >>
  qpat_x_assum `EVERY _ P` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Theorem dse_pair_skipped_literal[local]:
    frame_history vs C stk PG G tn1 fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\ LAST h = (inst,s) /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ inst.inst_id IN dead_ids /\
    mem_write_ops inst = SOME ops /\ ops.iao_ofst = Lit w /\
    MEM (a,n) (source_memory_write_ranges inst s) /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    ml_is_fixed loc /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    step_inst_base inst s = OK s' /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    dse_free_fresh fn dead_ids h s P Fr /\ taint_below_free Fr tg tn /\
    tn1 = step_taint inst s s' tn /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    s1.vs_current_bb = s.vs_current_bb /\
    P' = (if n = 0 then P
          else (loc,(a,n)) ::
            FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P) /\
    Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
    EVERY (\(_,(_,z)). 0 < z) P' /\
    taint_below_free Fr' tg tn1 /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr'
Proof
  strip_tac >>
  `PRE (LENGTH h) <= LENGTH h` by decide_tac >>
  drule_then (qspec_then `fn` strip_assume_tac) dse_latest_events_exists >>
  `loc.ml_alloca = NONE /\ dse_region_matches_history h events loc s a n` by
    metis_tac[dse_literal_write_geometry] >>
  `!aid. dse_dynamic_root fn loc <> SOME aid` by simp[dse_dynamic_root_def] >>
  mp_tac (Q.INST [`tg` |-> `tg`] dse_pair_skipped_store_free) >>
  impl_tac >- simp[] >> strip_tac >>
  `s1.vs_inst_idx = SUC s.vs_inst_idx` by simp[] >>
  qpat_x_assum `s1 = _` kall_tac >>
  qabbrev_tac `kept = FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P` >>
  mp_tac (Q.INST [`next` |-> `inst1`, `t` |-> `s1`, `P'` |-> `kept`,
                   `tn` |-> `tn1`] dse_pending_hist_discharge_step) >>
  impl_tac
  >- (simp[Abbr `kept`] >> rpt strip_tac >>
      rename1 `MEM (oldloc,(b,z)) P` >>
      `0 < z` by
        (qpat_x_assum `EVERY _ P` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
      `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` by
        (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ P`
           (drule_then ACCEPT_TAC o REWRITE_RULE [dse_pending_hist_def, EVERY_MEM])) >>
      metis_tac[dse_literal_write_discharges_clobber]) >>
  strip_tac >>
  Cases_on `n = 0`
  >- (
    `kept = P` by
      (simp[Abbr `kept`, FILTER_EQ_ID, EVERY_MEM] >>
       Q.X_GEN_TAC `entry` >> PairCases_on `entry` >> simp[] >> strip_tac >>
       qpat_x_assum `EVERY _ P` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >>
       simp[] >> decide_tac) >>
    fs[]) >>
  `dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 (loc,(a,n))` by
    metis_tac[dse_literal_new_entry, NOT_ZERO_LT_ZERO] >>
  `P' = (loc,(a,n))::kept` by simp[Abbr `kept`] >>
  gvs[dse_pending_hist_def]
QED

Theorem dse_pair_ret_barrier[local]:
    frame_history vs C (f::stk) PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    inst.inst_opcode = RET /\ inst.inst_id NOTIN dead_ids /\
    step_inst fuel C inst s = IntRet ret s_end /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME resumed /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn dead_ids h s P Fr /\
    (R D Fr tn s t : bool) ==>
    P = [] /\ Fr = {} /\ R D {} tn s t /\
    resumed.vs_fmp = f.cf_state.vs_fmp /\ w2n resumed.vs_fmp <= w2n s_end.vs_fmp
Proof
  strip_tac >>
  drule_then assume_tac frame_history_erasure >>
  `wf_function fn` by
    metis_tac[frame_reachable_functions_member, dftPacketShapeFactsTheory.dft_packet_shape_member_wf] >>
  `bp_get_read_location (dfg_build_function fn) bp inst AddrSp_Memory = ml_undefined` by
    simp[bp_get_read_location_def, is_raw_fmp_opcode_def] >>
  drule_all_then strip_assume_tac dse_pair_barrier_empty >>
  fs[ptr_discipline_of_run_ok] >>
  rename1 `EVERY (\g. o2_ptr_ok ptrs g /\ o2_ptr_ok ptrs (reachable_fn g)) C.ctx_functions` >>
  `EVERY (o2_ptr_ok ptrs) C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all_then strip_assume_tac frame_callee_fmp_floor >>
  drule_all_then strip_assume_tac ret_merge_callee_fmp_floor >>
  simp[]
QED

Theorem dse_pair_ret_resume[local]:
    frame_history vs C (f::stk) PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    inst.inst_opcode = RET /\ inst.inst_id NOTIN dead_ids /\
    step_inst fuel C inst s = IntRet ret s_end /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME resumed /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn dead_ids h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    taint_agree (ctx_has_dalloca C) D {} saved f.cf_state t_call /\
    taint_below_free {} saved_tg saved /\ saved.t_var = f.cf_tvar ==>
    P = [] /\ Fr = {} /\ resumed.vs_fmp = f.cf_state.vs_fmp /\
    w2n resumed.vs_fmp <= w2n s_end.vs_fmp /\
    ?t_end resumed_t.
      step_inst_base inst t = IntRet ret t_end /\
      bind_outputs f.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state t_call t_end)) = SOME resumed_t /\
      taint_agree (ctx_has_dalloca C) D {}
        (tn with t_var := DRESTRICT f.cf_tvar
          (COMPL (set f.cf_inst.inst_outputs))) resumed resumed_t /\
      taint_below_free {}
        (tg with t_var := DRESTRICT saved_tg.t_var (COMPL (set f.cf_inst.inst_outputs)))
        (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac
    (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`]
      (Q.INST_TYPE [`:'a` |-> `:dead`, `:'b` |-> `:venom_state`] dse_pair_ret_barrier)) >>
  gvs[] >>
  drule_then assume_tac frame_history_erasure >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C (f::stk) PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (drule frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `step_inst_base inst s = IntRet ret s_end` by gvs[step_inst_non_invoke] >>
  `s_end = s` by gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  `f.cf_state.vs_initial_fmp = s_end.vs_initial_fmp` by
    (drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> simp[]) >>
  `f.cf_state.vs_call_ctx.cc_address = s_end.vs_call_ctx.cc_address` by
    (drule ptrDisciplineCallCtxTheory.ptr_reachable_stack_call_ctx >>
     disch_then (qspec_then `f` mp_tac) >> simp[]) >>
  `f.cf_state.vs_alloca_next <= s_end.vs_alloca_next` by
    (drule_then strip_assume_tac o1LowerDloadOccurrenceTheory.frame_reachable_occurrence_lift >>
     drule o1LowerDloadStackFrontierTheory.ld_occ_saved_frontiers >> simp[]) >>
  `MEM inst.inst_opcode [RET; RETFMP]` by simp[] >>
  drule_all_then strip_assume_tac
    (SIMP_RULE bool_ss []
      (Q.INST [`un` |-> `tn`, `X` |-> `{}`] taint_agree_internal_return)) >>
  qpat_x_assum `!a b saved Y outs sa. _`
    (qspecl_then [`f.cf_state`, `t_call`, `saved`, `{}`,
                  `f.cf_inst.inst_outputs`, `resumed`] mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `tb` >> simp[] >>
  gen_tac >>
  qpat_x_assum `!v. op_taint saved_tg (Var v) SUBSET _` (qspec_then `v` mp_tac) >>
  Cases_on `MEM v f.cf_inst.inst_outputs` >> simp[op_taint_def, FLOOKUP_DRESTRICT]
QED

val dse_candidate_dynamic_insert_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G tn1 fn next t hs (h ++ [(next,t)]) /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    inst.inst_id IN dead_ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    MEM (a,n) (source_memory_write_ranges inst s) /\ 0 < n /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    dse_dynamic_root fn loc = SOME aid /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx ==>
    ?events. dse_latest_events fn h (PRE (LENGTH h)) events /\
      dse_region_matches_history h events loc s a n /\
      dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t
        (loc,(a,n))``

Theorem dse_candidate_dynamic_insert[local]:
    ^dse_candidate_dynamic_insert_statement
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `wf_function fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  `PRE (LENGTH h) <= LENGTH h` by decide_tac >>
  drule_then (qspec_then `fn` strip_assume_tac) dse_latest_events_exists >>
  `dse_region_matches_history h events loc s a n` by metis_tac[dse_candidate_dynamic_write_geometry] >>
  `!m. loc.ml_size = SOME m ==> n = m` by metis_tac[dse_candidate_write_span] >>
  `IS_SOME loc.ml_alloca` by
    (qpat_x_assum `dse_dynamic_root _ _ = _` mp_tac >>
     Cases_on `loc.ml_alloca` >> simp[dse_dynamic_root_def]) >>
  qexists_tac `events` >> asm_rewrite_tac[] >>
  mp_tac (Q.INST [`tn` |-> `tn1`] dse_entry_dead_insert_step) >>
  asm_rewrite_tac[]
QED

val dse_entry_dead_after_uncovered_write_statement =
  ``frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\ LAST h = (inst,s) /\
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (loc,(a,n)) /\ 0 < n /\
    (!j events. j < LENGTH h /\
       is_memory_def_opcode AddrSp_Memory (FST (EL j h)).inst_opcode /\
       dse_latest_events fn h j events /\
       dse_region_matches_history h events loc (SND (EL j h)) a n /\
       (!aid k. dse_dynamic_root fn loc = SOME aid /\ j < k /\ k < LENGTH h ==>
          (FST (EL k h)).inst_id <> aid) /\
       dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst ==>
       w <= a /\ a + n <= w + m) /\
    ~(w <= a /\ a + n <= w + m) ==>
    dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t
      (loc,(a,n))``

Theorem dse_entry_dead_after_uncovered_write[local]:
    ^dse_entry_dead_after_uncovered_write_statement
Proof
  strip_tac >>
  Cases_on `dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst`
  >- (
    qpat_x_assum `dse_entry_dead _ _ _ _ _ _ _` mp_tac >>
    simp[dse_entry_dead_def] >>
    disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (qx_choosel_then [`j`, `bbj`, `events`]
        (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
    qpat_x_assum `(_ /\ _ /\ _) \/ _` strip_assume_tac
    >- (qpat_x_assum `!j events. _` (qspecl_then [`j`, `events`] mp_tac) >>
        asm_rewrite_tac[] >> metis_tac[]) >>
    drule_all_then strip_assume_tac dse_saved_entry_append >>
    qexistsl_tac [`j`, `bbj`, `events`] >>
    simp[EL_APPEND1] >>
    (conj_tac >- metis_tac[]) >>
    (conj_tac >- metis_tac[]) >>
    disj2_tac >> qexistsl_tac [`r`, `rbb`] >>
    simp[EL_APPEND1] >> metis_tac[LESS_TRANS, EL_APPEND1]) >>
  metis_tac[dse_entry_dead_snoc]
QED

val dse_pair_kept_ok_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\
    inst.inst_opcode <> INVOKE /\ inst.inst_id NOTIN dead_ids /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    step_inst_base inst s = OK s' /\
    dse_reads_none Fr inst s /\
    taint_below_free Fr tg tn /\ dse_free_fresh fn dead_ids h s P Fr /\
    (!e. MEM e P' ==> MEM e P) /\
    (!loc a n i. MEM (loc,(a,n)) P /\ ~MEM (loc,(a,n)) P' /\
       a <= i /\ i < a + n ==> i IN range_bytes (step_writes inst s s')) /\
    Fr' = (Fr DIFF range_bytes (step_writes inst s s')) DIFF
          (step_taint inst s s' tn).t_mem /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
    ?t'. step_inst_base inst t = OK t' /\
         taint_agree (ctx_has_dalloca C) D Fr' (step_taint inst s s' tn) s' t' /\
         taint_below_free Fr' (step_taint inst t t' tg) (step_taint inst s s' tn) /\
         dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr'``

Theorem dse_pair_kept_ok[local]:
    ^dse_pair_kept_ok_statement
Proof
  strip_tac >>
  drule_then assume_tac frame_history_active >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `fn_inst_wf fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `inst_wf inst` by (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [terminates_def]
      (Q.INST [`r` |-> `OK s'`] dse_pair_kept_base)) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs` (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `inst.inst_opcode <> DRET` by
    (strip_tac >> fs[ptr_discipline_of_run_ok, EVERY_MEM] >>
     rename1 `!f. MEM f C.ctx_functions ==> o2_ptr_ok ptrs f /\ o2_ptr_ok ptrs (reachable_fn f)` >>
     `o2_ptr_ok ptrs fn` by metis_tac[] >>
     fs[o2_ptr_ok_def] >> res_tac >> fs[]) >>
  qexists_tac `t'` >> asm_rewrite_tac[] >>
  conj_tac
  >- (
    Cases_on `MEM inst.inst_opcode
      [MSTORE; ISTORE; MSTORE8; CALLDATACOPY; CODECOPY; DLOADBYTES;
       RETURNDATACOPY; EXTCODECOPY]`
    >- (drule_all_then strip_assume_tac dse_pair_kept_store_copy >> gvs[]) >>
    Cases_on `inst.inst_opcode = MCOPY`
    >- (drule_all_then strip_assume_tac dse_pair_kept_mcopy >> gvs[]) >>
    Cases_on `MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL]`
    >- (qpat_x_assum `Fr' = _` SUBST_ALL_TAC >>
        mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`, `fn` |-> `fn:ir_function`]
          (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_pair_kept_call)) >>
        asm_rewrite_tac[]) >>
    `step_writes inst s s' = []` by
      (qpat_x_assum `~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL]` mp_tac >>
       qpat_x_assum `inst.inst_opcode <> MCOPY` mp_tac >>
       qpat_x_assum `~MEM inst.inst_opcode (MSTORE::_)` mp_tac >>
       qpat_x_assum `inst.inst_opcode <> DRET` mp_tac >>
       POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `inst.inst_opcode` >>
       simp[step_writes_def, source_memory_write_ranges_def]) >>
    qpat_x_assum `Fr' = _` SUBST_ALL_TAC >>
    simp[range_bytes_def] >>
    qabbrev_tac `post = step_taint inst s s' tn` >>
    `Fr UNION post.t_mem = (Fr DIFF post.t_mem) UNION post.t_mem` by
      pred_setLib.SET_TAC[] >>
    mp_tac (Q.INST [`X` |-> `Fr`, `Y` |-> `Fr DIFF post.t_mem`,
                     `tn` |-> `post`, `M` |-> `post.t_mem`,
                     `dyn` |-> `ctx_has_dalloca C`,
                     `s` |-> `s'`, `t` |-> `t'`] dse_taint_agree_mask_union) >>
    disch_then (fn th =>
      qpat_x_assum `Fr UNION post.t_mem = _` (mp_tac o MATCH_MP th)) >>
    simp[]) >>
  mp_tac (Q.INST [`tn'` |-> `tg`] dse_pair_kept_step_free) >>
  asm_rewrite_tac[]
QED

Theorem dse_skipped_write_expansion[local]:
  is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
  effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
  step_inst_base inst s = OK s' ==>
  ?a bytes. s' = write_memory_with_expansion a bytes s /\
    step_writes inst s s' = [(a,LENGTH bytes)]
Proof
  strip_tac >>
  `!a w. mstore8 a w s = write_memory_with_expansion a [w2w w] s` by
    simp[mstore8_def, write_memory_with_expansion_def] >>
  drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs(), mcopy_def,
      venomMemPropsTheory.mstore_eq_write_mem, step_writes_def,
      source_memory_write_ranges_def, fixed_source_write_range_def,
      sized_source_write_range_def, byteTheory.LENGTH_word_to_bytes,
      LENGTH_TAKE_EQ, MIN_DEF] >>
  irule_at Any EQ_REFL >>
  simp[byteTheory.LENGTH_word_to_bytes, venomLayoutTheory.dimindex_256, LENGTH_TAKE_EQ]
QED

val dse_pair_skipped_store_agreement_statement =
  ``is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ step_inst_base inst s = OK s' /\
    taint_agree dyn D Fr tn s t /\
    Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem ==>
    step_inst_base (mk_nop_inst inst) t = OK t /\
    step_taint (mk_nop_inst inst) t t tg = tg /\
    taint_agree dyn D Fr' (step_taint inst s s' tn) s' t``

Theorem dse_pair_skipped_store_agreement[local]:
    ^dse_pair_skipped_store_agreement_statement
Proof
  strip_tac >>
  `step_inst_base (mk_nop_inst inst) t = OK t` by simp[passSharedDefsTheory.mk_nop_inst_def, step_inst_base_opcode_eqs] >>
  `step_taint (mk_nop_inst inst) t t tg = tg` by
    (simp[passSharedDefsTheory.mk_nop_inst_def, step_taint_def, mem_taint_def,
          step_writes_def, source_memory_write_ranges_def, new_site_bytes_def,
          range_bytes_def, FLOOKUP_DEF, written_taint_def, set_var_taint_def, DRESTRICT_UNIV,
          adopt_reset_def, store_taint_def, imm_taint_def, taint_component_equality] >>
     pred_setLib.SET_TAC[]) >>
  asm_rewrite_tac[] >>
  drule_all_then strip_assume_tac dse_skipped_write_expansion >>
  `step_taint inst s s' tn = tn with t_mem := mem_taint tn inst s s'` by
    (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     gvs[inst_wf_def, step_taint_def, set_var_taint_def, DRESTRICT_UNIV,
         adopt_reset_def, store_taint_def, imm_taint_def, taint_component_equality]) >>
  qabbrev_tac `mask = Fr UNION range_bytes (step_writes inst s s')` >>
  `taint_agree dyn D mask tn s t` by
    (irule taint_agree_hidden_mono >> qexists_tac `Fr` >>
     simp[Abbr `mask`] >> pred_setLib.SET_TAC[]) >>
  `taint_agree dyn D mask (step_taint inst s s' tn) s' t` by
    (mp_tac (Q.INST [`X` |-> `mask`, `M` |-> `mem_taint tn inst s s'`,
                      `ms` |-> `s'.vs_memory`, `mt` |-> `t.vs_memory`]
       taint_agree_memory_update) >>
     asm_rewrite_tac[] >> impl_tac
     >- (gen_tac >> strip_tac >>
         `i NOTIN Fr /\ i NOTIN range_bytes (step_writes inst s s')` by
           fs[Abbr `mask`] >>
         `i NOTIN tn.t_mem` by (fs[mem_taint_def] >> metis_tac[]) >>
         `~(a <= i /\ i < a + LENGTH bytes)` by
           (qpat_x_assum `i NOTIN range_bytes _` mp_tac >>
            simp[range_bytes_def, ADD_COMM]) >>
         fs[regularCallEmitSimTheory.read_byte_write_memory_with_expansion] >>
         metis_tac[taint_agree_memory]) >>
     simp[write_memory_with_expansion_def]) >>
  qabbrev_tac `post = step_taint inst s s' tn` >>
  `mask UNION post.t_mem = Fr' UNION post.t_mem` by
    (qpat_x_assum `Fr' = _` SUBST1_TAC >>
     simp[Abbr `mask`, Abbr `post`] >> pred_setLib.SET_TAC[]) >>
  mp_tac (Q.INST [`X` |-> `mask`, `Y` |-> `Fr'`,
                   `tn` |-> `post`, `M` |-> `post.t_mem`,
                   `s` |-> `s'`] dse_taint_agree_mask_union) >>
  disch_then (fn th =>
    qpat_x_assum `mask UNION post.t_mem = _` (mp_tac o MATCH_MP th)) >>
  simp[]
QED

val dse_pending_hist_discharge_arm_a_statement =
  ``frame_history vs C stk PG G tn fn next t hs (h ++ [(next,t)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\ LAST h = (inst,s) /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    (!loc b z j events. MEM (loc,(b,z)) P /\ 0 < z /\ j < LENGTH h /\
       is_memory_def_opcode AddrSp_Memory (FST (EL j h)).inst_opcode /\
       dse_latest_events fn h j events /\
       dse_region_matches_history h events loc (SND (EL j h)) b z /\
       (!aid k. dse_dynamic_root fn loc = SOME aid /\ j < k /\ k < LENGTH h ==>
          (FST (EL k h)).inst_id <> aid) /\
       dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst ==>
       a <= b /\ b + z <= a + n) /\
    P' = FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t P' /\
    EVERY (\(_,(_,z)). 0 < z) P'``

Theorem dse_pending_hist_discharge_arm_a[local]:
    ^dse_pending_hist_discharge_arm_a_statement
Proof
  strip_tac >>
  qpat_x_assum `P' = _` SUBST_ALL_TAC >>
  simp[dse_pending_hist_def, EVERY_MEM, MEM_FILTER] >>
  conj_tac
  >- (
    Q.X_GEN_TAC `entry` >> PairCases_on `entry` >> simp[] >>
    disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
    rename1 `MEM (loc,(b,z)) P` >>
    `0 < z` by
      (qpat_x_assum `EVERY _ P` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
    `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (loc,(b,z))` by
      (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ P`
         (drule_then ACCEPT_TAC o REWRITE_RULE [dse_pending_hist_def, EVERY_MEM])) >>
    mp_tac (Q.INST [`a` |-> `b`, `n` |-> `z`, `w` |-> `a`, `m` |-> `n`]
      dse_entry_dead_after_uncovered_write) >>
    asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_x_assum `EVERY _ P` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  simp[] >> metis_tac[]
QED

val dse_pair_skipped_dynamic_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G tn1 fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ inst.inst_id IN dead_ids /\
    MEM (a,n) (source_memory_write_ranges inst s) /\ 0 < n /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    dse_dynamic_root fn loc = SOME aid /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    step_inst_base inst s = OK s' /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    dse_free_fresh fn dead_ids h s P Fr /\ taint_below_free Fr tg tn /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    tn1 = step_taint inst s s' tn /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    s1.vs_current_bb = s.vs_current_bb /\
    P' = (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P /\
    Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
    EVERY (\(_,(_,z)). 0 < z) P' /\
    taint_below_free Fr' tg tn1 /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr' /\
    step_inst_base (mk_nop_inst inst) t = OK t /\
    step_taint (mk_nop_inst inst) t t tg = tg /\
    taint_agree (ctx_has_dalloca C) D Fr' tn1 s' t``

Theorem dse_pair_skipped_dynamic[local]:
    ^dse_pair_skipped_dynamic_statement
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (assume_tac o MATCH_MP frame_history_erasure) >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def,
       EVERY_MEM] >>
  `s1.vs_inst_idx = SUC s.vs_inst_idx` by simp[] >>
  drule_all_then strip_assume_tac dse_candidate_dynamic_insert >>
  drule_all_then assume_tac is_memory_def_opcode_memory_effects_in_space >>
  `step_writes inst s s' = [(a,n)]` by metis_tac[dse_candidate_write_span] >>
  `source_memory_write_ranges inst s = [(a,n)]` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     qpat_x_assum `step_writes inst s s' = _` mp_tac >> simp[step_writes_def]) >>
  `~in_revert_forward fn s` by
    (qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
       (assume_tac o MATCH_MP frame_history_active) >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
     fs[in_revert_forward_def] >> strip_tac >> gvs[] >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  `access_ok lo G fn inst s` by
    (`frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
       (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
        drule frame_reachable_while_not_decode_stop >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
     fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`tg` |-> `tg`, `dyn` |-> `ctx_has_dalloca C`] dse_pair_skipped_store_agreement) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`tg` |-> `tg`] dse_pair_skipped_store_free) >>
  impl_tac >-
    (simp[GSYM NOT_ZERO_LT_ZERO] >>
     `loc.ml_alloca = SOME (Allocation aid)` by
       (qpat_assum `dse_dynamic_root fn loc = SOME aid` mp_tac >>
        simp_tac (srw_ss()) [dse_dynamic_root_def, AllCaseEqs()] >>
        strip_tac >> Cases_on `a'` >> gvs[]) >>
     mp_tac (Q.INST [`loc` |-> `loc`, `aid` |-> `aid`, `inst` |-> `inst`,
       `s` |-> `s`, `fn` |-> `fn`, `a` |-> `a`, `n` |-> `n`]
       dse_candidate_allocated_address) >> simp[]) >>
  strip_tac >>
  qabbrev_tac `kept = FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P` >>
  mp_tac (Q.INST [`next` |-> `inst1`, `t` |-> `s1`, `P'` |-> `kept`,
                   `tn` |-> `tn1`] dse_pending_hist_discharge_arm_a) >>
  impl_tac
  >- (simp[Abbr `kept`] >>
      qx_genl_tac [`oldloc`, `b`, `z`, `j`, `saved_events`] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` by
        (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ P`
           (drule_then ACCEPT_TAC o REWRITE_RULE [dse_pending_hist_def, EVERY_MEM])) >>
      `oldloc.ml_size <> SOME 0` by
        (qpat_assum `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` (mp_tac o REWRITE_RULE [dse_entry_dead_def]) >>
         metis_tac[NOT_ZERO_LT_ZERO]) >>
      `completely_contains loc oldloc` by metis_tac[dse_inst_clobbers_def] >>
      `loc.ml_alloca = SOME (Allocation aid)` by
        (qpat_x_assum `dse_dynamic_root fn loc = SOME aid` mp_tac >>
         Cases_on `loc.ml_alloca` >> simp[dse_dynamic_root_def] >>
         rename1 `loc.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
         simp[AllCaseEqs()]) >>
      `oldloc.ml_alloca = SOME (Allocation aid)` by
        (qpat_x_assum `completely_contains loc oldloc` mp_tac >>
         asm_simp_tac bool_ss [completely_contains_def, optionTheory.NOT_NONE_SOME] >>
         metis_tac[]) >>
      `dse_dynamic_root fn oldloc = SOME aid` by metis_tac[dse_dynamic_root_def] >>
      `!m. oldloc.ml_size = SOME m ==> z = m` by
        (qpat_assum `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` (mp_tac o REWRITE_RULE [dse_entry_dead_def]) >>
         metis_tac[]) >>
      `!k. j < k /\ k < LENGTH h ==> (FST (EL k h)).inst_id <> aid` by metis_tac[] >>
      mp_tac (Q.INST [`loc` |-> `oldloc`, `a` |-> `b`, `n` |-> `z`,
                       `events` |-> `saved_events`, `post` |-> `s'`]
        dse_arm_a_dynamic_clobber) >>
      simp[] >> metis_tac[]) >>
  strip_tac >>
  `P' = (loc,(a,n))::kept` by simp[Abbr `kept`] >>
  gvs[dse_pending_hist_def, Abbr `kept`]
QED

val dse_pair_skipped_empty_statement =
  ``frame_history vs C stk PG G tn1 fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ h <> [] /\ LAST h = (inst,s) /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ MEM (a,0) (source_memory_write_ranges inst s) /\
    step_inst_base inst s = OK s' /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    dse_free_fresh fn dead_ids h s P Fr /\ taint_agree dyn D Fr tn s t /\
    tn1 = step_taint inst s s' tn /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
    tn1 = tn /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P Fr /\
    step_inst_base (mk_nop_inst inst) t = OK t /\
    step_taint (mk_nop_inst inst) t t tg = tg /\
    taint_agree dyn D Fr tn1 s' t``

Theorem dse_pair_skipped_empty[local]:
    ^dse_pair_skipped_empty_statement
Proof
  strip_tac >>
  drule_all_then assume_tac is_memory_def_opcode_memory_effects_in_space >>
  `step_writes inst s s' = [(a,0)]` by metis_tac[dse_candidate_write_span] >>
  `range_bytes (step_writes inst s s') = {}` by simp[range_bytes_def] >>
  `s'.vs_allocas = s.vs_allocas` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     qspecl_then [`inst`, `s`, `s'`] mp_tac
       venomMemPropsTheory.step_inst_base_preserves_allocas >> simp[]) >>
  `s'.vs_fmp = s.vs_fmp` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     mp_tac (SPEC_ALL step_inst_base_OK_fmp_frame) >> simp[]) >>
  `new_site_bytes s s' = {}` by (simp[new_site_bytes_def] >> pred_setLib.SET_TAC[FLOOKUP_DEF]) >>
  `written_taint tn inst s = {}` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     qpat_x_assum `MEM (a,0) _` mp_tac >>
     simp[source_memory_write_ranges_def] >>
     rpt (CASE_TAC >> simp[fixed_source_write_range_def, sized_source_write_range_def,
                           written_taint_def])) >>
  `step_taint inst s s' tn = tn` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     fs[step_taint_def, set_var_taint_def, DRESTRICT_UNIV, inst_wf_def,
        store_taint_def, adopt_reset_def, imm_taint_def, mem_taint_def,
        taint_component_equality]) >>
  `step_inst_base (mk_nop_inst inst) t = OK t /\
    step_taint (mk_nop_inst inst) t t tg = tg /\
    taint_agree dyn D (Fr DIFF tn.t_mem) tn s' t` by
    (mp_tac (Q.INST [`Fr'` |-> `Fr DIFF tn.t_mem`]
      dse_pair_skipped_store_agreement) >>
     asm_rewrite_tac[UNION_EMPTY]) >>
  `taint_agree dyn D Fr tn s' t` by
    (irule taint_agree_hidden_mono >>
     qexists_tac `Fr DIFF tn.t_mem` >> asm_rewrite_tac[DIFF_SUBSET]) >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (
    simp[dse_pending_hist_def, EVERY_MEM] >>
    Q.X_GEN_TAC `entry` >> PairCases_on `entry` >> simp[] >>
    strip_tac >> rename1 `MEM (oldloc,(b,z)) P` >>
    `0 < z` by
      (qpat_x_assum `EVERY _ P` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
    `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` by
      (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ P`
         (drule_then ACCEPT_TAC o REWRITE_RULE [dse_pending_hist_def, EVERY_MEM])) >>
    `oldloc.ml_size <> SOME 0` by
      (qpat_assum `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` (mp_tac o REWRITE_RULE [dse_entry_dead_def]) >>
       metis_tac[NOT_ZERO_LT_ZERO]) >>
    `~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory oldloc inst` by
      (qabbrev_tac `outer = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory` >>
       `!m. outer.ml_size = SOME m ==> m = 0` by metis_tac[dse_candidate_write_span, Abbr `outer`] >>
       simp[dse_inst_clobbers_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
              (ASSUME ``Abbrev (outer = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory)``))] >>
       simp[completely_contains_def] >>
       Cases_on `oldloc.ml_size` >> Cases_on `outer.ml_size` >> fs[] >>
       rpt strip_tac >> decide_tac) >>
    mp_tac (Q.INST [`a` |-> `b`, `n` |-> `z`, `loc` |-> `oldloc`,
                     `next` |-> `inst1`, `t` |-> `s1`, `tn` |-> `tn1`] dse_entry_dead_snoc) >>
    asm_rewrite_tac[]) >>
  `s1.vs_allocas = s.vs_allocas` by simp[] >>
  `dse_site_run s1 (inst,s) = NONE` by
    (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
     simp[dyn_alloc_site_def]) >>
  mp_tac (Q.INST [`Wr` |-> `{} : num set`, `Tm` |-> `{} : num set`, `P'` |-> `P`] dse_free_fresh_step) >>
  simp[] >> metis_tac[]
QED

val dse_history_static_cache_statement =
  ``!vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    (!i u aid site. MEM (i,u) h /\ FLOOKUP u.vs_allocas aid = SOME site ==>
       FLOOKUP s.vs_allocas aid = SOME site) /\
    LIST_REL (\f fh. !i u aid site.
      MEM (i,u) fh /\ FLOOKUP u.vs_allocas aid = SOME site ==>
      FLOOKUP f.cf_state.vs_allocas aid = SOME site) stk hs``

val dse_history_tracked_static_statement =
  ``!vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions ==>
    !f H u. (f = fn /\ H = G /\ u = s \/
      ?frame. MEM frame stk /\ f = frame.cf_fn /\
        H = frame.cf_prov /\ u = frame.cf_state) ==>
    wf_ssa f ==> !v w aid off visited.
      lookup_var v u = SOME w /\
      bp_get_ptrs (bp_analyze (cfg_analyze f) f) v = [Ptr (Allocation aid) off] /\
      ~allocation_is_dynamic (dfg_build_function f) (Allocation aid) /\
      ~bp_may_include_untracked_root (dfg_build_function f)
        (bp_analyze (cfg_analyze f) f) visited v ==>
      ?b sz. FLOOKUP u.vs_allocas aid = SOME (b,sz) /\ FLOOKUP H v = SOME (b,sz) /\
        !k. off = SOME k ==> w = n2w (b + k)``

Theorem dse_history_static_cache[local]:
    ^dse_history_static_cache_statement
Proof
  ho_match_mp_tac frame_history_ind >>
  rpt conj_tac >> rpt gen_tac >> simp[MEM_APPEND] >> rpt strip_tac >> gvs[]
  >- metis_tac[frameOriginCacheTheory.step_inst_cache_preserved]
  >- (`inst.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      drule ptrDisciplineEmptyTaintTheory.enters_block_allocas >> strip_tac >>
      metis_tac[frameOriginCacheTheory.step_inst_cache_preserved])
  >- (drule frameOriginCacheTheory.return_bind_cache >> simp[] >> metis_tac[])
QED

Theorem dse_history_tracked_static:
    ^dse_history_tracked_static_statement
Proof
  ho_match_mp_tac frame_history_strongind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  simp[] >> rpt gen_tac >> strip_tac >> gvs[] >>
  rpt gen_tac >> strip_tac
  >- (
    `vs.vs_vars = FEMPTY` by
      fs[o1PassContractTheory.o1_run_state_ok_def,
         unitTransformDefsTheory.o1_initial_state_ok_def] >>
    fs[enters_block_def] >>
    drule basePtrProofsTheory.eval_phis_lookup_cases >>
    disch_then (qspec_then `v` mp_tac) >>
    gs[lookup_var_def])
  >- suspend "ordinary"
  >- (first_x_assum (qspecl_then [`frame.cf_fn`, `frame.cf_prov`, `frame.cf_state`] mp_tac) >>
      simp[] >> metis_tac[])
  >- suspend "block"
  >- (first_x_assum (qspecl_then [`frame.cf_fn`, `frame.cf_prov`, `frame.cf_state`] mp_tac) >>
      simp[] >> metis_tac[])
  >- (
    `cs.vs_vars = FEMPTY /\ cs.vs_prev_bb = NONE` by gvs[setup_callee_def, AllCaseEqs()] >>
    fs[enters_block_def] >>
    drule basePtrProofsTheory.eval_phis_lookup_cases >>
    simp[lookup_var_def])
  >- (first_x_assum (qspecl_then [`f`, `G`, `s`] mp_tac) >> simp[])
  >- (first_x_assum (qspecl_then [`frame.cf_fn`, `frame.cf_prov`, `frame.cf_state`] mp_tac) >>
      simp[] >> metis_tac[])
  >- suspend "return"
  >> (first_x_assum (qspecl_then [`frame.cf_fn`, `frame.cf_prov`, `frame.cf_state`] mp_tac) >>
      simp[] >> metis_tac[])
QED

Resume dse_history_tracked_static[ordinary]:
  rpt gen_tac >> strip_tac >>
  `lookup_var v s' = SOME w` by fs[lookup_var_def] >>
  rename1 `wf_ssa f` >>
  qpat_x_assum `!f' H u. _` (qspecl_then [`f`, `G`, `s`] mp_tac) >>
  simp[] >> disch_then assume_tac >>
  Cases_on `MEM v inst.inst_outputs`
  >- suspend "ordinary_write" >>
  `lookup_var v s = SOME w` by metis_tac[basePtrProofsTheory.step_inst_preserves_lookup] >>
  first_x_assum (qspecl_then [`v`, `w`, `aid`, `off`, `visited`] mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`b`, `sz`] >>
  simp[step_prov_def, o1FrameLockstepTheory.FLOOKUP_set_prov] >>
  metis_tac[frameOriginCacheTheory.step_inst_cache_preserved]
QED

Resume dse_history_tracked_static[return]:
  rpt gen_tac >> strip_tac >>
  `lookup_var v s' = SOME w` by fs[lookup_var_def] >>
  drule frame_history_local_structure_stack >> simp[] >> strip_tac >>
  `MEM f.cf_inst (fn_insts f.cf_fn)` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `~MEM v f.cf_inst.inst_outputs` by
    (strip_tac >> `ssa_form f.cf_fn` by fs[wf_ssa_def] >>
     drule_all bp_dfg_writer >> simp[]) >>
  `lookup_var v f.cf_state = SOME w` by
    (`lookup_var v s' = lookup_var v
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end))` by
       metis_tac[tailMergeStepTheory.bind_outputs_lookup_outside] >>
     Cases_on `ret.iret_adopt_fmp` >>
     fs[lookup_var_def, adopt_return_fmp_def, merge_callee_state_def]) >>
  drule frameOriginCacheTheory.return_bind_cache >> simp[] >> strip_tac >>
  qpat_x_assum `!f' H u. _`
    (qspecl_then [`f.cf_fn`, `f.cf_prov`, `f.cf_state`] mp_tac) >>
  simp[FLOOKUP_DRESTRICT] >> strip_tac >> metis_tac[]
QED

Resume dse_history_tracked_static[ordinary_write]:
  `MEM f C.ctx_functions` by
    metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
  `wf_function f /\ fn_inst_wf f /\ o2_ptr_ok ptrs f /\ EVERY wf_function C.ctx_functions` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  pop_assum strip_assume_tac >>
  `ssa_form f` by fs[wf_ssa_def] >>
  `fn_reachable f s.vs_current_bb` by metis_tac[bp_frame_history_cfg_label] >>
  `?bb. MEM bb f.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `MEM inst (fn_insts f) /\ inst_wf inst` by
    metis_tac[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM, fn_inst_wf_def] >>
  pop_assum strip_assume_tac >>
  `MEM inst (bp_scan_insts f (cfg_analyze f).cfg_dfs_pre)` by
    metis_tac[bp_scan_reachable_instruction] >>
  drule_all bp_dfg_writer >> disch_then (CONJUNCTS_THEN assume_tac) >>
  `step_inst_base inst s = OK s'` by metis_tac[step_inst_non_invoke] >>
  `inst.inst_opcode <> PHI` by (strip_tac >> fs[step_inst_base_opcode_eqs]) >>
  `inst.inst_opcode <> BUMP` by metis_tac[o2_ptr_ok_def] >>
  `inst.inst_outputs = [v]` by
    (qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp_tac std_ss [MEM] >>
     strip_tac >> gvs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  Cases_on `MEM inst.inst_opcode [ALLOCA; DALLOCA]`
  >- (
    mp_tac (Q.INST [`fn` |-> `f`, `bp` |-> `bp_analyze (cfg_analyze f) f`]
      bp_tracked_dalloca_and_assign) >> asm_rewrite_tac[] >> strip_tac >>
    `inst.inst_id = aid /\ off = SOME 0` by fs[] >>
    `inst.inst_opcode = ALLOCA` by
      (Cases_on `inst.inst_opcode = ALLOCA` >> fs[] >>
       drule dfgCorrectnessProofTheory.dfg_build_function_ids_complete >>
       disch_then (qx_choose_then `root` assume_tac) >>
       drule dfgCorrectnessProofTheory.dfg_build_function_ids_sound >> strip_tac >>
       `root = inst` by metis_tac[venomInstIdsPropsTheory.fn_inst_ids_distinct_inj, wf_function_def, mmDfgProofsTheory.function_ids_key] >>
       gvs[allocation_is_dynamic_def]) >>
    `?size. inst.inst_operands = [Lit size]` by fs[inst_wf_def] >>
    pop_assum strip_assume_tac >>
    gvs[step_inst_base_opcode_eqs, eval_operand_def, exec_alloca_def, AllCaseEqs(),
        update_var_def, lookup_var_def,
        step_prov_def, out_prov_def, o1FrameLockstepTheory.FLOOKUP_set_prov, FLOOKUP_UPDATE])
  >> Cases_on `inst.inst_opcode = ASSIGN`
  >- (
    mp_tac (Q.INST [`fn` |-> `f`, `bp` |-> `bp_analyze (cfg_analyze f) f`]
      bp_tracked_dalloca_and_assign) >> asm_rewrite_tac[] >> strip_tac >>
    rename1 `inst.inst_operands = [Var src]` >>
    `lookup_var src s = SOME w` by
      (gvs[step_inst_base_opcode_eqs, eval_operand_def, lookup_var_def, update_var_def,
           AllCaseEqs(), FLOOKUP_UPDATE]) >>
    qpat_x_assum `!v w aid off visited. _`
      (qspecl_then [`src`, `w`, `aid`, `off`, `v::visited`] mp_tac) >>
    simp[] >> strip_tac >>
    qexistsl_tac [`b`, `sz`] >>
    simp[step_prov_def, out_prov_def, first_prov_def, op_prov_def, o1FrameLockstepTheory.FLOOKUP_set_prov] >>
    metis_tac[frameOriginCacheTheory.step_inst_cache_preserved]) >>
  `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB` by (fs[] >> metis_tac[]) >>
  `bp_inst_output inst = SOME v` by simp[bp_inst_output_def, inst_output_def] >>
  `bp_write inst (bp_analyze (cfg_analyze f) f)
    [Ptr (Allocation aid) off]` by metis_tac[bp_tracked_affine_write, NOT_CONS_NIL] >>
  `bp_write inst (bp_analyze (cfg_analyze f) f)
    (bp_get_ptrs (bp_analyze (cfg_analyze f) f) v)` by simp[] >>
  mp_tac (Q.INST [`dfg` |-> `dfg_build_function f`, `bp` |-> `bp_analyze (cfg_analyze f) f`]
    bp_tracked_affine_source) >> asm_rewrite_tac[] >> strip_tac >>
  `?lhs rhs. inst.inst_operands = [lhs;rhs]` by
    fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  pop_assum strip_assume_tac >>
  `op_prov G lhs = NONE \/ op_prov G rhs = NONE` by
    metis_tac[o2_frame_affine_provenance_exclusions, frame_history_erasure] >>
  `?x. lookup_var src s = SOME x` by
    (qpat_x_assum `MEM (Var src) inst.inst_operands` mp_tac >>
     simp[] >> strip_tac >>
     qpat_x_assum `step_inst_base inst s = OK s'` mp_tac >>
     Cases_on `lookup_var src s` >> simp[] >>
     stepInstBaseLib.with_opcode_clause (fn clauses => simp clauses) >>
     qpat_x_assum `Var src = _` (SUBST_ALL_TAC o SYM) >>
     `eval_operand (Var src) s = NONE` by simp[eval_operand_def] >>
     qpat_x_assum `inst.inst_operands = _` (fn eq =>
       PURE_ONCE_REWRITE_TAC [exec_pure2_def] >> PURE_REWRITE_TAC [eq]) >>
     qpat_x_assum `eval_operand (Var src) s = NONE` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[] >> rpt CASE_TAC >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `!v w aid off visited. _`
    (qspecl_then [`src`, `x`, `aid`, `src_off`, `v::visited`] mp_tac) >>
  simp[] >> strip_tac >>
  `!src' src_off'. MEM (Var src') inst.inst_operands /\
    bp_get_ptrs (bp_analyze (cfg_analyze f) f) src' = [Ptr (Allocation aid) src_off'] ==>
    FLOOKUP G src' = SOME (b,sz) /\
    (!k. src_off' = SOME k ==> lookup_var src' s = SOME (n2w (b + k)))` by
    (rpt strip_tac >> `src' = src` by metis_tac[] >> gvs[]) >>
  mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze f) f`, `t` |-> `s'`]
    bp_affine_write_preserves_region) >> asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`b`, `sz`] >>
  metis_tac[frameOriginCacheTheory.step_inst_cache_preserved, optionTheory.SOME_11]
QED

Resume dse_history_tracked_static[block]:
  rpt gen_tac >> strip_tac >>
  rename1 `enters_block f post t` >>
  `MEM f C.ctx_functions` by
    metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
  `wf_function f /\ fn_inst_wf f /\ o2_ptr_ok ptrs f /\ EVERY wf_function C.ctx_functions` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  pop_assum strip_assume_tac >>
  `ssa_form f` by fs[wf_ssa_def] >>
  drule_all frameCfgBoundaryTheory.active_terminator_cfg_transition >> strip_tac >>
  drule frameCfgBoundaryTheory.enters_block_control_labels >> strip_tac >>
  `post.vs_prev_bb = SOME s.vs_current_bb` by metis_tac[] >>
  `fn_reachable f t.vs_current_bb` by
    metis_tac[bp_frame_history_cfg_label, fn_reachable_step] >>
  `!src. lookup_var src post = lookup_var src s` by
    metis_tac[venomExecProofsTheory.step_terminator_preserves_vars] >>
  `inst.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  `t.vs_allocas = post.vs_allocas` by metis_tac[ptrDisciplineEmptyTaintTheory.enters_block_allocas] >>
  qpat_x_assum `!f' H u. _` (qspecl_then [`f`, `G`, `s`] mp_tac) >>
  simp[] >> disch_then assume_tac >>
  Cases_on `?bb phi. lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
    MEM phi (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) /\
    MEM v phi.inst_outputs`
  >- suspend "phi" >>
  `FLOOKUP (entry_prov f post G) v = FLOOKUP G v /\ lookup_var v t = lookup_var v post` by
    metis_tac[bp_entered_phi_lookup_frame] >>
  pop_assum strip_assume_tac >>
  `lookup_var v s = SOME w` by metis_tac[] >>
  qpat_x_assum `!v w aid off visited. _`
    (qspecl_then [`v`, `w`, `aid`, `off`, `visited`] mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`b`, `sz`] >>
  metis_tac[frameOriginCacheTheory.step_inst_cache_preserved]
QED

Resume dse_history_tracked_static[phi]:
  pop_assum strip_assume_tac >>
  `MEM bb f.fn_blocks /\ bb.bb_label = t.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  pop_assum strip_assume_tac >>
  `MEM phi bb.bb_instructions` by metis_tac[MEM_TAKE] >>
  `phi.inst_opcode = PHI` by
    (qpat_x_assum `MEM phi (TAKE _ _)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     `n < phi_prefix_length bb.bb_instructions` by fs[LENGTH_TAKE, phi_prefix_length_le] >>
     `phi = EL n bb.bb_instructions` by fs[EL_TAKE] >>
     metis_tac[phi_prefix_length_el_phi]) >>
  `MEM phi (fn_insts f)` by metis_tac[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
  `inst_wf phi` by metis_tac[fn_inst_wf_def] >>
  `phi.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf phi` mp_tac >>
     qpat_x_assum `phi.inst_opcode = PHI` mp_tac >>
     qpat_x_assum `MEM v phi.inst_outputs` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `phi.inst_outputs` >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> rw[] >> fs[]) >>
  `dfg_get_def (dfg_build_function f) v = SOME phi` by metis_tac[bp_dfg_writer] >>
  `2 * LENGTH (phi_pairs phi.inst_operands) = LENGTH phi.inst_operands` by
    (qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
     simp[Once bp_may_include_untracked_root_def]) >>
  `ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) bb.bb_instructions))` by
    metis_tac[ssa_form_def, fn_insts_def, venomFnInstsProofsTheory.ssa_block_outputs_all_distinct] >>
  `lookup_block post.vs_current_bb f.fn_blocks = SOME bb` by metis_tac[] >>
  `?src. resolve_phi s.vs_current_bb phi.inst_operands = SOME (Var src)` by
    (`eval_one_phi post phi <> NONE` suffices_by
       (Cases_on `resolve_phi s.vs_current_bb phi.inst_operands` >>
        simp[eval_one_phi_def] >>
        drule_all resolve_tracked_phi_var >> metis_tac[]) >>
     `?p. eval_phis post bb.bb_instructions = OK p` by
       (qpat_assum `enters_block _ _ _` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
        metis_tac[optionTheory.SOME_11]) >>
     pop_assum strip_assume_tac >>
     `MEM v phi.inst_outputs` by simp[] >>
     drule_all venomExecPropsTheory.eval_phis_lookup_output >> strip_tac >> simp[]) >>
  pop_assum strip_assume_tac >>
  `fn_reachable f bb.bb_label` by metis_tac[] >>
  `MEM phi (bp_scan_insts f (cfg_analyze f).cfg_dfs_pre)` by
    metis_tac[bp_scan_reachable_instruction] >>
  `inst_output phi = SOME v` by simp[inst_output_def] >>
  `MEM src (MAP SND (phi_pairs phi.inst_operands))` by
    (drule frameOriginHistoryCompletedWritesTheory.resolve_phi_var_pair >>
     simp[MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  mp_tac (Q.INST [`fn` |-> `f`, `dfg` |-> `dfg_build_function f`,
    `bp` |-> `bp_analyze (cfg_analyze f) f`, `cfg` |-> `cfg_analyze f`] bp_tracked_phi_source) >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_all bp_entered_phi_lookup_selected >> strip_tac >>
  `lookup_var src s = SOME w` by metis_tac[] >>
  qpat_x_assum `!v w aid off visited. _`
    (qspecl_then [`src`, `w`, `aid`, `src_off`, `v::visited`] mp_tac) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`b`, `sz`] >>
  metis_tac[frameOriginCacheTheory.step_inst_cache_preserved]
QED

Finalise dse_history_tracked_static

val dse_candidate_static_insert_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G tn1 fn next t hs (h ++ [(next,t)]) /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    inst.inst_id IN dead_ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    MEM (a,n) (source_memory_write_ranges inst s) /\ 0 < n /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    loc.ml_alloca = SOME (Allocation aid) /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx ==>
    ?events. dse_latest_events fn h (PRE (LENGTH h)) events /\
      dse_region_matches_history h events loc s a n /\
      dse_entry_dead (cfg_analyze fn) bp dead_ids fn (h ++ [(next,t)]) t
        (loc,(a,n))``

Theorem dse_candidate_static_insert[local]:
    ^dse_candidate_static_insert_statement
Proof
  strip_tac >>
  drule_all_then assume_tac is_memory_def_opcode_memory_effects_in_space >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (assume_tac o MATCH_MP frame_history_erasure) >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  `loc = bp_get_write_location (dfg_build_function fn)
    (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory` by metis_tac[] >>
  drule_all_then strip_assume_tac dse_candidate_allocated_address >>
  `?ptrs. EVERY (o2_ptr_ok ptrs) C.ctx_functions` by
    (fs[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (mp_tac o MATCH_MP (Q.INST [`ptrs` |-> `ptrs`] dse_history_tracked_static)) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`fn`, `G`, `s`] mp_tac) >>
  simp[] >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `loc.ml_offset`, `[]`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  `~in_revert_forward fn s` by
    (qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
       (assume_tac o MATCH_MP frame_history_active) >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
     fs[in_revert_forward_def] >> strip_tac >> gvs[] >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  `access_ok lo G fn inst s` by
    (`frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
       (qpat_x_assum `inst.inst_opcode = MSTORE \/ _` strip_assume_tac >>
        drule frame_reachable_while_not_decode_stop >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
     fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `n <> 0` by decide_tac >>
  drule_all_then strip_assume_tac access_ok_write_site_bounds >>
  `b < dimword (:256)` by metis_tac[w2n_lt, LESS_EQ_LESS_TRANS] >>
  `!off. loc.ml_offset = SOME off ==> a = b + off` by
    (rpt strip_tac >>
     `ssa_form fn` by fs[wf_ssa_def] >>
     `MEM (Ptr (Allocation aid) (SOME off))
       (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by simp[] >>
     `off < dimword (:256)` by metis_tac[loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word] >>
     metis_tac[dse_mstore_address_nat]) >>
  `!m. loc.ml_size = SOME m ==> n = m` by metis_tac[dse_candidate_write_span] >>
  `PRE (LENGTH h) <= LENGTH h` by decide_tac >>
  drule_then (qspec_then `fn` strip_assume_tac) dse_latest_events_exists >>
  `events aid = NONE` by
    (qpat_x_assum `dse_latest_events _ _ _ _` (mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
     disch_then (qspec_then `aid` mp_tac) >>
     Cases_on `events aid` >> simp[]) >>
  `dse_region_matches_history h events loc s a n` by
    (ntac 2 (qpat_x_assum `loc = bp_get_write_location _ _ _ _` kall_tac) >>
     qpat_x_assum `a = w2n w` kall_tac >>
     simp[o2DseOneStoreTheory.dse_region_matches_history_def] >>
     conj_tac >- metis_tac[LESS_EQ_REFL] >>
     qexistsl_tac [`b`, `sz`] >>
     simp[o2DseOneStoreTheory.dse_root_region_def,
          basePtrProofsTheory.bp_root_base_def]) >>
  `IS_SOME loc.ml_alloca` by simp[] >>
  qexists_tac `events` >>
  mp_tac (Q.INST [`tn` |-> `tn1`] dse_entry_dead_insert_step) >>
  gvs[]
QED

val dse_arm_a_static_clobber_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    outer.ml_alloca = SOME (Allocation aid) /\
    outer = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst /\
    j < LENGTH h /\ dse_latest_events fn h j saved_events /\
    dse_latest_events fn h (PRE (LENGTH h)) events /\
    dse_region_matches_history h saved_events loc (SND (EL j h)) b z /\
    dse_region_matches_history h events outer s a n /\
    (!m. loc.ml_size = SOME m ==> z = m) /\
    (!m. outer.ml_size = SOME m ==> n = m) /\ 0 < z /\ 0 < n ==>
    a <= b /\ b + z <= a + n``

Theorem dse_arm_a_static_clobber[local]:
    ^dse_arm_a_static_clobber_statement
Proof
  strip_tac >>
  `completely_contains outer loc` by metis_tac[dse_inst_clobbers_def] >>
  qpat_x_assum `outer = bp_get_write_location _ _ _ _` kall_tac >>
  `loc.ml_size <> SOME 0` by metis_tac[NOT_ZERO_LT_ZERO] >>
  `saved_events aid = NONE` by
    (qpat_x_assum `dse_latest_events fn h j saved_events`
       (mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
     disch_then (qspec_then `aid` mp_tac) >>
     Cases_on `saved_events aid` >> simp[]) >>
  `events aid = NONE` by
    (qpat_x_assum `dse_latest_events fn h (PRE (LENGTH h)) events`
       (mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
     disch_then (qspec_then `aid` mp_tac) >>
     Cases_on `events aid` >> simp[]) >>
  fs[completely_contains_def] >>
  Cases_on `outer.ml_offset` >> Cases_on `loc.ml_offset` >>
  Cases_on `outer.ml_size` >> Cases_on `loc.ml_size` >> gvs[] >>
  gvs[o2DseOneStoreTheory.dse_region_matches_history_def,
      o2DseOneStoreTheory.dse_root_region_def,
      basePtrProofsTheory.bp_root_base_def] >>
  `MEM (FST (EL j h),SND (EL j h)) h` by simp[EL_MEM] >>
  drule_then strip_assume_tac dse_history_static_cache >>
  qpat_x_assum `!i u aid site. _` (drule_all_then assume_tac) >>
  gvs[] >> decide_tac
QED

val dse_pair_skipped_static_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G tn1 fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ inst.inst_id IN dead_ids /\
    MEM (a,n) (source_memory_write_ranges inst s) /\ 0 < n /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    loc.ml_alloca = SOME (Allocation aid) /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    step_inst_base inst s = OK s' /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    dse_free_fresh fn dead_ids h s P Fr /\ taint_below_free Fr tg tn /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    tn1 = step_taint inst s s' tn /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    s1.vs_current_bb = s.vs_current_bb /\
    P' = (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P /\
    Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
    EVERY (\(_,(_,z)). 0 < z) P' /\
    taint_below_free Fr' tg tn1 /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr' /\
    step_inst_base (mk_nop_inst inst) t = OK t /\
    step_taint (mk_nop_inst inst) t t tg = tg /\
    taint_agree (ctx_has_dalloca C) D Fr' tn1 s' t``

Theorem dse_pair_skipped_static[local]:
    ^dse_pair_skipped_static_statement
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (assume_tac o MATCH_MP frame_history_erasure) >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def,
       EVERY_MEM] >>
  `s1.vs_inst_idx = SUC s.vs_inst_idx` by simp[] >>
  drule_all_then strip_assume_tac dse_candidate_static_insert >>
  drule_all_then assume_tac is_memory_def_opcode_memory_effects_in_space >>
  mp_tac (Q.INST [`tg` |-> `tg`, `dyn` |-> `ctx_has_dalloca C`] dse_pair_skipped_store_agreement) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`tg` |-> `tg`] dse_pair_skipped_store_free) >>
  impl_tac >- simp[dse_dynamic_root_def, NOT_ZERO_LT_ZERO, GSYM NOT_ZERO_LT_ZERO] >>
  strip_tac >>
  qabbrev_tac `kept = FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P` >>
  mp_tac (Q.INST [`next` |-> `inst1`, `t` |-> `s1`, `P'` |-> `kept`,
                   `tn` |-> `tn1`] dse_pending_hist_discharge_arm_a) >>
  impl_tac
  >- (simp[Abbr `kept`] >>
      qx_genl_tac [`oldloc`, `b`, `z`, `j`, `saved_events`] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))` by
        (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ P`
           (drule_then ACCEPT_TAC o REWRITE_RULE [dse_pending_hist_def, EVERY_MEM])) >>
      `!m. oldloc.ml_size = SOME m ==> z = m` by
        (qpat_assum `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (oldloc,(b,z))`
          (mp_tac o REWRITE_RULE [dse_entry_dead_def]) >> metis_tac[]) >>
      `!m. loc.ml_size = SOME m ==> n = m` by metis_tac[dse_candidate_write_span] >>
      irule dse_arm_a_static_clobber >> metis_tac[]) >>
  strip_tac >>
  `P' = (loc,(a,n))::kept` by simp[Abbr `kept`] >>
  gvs[dse_pending_hist_def, Abbr `kept`]
QED

val dse_kept_write_size_range_statement =
  ``inst_write_size inst = SOME len /\ mem_write_ops inst = SOME ops /\
    eval_operand ops.iao_ofst s = SOME w /\ step_inst_base inst s = OK post ==>
    MEM (w2n w,len) (step_writes inst s post)``

val dse_arm_a_allocated_kept_clobber_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    j < LENGTH h /\ is_memory_def_opcode AddrSp_Memory (FST (EL j h)).inst_opcode /\
    loc.ml_alloca = SOME (Allocation aid) /\
    dse_latest_events fn h j events /\
    dse_region_matches_history h events loc (SND (EL j h)) a n /\ 0 < n /\
    (!k. dse_dynamic_root fn loc = SOME aid /\ j < k /\ k < LENGTH h ==>
         (FST (EL k h)).inst_id <> aid) /\
    (!m. loc.ml_size = SOME m ==> n = m) /\
    dse_inst_clobbers (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      AddrSp_Memory loc inst /\ step_inst_base inst s = OK post ==>
    ?off len. MEM (off,len) (step_writes inst s post) /\
              off <= a /\ a + n <= off + len``

val dse_arm_a_absolute_kept_clobber_statement =
  ``loc.ml_alloca = NONE /\ inst.inst_opcode <> DLOAD /\
    dse_inst_clobbers dfg bp AddrSp_Memory loc inst /\
    dse_region_matches_history h events loc saved a n /\ 0 < n /\
    (!m. loc.ml_size = SOME m ==> n = m) /\ step_inst_base inst s = OK post ==>
    ?off len. MEM (off,len) (step_writes inst s post) /\
              off <= a /\ a + n <= off + len``

Theorem dse_kept_write_size_range[local]:
    ^dse_kept_write_size_range_statement
Proof
  strip_tac >>
  drule_all_then strip_assume_tac ptr_successful_literal_write_ready >>
  `MEM (w2n w,len) (source_memory_write_ranges inst s)` by
    metis_tac[ptr_ready_literal_write_range] >>
  `~MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL]` by
    (strip_tac >> fs[MEM] >> gvs[inst_write_size_def, mem_write_ops_def, AllCaseEqs()]) >>
  fs[step_writes_def, MEM]
QED

Theorem dse_arm_a_allocated_kept_clobber:
    ^dse_arm_a_allocated_kept_clobber_statement
Proof
  strip_tac >>
  `loc.ml_size = SOME n /\ IS_SOME loc.ml_offset` by
    (qpat_x_assum `dse_inst_clobbers _ _ _ _ _` mp_tac >>
     simp[dse_inst_clobbers_def, completely_contains_def] >>
     Cases_on `loc.ml_size` >> gvs[] >> metis_tac[NOT_ZERO_LT_ZERO]) >>
  pop_assum strip_assume_tac >>
  Cases_on `loc.ml_offset` >> fs[] >>
  rename1 `loc.ml_offset = SOME k` >>
  drule_all_then strip_assume_tac dse_allocated_clobber_write_descriptor >>
  drule_all_then strip_assume_tac ptr_successful_literal_write_ready >>
  `MEM (Var v) inst.inst_operands /\ inst.inst_opcode <> PHI` by
    metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand, MEM] >>
  pop_assum strip_assume_tac >>
  `?w. lookup_var v s = SOME w` by
    (`IS_SOME (eval_operands inst.inst_operands s)` by simp[] >>
     pop_assum mp_tac >>
     simp[o1LowerDloadJointInternalEffectsTheory.ld_eval_operands_defined, EVERY_MEM] >>
     disch_then (qspec_then `Var v` mp_tac) >>
     Cases_on `lookup_var v s` >> simp[eval_operand_def]) >>
  pop_assum strip_assume_tac >>
  `?b. w = n2w (b + off) /\ b + off < dimword (:256) /\ a = b + k` by
    (Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation aid)`
     >- suspend "dynamic"
     >- suspend "static") >>
  pop_assum strip_assume_tac >>
  `eval_operand ops.iao_ofst s = SOME w` by simp[eval_operand_def] >>
  drule_all_then assume_tac dse_kept_write_size_range >>
  qexistsl_tac [`w2n w`, `len`] >>
  fs[LESS_MOD] >> decide_tac
QED

Resume dse_arm_a_allocated_kept_clobber[dynamic]:
  `dse_dynamic_root fn loc = SOME aid` by simp[dse_dynamic_root_def] >>
  `!k. j < k /\ k < LENGTH h ==> (FST (EL k h)).inst_id <> aid` by metis_tac[] >>
  drule_all_then strip_assume_tac dse_arm_a_latest_event >>
  mp_tac (Q.INST [`P` |-> `ptrs`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`,
    `dfg` |-> `dfg_build_function fn`] bp_latest_dalloca_provenance_at_tracked_use) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `SOME off`] mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `dse_region_matches_history h (K (SOME _)) _ _ _ _` mp_tac >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def,
       o2DseOneStoreTheory.dse_root_region_def,
       basePtrProofsTheory.bp_root_base_def] >>
  strip_tac >>
  `b = b'` by metis_tac[bp_dynamic_root_event_canonical_base, optionTheory.SOME_11] >>
  `dalloca_no_wrap root pre` by
    (`MEM (root,pre) h` by
       (qpat_x_assum `bp_dynamic_root_event h i aid b` (assume_tac o REWRITE_RULE
          [basePtrProofsTheory.bp_dynamic_root_event_def]) >>
        metis_tac[EL_MEM]) >>
     drule_all_then mp_tac frame_history_dalloca_no_wrap >> simp[]) >>
  `b = w2n pre.vs_fmp` by
    (qpat_x_assum `bp_dynamic_root_event h i aid b` mp_tac >>
     simp[basePtrProofsTheory.bp_dynamic_root_event_def] >> strip_tac >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs(), inst_output_def, lookup_var_def,
         update_var_def, FLOOKUP_UPDATE, n2w_11, LESS_MOD, w2n_lt]) >>
  qexists_tac `b` >>
  fs[unitTransformDefsTheory.dalloca_no_wrap_def] >> gvs[] >> decide_tac
QED

Resume dse_arm_a_allocated_kept_clobber[static]:
  `events aid = NONE` by
    (qpat_x_assum `dse_latest_events _ _ _ _` (mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
     disch_then (qspec_then `aid` mp_tac) >> Cases_on `events aid` >> simp[]) >>
  qpat_x_assum `dse_region_matches_history _ _ _ _ _ _` mp_tac >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def,
       o2DseOneStoreTheory.dse_root_region_def,
       basePtrProofsTheory.bp_root_base_def] >>
  strip_tac >>
  `MEM (FST (EL j h),SND (EL j h)) h` by simp[EL_MEM] >>
  drule_then strip_assume_tac dse_history_static_cache >>
  qpat_x_assum `!i u aid site. _` (drule_all_then assume_tac) >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (mp_tac o MATCH_MP (Q.INST [`ptrs` |-> `ptrs`] dse_history_tracked_static)) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`fn`, `G`, `s`] mp_tac) >>
  simp[] >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `SOME off`, `[]`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  drule_then assume_tac frame_history_erasure >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1PassContractTheory.o1_run_state_ok_def,
       unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule_all_then assume_tac ld_frame_reachable_current_alloca_inv >>
  rename1 `FLOOKUP s.vs_allocas aid = SOME (b,sz)` >>
  `b + sz <= s.vs_alloca_next` by
    (fs[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
     first_x_assum drule >> simp[]) >>
  `s.vs_alloca_next < dimword (:256)` by
    (`EVERY wf_function C.ctx_functions` by
       fs[o2PassContractTheory.o1_ctx_shape_at_def,
          o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[frameRawEndpointsTheory.frame_reachable_mem_inv, unitMemInvTheory.raw_mem_ok_def]) >>
  decide_tac
QED

Finalise dse_arm_a_allocated_kept_clobber[local]

Theorem dse_arm_a_absolute_kept_clobber[local]:
    ^dse_arm_a_absolute_kept_clobber_statement
Proof
  strip_tac >>
  `loc.ml_size <> SOME 0` by metis_tac[NOT_ZERO_LT_ZERO] >>
  `?ops w len k. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Lit w /\
     inst_write_size inst = SOME len /\ loc.ml_offset = SOME k /\
     loc.ml_size = SOME n /\ w2n w <= k /\ k + n <= w2n w + len` by
    (qpat_x_assum `dse_inst_clobbers _ _ _ _ _` mp_tac >>
     simp[dse_inst_clobbers_def, bp_get_write_location_def] >>
     Cases_on `loc.ml_offset` >> Cases_on `loc.ml_size` >>
     rpt IF_CASES_TAC >>
     gvs[completely_contains_def, ml_is_fixed_def, ml_empty_def, ml_undefined_def] >>
     Cases_on `mem_write_ops inst` >> simp[ml_undefined_def, ml_is_fixed_def, inst_write_size_def] >>
     rename1 `mem_write_ops inst = SOME ops` >>
     Cases_on `ops.iao_ofst` >>
     simp[bp_segment_from_ops_def, ml_undefined_def, ml_is_fixed_def] >>
     rpt strip_tac >> rpt (CASE_TAC >> gvs[]) >> gvs[] >> metis_tac[ADD_COMM]) >>
  pop_assum strip_assume_tac >>
  `a = k` by gvs[o2DseOneStoreTheory.dse_region_matches_history_def] >>
  `eval_operand ops.iao_ofst s = SOME w` by simp[eval_operand_def] >>
  drule_all_then assume_tac dse_kept_write_size_range >>
  qexistsl_tac [`w2n w`, `len`] >> simp[] >> decide_tac
QED

val dse_kept_pending_filter_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G1 tn1 fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    inst.inst_opcode <> DLOAD /\ step_inst_base inst s = OK post /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    P' = FILTER (\(_, (b,z)).
      ~EXISTS (\(a,n). a <= b /\ b + z <= a + n) (step_writes inst s post)) P ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
    EVERY (\(_,(_,z)). 0 < z) P' /\
    (!e. MEM e P' ==> MEM e P) /\
    (!loc a n i. MEM (loc,(a,n)) P /\ ~MEM (loc,(a,n)) P' /\
       a <= i /\ i < a + n ==> i IN range_bytes (step_writes inst s post))``

Theorem dse_kept_pending_filter[local]:
    ^dse_kept_pending_filter_statement
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `wf_function fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  qpat_x_assum `P' = _` SUBST_ALL_TAC >>
  simp[dse_pending_hist_def, EVERY_MEM, MEM_FILTER, EXISTS_MEM] >>
  conj_tac
  >- (
    Q.X_GEN_TAC `entry` >> PairCases_on `entry` >> simp[] >>
    disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
    rename1 `MEM (loc,(a,n)) P` >>
    `0 < n` by
      (qpat_x_assum `EVERY _ P` (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
    `dse_entry_dead (cfg_analyze fn) bp dead_ids fn h s (loc,(a,n))` by
      (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ P`
         (drule_then ACCEPT_TAC o REWRITE_RULE [dse_pending_hist_def, EVERY_MEM])) >>
    `!m. loc.ml_size = SOME m ==> n = m` by
      (qpat_assum `dse_entry_dead _ _ _ _ _ _ _`
         (mp_tac o REWRITE_RULE [dse_entry_dead_def]) >> simp[]) >>
    mp_tac (Q.INST [`w` |-> `a`, `m` |-> `0`, `next` |-> `inst1`, `t` |-> `s1`,
                     `G` |-> `G1`, `tn` |-> `tn1`]
                    dse_entry_dead_after_uncovered_write) >>
    impl_tac >- (
      asm_rewrite_tac[] >>
      conj_tac
      >- (
        qx_genl_tac [`j`, `events`] >>
        disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
        `?off len. MEM (off,len) (step_writes inst s post) /\
          off <= a /\ a + n <= off + len` by
          (Cases_on `loc.ml_alloca`
           >- metis_tac[dse_arm_a_absolute_kept_clobber] >>
           rename1 `loc.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
           rename1 `loc.ml_alloca = SOME (Allocation aid)` >>
           qpat_assum `!aid k. _` (assume_tac o Q.SPEC `aid`) >>
           drule_all_then ACCEPT_TAC dse_arm_a_allocated_kept_clobber) >>
        qpat_x_assum `!e. MEM e (step_writes _ _ _) ==> _` mp_tac >>
        simp[] >>
        qexists_tac `(off,len)` >> simp[]) >>
      decide_tac) >>
    simp[]) >>
  conj_tac
  >- (qpat_x_assum `EVERY _ P` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      simp[] >> metis_tac[]) >>
  simp[range_bytes_def] >>
  rpt strip_tac >> PairCases_on `e` >> gvs[] >>
  rename1 `MEM (off,len) (step_writes inst s post)` >>
  qexistsl_tac [`off`, `len`] >> simp[] >> decide_tac
QED

val dse_pair_kept_ok_filtered_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G1 (step_taint inst s s' tn)
      fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DLOAD /\ inst.inst_id NOTIN dead_ids /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ step_inst_base inst s = OK s' /\
    dse_reads_none Fr inst s /\ taint_below_free Fr tg tn /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    bp = bp_analyze (cfg_analyze fn) fn /\ EVERY (\(_,(_,z)). 0 < z) P /\
    dse_free_fresh fn dead_ids h s P Fr /\
    P' = FILTER (\(_, (b,z)).
      ~EXISTS (\(a,n). a <= b /\ b + z <= a + n) (step_writes inst s s')) P /\
    Fr' = (Fr DIFF range_bytes (step_writes inst s s')) DIFF
          (step_taint inst s s' tn).t_mem /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
    EVERY (\(_,(_,z)). 0 < z) P' /\
    ?t'. step_inst_base inst t = OK t' /\
         taint_agree (ctx_has_dalloca C) D Fr' (step_taint inst s s' tn) s' t' /\
         taint_below_free Fr' (step_taint inst t t' tg) (step_taint inst s s' tn) /\
         dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr'``

Theorem dse_pair_kept_ok_filtered[local]:
    ^dse_pair_kept_ok_filtered_statement
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `?ptrs. EVERY (o2_ptr_ok ptrs) C.ctx_functions` by
    (fs[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac dse_kept_pending_filter >>
  asm_rewrite_tac[] >>
  drule_all_then (qspec_then `inst1` mp_tac) dse_pair_kept_ok >> asm_rewrite_tac[]
QED

val dse_assign_resolution_statement =
  ``!is. EVERY (\i. i.inst_outputs <> [] ==> dse_inst ids sp i = i) is ==>
    (!op. resolve_block_assigns (MAP (dse_inst ids sp) is) op =
          resolve_block_assigns is op) /\
    (!p q. same_after_assigns (MAP (dse_inst ids sp) is) p q =
           same_after_assigns is p q)``

Theorem dse_assign_resolution[local]:
  ^dse_assign_resolution_statement
Proof
  Induct >> simp[resolve_block_assigns_def, same_after_assigns_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `dse_inst ids sp h = h` >>
  simp[resolve_block_assigns_def, same_after_assigns_def] >>
  `h.inst_outputs = []` by metis_tac[] >>
  `(dse_inst ids sp h).inst_outputs = []` by
    rw[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
  conj_tac
  >- (gen_tac >> Cases_on `op` >> simp[]) >>
  rpt gen_tac >> Cases_on `p` >> Cases_on `q` >>
  simp[step_back_assign_def]
QED

Theorem dse_space_effects_opcode[local]:
  !inst. is_memory_def_opcode sp inst.inst_opcode /\ effects_in_space sp inst ==>
    inst.inst_opcode IN {MSTORE; MSTORE8; MCOPY; DLOAD; DLOADBYTES; CODECOPY; CALLDATACOPY; SSTORE; TSTORE}
Proof
  rpt strip_tac >>
  `sp IN {AddrSp_Memory; AddrSp_Storage; AddrSp_Transient}` by
    (Cases_on `sp` >> fs[is_memory_def_opcode_def]) >>
  qpat_x_assum `sp IN _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  simp[] >> metis_tac[is_memory_def_opcode_memory_effects_in_space,
    effects_in_space_storage_is_sstore, effects_in_space_transient_is_tstore]
QED

val dse_single_pass_revert_forward_statement =
  ``fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids /\
         is_memory_def_opcode sp i.inst_opcode ==>
         effects_in_space sp i) /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
    in_revert_forward fn s ==>
    in_revert_forward (dse_single_pass ids sp fn) t``

Theorem dse_single_pass_revert_forward:
  ^dse_single_pass_revert_forward_statement
Proof
  strip_tac >>
  fs[in_revert_forward_def, lookup_block_dse_single_pass] >>
  qexists_tac `block_map_transform (dse_inst ids sp) bb` >>
  simp[] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `!x. MEM x bb.bb_instructions ==>
       inst_wf x /\ x.inst_opcode <> DLOAD /\
       (x.inst_id IN ids /\
        is_memory_def_opcode sp x.inst_opcode ==>
        effects_in_space sp x)` by
    (rpt strip_tac >>
     `MEM x (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
     fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\x. x.inst_outputs <> [] ==>
       dse_inst ids sp x = x) bb.bb_instructions` by
    (rw[EVERY_MEM] >>
     first_x_assum drule >> strip_tac >>
     rw[dse_inst_def] >>
     `effects_in_space sp x` by simp[] >>
     drule_all dse_space_effects_opcode >>
     simp[] >> strip_tac >> fs[inst_wf_def]) >>
  `!k x. get_instruction bb k = SOME x /\
          (x.inst_opcode = ASSIGN \/ x.inst_opcode = RETURNDATACOPY \/
           x.inst_opcode = REVERT) ==>
          dse_inst ids sp x = x` by
    (rpt strip_tac >>
     `MEM x bb.bb_instructions` by
       (gvs[get_instruction_def, AllCaseEqs()] >> simp[EL_MEM]) >>
     qpat_x_assum `!x. MEM x bb.bb_instructions ==> _` drule >>
     strip_tac >> rw[dse_inst_def] >>
     `effects_in_space sp x` by simp[] >>
     mp_tac (Q.SPEC `x` dse_space_effects_opcode) >>
     simp[]) >>
  `!i j. revert_forward_pair bb i j ==>
         revert_forward_pair
           (block_map_transform (dse_inst ids sp) bb) i j` by
    (rpt gen_tac >> simp[revert_forward_pair_def] >> strip_tac >>
     simp[get_instruction_dse] >>
     conj_tac
     >- (rpt gen_tac >>
         Cases_on `get_instruction bb k` >> simp[] >>
         metis_tac[]) >>
     qexistsl_tac [`p`, `src`, `rds`, `p'`, `rds'`] >>
     `dse_inst ids sp inst1 = inst1 /\
      dse_inst ids sp inst2 = inst2` by metis_tac[] >>
     `EVERY (\x. x.inst_outputs <> [] ==> dse_inst ids sp x = x)
            (REVERSE (TAKE i bb.bb_instructions)) /\
      EVERY (\x. x.inst_outputs <> [] ==> dse_inst ids sp x = x)
            (REVERSE (TAKE (j - SUC i) (DROP (SUC i) bb.bb_instructions)))` by
       simp[EVERY_REVERSE, EVERY_TAKE, EVERY_DROP] >>
     imp_res_tac dse_assign_resolution >>
     fs[block_map_transform_def, GSYM MAP_TAKE, GSYM MAP_DROP,
        MAP_REVERSE]) >>
  metis_tac[revert_forward_at_def]
QED

val dse_single_pass_revert_forward = INST [``sp:addr_space`` |-> ``AddrSp_Memory``] dse_single_pass_revert_forward


val dse_single_pass_ptr_state_statement =
  ``fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids /\
      is_memory_def_opcode AddrSp_Memory i.inst_opcode ==>
      effects_in_space AddrSp_Memory i) /\
    inst.inst_opcode <> DRET /\ ptr_state_ok lo G tn fn inst s /\
    taint_agree dyn D Fr tn s t /\ taint_below_free Fr tg tn /\
    (dse_inst ids AddrSp_Memory inst = inst ==> dse_reads_none Fr inst s) ==>
    ptr_state_ok lo G tg (dse_single_pass ids AddrSp_Memory fn)
      (dse_inst ids AddrSp_Memory inst) t /\
    t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas``

Theorem dse_single_pass_ptr_state:
  ^dse_single_pass_ptr_state_statement
Proof
  strip_tac >>
  `t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
   t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas /\
   s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  fs[] >>
  Cases_on `dse_inst ids AddrSp_Memory inst = inst` >> simp[] >|
  [ALL_TAC,
   Cases_on `inst.inst_id IN ids /\
             is_memory_def_opcode AddrSp_Memory inst.inst_opcode` >>
   gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, ptr_state_ok_def,
       access_ok_def, taint_ok_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def]] >>
  fs[ptr_state_ok_def] >>
  `!op. MEM op inst.inst_operands /\
        ~MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] ==>
        eval_operand op s = eval_operand op t` by
    (rpt strip_tac >>
     `op_taint tn op = {}` by metis_tac[taint_ok_operand_exclusion] >>
     metis_tac[taint_agree_operand_clean]) >>
  `source_memory_read_ranges inst s = source_memory_read_ranges inst t` by
    (Cases_on `MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]`
     >- (fs[MEM] >> gvs[source_memory_read_ranges_def]) >>
     irule supply_read_ranges_cong >> simp[]) >>
  `source_memory_write_ranges inst t = source_memory_write_ranges inst s` by
    (drule_all taint_agree_write_ranges >> simp[]) >>
  conj_tac
  >- (`in_revert_forward fn s ==>
         in_revert_forward (dse_single_pass ids AddrSp_Memory fn) t` by
        (strip_tac >> irule dse_single_pass_revert_forward >>
         simp[] >> qexists_tac `s` >> simp[]) >>
      fs[access_ok_def] >>
      rpt conj_tac
      >- (strip_tac >> `~in_revert_forward fn s` by metis_tac[] >>
          fs[] >> conj_tac >> first_assum ACCEPT_TAC)
      >- (rpt strip_tac >>
          `eval_operand (Var u) s = eval_operand (Var u) t /\
           eval_operand (Var w) s = eval_operand (Var w) t` by
            (rpt conj_tac >>
             qpat_x_assum `!op. MEM op inst.inst_operands /\ _ ==> _` irule >>
             simp[]) >>
          qpat_x_assum `!u w. _ ==> ?b sz x y. _`
            (qspecl_then [`u`, `w`] mp_tac) >> simp[])) >>
  `!op. op_taint tg op SUBSET op_taint tn op` by
    (gen_tac >> Cases_on `op` >> simp[op_taint_def]) >>
  `!op. op_taint tn op = {} ==> op_taint tg op = {}` by
    metis_tac[SUBSET_EMPTY] >>
  fs[taint_ok_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `op_taint tn op <> {}` by metis_tac[] >>
      qpat_x_assum `!op. MEM op inst.inst_operands /\ _ ==> _` drule_all >>
      strip_tac >> simp[] >> metis_tac[taint_agree_operand_clean]) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

val dse_single_pass_fn_insts_statement =
  ``fn_insts (dse_single_pass ids space fn) =
    MAP (dse_inst ids space) (fn_insts fn)``

Theorem dse_single_pass_fn_insts[local]:
  ^dse_single_pass_fn_insts_statement
Proof
  simp[fn_insts_def, dse_single_pass_def, function_map_transform_def] >>
  qabbrev_tac `bbs = fn.fn_blocks` >>
  qpat_x_assum `Abbrev _` kall_tac >>
  Induct_on `bbs` >>
  simp[fn_insts_blocks_def, block_map_transform_def, MAP_APPEND]
QED

val dse_single_pass_reachable_fn_statement =
  ``reachable_fn (dse_single_pass ids space fn) =
    dse_single_pass ids space (reachable_fn fn)``

Theorem dse_single_pass_reachable_fn[local]:
  ^dse_single_pass_reachable_fn_statement
Proof
  qabbrev_tac `f = dse_single_pass ids space fn` >>
  qabbrev_tac `bt = block_map_transform (dse_inst ids space)` >>
  `f.fn_blocks = MAP bt fn.fn_blocks` by
    simp[Abbr `f`, Abbr `bt`, dse_single_pass_def, function_map_transform_def] >>
  `fn_entry_label f = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def, Abbr `bt`, block_map_transform_label]) >>
  `fn_cfg_edge f = fn_cfg_edge fn` by simp[Abbr `f`, dse_cfg_and_dominates] >>
  `fn_reachable f = fn_reachable fn` by simp[FUN_EQ_THM, fn_reachable_def] >>
  `reachable_preds f = reachable_preds fn` by
    simp[FUN_EQ_THM, reachable_preds_def, MAP_MAP_o, combinTheory.o_DEF,
         Abbr `bt`, dse_block_succs, block_map_transform_label] >>
  `!bs. FILTER (\bb. fn_reachable fn bb.bb_label) (MAP bt bs) =
         MAP bt (FILTER (\bb. fn_reachable fn bb.bb_label) bs)` by
    (Induct >> simp[Abbr `bt`, block_map_transform_label] >> rw[]) >>
  `!bb. MAP (reachable_inst fn bb.bb_label) (bt bb).bb_instructions =
         MAP (dse_inst ids space) (MAP (reachable_inst fn bb.bb_label) bb.bb_instructions)` by
    (simp[Abbr `bt`, block_map_transform_def, MAP_MAP_o, combinTheory.o_DEF,
          MAP_EQ_f] >>
     rpt strip_tac >> rename1 `MEM e bb.bb_instructions` >>
     Cases_on `e.inst_opcode = PHI`
     >- simp[reachable_inst_def, dse_inst_phi] >>
     Cases_on `e.inst_id IN ids /\ is_memory_def_opcode space e.inst_opcode` >>
     simp[reachable_inst_def, dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
  `!bs. (f with fn_blocks := bs) = (fn with fn_blocks := bs)` by
    simp[Abbr `f`, dse_single_pass_def, function_map_transform_def] >>
  `reachable_inst f = reachable_inst fn` by
    simp[FUN_EQ_THM, reachable_inst_def] >>
  simp[reachable_fn_def, dse_single_pass_def, function_map_transform_def,
       ir_function_component_equality, MAP_MAP_o, combinTheory.o_DEF,
       Abbr `bt`, block_map_transform_label, MAP_EQ_f,
       basic_block_component_equality, block_map_transform_def] >>
  qpat_x_assum `!bb. MAP _ _ = MAP _ _`
    (mp_tac o SIMP_RULE (srw_ss ())
      [block_map_transform_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f]) >>
  metis_tac[]
QED

val dse_single_pass_copy_phi_var_statement =
  ``MEM origin [RETPC_PARAM; GAS] ==>
    (copy_phi_var origin (dse_single_pass ids sp fn) x <=>
     copy_phi_var origin fn x)``

Theorem dse_single_pass_copy_phi_var[local]:
  ^dse_single_pass_copy_phi_var_statement
Proof
  `!seed g x. copy_phi_var seed g x ==>
       !h. (!i. MEM i (fn_insts g) /\ MEM i.inst_opcode [seed; ASSIGN; PHI] ==>
               MEM i (fn_insts h)) ==> copy_phi_var seed h x` by
    (Induct_on `copy_phi_var` >> metis_tac[copy_phi_var_rules, MEM]) >>
  strip_tac >>
  `!i. MEM i.inst_opcode [origin; ASSIGN; PHI] ==>
       (MEM i (fn_insts (dse_single_pass ids sp fn)) <=>
        MEM i (fn_insts fn))` by
    (simp[dse_single_pass_fn_insts, MEM_MAP] >>
     rpt gen_tac >> disch_tac >> eq_tac
     >- (strip_tac >> gvs[MEM, dse_inst_def, AllCaseEqs(),
                          passSharedDefsTheory.mk_nop_inst_def] >> metis_tac[]) >>
     strip_tac >> qexists_tac `i` >> simp[] >>
     qpat_x_assum `i.inst_opcode = origin \/ _` mp_tac >>
     qpat_x_assum `MEM origin _` mp_tac >>
     simp[MEM] >> rpt strip_tac >>
     Cases_on `sp` >> gvs[dse_inst_def, is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
         venomEffectsTheory.empty_effects_def]) >>
  metis_tac[]
QED

val dse_single_pass_retpc_shape_statement =
  ``retpc_shape_ok fn ==>
    retpc_shape_ok (dse_single_pass ids sp fn)``

Theorem dse_single_pass_retpc_shape[local]:
  ^dse_single_pass_retpc_shape_statement
Proof
  simp[retpc_shape_ok_def, dse_single_pass_reachable_fn,
       retpc_var_def, dse_single_pass_copy_phi_var,
       dse_single_pass_fn_insts, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  fs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  metis_tac[]
QED

val dse_single_pass_context_shape_statement =
  ``o1_ctx_shape_at ShapeO2 C /\
    EVERY wf_ssa C.ctx_functions /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
        i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       i.inst_id IN ids fn /\ is_memory_def_opcode sp i.inst_opcode ==>
       effects_in_space sp i) /\
    C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions ==>
    o1_ctx_shape_at ShapeO2 C' /\ EVERY wf_ssa C'.ctx_functions /\
    (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
        i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)``

Theorem dse_single_pass_context_shape:
  ^dse_single_pass_context_shape_statement
Proof
  strip_tac >>
  `ctx_fn_names C' = ctx_fn_names C /\ C'.ctx_entry = C.ctx_entry` by
    simp[ctx_fn_names_def, function_map_transform_def, dse_single_pass_def,
         MAP_MAP_o, combinTheory.o_DEF] >>
  `!id i. (dse_inst id sp i).inst_id = i.inst_id` by
    rw[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
  `ctx_wf C' /\ ctx_inst_ids_distinct C'` by
    (fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
     qpat_x_assum `ctx_inst_ids_distinct C` mp_tac >>
     simp[ctx_inst_ids_distinct_def, GSYM fn_insts_blocks_map_id,
          GSYM fn_insts_def, dse_single_pass_fn_insts, MAP_MAP_o, combinTheory.o_DEF]) >>
  `!fn. MEM fn C.ctx_functions ==>
     o1_fn_shape_at ShapeO2 C' (dse_single_pass (ids fn) sp fn) /\
     wf_ssa (dse_single_pass (ids fn) sp fn) /\
     EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts (dse_single_pass (ids fn) sp fn))` by
    (gen_tac >> disch_tac >>
     qabbrev_tac `dead_ids = ids fn` >>
     qabbrev_tac `f = dse_single_pass dead_ids sp fn` >>
     `o1_fn_shape_at ShapeO2 C fn` by
       (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
     `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
       (fn_insts fn)` by (simp[EVERY_MEM] >> metis_tac[]) >>
     `!i. MEM i (fn_insts fn) ==> inst_wf i` by
       (fs[o1_fn_shape_at_def, fn_inst_wf_def] >> metis_tac[fn_insts_mem_block]) >>
     fs[GSYM CONJ_ASSOC, o1_fn_shape_at_def] >>
     `wf_ssa fn` by fs[EVERY_MEM] >>
     `wf_ssa f` by
       (simp[Abbr `f`] >> irule dse_single_pass_preserves_wf_ssa >> simp[] >>
        qx_genl_tac [`d`, `u`, `v`] >> strip_tac >>
        rw[dse_inst_def] >>
        `inst_wf d /\ d.inst_opcode <> DLOAD /\ effects_in_space sp d` by
          (fs[Abbr `dead_ids`, EVERY_MEM] >> metis_tac[]) >>
        drule_all dse_space_effects_opcode >>
        simp[] >> strip_tac >> fs[inst_wf_def]) >>
     `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f)` by
       simp[Abbr `f`, dse_single_pass_preserves_no_dload] >>
     `f.fn_name = fn.fn_name /\ fn_labels f = fn_labels fn /\
      fn_entry_label f = fn_entry_label fn` by
       (Cases_on `fn.fn_blocks` >>
        simp[Abbr `f`, dse_single_pass_def, function_map_transform_def, fn_labels_def,
             fn_entry_label_def, entry_block_def, block_map_transform_label,
             MAP_MAP_o, combinTheory.o_DEF]) >>
     `fn_insts f = MAP (dse_inst dead_ids sp) (fn_insts fn)` by
       simp[Abbr `f`, dse_single_pass_fn_insts] >>
     `first_block_no_preds f /\ first_block_no_phi f` by
       (conj_tac
        >- (Cases_on `fn.fn_blocks` >>
            fs[Abbr `f`, dse_single_pass_def, function_map_transform_def,
               first_block_no_preds_def, dse_block_succs, block_map_transform_label,
               EVERY_MAP, combinTheory.o_DEF]) >>
        Cases_on `fn.fn_blocks` >>
        fs[Abbr `f`, dse_single_pass_def, function_map_transform_def,
           first_block_no_phi_def, block_map_transform_def,
           EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
        rw[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >> metis_tac[]) >>
     `retpc_shape_ok f` by
       (fs[fn_shape_ok_at_def] >> simp[Abbr `f`, dse_single_pass_retpc_shape]) >>
     `!x. (retpc_var f x <=> retpc_var fn x) /\ (gas_var f x <=> gas_var fn x)` by
       simp[Abbr `f`, retpc_var_def, gas_var_def, dse_single_pass_copy_phi_var] >>
     simp[] >> rpt conj_tac
     >- simp[Abbr `f`, dse_single_pass_preserves_wf]
     >- (simp[Abbr `f`, fn_inst_wf_def, dse_single_pass_def, function_map_transform_def,
              block_map_transform_def, MEM_MAP, PULL_EXISTS] >>
         rpt strip_tac >> rw[dse_inst_def]
         >- simp[passSharedDefsTheory.mk_nop_inst_def, inst_wf_def] >>
         fs[fn_inst_wf_def] >> metis_tac[])
     >- (fs[fn_shape_ok_at_def] >> simp[fn_shape_ok_at_def] >> rpt conj_tac
         >- (fs[opaque_use_ok_def] >> simp[opaque_use_ok_def, MEM_MAP, PULL_EXISTS] >>
             rpt strip_tac >> fs[dse_inst_def] >>
             rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
             metis_tac[])
         >- (simp[Abbr `f`, dse_single_pass_def, function_map_transform_def,
                  EVERY_MAP, combinTheory.o_DEF, block_map_transform_label])
         >- (fs[EVERY_MEM] >> simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
             rpt strip_tac >> rw[dse_inst_def] >>
             simp[NoAsms, passSharedDefsTheory.mk_nop_inst_def, inst_shape_ok_at_def] >>
             simp[NoAsms, o2_label_positions_ok_def] >>
             simp[NoAsms, label_positions_ok_def]))
     >- (fs[fn_invoke_ok_def] >> simp[fn_invoke_ok_def, MEM_MAP, PULL_EXISTS] >>
         rpt strip_tac >> fs[dse_inst_def] >>
         rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
         metis_tac[])
     >- (fs[fn_label_refs_ok_at_def] >> simp[fn_label_refs_ok_at_def, MEM_MAP, PULL_EXISTS] >>
         rpt strip_tac >> fs[dse_inst_def] >>
         rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
         metis_tac[])
     >- (fs[no_dret_def] >> simp[no_dret_def, MEM_MAP, PULL_EXISTS] >>
         rpt strip_tac >> fs[dse_inst_def] >>
         rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
         metis_tac[])
     >- (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> fs[dse_inst_def] >>
         rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
         metis_tac[])
     >- (fs[entry_fn_no_return_def, entry_fn_no_params_def, EVERY_MEM] >>
         simp[entry_fn_no_return_def, entry_fn_no_params_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
         rpt strip_tac >> fs[dse_inst_def] >>
         rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def,
              is_param_opcode_def]) >> metis_tac[])
     >- (fs[EVERY_MEM] >> simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
         rpt strip_tac >> fs[dse_inst_def] >>
         rpt (BasicProvers.FULL_CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
         metis_tac[])) >>
  simp[o1_ctx_shape_at_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qpat_x_assum `!fn. MEM fn C.ctx_functions ==> o1_fn_shape_at _ _ _ /\ _`
        drule >> simp[]) >>
  rpt strip_tac >>
  qpat_x_assum `!fn. MEM fn C.ctx_functions ==> o1_fn_shape_at _ _ _ /\ _`
    drule >>
  disch_then (mp_tac o CONJUNCT2 o CONJUNCT2) >>
  pure_rewrite_tac[EVERY_MEM] >>
  disch_then (qspec_then `i` mp_tac) >> simp[]
QED

val dse_single_pass_context_shape = INST [``sp:addr_space`` |-> ``AddrSp_Memory``] dse_single_pass_context_shape


val dse_candidate_location_cases_statement =
  ``is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    loc = bp_get_write_location dfg bp inst AddrSp_Memory ==>
    (?aid. loc.ml_alloca = SOME (Allocation aid)) \/
    (ml_is_fixed loc /\ ?ops w. mem_write_ops inst = SOME ops /\ ops.iao_ofst = Lit w)``

Theorem dse_candidate_location_cases[local]:
  ^dse_candidate_location_cases_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `loc.ml_alloca`
  >- (fs[] >>
      `mem_write_ops inst <> NONE` by
        (strip_tac >>
         drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
         gvs[bp_get_write_location_def, is_raw_fmp_opcode_def,
             venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def,
             ml_is_fixed_def, ml_undefined_def]) >>
      Cases_on `mem_write_ops inst` >> gvs[] >>
      rename1 `mem_write_ops inst = SOME ops` >>
      Cases_on `ops.iao_ofst` >> simp[] >>
      drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
      gvs[bp_get_write_location_def, is_raw_fmp_opcode_def,
          venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def,
          bp_segment_from_ops_def, ml_is_fixed_def, ml_undefined_def, AllCaseEqs()] >>
      rpt (BasicProvers.FULL_CASE_TAC >> gvs[])) >>
  Cases_on `x` >> simp[]
QED

val dse_pair_skipped_selected_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C stk PG G tn1 fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    inst_wf inst /\ inst.inst_id IN dead_ids /\
    MEM (a,n) (source_memory_write_ranges inst s) /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    step_inst_base inst s = OK s' /\
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\
    dse_free_fresh fn dead_ids h s P Fr /\ taint_below_free Fr tg tn /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    tn1 = step_taint inst s s' tn /\
    s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    s1.vs_current_bb = s.vs_current_bb /\
    P' = (if n = 0 then P else
       (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P) /\
    Fr' = (if n = 0 then Fr else
       (Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem) ==>
    dse_pending_hist (cfg_analyze fn) bp dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
    EVERY (\(_,(_,z)). 0 < z) P' /\
    taint_below_free Fr' tg tn1 /\
    dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr' /\
    step_inst_base (dse_inst dead_ids AddrSp_Memory inst) t = OK t /\
    step_taint (dse_inst dead_ids AddrSp_Memory inst) t t tg = tg /\
    taint_agree (ctx_has_dalloca C) D Fr' tn1 s' t``

Theorem dse_pair_skipped_selected[local]:
  ^dse_pair_skipped_selected_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `h <> [] /\ LAST h = (inst,s)` by metis_tac[frame_history_current_endpoint] >>
  `wf_function fn` by
    (drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
       frame_history_erasure >>
     fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]) >>
  simp[dse_inst_def] >>
  Cases_on `n = 0`
  >- (`MEM (a,0) (source_memory_write_ranges inst s)` by metis_tac[] >>
      drule_all dse_pair_skipped_empty >> simp[] >> metis_tac[]) >>
  `0 < n` by decide_tac >>
  `P' = (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P /\
   Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF tn1.t_mem` by
    simp[] >>
  drule_all dse_candidate_location_cases >> strip_tac
  >- (Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation aid)`
      >- (`dse_dynamic_root fn loc = SOME aid` by simp[dse_dynamic_root_def] >>
          drule_all dse_pair_skipped_dynamic >> simp[]) >>
      drule_all dse_pair_skipped_static >> simp[]) >>
  `Fr' = (Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem` by
    simp[] >>
  drule_all dse_pair_skipped_literal >>
  drule_all dse_pair_skipped_store_agreement >> simp[]
QED

val dse_read_location_geometry_statement =
  ``MEM (a,n) (source_memory_read_ranges inst s) ==>
    bp_get_read_location dfg bp inst AddrSp_Memory = ml_undefined \/
    ?ops w z sz.
      mem_read_ops inst = SOME ops /\
      bp_get_read_location dfg bp inst AddrSp_Memory = bp_segment_from_ops dfg bp ops /\
      eval_operand ops.iao_ofst s = SOME w /\ a = w2n w /\
      ops.iao_size = SOME sz /\ eval_operand sz s = SOME z /\ n = w2n z``

val dse_read_locations_overlap_statement =
  ``n <> 0 /\ m <> 0 /\ loc.ml_alloca = read.ml_alloca /\
    (!k. loc.ml_offset = SOME k ==> a = b + k) /\
    (!k. read.ml_offset = SOME k ==> c = b + k) /\
    (!k. loc.ml_size = SOME k ==> n = k) /\
    (!k. read.ml_size = SOME k ==> m = k) /\
    a <= i /\ i < a + n /\ c <= i /\ i < c + m ==>
    may_overlap loc read``

val _ =
  if type_of dse_read_location_geometry_statement = bool andalso
     type_of dse_read_locations_overlap_statement = bool
  then () else raise Fail "kept-read geometry statement is not a bool"

Theorem dse_read_location_geometry[local]:
  ^dse_read_location_geometry_statement
Proof
  Cases_on `inst.inst_opcode = LOG` >-
    (Cases_on `inst.inst_operands` >> simp[source_memory_read_ranges_def] >>
     rename1 `inst.inst_operands = head::rest` >>
     Cases_on `head` >> simp[] >>
     strip_tac >>
     `2 <= LENGTH (REVERSE rest)` by
       (Cases_on `LENGTH rest = w2n c + 2` >> fs[] >> decide_tac) >>
     namedCases_on `REVERSE rest` ["", "addr tail"] >> gvs[] >>
     namedCases_on `tail` ["", "sz topics"] >> gvs[] >>
     Cases_on `topics` >> Cases_on `LENGTH rest = w2n c + 2` >>
     gvs[source_memory_read_ranges_def, bp_get_read_location_def,
        is_raw_fmp_opcode_def, venomEffectsTheory.read_effects_def,
        mem_read_ops_def, memory_range_of_operands_def, AllCaseEqs(), LET_THM] >>
     qpat_x_assum `MEM (a,n) _` mp_tac >>
     rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> simp[]) >>
  Cases_on `inst.inst_opcode` >>
  FIRST [gvs[source_memory_read_ranges_def, bp_get_read_location_def,
             is_raw_fmp_opcode_def, venomEffectsTheory.read_effects_def,
             venomEffectsTheory.all_effects_def, mem_read_ops_def,
             memory_range_of_operands_def, AllCaseEqs()]] >>
  (* Keep each layer of case splitting and simplification a separate step;
     the longest read path has seven operands and their individual evaluations. *)
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  TRY BasicProvers.TOP_CASE_TAC >> gvs[mem_read_ops_def, AllCaseEqs()] >>
  simp[eval_operand_def, dimword_def]
QED

Theorem dse_read_locations_overlap[local]:
  ^dse_read_locations_overlap_statement
Proof
  rpt strip_tac >>
  `loc.ml_size <> SOME 0 /\ read.ml_size <> SOME 0` by metis_tac[] >>
  Cases_on `loc.ml_offset` >> Cases_on `read.ml_offset` >>
  Cases_on `loc.ml_size` >> Cases_on `read.ml_size` >>
  fs[may_overlap_def] >> decide_tac
QED

val dse_current_dynamic_site_before_dalloca_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\
    SUC q < LENGTH h /\ (FST (EL q h)).inst_opcode = DALLOCA /\
    w2n (SND (EL q h)).vs_initial_fmp <= b /\ z <> 0 /\
    (!r. q <= r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid) /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    FLOOKUP G v = SOME (b,z) /\ v NOTIN dse_stale_vars fn PG h ==>
    b + z <= w2n (SND (EL q h)).vs_fmp``

val _ =
  if type_of dse_current_dynamic_site_before_dalloca_statement = bool
  then () else raise Fail "dynamic site statement is not a bool"

Theorem dse_current_dynamic_site_before_dalloca[local]:
  ^dse_current_dynamic_site_before_dalloca_statement
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `w2n (SND (EL q h)).vs_fmp < b + z` by decide_tac >>
  qpat_assum `frame_history _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP
      (Q.INST [`P` |-> `ptrs`] o2DseStaleTheory.dse_stale_tracked_history)) >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o CONJUNCT1) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`q`, `b`, `z`, `aid`, `v`, `off`, `[]`] mp_tac) >>
  simp[]
QED

val dse_tracked_dynamic_access_site_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ wf_ssa fn /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))) /\
    inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands /\ lookup_var v s = SOME w /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    dse_latest_events fn h (PRE (LENGTH h)) events ==>
    ?k b z.
      events aid = SOME k /\ SUC k < LENGTH h /\
      (FST (EL k h)).inst_id = aid /\ (FST (EL k h)).inst_opcode = DALLOCA /\
      dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (b,z) /\
      FLOOKUP G v = SOME (b,z) /\
      w2n vs.vs_initial_fmp <= b /\ b < dimword (:256) /\
      (!r. k < r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid) /\
      (!d. off = SOME d ==> w = n2w (b + d))``

val _ =
  if type_of dse_tracked_dynamic_access_site_statement = bool
  then () else raise Fail "dynamic access statement is not a bool"

Theorem dse_tracked_dynamic_access_site[local]:
  ^dse_tracked_dynamic_access_site_statement
Proof
  rpt strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  `PRE (LENGTH h) < LENGTH h` by
    (Cases_on `h` >> gvs[] >> decide_tac) >>
  `EL (PRE (LENGTH h)) h = (inst,s)` by metis_tac[LAST_EL] >>
  `bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v) =
    SOME (Ptr (Allocation aid) off)` by simp[bp_ptr_from_op_def] >>
  drule_all_then strip_assume_tac dse_history_read_dynamic_event >>
  mp_tac (Q.INST [`P` |-> `ptrs`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`,
    `dfg` |-> `dfg_build_function fn`] bp_latest_dalloca_provenance_at_tracked_use) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `off`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_then strip_assume_tac bp_latest_dynamic_root_event_spec >>
  rename1 `events aid = SOME k` >>
  rename1 `bp_latest_dynamic_root_event h aid = SOME e` >>
  `e < PRE (LENGTH h)` by decide_tac >>
  `(FST (EL e h)).inst_id = aid` by
    fs[basePtrProofsTheory.bp_dynamic_root_event_def] >>
  `e <= k` by
    (CCONTR_TAC >> `k < e` by decide_tac >> metis_tac[]) >>
  `SUC k < LENGTH h` by decide_tac >>
  `k < LENGTH h` by decide_tac >>
  Cases_on `EL k h` >>
  rename1 `EL k h = (alloc,pre_k)` >>
  drule_all_then strip_assume_tac
    (Q.INST [`i` |-> `k`, `j` |-> `alloc`, `t` |-> `pre_k`]
      frame_history_observation_reachable) >>
  `active_inst fn alloc pre_k` by
    (qpat_x_assum `frame_reachable F vs C _ _ _ _ fn alloc pre_k` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM fn C.ctx_functions /\ MEM alloc (fn_insts fn)` by
    metis_tac[frame_reachable_functions_member,
              contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `alloc.inst_opcode <> BUMP` by (fs[EVERY_MEM, o2_ptr_ok_def] >> metis_tac[]) >>
  `alloc.inst_opcode = DALLOCA` by fs[dyn_alloc_site_def, AllCaseEqs()] >>
  `alloc.inst_id = aid` by fs[] >>
  `?base. bp_dynamic_root_event h k aid base` by
    (mp_tac (Q.INST [`i` |-> `k`, `root` |-> `alloc`, `pre` |-> `pre_k`]
       frame_history_completed_dalloca_event) >> simp[]) >>
  `k <= e` by metis_tac[] >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `raw_mem_ok C fn alloc pre_k` by
    (drule_all (Q.INST [`M` |-> `raw_mem_ok`, `inst` |-> `alloc`,
       `s` |-> `pre_k`] frameRawEndpointsTheory.frame_reachable_mem_inv) >> simp[]) >>
  `pre_k.vs_initial_fmp = vs.vs_initial_fmp` by
    metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >>
  `k = e` by decide_tac >>
  gvs[dyn_alloc_site_def, basePtrProofsTheory.bp_dynamic_root_event_def,
      unitMemInvTheory.raw_mem_ok_def] >>
  qpat_x_assum `step_inst_base alloc pre = OK t` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  strip_tac >> gvs[inst_output_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE,
                  contractABITheory.ceil32_def, fmpAlignmentTheory.ceil32_div_mul,
                  MULT_COMM] >>
  decide_tac
QED

val dse_saved_dynamic_write_site_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ o2_stale_run_ok C vs /\
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ wf_ssa fn /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))) /\
    j < LENGTH h /\ EL j h = (wi,u) /\
    dse_latest_events fn h j events /\
    mem_write_ops wi = SOME ops /\ ops.iao_ofst = Var v /\ lookup_var v u = SOME w /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) off] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    MEM (a,n) (source_memory_write_ranges wi u) /\ n <> 0 ==>
    ?ps pp pg pt ph k b z.
      frame_history vs C ps pp pg pt fn wi u ph (TAKE (SUC j) h) /\
      events aid = SOME k /\ k < j /\
      (FST (EL k h)).inst_id = aid /\ (FST (EL k h)).inst_opcode = DALLOCA /\
      dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (b,z) /\
      FLOOKUP pg v = SOME (b,z) /\
      w2n vs.vs_initial_fmp <= b /\ b < dimword (:256) /\
      (!r. k < r /\ r < j ==> (FST (EL r h)).inst_id <> aid) /\
      v NOTIN dse_stale_vars fn pp (TAKE (SUC j) h)``

val _ =
  if type_of dse_saved_dynamic_write_site_statement = bool
  then () else raise Fail "saved write site statement is not a bool"

Theorem dse_saved_dynamic_write_site[local]:
  ^dse_saved_dynamic_write_site_statement
Proof
  rpt strip_tac >>
  drule_all_then strip_assume_tac frame_history_prefix >>
  rename1 `frame_history vs C ps pp pg pt fn wi u ph (TAKE (SUC j) h)` >>
  qpat_assum `frame_history vs C ps pp pg pt fn wi u ph _`
    (assume_tac o MATCH_MP frame_history_erasure) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C ps pp pg pt fn wi u /\ ~decode_stop pg pt fn u` by
    (irule frame_reachable_while_not_decode_stop >>
     qpat_x_assum `MEM (a,n) (source_memory_write_ranges wi u)` mp_tac >>
     Cases_on `wi.inst_opcode` >>
     simp[source_memory_write_ranges_def,
          decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  pop_assum strip_assume_tac >>
  `o2DseStale$dse_stale_access_ok
      (dse_stale_vars fn pp (TAKE (SUC j) h)) wi u` by
    (qpat_x_assum `o2_stale_run_ok C vs`
       (mp_tac o REWRITE_RULE [o2DseStaleTheory.o2_stale_run_ok_def]) >>
     disch_then (qspecl_then
       [`ps`, `pp`, `pg`, `pt`, `fn`, `wi`, `u`, `ph`, `TAKE (SUC j) h`] mp_tac) >>
     simp[]) >>
  `v NOTIN dse_stale_vars fn pp (TAKE (SUC j) h)` by
    (fs[o2DseStaleTheory.dse_stale_access_ok_def] >> metis_tac[]) >>
  `PRE (LENGTH (TAKE (SUC j) h)) = j` by
    (simp[LENGTH_TAKE] >> decide_tac) >>
  `dse_latest_events fn (TAKE (SUC j) h) (PRE (LENGTH (TAKE (SUC j) h))) events` by
    (qpat_x_assum `dse_latest_events fn h j events` mp_tac >>
     simp[dse_latest_events_def] >>
     strip_tac >> qx_gen_tac `aid'` >>
     first_x_assum (qspec_then `aid'` mp_tac) >>
     Cases_on `events aid'` >> simp[] >> rpt strip_tac >>
     gvs[EL_TAKE] >> metis_tac[]) >>
  `MEM (Var v) wi.inst_operands /\ wi.inst_opcode <> PHI` by
    metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand, MEM] >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac
    (Q.INST [`h` |-> `TAKE (SUC j) h`, `s` |-> `u`, `inst` |-> `wi`]
      dse_tracked_dynamic_access_site) >>
  rename1 `events aid = SOME k` >>
  qexistsl_tac [`ps`, `pp`, `pg`, `pt`, `ph`, `k`] >>
  simp[] >>
  `LENGTH (TAKE (SUC j) h) = SUC j` by (simp[LENGTH_TAKE] >> decide_tac) >>
  `k < j` by decide_tac >>
  gvs[EL_TAKE] >>
  qexistsl_tac [`b`, `z`] >> simp[] >>
  rpt strip_tac >>
  `SUC r < SUC j` by decide_tac >>
  `r < SUC j` by decide_tac >> metis_tac[EL_TAKE]
QED

val dse_dalloca_region_is_site_statement =
  ``dse_root_region h u (SOME k) aid b z /\
    (FST (EL k h)).inst_opcode = DALLOCA ==>
    dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (b,z)``

val dse_dynamic_sites_overlap_same_run_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C ps pp pg pt fn wi u ph (TAKE (SUC j) h) /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\
    r < j /\ k < j /\ j < LENGTH h /\
    (FST (EL r h)).inst_opcode = DALLOCA /\
    (FST (EL k h)).inst_opcode = DALLOCA /\
    dyn_alloc_site (FST (EL r h)) (SND (EL r h)) = SOME (br,zr) /\
    dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (bw,zw) /\
    w2n vs.vs_initial_fmp <= br /\ w2n vs.vs_initial_fmp <= bw /\
    br <= i /\ i < br + zr /\ bw <= i /\ i < bw + zw /\
    (!q. r < q /\ SUC q < LENGTH h ==> (FST (EL q h)).inst_id <> ra) /\
    (!q. k < q /\ q < j ==> (FST (EL q h)).inst_id <> wa) /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) rv = [Ptr (Allocation ra) roff] /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) wv = [Ptr (Allocation wa) woff] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] rv /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] wv /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation ra) /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation wa) /\
    FLOOKUP G rv = SOME (br,zr) /\ FLOOKUP pg wv = SOME (bw,zw) /\
    rv NOTIN dse_stale_vars fn PG h /\
    wv NOTIN dse_stale_vars fn pp (TAKE (SUC j) h) ==> r = k``

val _ =
  if type_of dse_dalloca_region_is_site_statement = bool andalso
     type_of dse_dynamic_sites_overlap_same_run_statement = bool
  then () else raise Fail "dynamic overlap statement is not a bool"

Theorem dse_dalloca_region_is_site[local]:
  ^dse_dalloca_region_is_site_statement
Proof
  simp[o2DseOneStoreTheory.dse_root_region_def,
       basePtrProofsTheory.bp_root_base_def, basePtrProofsTheory.bp_dynamic_root_event_def] >>
  rpt strip_tac >> gvs[MEM, dyn_alloc_site_def] >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> strip_tac >>
  gvs[inst_output_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE,
      arithmeticTheory.LESS_MOD, contractABITheory.ceil32_def,
      fmpAlignmentTheory.ceil32_div_mul, MULT_COMM]
QED

Theorem dse_dynamic_sites_overlap_same_run[local]:
  ^dse_dynamic_sites_overlap_same_run_statement
Proof
  rpt strip_tac >>
  `br = w2n (SND (EL r h)).vs_fmp /\ bw = w2n (SND (EL k h)).vs_fmp` by
    gvs[dyn_alloc_site_def, AllCaseEqs()] >>
  pop_assum strip_assume_tac >>
  `!q. q < LENGTH h ==> (SND (EL q h)).vs_initial_fmp = vs.vs_initial_fmp` by
    (rpt strip_tac >>
     `EL q h = (FST (EL q h),SND (EL q h))` by simp[] >>
     drule_all_then strip_assume_tac
       (Q.INST [`i` |-> `q`, `t` |-> `SND (EL q h)`]
         frame_history_observation_reachable) >>
     metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp]) >>
  `r = k \/ r < k \/ k < r` by decide_tac >>
  pop_assum strip_assume_tac >> simp[]
  >- (`SUC k < LENGTH h /\ zr <> 0` by decide_tac >>
      pop_assum strip_assume_tac >>
      `!q. k <= q /\ SUC q < LENGTH h ==> (FST (EL q h)).inst_id <> ra` by
        (rpt strip_tac >> `r < q` by decide_tac >> metis_tac[]) >>
      `w2n (SND (EL k h)).vs_initial_fmp <= br` by
        (`k < LENGTH h` by decide_tac >> fs[]) >>
      drule_all_then assume_tac
        (Q.INST [`q` |-> `k`, `v` |-> `rv`, `h` |-> `h`]
          dse_current_dynamic_site_before_dalloca) >>
      decide_tac) >>
  `LENGTH (TAKE (SUC j) h) = SUC j` by (simp[LENGTH_TAKE] >> decide_tac) >>
  `SUC r < LENGTH (TAKE (SUC j) h) /\ zw <> 0` by decide_tac >>
  pop_assum strip_assume_tac >>
  `EL r (TAKE (SUC j) h) = EL r h` by simp[EL_TAKE] >>
  `!q. r <= q /\ SUC q < LENGTH (TAKE (SUC j) h) ==>
    (FST (EL q (TAKE (SUC j) h))).inst_id <> wa` by
    (rpt strip_tac >> `k < q /\ q < j` by decide_tac >>
     gvs[EL_TAKE]) >>
  `w2n (SND (EL r (TAKE (SUC j) h))).vs_initial_fmp <= bw` by
    (`r < LENGTH h` by decide_tac >> fs[]) >>
  `(FST (EL r (TAKE (SUC j) h))).inst_opcode = DALLOCA` by simp[] >>
  drule_all_then assume_tac
    (Q.INST [`q` |-> `r`, `v` |-> `wv`, `h` |-> `TAKE (SUC j) h`]
      dse_current_dynamic_site_before_dalloca) >>
  `bw + zw <= br` by
    (qpat_x_assum `bw + zw <= w2n (SND (EL r (TAKE (SUC j) h))).vs_fmp` mp_tac >>
     qpat_assum `EL r (TAKE (SUC j) h) = EL r h` (pure_rewrite_tac o single) >>
     simp[]) >>
  decide_tac
QED

val dse_allocated_read_descriptor_statement =
  ``MEM (a,n) (source_memory_read_ranges inst s) /\
    read = bp_get_read_location dfg bp inst AddrSp_Memory /\
    read.ml_alloca = SOME (Allocation aid) ==>
    ?ops v w.
      mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
      bp_get_ptrs bp v = [Ptr (Allocation aid) read.ml_offset] /\
      ~bp_may_include_untracked_root dfg bp [] v /\
      lookup_var v s = SOME w /\ a = w2n w /\
      MEM (Var v) inst.inst_operands /\ inst.inst_opcode <> PHI /\
      (!m. read.ml_size = SOME m ==> n = m)``

val _ =
  if type_of dse_allocated_read_descriptor_statement = bool
  then () else raise Fail "allocated read descriptor statement is not a bool"

Theorem dse_allocated_read_descriptor[local]:
  ^dse_allocated_read_descriptor_statement
Proof
  rpt strip_tac >>
  mp_tac (SPEC_ALL dse_read_location_geometry) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >- gvs[ml_undefined_def] >>
  `MEM ops.iao_ofst inst.inst_operands /\ inst.inst_opcode <> PHI` by
    metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand, MEM] >>
  pop_assum strip_assume_tac >>
  rename1 `ops.iao_size = SOME sz` >>
  qpat_assum `read.ml_alloca = SOME (Allocation aid)` mp_tac >>
  `read = bp_segment_from_ops dfg bp ops` by metis_tac[] >>
  Cases_on `ops.iao_ofst` >>
  simp[bp_segment_from_ops_def, bp_ptr_from_op_def, AllCaseEqs(), LET_THM, ml_undefined_def] >>
  rpt strip_tac >>
  gvs[bp_segment_from_ops_def, bp_ptr_from_op_def, eval_operand_def,
      AllCaseEqs(), LET_THM, ml_undefined_def] >>
  Cases_on `sz` >> gvs[eval_operand_def]
QED

val dse_dynamic_read_site_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ wf_ssa fn /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))) /\
    access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
    MEM (c,m) (source_memory_read_ranges inst s) /\ m <> 0 /\
    read = bp_get_read_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      inst AddrSp_Memory /\ read.ml_alloca = SOME (Allocation aid) /\
    allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
    ?ops v w k b z. mem_read_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
      MEM (Var v) inst.inst_operands /\ lookup_var v s = SOME w /\
      bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation aid) read.ml_offset] /\
      ~bp_may_include_untracked_root (dfg_build_function fn)
        (bp_analyze (cfg_analyze fn) fn) [] v /\
      SUC k < LENGTH h /\
      (FST (EL k h)).inst_id = aid /\ (FST (EL k h)).inst_opcode = DALLOCA /\
      dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (b,z) /\
      FLOOKUP G v = SOME (b,z) /\ w2n vs.vs_initial_fmp <= b /\
      b <= c /\ c + m <= b + z /\
      (!r. k < r /\ SUC r < LENGTH h ==> (FST (EL r h)).inst_id <> aid) /\
      (!off. read.ml_offset = SOME off ==> c = b + off) /\
      (!len. read.ml_size = SOME len ==> m = len)``

val _ =
  if type_of dse_dynamic_read_site_statement = bool
  then () else raise Fail "dynamic read site statement is not a bool"

Theorem dse_dynamic_read_site[local]:
  ^dse_dynamic_read_site_statement
Proof
  rpt strip_tac >>
  drule_all_then strip_assume_tac dse_allocated_read_descriptor >>
  `PRE (LENGTH h) <= LENGTH h` by decide_tac >>
  qpat_assum `PRE (LENGTH h) <= LENGTH h`
    (mp_tac o MATCH_MP dse_latest_events_exists) >>
  disch_then (qx_choose_then `events` assume_tac) >>
  drule_all_then strip_assume_tac dse_tracked_dynamic_access_site >>
  drule_all_then strip_assume_tac access_ok_read_site_bounds >>
  rename1 `events aid = SOME k` >>
  rename1 `FLOOKUP G v = SOME (b,z)` >>
  qexistsl_tac [`ops`, `v`, `w`, `k`, `b`, `z`] >> simp[] >>
  rpt strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `MEM (Ptr (Allocation aid) (SOME off))
    (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by simp[] >>
  `off < dimword (:256)` by metis_tac[loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word] >>
  metis_tac[dse_mstore_address_nat]
QED

val dse_dynamic_read_overlaps_dynamic_write_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ o2_stale_run_ok C vs /\
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ wf_ssa fn /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))) /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
    read = bp_get_read_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      inst AddrSp_Memory /\
    dse_dynamic_root fn read = SOME ra /\ dse_dynamic_root fn loc = SOME wa /\
    MEM (c,m) (source_memory_read_ranges inst s) /\ c <= i /\ i < c + m /\
    a <= i /\ i < a + n /\ (!len. loc.ml_size = SOME len ==> n = len) /\
    SUC j < LENGTH h /\ EL j h = (wi,u) /\
    dse_latest_events fn h j events /\ dse_region_matches_history h events loc u a n /\
    MEM (a,n) (source_memory_write_ranges wi u) /\
    mem_write_ops wi = SOME ops /\ ops.iao_ofst = Var v /\ lookup_var v u = SOME w /\
    bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation wa) loc.ml_offset] /\
    ~bp_may_include_untracked_root (dfg_build_function fn)
      (bp_analyze (cfg_analyze fn) fn) [] v /\
    (!k b z. SUC k < LENGTH h /\ dse_site_run s (EL k h) = SOME (b,z) /\
       b <= i /\ i < b + z /\
       (!q. k < q /\ SUC q < LENGTH h /\ (FST (EL q h)).inst_id = (FST (EL k h)).inst_id ==>
         dse_site_run s (EL q h) = NONE) ==> k < j) ==>
    may_overlap loc read``

val _ =
  if type_of dse_dynamic_read_overlaps_dynamic_write_statement = bool
  then () else raise Fail "dynamic read/write overlap statement is not a bool"

Theorem dse_dynamic_read_overlaps_dynamic_write[local]:
  ^dse_dynamic_read_overlaps_dynamic_write_statement
Proof
  rpt strip_tac >>
  `read.ml_alloca = SOME (Allocation ra) /\ loc.ml_alloca = SOME (Allocation wa) /\
   allocation_is_dynamic (dfg_build_function fn) (Allocation ra) /\
   allocation_is_dynamic (dfg_build_function fn) (Allocation wa)` by
    (qpat_x_assum `dse_dynamic_root fn read = SOME ra` mp_tac >>
     qpat_x_assum `dse_dynamic_root fn loc = SOME wa` mp_tac >>
     Cases_on `read.ml_alloca` >> Cases_on `loc.ml_alloca` >> simp[dse_dynamic_root_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> rpt strip_tac >> gvs[]) >>
  pop_assum strip_assume_tac >>
  `m <> 0 /\ n <> 0` by decide_tac >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac dse_dynamic_read_site >>
  rename1 `SUC r < LENGTH h` >>
  rename1 `FLOOKUP G rv = SOME (br,zr)` >>
  `br <= i /\ i < br + zr` by decide_tac >>
  pop_assum strip_assume_tac >>
  `dse_site_run s (EL r h) = SOME (br,zr)` by
    (Cases_on `EL r h` >> gvs[]) >>
  `r < j` by
    (qpat_x_assum `!k b z. SUC k < LENGTH h /\ _ ==> k < j`
       (qspecl_then [`r`, `br`, `zr`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `rv NOTIN dse_stale_vars fn PG h` by
    (qpat_x_assum `o2_stale_run_ok C vs`
       (mp_tac o REWRITE_RULE [o2DseStaleTheory.o2_stale_run_ok_def]) >>
     disch_then (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `hs`, `h`] mp_tac) >>
     simp[o2DseStaleTheory.dse_stale_access_ok_def] >> metis_tac[]) >>
  `j < LENGTH h` by decide_tac >>
  drule_all_then strip_assume_tac
    (Q.INST [`j` |-> `j`, `wi` |-> `wi`, `u` |-> `u`]
       dse_saved_dynamic_write_site) >>
  rename1 `events wa = SOME k` >>
  rename1 `FLOOKUP pg v = SOME (bw,zw)` >>
  `dse_root_region h u (SOME k) wa bw zw /\
    bw <= a /\ a+n <= bw+zw /\ (!d. loc.ml_offset = SOME d ==> a = bw+d)` by
    (qpat_x_assum `dse_region_matches_history h events loc u a n` mp_tac >>
     simp[o2DseOneStoreTheory.dse_region_matches_history_def] >> strip_tac >>
     rename1 `dse_root_region h u (SOME k) wa wb0 wz0` >>
     `dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (wb0,wz0)` by
       metis_tac[dse_dalloca_region_is_site] >>
     gvs[]) >>
  pop_assum strip_assume_tac >>
  `bw <= i /\ i < bw + zw` by decide_tac >>
  pop_assum strip_assume_tac >>
  drule_all_then assume_tac
    (Q.INST [`i` |-> `i`, `r` |-> `r`, `k` |-> `k`]
       dse_dynamic_sites_overlap_same_run) >>
  `ra = wa /\ br = bw` by metis_tac[pairTheory.PAIR_EQ, optionTheory.SOME_11] >>
  pop_assum strip_assume_tac >>
  irule dse_read_locations_overlap >> simp[] >>
  qexistsl_tac [`a`, `br`, `c`, `i`, `m`, `n`] >>
  simp[]
QED

val dse_read_overlap_unallocated_statement =
  ``MEM (c,m) (source_memory_read_ranges inst s) /\
    read = bp_get_read_location dfg bp inst AddrSp_Memory /\
    (read.ml_alloca = NONE \/ loc.ml_alloca = NONE) /\
    (!len. loc.ml_size = SOME len ==> n = len) /\
    (!off. loc.ml_alloca = NONE /\ loc.ml_offset = SOME off ==> a = off) /\
    a <= i /\ i < a + n /\ c <= i /\ i < c + m ==>
    may_overlap loc read``

val _ =
  if type_of dse_read_overlap_unallocated_statement = bool
  then () else raise Fail "unallocated overlap statement is not a bool"

Theorem dse_read_overlap_unallocated[local]:
  ^dse_read_overlap_unallocated_statement
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `n <> 0 /\ m <> 0` by decide_tac >>
  pop_assum strip_assume_tac >>
  `loc.ml_size <> SOME 0` by metis_tac[] >>
  mp_tac (Q.INST [`a` |-> `c`, `n` |-> `m`] dse_read_location_geometry) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >- gvs[ml_undefined_def, may_overlap_def] >>
  `read = bp_segment_from_ops dfg bp ops` by metis_tac[] >>
  `(!len. read.ml_size = SOME len ==> m = len) /\
   (!off. read.ml_alloca = NONE /\ read.ml_offset = SOME off ==> c = off)` by
    (qpat_assum `read = bp_segment_from_ops dfg bp ops` SUBST1_TAC >>
     rename1 `ops.iao_size = SOME sz` >>
     Cases_on `ops.iao_ofst` >> Cases_on `sz` >>
     gvs[bp_segment_from_ops_def, ml_undefined_def, eval_operand_def, AllCaseEqs()] >>
     rpt (BasicProvers.TOP_CASE_TAC >> gvs[AllCaseEqs()])) >>
  pop_assum strip_assume_tac >>
  `read.ml_size <> SOME 0` by metis_tac[] >>
  Cases_on `read.ml_alloca` >> Cases_on `loc.ml_alloca` >> fs[]
  >- (irule dse_read_locations_overlap >> conj_tac
      >- (qexistsl_tac [`a`, `0`, `w2n w`, `i`, `w2n z`, `n`] >> gvs[]) >>
      metis_tac[]) >>
  gvs[may_overlap_def]
QED

val dse_saved_static_site_current_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    j < LENGTH h /\
    loc.ml_alloca = SOME (Allocation aid) /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) /\
    dse_latest_events fn h j events /\
    dse_region_matches_history h events loc (SND (EL j h)) a n /\ n <> 0 ==>
    ?b z. FLOOKUP s.vs_allocas aid = SOME (b,z) /\
          b <= a /\ a + n <= b + z /\
          (!off. loc.ml_offset = SOME off ==> a = b + off)``

val dse_static_read_site_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\
    access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
    MEM (c,m) (source_memory_read_ranges inst s) /\ m <> 0 /\
    read = bp_get_read_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      inst AddrSp_Memory /\ read.ml_alloca = SOME (Allocation aid) /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation aid) ==>
    ?b z. FLOOKUP s.vs_allocas aid = SOME (b,z) /\
          b <= c /\ c + m <= b + z /\
          (!off. read.ml_offset = SOME off ==> c = b + off) /\
          (!len. read.ml_size = SOME len ==> m = len)``

val _ =
  if type_of dse_saved_static_site_current_statement = bool andalso
     type_of dse_static_read_site_statement = bool
  then () else raise Fail "static site statement is not a bool"

Theorem dse_saved_static_site_current[local]:
  ^dse_saved_static_site_current_statement
Proof
  rpt strip_tac >>
  `events aid = NONE` by
    (qpat_x_assum `dse_latest_events fn h j events`
       (qspec_then `aid` mp_tac o REWRITE_RULE [dse_latest_events_def]) >>
     Cases_on `events aid` >> simp[]) >>
  qpat_x_assum `dse_region_matches_history h events loc _ a n` mp_tac >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def,
       o2DseOneStoreTheory.dse_root_region_def, basePtrProofsTheory.bp_root_base_def] >>
  strip_tac >>
  drule_then (assume_tac o CONJUNCT1) dse_history_static_cache >>
  `MEM (FST (EL j h),SND (EL j h)) h` by simp[EL_MEM] >>
  metis_tac[]
QED

Theorem dse_static_read_site[local]:
  ^dse_static_read_site_statement
Proof
  rpt strip_tac >>
  drule_all_then strip_assume_tac dse_allocated_read_descriptor >>
  qpat_assum `frame_history _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP
      (Q.INST [`ptrs` |-> `ptrs`] (SPECL
        [``vs:venom_state``, ``C:venom_context``, ``stk:call_frame list``,
         ``PG:(num # num) option list``, ``G:string |-> num # num``,
         ``tn:taint``, ``fn:ir_function``, ``inst:instruction``,
         ``s:venom_state``, ``hs:(instruction # venom_state) list list``,
         ``h:(instruction # venom_state) list``]
       dse_history_tracked_static))) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`fn`, `G`, `s`] mp_tac) >>
  impl_tac >- simp[] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`v`, `w`, `aid`, `read.ml_offset`, `[]`] mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  drule_all_then strip_assume_tac access_ok_read_site_bounds >>
  drule_then assume_tac frame_history_erasure >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule_all_then assume_tac o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all_then assume_tac
    (Q.INST [`M` |-> `raw_mem_ok`] frameRawEndpointsTheory.frame_reachable_mem_inv) >>
  `b + sz <= s.vs_alloca_next` by
    metis_tac[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
  `b < dimword (:256)` by (fs[unitMemInvTheory.raw_mem_ok_def] >> decide_tac) >>
  qexistsl_tac [`b`, `sz`] >> simp[] >>
  rpt strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `MEM (Ptr (Allocation aid) (SOME off))
    (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by simp[] >>
  `off < dimword (:256)` by metis_tac[loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word] >>
  metis_tac[dse_mstore_address_nat]
QED

val dse_static_read_overlaps_static_write_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\
    access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
    MEM (c,m) (source_memory_read_ranges inst s) /\
    read = bp_get_read_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      inst AddrSp_Memory /\
    read.ml_alloca = SOME (Allocation ra) /\ loc.ml_alloca = SOME (Allocation wa) /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation ra) /\
    ~allocation_is_dynamic (dfg_build_function fn) (Allocation wa) /\
    j < LENGTH h /\ dse_latest_events fn h j events /\
    dse_region_matches_history h events loc (SND (EL j h)) a n /\
    (!len. loc.ml_size = SOME len ==> n = len) /\
    a <= i /\ i < a+n /\ c <= i /\ i < c+m ==>
    may_overlap loc read``

val dse_static_site_below_dynamic_floor_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    k < LENGTH h /\ (FST (EL k h)).inst_opcode = DALLOCA /\
    FLOOKUP s.vs_allocas aid = SOME (b,z) ==>
    b + z <= w2n vs.vs_initial_fmp``

val _ =
  if type_of dse_static_read_overlaps_static_write_statement = bool andalso
     type_of dse_static_site_below_dynamic_floor_statement = bool
  then () else raise Fail "static overlap and floor statements must be bools"

Theorem dse_static_read_overlaps_static_write[local]:
  ^dse_static_read_overlaps_static_write_statement
Proof
  rpt strip_tac >>
  `m <> 0 /\ n <> 0` by decide_tac >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac dse_static_read_site >>
  drule_all_then strip_assume_tac dse_saved_static_site_current >>
  drule_then assume_tac frame_history_erasure >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule_all_then assume_tac o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv >>
  rename1 `FLOOKUP s.vs_allocas ra = SOME (br,zr)` >>
  rename1 `FLOOKUP s.vs_allocas wa = SOME (bw,zw)` >>
  `br <= i /\ i < br+zr /\ bw <= i /\ i < bw+zw` by decide_tac >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`aid` |-> `ra`, `aid'` |-> `wa`, `b` |-> `br`, `b'` |-> `bw`,
                  `sz` |-> `zr`, `sz'` |-> `zw`, `byte` |-> `i`]
            frameActivationSeparationTheory.alloca_inv_byte_unique) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`b` |-> `br`] dse_read_locations_overlap) >> fs[]
QED

Theorem dse_static_site_below_dynamic_floor[local]:
  ^dse_static_site_below_dynamic_floor_statement
Proof
  strip_tac >>
  `?ks kp kg kt. frame_reachable F vs C ks kp kg kt fn (FST (EL k h)) (SND (EL k h))` by
    (mp_tac (Q.INST [`i` |-> `k`, `j` |-> `FST (EL k h)`, `t` |-> `SND (EL k h)`]
               frame_history_observation_reachable) >> simp[]) >>
  pop_assum strip_assume_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn (FST (EL k h)) (SND (EL k h))` by
    (qpat_assum `frame_reachable F _ _ ks _ _ _ _ _ _` mp_tac >>
     PURE_ONCE_REWRITE_TAC [frame_reachable_cases] >> rpt strip_tac >> gvs[]) >>
  `ctx_has_dalloca C` by
    (simp[ctx_has_dalloca_def, EXISTS_MEM] >>
     qexists_tac `fn` >> simp[] >>
     metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts]) >>
  qpat_assum `frame_history _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp o
      MATCH_MP frame_history_erasure) >>
  qpat_x_assum `taintAgreeReadWindow$ptr_discipline_of F _ _ _ _`
    (mp_tac o REWRITE_RULE [ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
  strip_tac >>
  `allocas_below_fmp s` by metis_tac[] >>
  fs[allocas_below_fmp_def] >> metis_tac[]
QED

val dse_static_dynamic_spans_separate_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs /\
    EVERY (o2_ptr_ok ptrs) C.ctx_functions /\ wf_ssa fn /\
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ o2_stale_run_ok C vs /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))) /\
    access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
    MEM (c,m) (source_memory_read_ranges inst s) /\ m <> 0 /\ n <> 0 /\
    read = bp_get_read_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
      inst AddrSp_Memory /\
    read.ml_alloca = SOME (Allocation ra) /\ loc.ml_alloca = SOME (Allocation wa) /\
    (allocation_is_dynamic (dfg_build_function fn) (Allocation ra) <>
     allocation_is_dynamic (dfg_build_function fn) (Allocation wa)) /\
    j < LENGTH h /\ dse_latest_events fn h j events /\
    dse_region_matches_history h events loc (SND (EL j h)) a n /\
    MEM (a,n) (source_memory_write_ranges (FST (EL j h)) (SND (EL j h))) /\
    (allocation_is_dynamic (dfg_build_function fn) (Allocation wa) ==>
      ?ops v w. mem_write_ops (FST (EL j h)) = SOME ops /\ ops.iao_ofst = Var v /\
        lookup_var v (SND (EL j h)) = SOME w /\
        bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = [Ptr (Allocation wa) loc.ml_offset] /\
        ~bp_may_include_untracked_root (dfg_build_function fn)
          (bp_analyze (cfg_analyze fn) fn) [] v) ==>
    a + n <= c \/ c + m <= a``

val _ =
  if type_of dse_static_dynamic_spans_separate_statement = bool
  then () else raise Fail "mixed static and dynamic span statement is not a bool"

Theorem dse_static_dynamic_spans_separate[local]:
  ^dse_static_dynamic_spans_separate_statement
Proof
  rpt strip_tac >>
  Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation ra)`
  >- (`~allocation_is_dynamic (dfg_build_function fn) (Allocation wa)` by fs[] >>
      drule_all_then strip_assume_tac dse_dynamic_read_site >>
      drule_all_then strip_assume_tac dse_saved_static_site_current >>
      rename1 `FLOOKUP s.vs_allocas wa = SOME (bw,zw)` >>
      rename1 `SUC k < LENGTH h` >>
      `k < LENGTH h` by decide_tac >>
      drule_all_then assume_tac
        (Q.INST [`aid` |-> `wa`, `b` |-> `bw`, `z` |-> `zw`, `k` |-> `k`]
          dse_static_site_below_dynamic_floor) >>
      decide_tac) >>
  `allocation_is_dynamic (dfg_build_function fn) (Allocation wa)` by fs[] >>
  drule_all_then strip_assume_tac dse_static_read_site >>
  qpat_x_assum `allocation_is_dynamic _ (Allocation wa) ==> _`
    (drule_then strip_assume_tac) >>
  Cases_on `EL j h` >>
  rename1 `EL j h = (wi,u)` >>
  fs[] >>
  drule_all_then strip_assume_tac dse_saved_dynamic_write_site >>
  rename1 `events wa = SOME k` >>
  rename1 `FLOOKUP s.vs_allocas ra = SOME (br,zr)` >>
  `k < LENGTH h` by decide_tac >>
  drule_all_then assume_tac
    (Q.INST [`aid` |-> `ra`, `b` |-> `br`, `z` |-> `zr`, `k` |-> `k`]
      dse_static_site_below_dynamic_floor) >>
  qpat_x_assum `dse_region_matches_history h events loc u a n` mp_tac >>
  simp[o2DseOneStoreTheory.dse_region_matches_history_def] >>
  strip_tac >>
  rename1 `dse_root_region h u (SOME k) wa wb0 wz0` >>
  `dyn_alloc_site (FST (EL k h)) (SND (EL k h)) = SOME (wb0,wz0)` by
    metis_tac[dse_dalloca_region_is_site] >>
  gvs[] >> decide_tac
QED

val dse_free_byte_read_alias_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs /\
    wf_ssa fn /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ o2_stale_run_ok C vs /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel C fn s0))) /\
    access_ok lo G fn inst s /\ ~in_revert_forward fn s /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      dead_ids fn h s P /\
    dse_free_fresh fn dead_ids h s P Fr /\
    MEM (c,m) (source_memory_read_ranges inst s) /\ c <= i /\ i < c + m /\ i IN Fr ==>
    ?loc a n. MEM (loc,(a,n)) P /\
      dse_inst_reads_alias (dfg_build_function fn) FEMPTY
        (bp_analyze (cfg_analyze fn) fn) AddrSp_Memory loc inst``

val _ =
  if type_of dse_free_byte_read_alias_statement = bool
  then () else raise Fail "free byte read alias statement is not a bool"

Theorem dse_free_byte_read_alias[local]:
  ^dse_free_byte_read_alias_statement
Proof
  rpt strip_tac >>
  qpat_x_assum `dse_free_fresh _ _ _ _ _ _`
    (drule_then strip_assume_tac o REWRITE_RULE [dse_free_fresh_def]) >>
  rename1 `MEM (loc,(a,n)) P` >>
  rename1 `SUC j < LENGTH h` >>
  qexistsl_tac [`loc`, `a`, `n`] >> simp[] >>
  `!len. loc.ml_size = SOME len ==> n = len` by
    (qpat_x_assum `dse_pending_hist _ _ _ _ _ _ _` mp_tac >>
     simp[dse_pending_hist_def, EVERY_MEM] >>
     disch_then (qspec_then `(loc,(a,n))` mp_tac) >> simp[dse_entry_dead_def]) >>
  `m <> 0 /\ n <> 0 /\ j < LENGTH h` by decide_tac >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `read = bp_get_read_location (dfg_build_function fn)
    (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory` >>
  `may_overlap loc read` suffices_by
    (simp[Abbr `read`, dse_inst_reads_alias_def, memAliasDefsTheory.ma_may_alias_def] >>
     metis_tac[memLocPropsTheory.may_overlap_sym]) >>
  `(!off. loc.ml_alloca = NONE /\ loc.ml_offset = SOME off ==> a = off)` by
    (qpat_x_assum `dse_region_matches_history _ _ _ _ _ _` mp_tac >>
     Cases_on `loc.ml_alloca` >>
     simp[o2DseOneStoreTheory.dse_region_matches_history_def]) >>
  Cases_on `read.ml_alloca = NONE \/ loc.ml_alloca = NONE`
  >- (mp_tac (Q.INST [`dfg` |-> `dfg_build_function fn`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`]
               dse_read_overlap_unallocated) >>
      simp[Abbr `read`]) >>
  `?ra wa. read.ml_alloca = SOME (Allocation ra) /\ loc.ml_alloca = SOME (Allocation wa)` by
    (namedCases_on `read.ml_alloca` ["", "rd"] >>
     namedCases_on `loc.ml_alloca` ["", "wr"] >> gvs[] >>
     Cases_on `rd` >> Cases_on `wr` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `?ptrs. EVERY (o2_ptr_ok ptrs) C.ctx_functions` by
    (qpat_x_assum `taintAgreeReadWindow$ptr_discipline_of F _ _ _ _` mp_tac >>
     simp[ptr_discipline_of_run_ok, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `Abbrev (read = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation ra) =
            allocation_is_dynamic (dfg_build_function fn) (Allocation wa)`
  >- (Cases_on `allocation_is_dynamic (dfg_build_function fn) (Allocation ra)`
      >- (`allocation_is_dynamic (dfg_build_function fn) (Allocation wa)` by fs[] >>
          `dse_dynamic_root fn read = SOME ra /\ dse_dynamic_root fn loc = SOME wa` by
            simp[dse_dynamic_root_def] >>
          pop_assum strip_assume_tac >>
          qpat_x_assum `!aid. dse_dynamic_root fn loc = SOME aid ==> _`
            (qspec_then `wa` mp_tac) >>
          simp[] >> strip_tac >>
          Cases_on `EL j h` >>
          rename1 `EL j h = (wi,u)` >>
          mp_tac dse_dynamic_read_overlaps_dynamic_write >> fs[]) >>
      `~allocation_is_dynamic (dfg_build_function fn) (Allocation wa)` by fs[] >>
      mp_tac dse_static_read_overlaps_static_write >> simp[]) >>
  mp_tac (Q.INST [`ra` |-> `ra`, `wa` |-> `wa`] dse_static_dynamic_spans_separate) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    qpat_x_assum `!aid. dse_dynamic_root fn loc = SOME aid ==> _` (qspec_then `wa` mp_tac) >>
    simp[dse_dynamic_root_def] >> metis_tac[]) >>
  decide_tac
QED

Theorem dse_kept_reads_no_free[local]:
    frame_history vs0 ctx stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 ctx /\ vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted /\
    o1_run_state_ok vs0 /\ wf_ssa fn /\
    taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo ctx vs0 /\ mem_inv raw_mem_ok ctx vs0 /\
    o2_stale_run_ok ctx vs0 /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs0 ctx stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    (!fuel s0. fn_entry_state fn s0 ==>
       le_dyn_arith_ok fn (frame_visits [] (trace_function fuel ctx fn s0))) /\
    cfg = cfg_analyze fn /\ bp = bp_analyze cfg fn /\
    inst.inst_id NOTIN dead_ids /\
    dse_pending_hist cfg bp dead_ids fn h s P /\
    dse_free_fresh fn dead_ids h s P Fr ==>
    (~in_revert_forward fn s ==> dse_reads_none Fr inst s)
Proof
  rpt strip_tac >>
  qpat_x_assum `bp = bp_analyze cfg fn` SUBST_ALL_TAC >>
  qpat_x_assum `cfg = cfg_analyze fn` SUBST_ALL_TAC >>
  `access_ok lo G fn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `wf_function fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `i < off + len` by decide_tac >>
  drule_all_then strip_assume_tac dse_free_byte_read_alias >>
  drule_all_then (irule o NOT_ELIM) dse_pending_hist_kept_no_alias >>
  first_assum ACCEPT_TAC
QED

val dse_single_pass_forward_revert_ptr_state_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs /\
    fn_inst_wf fn /\ EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids /\
      is_memory_def_opcode AddrSp_Memory i.inst_opcode ==>
      effects_in_space AddrSp_Memory i) /\
    inst.inst_opcode = REVERT /\ in_revert_forward fn s /\
    taint_agree dyn D Fr tn s t /\ taint_below_free Fr tg tn /\
    fn' = dse_single_pass ids AddrSp_Memory fn /\
    o1_ctx_shape_at ShapeO2 C' /\ frame_reachable F vt C' stk' PG' G' tg fn' inst t ==>
    ptr_state_ok lo G' tg fn' (dse_inst ids AddrSp_Memory inst) t``

val _ =
  if type_of dse_single_pass_forward_revert_ptr_state_statement = bool
  then () else raise Fail "forwarding REVERT target pointer statement is not a bool"

Theorem dse_single_pass_forward_revert_ptr_state[local]:
  ^dse_single_pass_forward_revert_ptr_state_statement
Proof
  strip_tac >>
  `dse_inst ids AddrSp_Memory inst = inst` by
    simp[dse_inst_def, is_memory_def_opcode_def, is_terminator_def] >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  `in_revert_forward fn' t` by
    (mp_tac dse_single_pass_revert_forward >> simp[]) >>
  qpat_x_assum `fn' = dse_single_pass _ _ _` kall_tac >>
  `taint_ok fn tn inst s` by
    (drule_then assume_tac frame_history_erasure >>
     mp_tac (Q.INST [`retaint` |-> `F`] frame_reachable_while_not_decode_stop) >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >> strip_tac >>
     qpat_x_assum `taintAgreeReadWindow$ptr_discipline_of F _ _ _ _` mp_tac >>
     simp[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >>
     metis_tac[]) >>
  `EVERY wf_function C'.ctx_functions /\ EVERY (\f. EVERY inst_wf (fn_insts f)) C'.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, fn_inst_wf_def,
        fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn')` by
    (drule_then (assume_tac o CONJUNCT1) frame_reachable_functions_member >>
     qpat_x_assum `EVERY wf_function C'.ctx_functions`
       (qspec_then `fn'` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[wf_function_def]) >>
  `active_inst fn' inst t` by
    (qpat_assum `frame_reachable F vt C' _ _ _ _ _ _ _` mp_tac >>
     PURE_ONCE_REWRITE_TAC [frame_reachable_cases] >> rpt strip_tac >> gvs[]) >>
  `?bb k. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
         revert_forward_pair bb k t.vs_inst_idx` by
    (drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
     qpat_x_assum `in_revert_forward fn' t` mp_tac >>
     simp[in_revert_forward_def, revert_forward_at_def] >> strip_tac
     >- gvs[revert_forward_pair_def] >>
     metis_tac[]) >>
  drule_then (qx_choose_then `ht` assume_tac)
    concretizePtrChronologicalHistoryTheory.ptr_reachable_has_chrono_history >>
  `DISJOINT (range_bytes (source_memory_read_ranges inst t)) tg.t_mem` by
    (mp_tac (Q.INST [`vs` |-> `vt`, `C` |-> `C'`, `h` |-> `ht`, `i` |-> `k`,
                    `j` |-> `t.vs_inst_idx`,
                    `a` |-> `concretizePtrChronologicalHistory$ptr_observe stk' PG' G' tg fn' inst t`]
      ptrForwardRevertTaintPropsTheory.ptr_chrono_forward_revert_range_clean) >>
     simp[concretizePtrChronologicalHistoryTheory.ptr_observe_def]) >>
  `!op. MEM op inst.inst_operands ==> op_taint tg op = {}` by
    (rpt strip_tac >>
     `op_taint tn op = {}` by
       (qpat_x_assum `taint_ok fn tn inst s`
          (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
     Cases_on `op` >> fs[op_taint_def] >> metis_tac[SUBSET_EMPTY]) >>
  simp[ptr_state_ok_def, access_ok_def, taint_ok_def] >>
  fs[IN_DISJOINT, range_bytes_def, PULL_EXISTS] >> metis_tac[]
QED

val dse_ordinary_revert_payload_statement =
  ``frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\ taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs /\
    inst.inst_opcode = REVERT /\ ~in_revert_forward fn s /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ dse_reads_none Fr inst s /\
    step_inst_base inst s = Abort Revert_abort se ==>
    ?te. step_inst_base inst t = Abort Revert_abort te /\
         te.vs_returndata = se.vs_returndata``

val _ =
  if type_of dse_ordinary_revert_payload_statement = bool
  then () else raise Fail "ordinary REVERT payload statement is not a bool"

Theorem dse_ordinary_revert_payload:
  ^dse_ordinary_revert_payload_statement
Proof
  strip_tac >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >> metis_tac[]) >>
  qpat_x_assum `step_inst_base inst s = Abort Revert_abort se` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> strip_tac >> gvs[GSYM read_memory_def] >>
  rename1 `inst.inst_operands = [addr;szop]` >>
  rename1 `eval_operand addr s = SOME p` >>
  rename1 `eval_operand szop s = SOME len` >>
  `!op. MEM op inst.inst_operands ==> eval_operand op t = eval_operand op s` by
    (rpt strip_tac >>
     `op_taint tn op = {}` by
       (qpat_x_assum `taint_ok fn tn inst s`
          (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
     metis_tac[taint_agree_operand_clean]) >>
  `MEM (w2n p,w2n len) (source_memory_read_ranges inst s)` by
    simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
  `!i. w2n p <= i /\ i < w2n p + w2n len ==> i NOTIN tn.t_mem` by
    (qpat_x_assum `taint_ok fn tn inst s`
       (qspecl_then [`w2n p`, `w2n len`] mp_tac o CONJUNCT2 o
          REWRITE_RULE [taint_ok_def]) >>
     simp[] >> metis_tac[]) >>
  `read_memory (w2n p) (w2n len) s = read_memory (w2n p) (w2n len) t` by
    (irule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`] taint_agree_reachable_clean_read) >>
     qexistsl_tac [`C`, `D`, `G`, `o2_ptr_ok`, `PG`, `Fr`, `fn`, `inst`, `lo`, `stk`, `tn`, `vs`] >>
     simp[] >> metis_tac[ADD_COMM]) >>
  `eval_operand addr t = SOME p /\ eval_operand szop t = SOME len` by
    (qpat_x_assum `!op. MEM op inst.inst_operands ==> _` mp_tac >> simp[MEM] >> metis_tac[]) >>
  fs[step_inst_base_opcode_eqs, revert_state_def, set_returndata_def, GSYM read_memory_def]
QED

val dse_forward_revert_payload_statement =
  ``frame_reachable F vs C stk PG G tn fn inst s /\
    frame_reachable F vt C' stk' PG' G' tg fn' inst t /\
    EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions /\
    EVERY (\f. ALL_DISTINCT (fn_labels f)) C'.ctx_functions /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    revert_forward_pair bb s.vs_inst_idx j /\
    revert_forward_pair bb' t.vs_inst_idx j' /\
    taint_ok fn tn inst s /\ taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    exec_block k C bb s = Abort Revert_abort se /\
    exec_block k' C' bb' t = Abort Revert_abort te ==>
    te.vs_returndata = se.vs_returndata``

val _ =
  if type_of dse_forward_revert_payload_statement = bool
  then () else raise Fail "forwarding REVERT payload statement is not a bool"

Theorem dse_forward_revert_payload:
  ^dse_forward_revert_payload_statement
Proof
  strip_tac >>
  `MEM fn C.ctx_functions /\ MEM fn' C'.ctx_functions` by
    metis_tac[frame_reachable_functions_member] >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    fs[EVERY_MEM] >>
  `active_inst fn inst s /\ active_inst fn' inst t` by
    (conj_tac >|
       [qpat_assum `frame_reachable F vs C _ _ _ _ _ _ _` mp_tac,
        qpat_assum `frame_reachable F vt C' _ _ _ _ _ _ _` mp_tac] >>
     PURE_ONCE_REWRITE_TAC [frame_reachable_cases] >> rpt strip_tac >> gvs[]) >>
  `get_instruction bb s.vs_inst_idx = SOME inst /\
   get_instruction bb' t.vs_inst_idx = SOME inst` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup,
              optionTheory.SOME_11] >>
  `inst.inst_opcode = RETURNDATACOPY /\ ?dst src sz. inst.inst_operands = [dst;src;sz]` by
    (qpat_x_assum `revert_forward_pair bb _ _`
       (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
     gvs[] >> metis_tac[]) >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> drule taint_agree_operand_clean >>
     disch_then irule >>
     qpat_assum `taint_ok fn tn inst s`
       (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
     fs[]) >>
  `s.vs_returndata = t.vs_returndata` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  `(!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
       eval_operand p s = eval_operand q s) /\
   (!p q. same_after_assigns (REVERSE (TAKE t.vs_inst_idx bb'.bb_instructions)) p q ==>
       eval_operand p t = eval_operand q t)` by
    (conj_tac >> rpt strip_tac >>
     irule frameReachableAssignAliasTheory.frame_reachable_same_after_assigns_eval >>
     goal_assum (drule_at Any) >> simp[] >>
     metis_tac[lookup_block_MEM, lookup_block_label]) >>
  qpat_assum `exec_block k C bb s = _`
    (mp_then Any mp_tac fmpStageOpFrameForwardAbortTheory.fmp_payload_forward_slice) >>
  disch_then (qspecl_then [`sz`, `src`, `j`, `inst`, `dst`] mp_tac) >>
  simp[] >> strip_tac >>
  qpat_assum `exec_block k' C' bb' t = _`
    (mp_then Any mp_tac fmpStageOpFrameForwardAbortTheory.fmp_payload_forward_slice) >>
  disch_then (qspecl_then [`sz`, `src`, `j'`, `inst`, `dst`] mp_tac) >>
  simp[] >> strip_tac >>
  metis_tac[optionTheory.SOME_11]
QED

val dse_kept_reads_ordinary_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ o2_stale_run_ok C vs /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      dead_ids fn h s P /\
    dse_free_fresh fn dead_ids h s P Fr /\ inst.inst_id NOTIN dead_ids /\
    (in_revert_forward fn s ==> inst.inst_opcode <> REVERT) ==>
    dse_reads_none Fr inst s``

Theorem dse_kept_reads_ordinary[local]:
  ^dse_kept_reads_ordinary_statement
Proof
  strip_tac >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  Cases_on `in_revert_forward fn s`
  >- (drule_then assume_tac frame_history_active >>
      `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
      drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
      `revert_forward_at bb s.vs_inst_idx` by fs[in_revert_forward_def] >>
      drule_all memSafeRunTheory.revert_forward_at_opcode >>
      fs[source_memory_read_ranges_def]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  drule_all_then assume_tac dse_frame_history_dyn_arith_ok >>
  mp_tac (Q.INST [`vs0` |-> `vs`, `ctx` |-> `C`,
                  `cfg` |-> `cfg_analyze fn`,
                  `bp` |-> `bp_analyze (cfg_analyze fn) fn`]
           dse_kept_reads_no_free) >>
  simp[]
QED

val dse_pair_kept_abort_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ o2_stale_run_ok C vs /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      dead_ids fn h s P /\
    dse_free_fresh fn dead_ids h s P Fr /\ inst.inst_id NOTIN dead_ids /\
    inst.inst_opcode <> INVOKE /\ taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    step_inst_base inst s = Abort reason se ==>
    ?te. step_inst_base inst t = Abort reason te /\
         (reason = Revert_abort /\ ~in_revert_forward fn s ==>
          te.vs_returndata = se.vs_returndata)``

val _ =
  if type_of dse_pair_kept_abort_statement = bool
  then () else raise Fail "kept abort statement is not a bool"

Theorem dse_pair_kept_abort[local]:
  ^dse_pair_kept_abort_statement
Proof
  strip_tac >>
  drule_then assume_tac frame_history_active >>
  drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
    frame_history_erasure >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `inst_wf inst` by
    (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  Cases_on `in_revert_forward fn s /\ inst.inst_opcode = REVERT`
  >- (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`, `X` |-> `Fr`]
       (Q.INST_TYPE [`:'a` |-> `:ir_function`] taint_agree_assert_step)) >>
      simp[] >> metis_tac[]) >>
  `dse_reads_none Fr inst s` by
    (mp_tac dse_kept_reads_ordinary >> simp[] >> metis_tac[]) >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [terminates_def]
      (Q.INST [`r` |-> `Abort reason se`] dse_pair_kept_base)) >>
  qexists_tac `t'` >> simp[] >> strip_tac >>
  qpat_x_assum `reason = Revert_abort` SUBST_ALL_TAC >>
  Cases_on `inst.inst_opcode = REVERT`
  >- (qpat_assum `o1_run_state_ok vs` (strip_assume_tac o REWRITE_RULE [o1_run_state_ok_def]) >>
      drule_all_then strip_assume_tac dse_ordinary_revert_payload >> gvs[]) >>
  `se.vs_returndata = [] /\ t'.vs_returndata = []` by
    metis_tac[passSharedFrameTheory.step_inst_base_nonrevert_revert_empty] >>
  simp[]
QED

val dse_pair_enters_block_statement =
  ``taint_agree dyn D Fr tn s t /\ taint_below_free Fr tg tn /\
    enters_block fn s s1 /\ fn' = dse_single_pass ids AddrSp_Memory fn ==>
    ?t1. enters_block fn' t t1 /\
         taint_agree dyn D Fr (entry_taint_vars fn s tn) s1 t1 /\
         taint_below_free Fr (entry_taint_vars fn' t tg) (entry_taint_vars fn s tn) /\
         entry_prov fn' t G = entry_prov fn s G``

val _ =
  if type_of dse_pair_enters_block_statement = bool
  then () else raise Fail "paired block entry statement is not a bool"

Theorem dse_pair_enters_block[local]:
  ^dse_pair_enters_block_statement
Proof
  strip_tac >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  fs[enters_block_def] >>
  drule_all_then strip_assume_tac taint_agree_eval_phis >>
  `!is. phis_prov s.vs_prev_bb G (MAP (dse_inst ids AddrSp_Memory) is) =
         phis_prov s.vs_prev_bb G is /\
        phis_taint s.vs_prev_bb tg (MAP (dse_inst ids AddrSp_Memory) is) =
         phis_taint s.vs_prev_bb tg is` by
    (Induct >> simp[phis_prov_def, phis_taint_def] >> gen_tac >>
     Cases_on `h.inst_opcode = PHI`
     >- gvs[dse_inst_phi, phis_prov_def, phis_taint_def] >>
     Cases_on `h.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory h.inst_opcode` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def,
          phis_prov_def, phis_taint_def]) >>
  `!is. phis_taint s.vs_prev_bb (tn with t_mem := tn.t_mem UNION Fr) is =
         phis_taint s.vs_prev_bb tn is` by
    (Induct >> simp[phis_taint_def, phi_taint_def] >>
     rpt strip_tac >> rpt CASE_TAC >> simp[op_taint_widen_memory]) >>
  `taint_below tg (tn with t_mem := tn.t_mem UNION Fr)` by
    fs[op_taint_widen_memory] >>
  `vars_below (phis_taint s.vs_prev_bb tg bb.bb_instructions)
     (phis_taint s.vs_prev_bb (tn with t_mem := tn.t_mem UNION Fr) bb.bb_instructions)` by
    metis_tac[phis_taint_mono] >>
  qexists `t1 with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  simp[enters_block_def, lookup_block_dse_single_pass, block_map_transform_def,
       eval_phis_dse, phi_prefix_length_dse, entry_taint_vars_def, entry_prov_def,
       taint_agree_inst_idx] >>
  gvs[op_taint_def, taint_agree_inst_idx]
QED

val dse_decode_abort_payload_statement =
  ``decode_stop G tn fn s /\ taint_agree dyn D Fr tn s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    bb' = block_map_transform (dse_inst ids AddrSp_Memory) bb /\
    exec_block k C bb s = Abort Revert_abort se ==>
    ?te. exec_block k' C' bb' t = Abort Revert_abort te /\
         te.vs_returndata = se.vs_returndata``

val _ =
  if type_of dse_decode_abort_payload_statement = bool
  then () else raise Fail "paired decode-abort payload statement is not a bool"

Theorem dse_decode_abort_payload[local]:
  ^dse_decode_abort_payload_statement
Proof
  strip_tac >>
  drule_all_then strip_assume_tac decode_stop_at_block >>
  `se.vs_returndata = []` by
    (mp_tac (Q.INST [`fuel` |-> `k`, `ctx` |-> `C`]
       decodeAbortBlockTheory.decode_abort_prefix_exec_block_empty) >> simp[]) >>
  `t.vs_inst_idx = s.vs_inst_idx /\ t.vs_labels = s.vs_labels /\
   t.vs_call_ctx = s.vs_call_ctx /\ t.vs_returndata = s.vs_returndata /\
   t.vs_code = s.vs_code /\ t.vs_data_section = s.vs_data_section` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  `!v. op_taint tn (Var v) = {} ==> lookup_var v t = lookup_var v s` by
    (rpt strip_tac >>
     drule_all taint_agree_operand_clean >> simp[eval_operand_def]) >>
  `!v. IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)` by
    (gen_tac >> drule taint_agree_operand_defined >>
     disch_then (qspec_then `Var v` mp_tac) >>
     simp[eval_operand_def]) >>
  `decode_abort_prefix_at bb t` by
    (mp_tac decode_prefix_reloc_ok_identity >>
     simp[decodeAbortDefsTheory.decode_abort_prefix_at_def]) >>
  `!i inst. get_instruction bb i = SOME inst /\
     (decodeAbortDefs$pure_decode_opcode inst.inst_opcode \/
      MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
     get_instruction bb' i = SOME inst` by
    (rpt strip_tac >> simp[get_instruction_dse] >>
     Cases_on `inst.inst_opcode` >>
     gvs[dse_inst_def, is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
         venomEffectsTheory.empty_effects_def,
         decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  drule_all_then (qspecl_then [`k'`, `C'`] strip_assume_tac)
    (Q.INST [`s` |-> `t`, `tb` |-> `bb'`]
       decodeAbortBlockTheory.decode_abort_prefix_block_replay) >>
  qexists_tac `post` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `se.vs_returndata = []` SUBST1_TAC >>
  qpat_assum `post = _` (mp_tac o Q.AP_TERM `\u. u.vs_returndata`) >>
  simp[NoAsms, revert_state_def, set_returndata_def]
QED

val dse_forward_copy_block_abort_statement =
  ``revert_forward_pair bb s.vs_inst_idx j /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    bb' = block_map_transform (dse_inst ids AddrSp_Memory) bb /\
    (!i. MEM i bb.bb_instructions /\ i.inst_id IN ids /\
      is_memory_def_opcode AddrSp_Memory i.inst_opcode ==>
      effects_in_space AddrSp_Memory i) /\
    taint_ok fn tn inst s /\ taint_agree dyn D Fr tn s t /\
    exec_block k C bb s = Abort reason se ==>
    ?te. exec_block k' C' bb' t = Abort reason te /\
         (reason = Revert_abort \/ te.vs_returndata = se.vs_returndata)``

val _ =
  if type_of dse_forward_copy_block_abort_statement = bool
  then () else raise Fail "matched forwarding-copy abort statement is not a bool"

Theorem dse_forward_copy_block_abort:
  ^dse_forward_copy_block_abort_statement
Proof
  strip_tac >>
  `t.vs_inst_idx = s.vs_inst_idx /\ t.vs_labels = s.vs_labels /\
   t.vs_returndata = s.vs_returndata` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  `!v x. FLOOKUP s.vs_vars v = SOME x ==> ?y. FLOOKUP t.vs_vars v = SOME y` by
    (drule taint_agree_var_domain >> simp[FLOOKUP_DEF]) >>
  qpat_assum `revert_forward_pair bb _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  `inst1 = inst` by fs[] >> pop_assum SUBST_ALL_TAC >>
  rename1 `inst.inst_operands = [dst;src;sz]` >>
  `!d. d <= j - s.vs_inst_idx ==>
       get_instruction bb (s.vs_inst_idx + d) =
       get_instruction bb' (t.vs_inst_idx + d)` by
    (rpt strip_tac >> asm_rewrite_tac[get_instruction_dse] >>
     Cases_on `get_instruction bb (s.vs_inst_idx + d)` >> simp[] >>
     rename1 `get_instruction bb (s.vs_inst_idx + d) = SOME i` >>
     `MEM i bb.bb_instructions` by
       (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
     `i.inst_opcode = ASSIGN \/ i.inst_opcode = RETURNDATACOPY \/ i.inst_opcode = REVERT` by
       (Cases_on `d = 0` >- gvs[] >>
        Cases_on `s.vs_inst_idx + d = j` >- gvs[] >>
        `s.vs_inst_idx < s.vs_inst_idx + d /\ s.vs_inst_idx + d < j` by decide_tac >>
        metis_tac[]) >>
     simp[dse_inst_def, is_memory_def_opcode_def, is_terminator_def,
          venomEffectsTheory.write_effects_def, venomEffectsTheory.empty_effects_def] >>
     `i.inst_id NOTIN ids` suffices_by simp[] >>
     strip_tac >>
     `is_memory_def_opcode AddrSp_Memory i.inst_opcode` by
       simp[is_memory_def_opcode_def, is_terminator_def, venomEffectsTheory.write_effects_def] >>
     qpat_x_assum `!x. MEM x bb.bb_instructions /\ _ ==> _` drule_all >>
     simp[effects_in_space_def, venomEffectsTheory.read_effects_def,
          venomEffectsTheory.write_effects_def, SUBSET_DEF]) >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> drule taint_agree_operand_clean >>
     disch_then irule >>
     qpat_assum `taint_ok fn tn inst s`
       (qspec_then `op` mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
     fs[]) >>
  irule fmpStageOpFrameForwardAbortTheory.fmp_forward_available_abort_at >>
  qexistsl_tac [`C`, `bb`, `dst`, `k`, `inst`, `j`, `s`, `src`, `sz`] >>
  fs[] >> metis_tac[]
QED

val dse_pair_step_prov_statement =
  ``inst_wf inst /\ inst.inst_opcode <> DLOAD /\
    (inst.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode ==>
     effects_in_space AddrSp_Memory inst) /\
    target = dse_inst ids AddrSp_Memory inst /\
    taint_agree dyn D Fr tn s t /\ taint_agree dyn D Fr' tn' s' t' /\
    step_inst_base inst s = OK s' /\ step_inst_base target t = OK t' ==>
    step_prov PG G target t' = step_prov PG G inst s' /\
    dse_stale_step G stale target t = dse_stale_step G stale inst s``

val _ =
  if type_of dse_pair_step_prov_statement = bool
  then () else raise Fail "paired provenance step statement is not a bool"

Theorem dse_pair_step_prov[local]:
  ^dse_pair_step_prov_statement
Proof
  strip_tac >>
  Cases_on `inst.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode`
  >- (`effects_in_space AddrSp_Memory inst` by simp[] >>
      qpat_x_assum `inst.inst_id IN ids /\ _` strip_assume_tac >>
      drule_all is_memory_def_opcode_memory_effects_in_space >>
      strip_tac >>
      gvs[inst_wf_def, dse_inst_def, passSharedDefsTheory.mk_nop_inst_def,
          step_prov_def, set_prov_def, out_prov_def, DRESTRICT_UNIV,
          o2DseStaleTheory.dse_stale_step_def]) >>
  `target = inst` by fs[dse_inst_def] >> pop_assum SUBST_ALL_TAC >>
  `s.vs_fmp = t.vs_fmp /\ s.vs_initial_fmp = t.vs_initial_fmp` by
    (qpat_assum `taint_agree dyn D Fr tn s t` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `s'.vs_allocas = t'.vs_allocas /\ s'.vs_fmp = t'.vs_fmp` by
    (qpat_assum `taint_agree dyn D Fr' tn' s' t'` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  simp[step_prov_def, out_prov_def, o2DseStaleTheory.dse_stale_step_def] >>
  Cases_on `inst.inst_opcode = DALLOCA` >> simp[] >>
  mp_tac (Q.INST [`i` |-> `inst`, `s` |-> `s`, `s'` |-> `s'`]
    lowerDloadPtrDallocaTheory.dalloca_step_success) >>
  simp[step_inst_non_invoke] >> strip_tac >>
  mp_tac (Q.INST [`i` |-> `inst`, `s` |-> `t`, `s'` |-> `t'`]
    lowerDloadPtrDallocaTheory.dalloca_step_success) >>
  simp[step_inst_non_invoke] >> strip_tac >>
  fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

val dse_active_inst_statement =
  ``active_inst fn inst s /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx ==>
    active_inst (dse_single_pass ids AddrSp_Memory fn)
      (dse_inst ids AddrSp_Memory inst) t``

val dse_pair_kept_next_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass dead_ids AddrSp_Memory fn)
      inst t hs' h' /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ o2_stale_run_ok C vs /\
    fn_inst_ids_distinct fn /\ inst.inst_id NOTIN dead_ids /\
    ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    inst.inst_opcode <> DLOAD /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn dead_ids h s P Fr /\
    step_inst_base inst s = OK s' /\ s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    active_inst fn inst1 s1 /\
    P' = FILTER (\(_, (b,z)).
      ~EXISTS (\(a,n). a <= b /\ b + z <= a + n) (step_writes inst s s')) P /\
    Fr' = (Fr DIFF range_bytes (step_writes inst s s')) DIFF
          (step_taint inst s s' tn).t_mem ==>
    ?t' t1.
      step_inst_base inst t = OK t' /\ t1 = t' with vs_inst_idx := SUC t.vs_inst_idx /\
      frame_history vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' PG (step_prov PG G inst s') (step_taint inst t t' tg)
        (dse_single_pass dead_ids AddrSp_Memory fn) (dse_inst dead_ids AddrSp_Memory inst1)
        t1 hs' (h' ++ [(dse_inst dead_ids AddrSp_Memory inst1,t1)]) /\
      taint_agree (ctx_has_dalloca C) D Fr' (step_taint inst s s' tn) s1 t1 /\
      taint_below_free Fr' (step_taint inst t t' tg) (step_taint inst s s' tn) /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
        dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
      EVERY (\(_,(_,z)). 0 < z) P' /\
      dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr' /\
      dse_stale_step G stale inst t = dse_stale_step G stale inst s``

val _ =
  if List.all (fn tm => type_of tm = bool)
       [dse_kept_reads_ordinary_statement, dse_active_inst_statement, dse_pair_kept_next_statement]
  then () else raise Fail "kept successor statements are not all bool"

Theorem dse_active_inst[local]:
  ^dse_active_inst_statement
Proof
  simp[active_inst_def, dse_single_pass_def, function_map_transform_def, MEM_MAP] >>
  strip_tac >> qexists_tac `block_map_transform (dse_inst ids AddrSp_Memory) bb` >>
  simp[block_map_transform_def, EL_MAP] >> metis_tac[]
QED

Theorem dse_active_inst_pullback[local]:
    active_inst (dse_single_pass ids AddrSp_Memory fn) j t /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx ==>
    ?inst. active_inst fn inst s /\ j = dse_inst ids AddrSp_Memory inst
Proof
  simp[active_inst_def, dse_single_pass_def, function_map_transform_def, MEM_MAP] >>
  strip_tac >> gvs[block_map_transform_def, EL_MAP] >> metis_tac[]
QED

Theorem dse_pair_kept_next[local]:
  ^dse_pair_kept_next_statement
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (assume_tac o MATCH_MP frame_history_active) >>
  `step_inst 0 C inst s = OK s'` by simp[step_inst_non_invoke] >>
  `frame_history vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn)
      fn inst1 s1 hs (h ++ [(inst1,s1)])` by
    (qpat_assum `s1 = _` SUBST_ALL_TAC >>
     metis_tac[frame_history_next]) >>
  `dse_reads_none Fr inst s` by
    (`inst.inst_opcode <> REVERT` by (strip_tac >> fs[is_terminator_def]) >>
     mp_tac dse_kept_reads_ordinary >> simp[]) >>
  mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`,
                   `G1` |-> `step_prov PG G inst s'`]
            dse_pair_kept_ok_filtered) >>
  asm_rewrite_tac[] >> strip_tac >>
  `inst_wf inst` by
    (drule_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member))
       frame_history_erasure >>
     `fn_inst_wf fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  `dse_inst dead_ids AddrSp_Memory inst = inst` by simp[dse_inst_def] >>
  mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`, `ids` |-> `dead_ids`,
                   `target` |-> `inst`, `tn'` |-> `step_taint inst s s' tn`]
            dse_pair_step_prov) >>
  asm_rewrite_tac[] >> strip_tac >>
  `t.vs_inst_idx = s.vs_inst_idx /\ t'.vs_current_bb = s'.vs_current_bb` by
    (qpat_assum `taint_agree _ _ Fr _ s t` (mp_tac o MATCH_MP taint_agree_frame) >>
     qpat_assum `taint_agree _ _ _ _ s' t'` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  qabbrev_tac `t1 = t' with vs_inst_idx := SUC t.vs_inst_idx` >>
  `active_inst (dse_single_pass dead_ids AddrSp_Memory fn)
      (dse_inst dead_ids AddrSp_Memory inst1) t1` by
    (irule dse_active_inst >> qexists_tac `s1` >>
     fs[Abbr `t1`]) >>
  `step_inst 0 C' inst t = OK t'` by simp[step_inst_non_invoke] >>
  `frame_history vs C' stk' PG (step_prov PG G inst t') (step_taint inst t t' tg)
      (dse_single_pass dead_ids AddrSp_Memory fn) (dse_inst dead_ids AddrSp_Memory inst1)
      t1 hs' (h' ++ [(dse_inst dead_ids AddrSp_Memory inst1,t1)])` by
    (qunabbrev_tac `t1` >>
     metis_tac[frame_history_next, frame_history_active]) >>
  qexistsl_tac [`t'`, `t1`] >>
  gvs[Abbr `t1`, taint_agree_inst_idx]
QED

val dse_pair_block_next_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass ids AddrSp_Memory fn) inst t hs' h' /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ inst_wf inst /\
    taint_ok fn tn inst s /\ is_terminator inst.inst_opcode /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    dse_pending_hist (cfg_analyze fn) bp ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn ids h s P Fr /\
    step_inst_base inst s = OK s' /\ ~s'.vs_halted /\
    enters_block fn s' s1 /\ active_inst fn inst1 s1 ==>
    ?t' t1. step_inst_base inst t = OK t' /\ ~t'.vs_halted /\
      enters_block (dse_single_pass ids AddrSp_Memory fn) t' t1 /\
      frame_history vs C stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' PG (entry_prov fn s' G)
        (entry_taint_vars (dse_single_pass ids AddrSp_Memory fn) t' tg)
        (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1)
        t1 hs' (h' ++ [(dse_inst ids AddrSp_Memory inst1,t1)]) /\
      taint_agree (ctx_has_dalloca C) D Fr (entry_taint_vars fn s' tn) s1 t1 /\
      taint_below_free Fr (entry_taint_vars (dse_single_pass ids AddrSp_Memory fn) t' tg)
        (entry_taint_vars fn s' tn) /\
      dse_pending_hist (cfg_analyze fn) bp ids fn (h ++ [(inst1,s1)]) s1 P /\
      dse_free_fresh fn ids (h ++ [(inst1,s1)]) s1 P Fr``

val dse_pair_context_entry_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
    enters_block fn s0 s /\ active_inst fn inst s /\ fn' = dse_single_pass (ids fn) AddrSp_Memory fn ==>
    C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\ enters_block fn' s0 s /\
    frame_history vs C [] [] FEMPTY entry_taint fn inst s [] [(inst,s)] /\
    frame_history vs C' [] [] FEMPTY entry_taint fn' (dse_inst (ids fn) AddrSp_Memory inst) s []
      [(dse_inst (ids fn) AddrSp_Memory inst,s)] /\
    taint_agree (ctx_has_dalloca C) D {} entry_taint s s /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn) fn [(inst,s)] s [] /\
    dse_free_fresh fn (ids fn) [(inst,s)] s [] {}``

val _ =
  if List.all (fn tm => type_of tm = bool)
       [dse_pair_block_next_statement, dse_pair_context_entry_statement]
  then () else raise Fail "paired block and context entry statements are not both bool"

Theorem dse_pair_context_entry[local]:
  ^dse_pair_context_entry_statement
Proof
  strip_tac >>
  `C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME fn'` by
    (mp_tac (Q.SPECL [`name`, `C.ctx_functions`,
        `\f. dse_single_pass (ids f) AddrSp_Memory f`] lookup_function_map) >>
     simp[dse_single_pass_def, function_map_transform_def]) >>
  `fn_entry_label fn' = SOME lbl` by
    (qpat_assum `fn' = _` SUBST_ALL_TAC >> Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, dse_single_pass_def,
         function_map_transform_def, block_map_transform_def]) >>
  `enters_block fn' s0 s` by
    (fs[enters_block_def, lookup_block_dse_single_pass] >>
     qexistsl_tac [`block_map_transform (dse_inst (ids fn) AddrSp_Memory) bb`, `s_phi`] >>
     gvs[block_map_transform_def, eval_phis_dse, phi_prefix_length_dse]) >>
  `active_inst fn' (dse_inst (ids fn) AddrSp_Memory inst) s` by
    (qpat_assum `fn' = _` SUBST_ALL_TAC >> irule dse_active_inst >>
     qexists_tac `s` >> simp[]) >>
  asm_rewrite_tac[] >> conj_tac
  >- (irule frame_history_entry >> metis_tac[]) >>
  conj_tac
  >- (irule frame_history_entry >> metis_tac[]) >>
  simp[taint_agree_def, ld_shared_agree_refl, word_agree_except_def,
       venom_state_component_equality, dse_pending_hist_def, dse_free_fresh_def]
QED

Theorem dse_pair_block_next[local]:
  ^dse_pair_block_next_statement
Proof
  strip_tac >>
  `MEM inst.inst_opcode [JMP; JNZ; DJMP]` by
    (simp[] >> metis_tac[step_inst_base_ok_terminator_jump]) >>
  `inst.inst_outputs = [] /\ inst.inst_opcode <> INVOKE` by
    (qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
     fs[inst_wf_def]) >>
  `active_inst fn inst s /\ h <> [] /\ LAST h = (inst,s)` by
    metis_tac[frame_history_active, frame_history_current_endpoint] >>
  `step_inst 0 C inst s = OK s'` by simp[step_inst_non_invoke] >>
  `frame_history vs C stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn)
      fn inst1 s1 hs (h ++ [(inst1,s1)])` by metis_tac[frame_history_block] >>
  drule_all_then strip_assume_tac taint_agree_jump >>
  `step_taint inst s s' tn = tn` by metis_tac[step_taint_jump] >>
  `taint_agree (ctx_has_dalloca C) D Fr tn s' t'` by fs[] >>
  `~t'.vs_halted` by
    (qpat_assum `taint_agree _ _ _ _ s' t'` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  mp_tac (Q.INST [`s` |-> `s'`, `t` |-> `t'`, `dyn` |-> `ctx_has_dalloca C`,
                  `fn'` |-> `dse_single_pass ids AddrSp_Memory fn`]
            dse_pair_enters_block) >>
  asm_rewrite_tac[] >> strip_tac >>
  `active_inst (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1) t1` by
    (irule dse_active_inst >> qexists_tac `s1` >>
     qpat_assum `taint_agree _ _ _ _ s1 t1` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `step_inst 0 C' inst t = OK t'` by simp[step_inst_non_invoke] >>
  `frame_history vs C' stk' PG (entry_prov fn s' G)
       (entry_taint_vars (dse_single_pass ids AddrSp_Memory fn) t' tg)
       (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1)
       t1 hs' (h' ++ [(dse_inst ids AddrSp_Memory inst1,t1)])` by
    (qpat_assum `entry_prov _ _ _ = _` (SUBST1_TAC o GSYM) >>
     metis_tac[frame_history_block, frame_history_active]) >>
  qexistsl_tac [`t'`, `t1`] >> asm_rewrite_tac[] >>
  conj_tac
  >- (simp[dse_pending_hist_def, EVERY_MEM] >> gen_tac >> PairCases_on `e` >> strip_tac >>
      rename1 `MEM (loc,(a,n)) P` >>
      `0 < n /\ dse_entry_dead (cfg_analyze fn) bp ids fn h s (loc,(a,n))` by
        (qpat_assum `EVERY _ P`
           (mp_tac o Q.SPEC `(loc,(a,n))` o REWRITE_RULE [EVERY_MEM]) >>
         simp[] >> fs[dse_pending_hist_def, EVERY_MEM]) >>
      `loc.ml_size <> SOME 0` by (strip_tac >> fs[dse_entry_dead_def]) >>
      `~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst` by
        (irule deadStoreElimJumpStepsTheory.dse_jump_no_clobber >> fs[]) >>
      drule_all_then ACCEPT_TAC dse_entry_dead_snoc) >>
  `s1.vs_allocas = s.vs_allocas` by
    (`s'.vs_allocas = s.vs_allocas` by
       (qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
        gvs[step_inst_base_opcode_eqs, AllCaseEqs(), jump_to_def]) >>
     metis_tac[lowerDloadAllocationOriginsTheory.ld_enters_block_allocas]) >>
  mp_tac (Q.INST [`P'` |-> `P`, `dead_ids` |-> `ids`,
                  `Wr` |-> `{}`, `Tm` |-> `{}`]
            dse_free_fresh_step) >>
  qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
  simp[o2DynRootsDefsTheory.dyn_alloc_site_def] >> metis_tac[]
QED

val dse_pair_kept_halt_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ o2_stale_run_ok C vs /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      dead_ids fn h s P /\
    dse_free_fresh fn dead_ids h s P Fr /\ inst.inst_id NOTIN dead_ids /\
    inst.inst_opcode <> INVOKE /\ taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    step_inst_base inst s = Halt se ==>
    ?te. step_inst_base inst t = Halt te /\ dead_result_rel D (Halt se) (Halt te)``

val _ =
  if type_of dse_pair_kept_halt_statement = bool
  then () else raise Fail "kept halt statement is not a bool"

val dse_pair_decode_stop_statement =
  ``decode_stop G tn fn s /\ active_inst fn inst s /\ wf_function fn /\ fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids /\
      is_memory_def_opcode AddrSp_Memory i.inst_opcode ==> effects_in_space AddrSp_Memory i) /\
    taint_agree dyn D Fr tn s t /\ taint_below_free Fr tg tn ==>
    decode_stop G tg (dse_single_pass ids AddrSp_Memory fn) t``

val _ =
  if type_of dse_pair_decode_stop_statement = bool
  then () else raise Fail "paired decode stop statement is not a bool"

Theorem dse_pair_kept_halt[local]:
  ^dse_pair_kept_halt_statement
Proof
  strip_tac >>
  `inst.inst_opcode <> REVERT` by
    (strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  `dse_reads_none Fr inst s` by (mp_tac dse_kept_reads_ordinary >> simp[]) >>
  drule_all_then ACCEPT_TAC
    (SIMP_RULE (srw_ss()) [terminates_def]
      (Q.INST [`r` |-> `Halt se`] dse_pair_kept_base))
QED

Theorem dse_pair_decode_stop[local]:
  ^dse_pair_decode_stop_statement
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  qabbrev_tac `fn' = dse_single_pass ids AddrSp_Memory fn` >>
  qabbrev_tac `bt = block_map_transform (dse_inst ids AddrSp_Memory) bb` >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
    t.vs_labels = s.vs_labels /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_returndata = s.vs_returndata /\ t.vs_code = s.vs_code /\
    t.vs_data_section = s.vs_data_section` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bt` by
    simp[Abbr `fn'`, Abbr `bt`, lookup_block_dse_single_pass] >>
  `!i. MEM i bb.bb_instructions /\
       (decodeAbortDefs$pure_decode_opcode i.inst_opcode \/
        MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
       dse_inst ids AddrSp_Memory i = i` by
    (rpt strip_tac >> Cases_on `i.inst_opcode` >>
     gvs[dse_inst_def, is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
         venomEffectsTheory.empty_effects_def, decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `!i. MEM i bb.bb_instructions ==> (dse_inst ids AddrSp_Memory i).inst_outputs = i.inst_outputs` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn) /\ inst_wf i` by
       (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
     Cases_on `i.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory i.inst_opcode` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
     `i.inst_opcode <> DLOAD /\ effects_in_space AddrSp_Memory i` by fs[EVERY_MEM] >>
     mp_tac (Q.SPEC `i` is_memory_def_opcode_memory_effects_in_space) >>
     impl_tac >- metis_tac[] >> strip_tac >> gvs[inst_wf_def]) >>
  `get_instruction bt t.vs_inst_idx = SOME inst` by
    (drule_all_then assume_tac decode_stop_head_opcode >>
     `MEM inst bb.bb_instructions` by
       (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
     simp[Abbr `bt`, get_instruction_dse] >> metis_tac[MEM]) >>
  `!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
       read_window_anchored bt.bb_instructions t.vs_inst_idx (t.vs_inst_idx + (m - s.vs_inst_idx))` by
    (rpt strip_tac >>
     `s.vs_inst_idx + (m - s.vs_inst_idx) = m` by
       (fs[decodeAbortDefsTheory.read_window_anchored_def] >> decide_tac) >>
     simp[Abbr `bt`, block_map_transform_def] >>
     irule readWindowTransportTheory.read_window_anchored_map >> fs[] >> metis_tac[]) >>
  `!prefix tail. DROP s.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
                 decodeAbortDefs$pure_decode_opcode i.inst_opcode \/
                 i.inst_opcode = ASSERT \/ i.inst_opcode = NOP) prefix ==>
      ?tail'. DROP t.vs_inst_idx bt.bb_instructions = prefix ++ tail'` by
    (rpt strip_tac >>
     `!i. MEM i prefix ==> MEM i bb.bb_instructions` by
       metis_tac[MEM_APPEND, rich_listTheory.MEM_DROP_IMP] >>
     `MAP (dse_inst ids AddrSp_Memory) prefix = prefix` by
       (simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
        rename1 `k < LENGTH prefix` >>
        `MEM (EL k prefix) prefix` by simp[EL_MEM] >>
        fs[EVERY_MEM] >> metis_tac[MEM]) >>
     qexists_tac `MAP (dse_inst ids AddrSp_Memory) tail` >>
     fs[Abbr `bt`, block_map_transform_def, GSYM MAP_DROP, MAP_APPEND]) >>
  `!v. op_taint tn (Var v) = {} ==> lookup_var v t = lookup_var v s` by
    (rpt strip_tac >> drule_all taint_agree_operand_clean >> simp[eval_operand_def]) >>
  `!v. IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v t)` by
    (gen_tac >> drule taint_agree_operand_defined >>
     disch_then (qspec_then `Var v` mp_tac) >> simp[eval_operand_def]) >>
  `!v. retpc_var fn' v <=> retpc_var fn v` by
    simp[Abbr `fn'`, retpc_var_def, dse_single_pass_copy_phi_var] >>
  `decode_prefix_reloc_ok G tg fn' t` by
    (simp[decode_prefix_reloc_ok_def, Excl "EXP"] >>
     qx_genl_tac [`move`, `u`] >> strip_tac >>
     mp_tac (Q.INST [`bbt` |-> `bt`, `kt` |-> `t.vs_inst_idx`,
                     `t` |-> `u`]
       concretizeDecodeRunTheory.decode_stop_relocated_aligned) >>
     simp[Excl "EXP"] >> impl_tac
     >- (rpt strip_tac >>
         `op_taint tg (Var v) = {}` by
           (qpat_assum `op_taint tn (Var v) = {}` (fn clean =>
              qpat_assum `!v. op_taint tg (Var v) SUBSET _`
                (mp_tac o REWRITE_RULE [clean, SUBSET_EMPTY] o Q.SPEC `v`)) >> simp[]) >>
         metis_tac[]) >>
     simp[]) >>
  `wf_function fn'` by simp[Abbr `fn'`, dse_single_pass_preserves_wf] >>
  `decode_abort_prefix_at bt t` by metis_tac[decode_prefix_reloc_ok_abort_prefix] >>
  simp[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
  metis_tac[wf_lookup_block, optionTheory.SOME_11]
QED

val dse_pair_boundary_state_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ o2_stale_run_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids ==>
      is_memory_def_opcode AddrSp_Memory i.inst_opcode /\ effects_in_space AddrSp_Memory i) /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) ids fn h s P /\
    dse_free_fresh fn ids h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    fn' = dse_single_pass ids AddrSp_Memory fn /\ j = dse_inst ids AddrSp_Memory inst /\
    o1_ctx_shape_at ShapeO2 C' /\ frame_reachable F vs C' stk' PG G tg fn' j t /\
    ptr_state_ok lo G tn fn inst s ==>
    ptr_state_ok lo G tg fn' j t /\
    t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas``

val _ =
  if type_of dse_pair_boundary_state_statement = bool
  then () else raise Fail "paired boundary state statement is not a bool"

Theorem dse_pair_boundary_state[local]:
  ^dse_pair_boundary_state_statement
Proof
  strip_tac >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (assume_tac o MATCH_MP frame_history_active) >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member) o
     MATCH_MP frame_history_erasure) >>
  `fn_inst_wf fn /\ no_dret fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> DRET` by fs[no_dret_def, EVERY_MEM] >>
  `t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_allocas = s.vs_allocas` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  asm_rewrite_tac[] >>
  `!i. MEM i (fn_insts fn) /\ i.inst_id IN ids /\
       is_memory_def_opcode AddrSp_Memory i.inst_opcode ==> effects_in_space AddrSp_Memory i` by
    metis_tac[] >>
  Cases_on `in_revert_forward fn s /\ inst.inst_opcode = REVERT`
  >- (`j = inst` by fs[dse_inst_def, is_memory_def_opcode_def, is_terminator_def] >>
      mp_tac (Q.INST [`vt` |-> `vs`, `PG'` |-> `PG`, `G'` |-> `G`,
                       `dyn` |-> `ctx_has_dalloca C`]
                dse_single_pass_forward_revert_ptr_state) >>
      fs[]) >>
  `dse_inst ids AddrSp_Memory inst = inst ==> dse_reads_none Fr inst s` by
    (strip_tac >>
     `inst.inst_id NOTIN ids` by
       (strip_tac >>
        `is_memory_def_opcode AddrSp_Memory inst.inst_opcode` by metis_tac[] >>
        `inst.inst_opcode = NOP` by
          (qpat_x_assum `dse_inst ids AddrSp_Memory inst = inst`
             (mp_tac o Q.AP_TERM `\i. i.inst_opcode`) >>
           simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def] >>
           disch_then (ACCEPT_TAC o SYM)) >>
        fs[is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
           venomEffectsTheory.empty_effects_def]) >>
     mp_tac (Q.INST [`dead_ids` |-> `ids`] dse_kept_reads_ordinary) >>
     simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`] dse_single_pass_ptr_state) >>
  asm_rewrite_tac[]
QED

val dse_pair_skipped_next_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass ids AddrSp_Memory fn)
      (dse_inst ids AddrSp_Memory inst) t hs' h' /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ inst_wf inst /\
    inst.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    dse_pending_hist (cfg_analyze fn) bp ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn ids h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    step_inst_base inst s = OK s' /\ s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
    active_inst fn inst1 s1 ==>
    ?a n P' Fr' t1.
      MEM (a,n) (source_memory_write_ranges inst s) /\
      P' = (if n = 0 then P else
        (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P) /\
      Fr' = (if n = 0 then Fr else
        (Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem) /\
      step_inst_base (dse_inst ids AddrSp_Memory inst) t = OK t /\
      t1 = t with vs_inst_idx := SUC t.vs_inst_idx /\
      frame_history vs C stk PG G (step_taint inst s s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' PG G tg
        (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1)
        t1 hs' (h' ++ [(dse_inst ids AddrSp_Memory inst1,t1)]) /\
      taint_agree (ctx_has_dalloca C) D Fr' (step_taint inst s s' tn) s1 t1 /\
      taint_below_free Fr' tg (step_taint inst s s' tn) /\
      dse_pending_hist (cfg_analyze fn) bp ids fn (h ++ [(inst1,s1)]) s1 P' /\
      EVERY (\(_,(_,z)). 0 < z) P' /\ dse_free_fresh fn ids (h ++ [(inst1,s1)]) s1 P' Fr'``

val _ =
  if type_of dse_pair_skipped_next_statement = bool
  then () else raise Fail "paired skipped successor statement is not a bool"

Theorem dse_pair_skipped_next[local]:
  ^dse_pair_skipped_next_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac dse_skipped_write_expansion >>
  `MEM (a,LENGTH bytes) (source_memory_write_ranges inst s) /\
    s1.vs_current_bb = s.vs_current_bb` by
    (conj_tac
     >- (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
         gvs[step_writes_def]) >>
     simp[write_memory_with_expansion_def]) >>
  `inst.inst_outputs = [] /\ ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    step_prov PG G inst s' = G` by
    (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     gvs[inst_wf_def, is_terminator_def, step_prov_def, out_prov_def, set_prov_def, DRESTRICT_UNIV]) >>
  `active_inst fn inst s` by metis_tac[frame_history_active] >>
  `step_inst 0 C inst s = OK s'` by simp[step_inst_non_invoke] >>
  `frame_history vs C stk PG G (step_taint inst s s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)])` by
    (qpat_assum `s1 = _` SUBST_ALL_TAC >>
     mp_tac (Q.SPECL [`vs`, `C`, `stk`, `PG`, `G`, `tn`, `fn`, `inst`, `inst1`,
                      `s`, `s'`, `0`, `hs`, `h`] frame_history_next) >>
     impl_tac >- simp[] >>
     qpat_assum `step_prov PG G inst s' = G` (fn th => REWRITE_TAC [th]) >> simp[]) >>
  qabbrev_tac `n = LENGTH bytes` >>
  qabbrev_tac `P' = if n = 0 then P else
      (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P` >>
  qabbrev_tac `Fr' = if n = 0 then Fr else
      (Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem` >>
  mp_tac (Q.INST [`dead_ids` |-> `ids`, `tn1` |-> `step_taint inst s s' tn`]
            dse_pair_skipped_selected) >>
  impl_tac >- simp[Abbr `n`, Abbr `P'`, Abbr `Fr'`] >>
  strip_tac >>
  `t.vs_inst_idx = s.vs_inst_idx /\ t.vs_current_bb = s.vs_current_bb` by
    (qpat_assum `taint_agree _ _ Fr _ s t` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  qabbrev_tac `t1 = t with vs_inst_idx := SUC t.vs_inst_idx` >>
  `active_inst (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1) t1` by
    (irule dse_active_inst >> qexists_tac `s1` >> fs[Abbr `t1`]) >>
  `(dse_inst ids AddrSp_Memory inst).inst_opcode = NOP /\
    step_prov PG G (dse_inst ids AddrSp_Memory inst) t = G` by
    simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, step_prov_def,
         out_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  `step_inst 0 C' (dse_inst ids AddrSp_Memory inst) t = OK t` by simp[step_inst_non_invoke] >>
  `frame_history vs C' stk' PG G tg
        (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1)
        t1 hs' (h' ++ [(dse_inst ids AddrSp_Memory inst1,t1)])` by
    (qunabbrev_tac `t1` >>
     mp_tac (Q.SPECL [`vs`, `C'`, `stk'`, `PG`, `G`, `tg`,
                      `dse_single_pass ids AddrSp_Memory fn`, `dse_inst ids AddrSp_Memory inst`,
                      `dse_inst ids AddrSp_Memory inst1`, `t`, `t`, `0`, `hs'`, `h'`]
               frame_history_next) >>
     `active_inst (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst) t` by
       metis_tac[frame_history_active] >>
     asm_rewrite_tac[] >> simp[is_terminator_def]) >>
  qexistsl_tac [`a`, `n`, `P'`, `Fr'`, `t1`] >>
  gvs[Abbr `t1`, Abbr `n`, Abbr `P'`, Abbr `Fr'`, taint_agree_inst_idx]
QED

val dse_skipped_source_step_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    (!f i l. MEM f C.ctx_functions /\ MEM i (fn_insts f) /\
      MEM (Label l) (inst_value_operands i) ==>
      IS_SOME (FLOOKUP vs.vs_labels l)) /\
    wf_ssa fn /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD ==>
    ?s'. step_inst_base inst s = OK s'``

val _ =
  if type_of dse_skipped_source_step_statement = bool
  then () else raise Fail "skipped source step statement is not a bool"

Theorem dse_raw_frame_entry:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
    ?s0. fn_entry_state fn s0 /\ frame_reach C fn s0 inst s
Proof
  ho_match_mp_tac contextRawReachableTheory.raw_reachable_ind >>
  rpt conj_tac >> rpt strip_tac
  >- (qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                              vs_inst_idx := 0|>` >>
      metis_tac[o1PassLiftTheory.context_fn_entry_state, o1PassLiftTheory.frame_reach_start])
  >- (res_tac >> metis_tac[o1PassLiftTheory.frame_reach_next])
  >- (res_tac >> metis_tac[o1PassLiftTheory.frame_reach_block])
  >> qexists_tac `cs` >>
     metis_tac[o1PassLiftTheory.setup_callee_fn_entry_state, o1PassLiftTheory.frame_reach_start]
QED

Theorem dse_skipped_source_step[local]:
  ^dse_skipped_source_step_statement
Proof
  strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_then assume_tac frame_history_erasure >>
  dxrule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  drule_then strip_assume_tac contextRawReachableTheory.raw_reachable_members >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `inst_wf inst` by
    (drule_then assume_tac frame_history_active >>
     fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule dse_raw_frame_entry >> simp[] >> strip_tac >>
  `inst_value_operands inst = inst.inst_operands /\ inst.inst_opcode <> PHI` by
    (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     simp[o2DataLabelRefsTheory.inst_value_operands_def]) >>
  `s.vs_labels = vs.vs_labels` by metis_tac[o1PassLiftTheory.raw_reachable_labels] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) inst.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[eval_operand_def] >> strip_tac
     >- (simp[lookup_var_def, FLOOKUP_DEF] >>
         metis_tac[o1ContractSueTheory.sue_frame_reach_operand_defined])
     >> metis_tac[]) >>
  drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, step_inst_base_opcode_eqs, exec_write2_def,
      optionTheory.IS_SOME_EXISTS]
QED

val dse_pair_skipped_pullback_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass ids AddrSp_Memory fn)
      (dse_inst ids AddrSp_Memory inst) t hs' h' /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    (!f i l. MEM f C.ctx_functions /\ MEM i (fn_insts f) /\
      MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\ wf_ssa fn /\ fn_inst_ids_distinct fn /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ inst_wf inst /\
    inst.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\ inst.inst_opcode <> DLOAD /\
    bp = bp_analyze (cfg_analyze fn) fn /\
    loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
    (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc AddrSp_Memory
      fn bb s.vs_inst_idx /\
    dse_pending_hist (cfg_analyze fn) bp ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn ids h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    t1 = t with vs_inst_idx := SUC t.vs_inst_idx /\
    active_inst (dse_single_pass ids AddrSp_Memory fn) j t1 ==>
    ?a n P' Fr' s' s1 inst1.
      step_inst_base inst s = OK s' /\
      s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
      active_inst fn inst1 s1 /\ j = dse_inst ids AddrSp_Memory inst1 /\
      MEM (a,n) (source_memory_write_ranges inst s) /\
      P' = (if n = 0 then P else
        (loc,(a,n)) :: FILTER (\(_, (b,z)). ~(a <= b /\ b + z <= a + n)) P) /\
      Fr' = (if n = 0 then Fr else
        (Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem) /\
      step_inst_base (dse_inst ids AddrSp_Memory inst) t = OK t /\
      frame_history vs C stk PG G (step_taint inst s s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' PG G tg
        (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst1)
        t1 hs' (h' ++ [(dse_inst ids AddrSp_Memory inst1,t1)]) /\
      taint_agree (ctx_has_dalloca C) D Fr' (step_taint inst s s' tn) s1 t1 /\
      taint_below_free Fr' tg (step_taint inst s s' tn) /\
      dse_pending_hist (cfg_analyze fn) bp ids fn (h ++ [(inst1,s1)]) s1 P' /\
      EVERY (\(_,(_,z)). 0 < z) P' /\ dse_free_fresh fn ids (h ++ [(inst1,s1)]) s1 P' Fr'``

val _ =
  if type_of dse_pair_skipped_pullback_statement = bool
  then () else raise Fail "paired pullback over a skipped write is not a bool"

Theorem dse_pair_skipped_pullback[local]:
  ^dse_pair_skipped_pullback_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac dse_skipped_source_step >>
  drule_all_then strip_assume_tac dse_skipped_write_expansion >>
  qabbrev_tac `s1 = s' with vs_inst_idx := SUC s.vs_inst_idx` >>
  `s1.vs_inst_idx = t1.vs_inst_idx /\ s1.vs_current_bb = t1.vs_current_bb` by
    (qpat_assum `taint_agree _ _ Fr _ s t` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[Abbr `s1`, write_memory_with_expansion_def, venom_state_component_equality]) >>
  `?inst1. active_inst fn inst1 s1 /\ j = dse_inst ids AddrSp_Memory inst1` by
    (irule dse_active_inst_pullback >> qexists_tac `t1` >> simp[]) >>
  `s1 = s' with vs_inst_idx := SUC s.vs_inst_idx` by simp[Abbr `s1`] >>
  mp_tac dse_pair_skipped_next >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `MEM (a_out,n) (source_memory_write_ranges inst s)` >>
  qexistsl_tac [`a_out`, `n`, `P'`, `Fr'`, `s'`, `s1`, `inst1`] >>
  gvs[Abbr `s1`]
QED

val dse_pair_ret_next_statement =
  ``frame_history vs C (f::stk) PG G tn fn inst s (caller_h::hs) h /\
    frame_history vs C' (g::stk') PG G tg (dse_single_pass ids AddrSp_Memory fn)
      inst t (caller_h'::hs') h' /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    inst.inst_opcode = RET /\ inst.inst_id NOTIN ids /\
    step_inst fuel C inst s = IntRet ret s_end /\
    bind_outputs f.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME resumed /\
    dse_pending_hist (cfg_analyze fn) bp ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn ids h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    g.cf_fn = dse_single_pass caller_ids AddrSp_Memory f.cf_fn /\
    g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
    taint_agree (ctx_has_dalloca C) D {} saved f.cf_state g.cf_state /\
    taint_below_free {} saved_tg saved /\
    saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar /\
    s1 = resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx /\
    active_inst f.cf_fn inst1 s1 ==>
    P = [] /\ Fr = {} /\
    ?t_end resumed_t t1 G1 tn1 tg1.
      step_inst_base inst t = IntRet ret t_end /\
      bind_outputs g.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state g.cf_state t_end)) = SOME resumed_t /\
      t1 = resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx /\
      G1 = DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)) /\
      tn1 = tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)) /\
      tg1 = tg with t_var := DRESTRICT g.cf_tvar (COMPL (set g.cf_inst.inst_outputs)) /\
      frame_history vs C stk f.cf_params G1 tn1
        f.cf_fn inst1 s1 hs (caller_h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' f.cf_params G1 tg1
        g.cf_fn (dse_inst caller_ids AddrSp_Memory inst1)
        t1 hs' (caller_h' ++ [(dse_inst caller_ids AddrSp_Memory inst1,t1)]) /\
      taint_agree (ctx_has_dalloca C) D {} tn1 s1 t1 /\ taint_below_free {} tg1 tn1 /\
      dse_pending_hist (cfg_analyze f.cf_fn) caller_bp caller_ids
        f.cf_fn (caller_h ++ [(inst1,s1)]) s1 [] /\
      dse_free_fresh f.cf_fn caller_ids (caller_h ++ [(inst1,s1)]) s1 [] {}``

val _ =
  if type_of dse_pair_ret_next_statement = bool
  then () else raise Fail "paired return continuation is not a bool"

Theorem dse_pair_ret_next[local]:
  ^dse_pair_ret_next_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`dead_ids` |-> `ids`, `hs` |-> `caller_h::hs`,
                  `t_call` |-> `g.cf_state`] dse_pair_ret_resume) >>
  asm_rewrite_tac[] >> strip_tac >>
  rename1 `step_inst_base inst t = IntRet ret t_end` >>
  rename1 `bind_outputs _ _ (adopt_return_fmp ret (merge_callee_state g.cf_state t_end)) =
           SOME resumed_t` >>
  qabbrev_tac `G1 = DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))` >>
  qabbrev_tac `tn1 = tn with t_var := DRESTRICT f.cf_tvar
          (COMPL (set f.cf_inst.inst_outputs))` >>
  qabbrev_tac `tg1 = tg with t_var := DRESTRICT g.cf_tvar
          (COMPL (set g.cf_inst.inst_outputs))` >>
  qabbrev_tac `t1 = resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx` >>
  `f.cf_state.vs_inst_idx = g.cf_state.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ {} saved _ _` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `taint_agree (ctx_has_dalloca C) D {} tn1 s1 t1` by
    (simp[Abbr `tn1`, Abbr `t1`, taint_agree_inst_idx]) >>
  `active_inst g.cf_fn (dse_inst caller_ids AddrSp_Memory inst1) t1` by
    (simp[] >> irule dse_active_inst >> qexists_tac `s1` >>
     qpat_assum `taint_agree _ _ {} tn1 s1 t1` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `active_inst fn inst s` by metis_tac[frame_history_active] >>
  `frame_history vs C stk f.cf_params G1 tn1
       f.cf_fn inst1 s1 hs (caller_h ++ [(inst1,s1)])` by
    (mp_tac (Q.SPECL [`vs`, `C`, `f`, `stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`,
                     `ret`, `s_end`, `resumed`, `inst1`, `fuel`, `hs`, `h`, `caller_h`]
              frame_history_ret) >>
     gvs[Abbr `G1`, Abbr `tn1`]) >>
  `step_inst 0 C' inst t = IntRet ret t_end` by simp[step_inst_non_invoke] >>
  `frame_history vs C' stk' f.cf_params G1 tg1
       g.cf_fn (dse_inst caller_ids AddrSp_Memory inst1)
       t1 hs' (caller_h' ++ [(dse_inst caller_ids AddrSp_Memory inst1,t1)])` by
    (mp_tac (Q.SPECL [`vs`, `C'`, `g`, `stk'`, `PG`, `G`, `tg`,
                     `dse_single_pass ids AddrSp_Memory fn`, `inst`, `t`,
                     `ret`, `t_end`, `resumed_t`, `dse_inst caller_ids AddrSp_Memory inst1`,
                     `0`, `hs'`, `h'`, `caller_h'`] frame_history_ret) >>
     `active_inst (dse_single_pass ids AddrSp_Memory fn) inst t` by
       metis_tac[frame_history_active] >>
     gvs[Abbr `G1`, Abbr `tg1`, Abbr `t1`]) >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  qexistsl_tac [`t_end`, `resumed_t`, `t1`, `G1`, `tn1`, `tg1`] >>
  gvs[Abbr `G1`, Abbr `tn1`, Abbr `tg1`, Abbr `t1`,
      dse_pending_hist_def, dse_free_fresh_def]
QED

val dse_kept_step_terminates_statement =
  ``inst_wf inst /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DRET /\
    taint_ok fn tn inst s /\ taint_agree dyn D Fr tn s t /\
    terminates (step_inst_base inst t) ==> terminates (step_inst_base inst s)``

val _ =
  if type_of dse_kept_step_terminates_statement = bool
  then () else raise Fail "kept step definedness is not a bool"

val dse_termination_envelopes = let
  val project = ``terminates : exec_result -> bool``
  val envelopes = [``:'a option``, ``:'a list``, ``:'a # 'b``, ``:operand``]
  fun through ty = BETA_RULE (ISPEC project (TypeBase.case_rand_of ty))
  fun constant ty = Prim_rec.prove_case_const_thm
    {case_def = TypeBase.case_def_of ty, nchotomy = TypeBase.nchotomy_of ty}
  val result_clauses = map (SIMP_CONV (srw_ss()) [terminates_def])
    [``terminates (OK s)``, ``terminates (IntRet ret s)``, ``terminates (Halt s)``,
     ``terminates (Abort a s)``, ``terminates (Error e)``]
in
  map through envelopes @ map constant envelopes @ result_clauses @
  [BETA_RULE (PART_MATCH (rator o lhs) COND_RAND project)]
end

Theorem dse_kept_step_terminates:
  ^dse_kept_step_terminates_statement
Proof
  strip_tac >>
  `s.vs_params = t.vs_params /\ s.vs_labels = t.vs_labels /\ s.vs_call_ctx = t.vs_call_ctx` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  Cases_on `inst.inst_opcode = DJMP`
  >- (`!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
        (rpt strip_tac >>
         `op_taint tn op = {}` by
           (qpat_assum `taint_ok _ _ _ _`
              (mp_tac o SIMP_RULE (srw_ss()) [taint_ok_def]) >>
            simp[] >> metis_tac[]) >>
         metis_tac[taint_agree_operand_clean]) >>
      Cases_on `inst.inst_operands` >> gvs[step_inst_base_opcode_eqs, terminates_def] >>
      rpt (CASE_TAC >> gvs[terminates_def])) >>
  `!op. eval_operand op s = NONE <=> eval_operand op t = NONE` by
    (drule taint_agree_operand_defined >> simp[optionTheory.IS_SOME_EQ_NOT_NONE]) >>
  `!ops. eval_operands ops s = NONE <=> eval_operands ops t = NONE` by
    (gen_tac >>
     mp_tac (Q.SPECL [`ops`, `s`, `t`] o1LowerDloadOpaqueTheory.eval_operands_defined_iff) >>
     simp[optionTheory.IS_SOME_EQ_NOT_NONE]) >>
  `!ops u. eval_operands ops u = SOME [] <=> ops = []` by
    (Cases >> simp[eval_operands_def, AllCaseEqs()]) >>
  qpat_x_assum `taint_ok _ _ _ _` kall_tac >>
  qpat_x_assum `taint_agree _ _ _ _ _ _` kall_tac >>
  Cases_on `inst.inst_opcode` >> fs[] >>
  qpat_assum `inst.inst_opcode = _` (fn opcode =>
    let
      val step = MATCH_MP (stepInstBaseLib.opcode_clause (rhs (concl opcode))) opcode
      val wf = REWRITE_CONV [inst_wf_def, opcode, opcode_case_def] ``inst_wf inst``
    in
      PURE_ONCE_REWRITE_TAC [step] >>
      qpat_x_assum `terminates (step_inst_base inst t)`
        (assume_tac o ONCE_REWRITE_RULE [step]) >>
      qpat_x_assum `inst_wf inst`
        (strip_assume_tac o REWRITE_RULE [wf, LENGTH_EQ_NUM_compute])
    end) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read0_def, exec_read1_def, exec_write2_def, exec_gas_def, exec_alloca_def,
      exec_ext_call_def, exec_delegatecall_def, exec_create_def, LET_THM]) >>
  PURE_REWRITE_TAC [exec_pure1_def, exec_pure2_def, exec_pure3_def,
      exec_read0_def, exec_read1_def, exec_write2_def, exec_gas_def, exec_alloca_def,
      exec_ext_call_def, exec_delegatecall_def, exec_create_def, LET_THM] >>
  simp dse_termination_envelopes >>
  fs (dse_termination_envelopes @
      [optionTheory.option_case_compute, optionTheory.IS_SOME_EQ_NOT_NONE, list_case_compute]) >>
  Cases_on `eval_operands inst.inst_operands s` >> gvs[] >>
  Cases_on `eval_operands inst.inst_operands t` >> gvs[] >>
  strip_tac >> fs[NULL_EQ] >>
  `inst.inst_operands = []` by metis_tac[] >>
  gvs[eval_operands_def]
QED

val dse_pair_kept_pullback_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass dead_ids AddrSp_Memory fn)
      inst t hs' h' /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ wf_ssa fn /\ o2_stale_run_ok C vs /\
    fn_inst_ids_distinct fn /\ inst.inst_id NOTIN dead_ids /\
    ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    inst.inst_opcode <> DLOAD /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
      dead_ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn dead_ids h s P Fr /\
    step_inst_base inst t = OK t' /\ t1 = t' with vs_inst_idx := SUC t.vs_inst_idx /\
    active_inst (dse_single_pass dead_ids AddrSp_Memory fn) j t1 ==>
    ?s' s1 inst1 P' Fr'.
      step_inst_base inst s = OK s' /\ s1 = s' with vs_inst_idx := SUC s.vs_inst_idx /\
      active_inst fn inst1 s1 /\ j = dse_inst dead_ids AddrSp_Memory inst1 /\
      P' = FILTER (\(_, (b,z)).
        ~EXISTS (\(a,n). a <= b /\ b + z <= a + n) (step_writes inst s s')) P /\
      Fr' = (Fr DIFF range_bytes (step_writes inst s s')) DIFF
        (step_taint inst s s' tn).t_mem /\
      frame_history vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' PG (step_prov PG G inst s') (step_taint inst t t' tg)
        (dse_single_pass dead_ids AddrSp_Memory fn) (dse_inst dead_ids AddrSp_Memory inst1)
        t1 hs' (h' ++ [(dse_inst dead_ids AddrSp_Memory inst1,t1)]) /\
      taint_agree (ctx_has_dalloca C) D Fr' (step_taint inst s s' tn) s1 t1 /\
      taint_below_free Fr' (step_taint inst t t' tg) (step_taint inst s s' tn) /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn)
        dead_ids fn (h ++ [(inst1,s1)]) s1 P' /\
      EVERY (\(_,(_,z)). 0 < z) P' /\
      dse_free_fresh fn dead_ids (h ++ [(inst1,s1)]) s1 P' Fr'``

val _ =
  if type_of dse_pair_kept_pullback_statement = bool
  then () else raise Fail "paired pullback over a kept instruction is not a bool"

Theorem dse_pair_kept_pullback[local]:
  ^dse_pair_kept_pullback_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `active_inst fn inst s` by metis_tac[frame_history_active] >>
  `inst_wf inst` by
    (qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
       (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member) o
        MATCH_MP frame_history_erasure) >>
     `fn_inst_wf fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     fs[active_inst_def, fn_inst_wf_def] >> metis_tac[MEM_EL]) >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> REVERT` by
    (rpt strip_tac >> fs[is_terminator_def]) >>
  `taint_ok fn tn inst s` by
    (fs[src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >>
     metis_tac[]) >>
  `terminates (step_inst_base inst s)` by
    (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`]
      (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_kept_step_terminates)) >>
     simp[terminates_def]) >>
  `dse_reads_none Fr inst s` by (mp_tac dse_kept_reads_ordinary >> simp[]) >>
  `?s'. step_inst_base inst s = OK s' /\
        taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s s' tn) s' t'` by
    (mp_tac (Q.INST [`r` |-> `step_inst_base inst s`] dse_pair_kept_base) >>
     impl_tac >- asm_rewrite_tac[] >>
     Cases_on `step_inst_base inst s` >> gvs[terminates_def]) >>
  qabbrev_tac `s1 = s' with vs_inst_idx := SUC s.vs_inst_idx` >>
  `s1.vs_current_bb = t1.vs_current_bb /\ s1.vs_inst_idx = t1.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ Fr tn s t` (mp_tac o MATCH_MP taint_agree_frame) >>
     qpat_assum `taint_agree _ _ Fr _ s' t'` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[Abbr `s1`, venom_state_component_equality]) >>
  `?inst1. active_inst fn inst1 s1 /\ j = dse_inst dead_ids AddrSp_Memory inst1` by
    (irule dse_active_inst_pullback >> qexists_tac `t1` >> simp[]) >>
  qabbrev_tac `P' = FILTER (\(_, (b,z)).
        ~EXISTS (\(a,n). a <= b /\ b + z <= a + n) (step_writes inst s s')) P` >>
  qabbrev_tac `Fr' = (Fr DIFF range_bytes (step_writes inst s s')) DIFF
        (step_taint inst s s' tn).t_mem` >>
  mp_tac dse_pair_kept_next >>
  impl_tac >- simp[Abbr `s1`, Abbr `P'`, Abbr `Fr'`] >>
  strip_tac >>
  qexistsl_tac [`s'`, `s1`, `inst1`, `P'`, `Fr'`] >>
  gvs[Abbr `s1`, Abbr `P'`, Abbr `Fr'`]
QED

val dse_pair_block_pullback_statement =
  ``frame_history vs C stk PG G tn fn inst s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass ids AddrSp_Memory fn) inst t hs' h' /\
    wf_function fn /\ fn_inst_ids_distinct fn /\ inst_wf inst /\
    taint_ok fn tn inst s /\ is_terminator inst.inst_opcode /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    dse_pending_hist (cfg_analyze fn) bp ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn ids h s P Fr /\
    step_inst_base inst t = OK t' /\ ~t'.vs_halted /\
    enters_block (dse_single_pass ids AddrSp_Memory fn) t' t1 /\
    active_inst (dse_single_pass ids AddrSp_Memory fn) j t1 ==>
    ?s' s1 inst1. step_inst_base inst s = OK s' /\ ~s'.vs_halted /\
      enters_block fn s' s1 /\ active_inst fn inst1 s1 /\ j = dse_inst ids AddrSp_Memory inst1 /\
      frame_history vs C stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn)
        fn inst1 s1 hs (h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' PG (entry_prov fn s' G)
        (entry_taint_vars (dse_single_pass ids AddrSp_Memory fn) t' tg)
        (dse_single_pass ids AddrSp_Memory fn) j t1 hs' (h' ++ [(j,t1)]) /\
      taint_agree (ctx_has_dalloca C) D Fr (entry_taint_vars fn s' tn) s1 t1 /\
      taint_below_free Fr (entry_taint_vars (dse_single_pass ids AddrSp_Memory fn) t' tg)
        (entry_taint_vars fn s' tn) /\
      dse_pending_hist (cfg_analyze fn) bp ids fn (h ++ [(inst1,s1)]) s1 P /\
      dse_free_fresh fn ids (h ++ [(inst1,s1)]) s1 P Fr``

val _ =
  if type_of dse_pair_block_pullback_statement = bool
  then () else raise Fail "paired pullback over a block transition is not a bool"

Theorem dse_pair_block_pullback[local]:
  ^dse_pair_block_pullback_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM inst.inst_opcode [JMP; JNZ; DJMP]` by
    (simp[] >> metis_tac[step_inst_base_ok_terminator_jump]) >>
  `inst.inst_outputs = []` by
    (qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
     fs[inst_wf_def]) >>
  `?s'. step_inst_base inst s = OK s'` by
    (`!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
       (rpt strip_tac >>
        `op_taint tn op = {}` by
          (qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
           gvs[taint_ok_def] >> metis_tac[]) >>
        metis_tac[taint_agree_operand_clean]) >>
     `s.vs_labels = t.vs_labels` by metis_tac[taint_agree_labels] >>
     qpat_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
     qpat_x_assum `step_inst_base inst t = OK t'` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >>
     strip_tac >> gvs[]) >>
  drule_all_then strip_assume_tac taint_agree_jump >>
  `step_taint inst s s' tn = tn` by metis_tac[step_taint_jump] >>
  `taint_agree (ctx_has_dalloca C) D Fr tn s' t'` by gvs[] >>
  `s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb /\
    s'.vs_labels = t'.vs_labels /\ ~s'.vs_halted` by
    (qpat_assum `taint_agree _ _ Fr tn s' t'` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `?s1. enters_block fn s' s1 /\
         s1.vs_current_bb = t1.vs_current_bb /\ s1.vs_inst_idx = t1.vs_inst_idx` by
    (Cases_on `lookup_block t'.vs_current_bb fn.fn_blocks`
     >- fs[enters_block_def, lookup_block_dse_single_pass] >>
     rename1 `lookup_block t'.vs_current_bb fn.fn_blocks = SOME bb` >>
     `?tp. eval_phis t' bb.bb_instructions = OK tp /\
           t1 = tp with vs_inst_idx := phi_prefix_length bb.bb_instructions` by
       fs[enters_block_def, lookup_block_dse_single_pass, block_map_transform_def,
          eval_phis_dse, phi_prefix_length_dse] >>
     `?sp. eval_phis s' bb.bb_instructions = OK sp` by
       (mp_tac (Q.SPECL [`bb.bb_instructions`, `UNIV`, `s'`, `t'`, `tp`]
                   lowerDloadPtrPhiTheory.eval_phis_definedness) >>
        simp[] >> impl_tac
        >- (gen_tac >>
            qpat_assum `taint_agree _ _ Fr tn s' t'`
              (mp_tac o Q.INST [`op` |-> `Var v`] o MATCH_MP taint_agree_operand_defined) >>
            simp[eval_operand_def, optionTheory.IS_SOME_EQ_NOT_NONE]) >>
        metis_tac[]) >>
     qexists_tac `sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
     conj_tac >- (simp[enters_block_def] >> metis_tac[]) >>
     fs[] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `?inst1. active_inst fn inst1 s1 /\ j = dse_inst ids AddrSp_Memory inst1` by
    (irule dse_active_inst_pullback >> qexists_tac `t1` >> simp[]) >>
  mp_tac dse_pair_block_next >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!u. enters_block (dse_single_pass ids AddrSp_Memory fn) t' u ==> u = t1` by
    (rpt strip_tac >>
     fs[enters_block_def] >> gvs[]) >>
  qexistsl_tac [`s'`, `s1`, `inst1`] >> gvs[]
QED

val dse_pair_ret_pullback_statement =
  ``frame_history vs C (f::stk) PG G tn fn inst s (caller_h::hs) h /\
    frame_history vs C' (g::stk') PG G tg (dse_single_pass ids AddrSp_Memory fn)
      inst t (caller_h'::hs') h' /\
    o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    inst.inst_opcode = RET /\ inst.inst_id NOTIN ids /\
    step_inst_base inst t = IntRet ret t_end /\
    bind_outputs g.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state g.cf_state t_end)) = SOME resumed_t /\
    dse_pending_hist (cfg_analyze fn) bp ids fn h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn ids h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn /\
    g.cf_fn = dse_single_pass caller_ids AddrSp_Memory f.cf_fn /\
    g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
    taint_agree (ctx_has_dalloca C) D {} saved f.cf_state g.cf_state /\
    taint_below_free {} saved_tg saved /\
    saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar /\
    t1 = resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx /\
    active_inst g.cf_fn j t1 ==>
    P = [] /\ Fr = {} /\
    ?s_end resumed s1 inst1 G1 tn1 tg1.
      step_inst_base inst s = IntRet ret s_end /\
      bind_outputs f.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) = SOME resumed /\
      s1 = resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx /\
      active_inst f.cf_fn inst1 s1 /\ j = dse_inst caller_ids AddrSp_Memory inst1 /\
      G1 = DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)) /\
      tn1 = tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)) /\
      tg1 = tg with t_var := DRESTRICT g.cf_tvar (COMPL (set g.cf_inst.inst_outputs)) /\
      frame_history vs C stk f.cf_params G1 tn1
        f.cf_fn inst1 s1 hs (caller_h ++ [(inst1,s1)]) /\
      frame_history vs C' stk' f.cf_params G1 tg1
        g.cf_fn j t1 hs' (caller_h' ++ [(j,t1)]) /\
      taint_agree (ctx_has_dalloca C) D {} tn1 s1 t1 /\ taint_below_free {} tg1 tn1 /\
      dse_pending_hist (cfg_analyze f.cf_fn) caller_bp caller_ids
        f.cf_fn (caller_h ++ [(inst1,s1)]) s1 [] /\
      dse_free_fresh f.cf_fn caller_ids (caller_h ++ [(inst1,s1)]) s1 [] {}``

val _ =
  if type_of dse_pair_ret_pullback_statement = bool
  then () else raise Fail "paired pullback over a return is not a bool"

Theorem dse_pair_ret_pullback[local]:
  ^dse_pair_ret_pullback_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `frame_history vs C (f::stk) PG G tn fn inst s _ h`
    (assume_tac o MATCH_MP frame_history_erasure) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       vs C (f::stk) PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (drule frame_reachable_while_not_decode_stop >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `eval_operands inst.inst_operands s = eval_operands inst.inst_operands t` by
    (irule supply_eval_operands_cong >> rpt strip_tac >>
     `op_taint tn op = {}` by (gvs[taint_ok_def] >> metis_tac[]) >>
     metis_tac[taint_agree_operand_clean]) >>
  `step_inst_base inst s = IntRet ret s` by
    (qpat_x_assum `step_inst_base inst t = IntRet ret t_end` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  `step_inst 0 C inst s = IntRet ret s` by simp[step_inst_non_invoke] >>
  `LENGTH f.cf_inst.inst_outputs = LENGTH ret.iret_values` by
    fs[bind_outputs_def, AllCaseEqs()] >>
  `?resumed. bind_outputs f.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state f.cf_state s)) = SOME resumed` by
    simp[bind_outputs_def] >>
  qabbrev_tac `s1 = resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >>
  `f.cf_state.vs_current_bb = g.cf_state.vs_current_bb /\
    f.cf_state.vs_inst_idx = g.cf_state.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ {} saved _ _` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `s1.vs_current_bb = t1.vs_current_bb /\ s1.vs_inst_idx = t1.vs_inst_idx` by
    (imp_res_tac frameHistoryCfgTheory.return_binding_current_bb >> simp[Abbr `s1`]) >>
  `?inst1. active_inst f.cf_fn inst1 s1 /\ j = dse_inst caller_ids AddrSp_Memory inst1` by
    (irule dse_active_inst_pullback >> qexists_tac `t1` >> gvs[]) >>
  `s1 = resumed with vs_inst_idx := SUC f.cf_state.vs_inst_idx` by simp[Abbr `s1`] >>
  mp_tac (Q.INST [`fuel` |-> `0`, `s_end` |-> `s`] dse_pair_ret_next) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  simp[] >>
  qexists_tac `inst1` >>
  gvs[Abbr `s1`]
QED

val dse_single_pass_ptr_context_statement =
  ``o1_ctx_shape_at ShapeO2 C /\
    EVERY (\fn. o2_ptr_ok ptrs fn /\ o2_ptr_ok ptrs (reachable_fn fn)) C.ctx_functions /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==> i.inst_opcode <> DLOAD) /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\ i.inst_id IN ids fn ==>
       is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i) /\
    C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions ==>
    EVERY (\fn. o2_ptr_ok ptrs fn /\ o2_ptr_ok ptrs (reachable_fn fn)) C'.ctx_functions /\
    (ctx_has_dalloca C' <=> ctx_has_dalloca C)``

val _ =
  if type_of dse_single_pass_ptr_context_statement = bool
  then () else raise Fail "one-round pointer context statement is not a bool"

val dse_single_pass_ptr_code_statement =
  ``o2_ptr_ok ptrs fn /\ fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids ==>
       is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i) ==>
    o2_ptr_ok ptrs (dse_single_pass ids sp fn)``

val _ =
  if type_of dse_single_pass_ptr_code_statement = bool
  then () else raise Fail "one-round pointer code statement is not a bool"

Theorem dse_single_pass_ptr_code:
  ^dse_single_pass_ptr_code_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `fn' = dse_single_pass ids sp fn` >>
  `fn'.fn_name = fn.fn_name /\ fn'.fn_forced_alloc_positions = fn.fn_forced_alloc_positions` by
    simp[Abbr `fn'`, dse_single_pass_def, function_map_transform_def] >>
  `!i. MEM i (fn_insts fn') ==>
       MEM i (fn_insts fn) \/
       (i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [])` by
    (simp[Abbr `fn'`, dse_single_pass_fn_insts, MEM_MAP] >>
     rpt strip_tac >> gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, AllCaseEqs()]) >>
  `!bb i. MEM bb fn'.fn_blocks /\ MEM i bb.bb_instructions /\ i.inst_opcode <> NOP ==>
       ?b. MEM b fn.fn_blocks /\ MEM i b.bb_instructions` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
     `MEM i (fn_insts fn)` by metis_tac[] >>
     fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `!i. (~is_memory_def_opcode sp i.inst_opcode /\ i.inst_opcode <> NOP) ==>
       (MEM i (fn_insts fn') <=> MEM i (fn_insts fn))` by
    (rpt strip_tac >> eq_tac >- metis_tac[] >>
     simp[Abbr `fn'`, dse_single_pass_fn_insts, MEM_MAP] >> strip_tac >>
     qexists_tac `i` >> simp[dse_inst_def]) >>
  `!i. MEM i.inst_opcode [ALLOCA; DALLOCA; PARAM; SETFMP; ADD; SUB; ASSIGN; PHI] ==>
       (MEM i (fn_insts fn') <=> MEM i (fn_insts fn))` by
    (rpt strip_tac >>
     qpat_x_assum `!i. _ ==> (MEM i (fn_insts fn') <=> _)` irule >>
     qpat_x_assum `MEM i.inst_opcode _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     Cases_on `sp` >>
     gvs[is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
         venomEffectsTheory.empty_effects_def]) >>
  `alloca_roots fn' = alloca_roots fn /\ ptr_roots ptrs fn' = ptr_roots ptrs fn` by
    (fs[pointerConfinedDefsTheory.alloca_roots_def, EXTENSION, ptr_roots_def] >> metis_tac[MEM]) >>
  `!i. is_pointer_preserving_op i.inst_opcode ==>
       (MEM i (fn_insts fn') <=> MEM i (fn_insts fn))` by
    (rpt strip_tac >>
     qpat_x_assum `!i. MEM i.inst_opcode _ ==> _` irule >>
     Cases_on `i.inst_opcode` >> gvs[pointerConfinedDefsTheory.is_pointer_preserving_op_def]) >>
  `!roots. pointer_derived_vars fn' roots = pointer_derived_vars fn roots` by
    (simp[pointerConfinedDefsTheory.pointer_derived_vars_def] >> gen_tac >>
     irule SUBSET_ANTISYM >> simp[SUBSET_DEF] >> conj_tac
     >- (mp_tac (Q.SPECL [`fn'`, `SET_TO_LIST roots`,
                    `set (pointer_use_vars fn (SET_TO_LIST roots))`]
                   pointerConfinedPropsTheory.pointer_use_vars_least) >>
         simp[pointerConfinedPropsTheory.pointer_use_vars_initial] >>
         impl_tac >- (rpt strip_tac >>
           `MEM inst (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
           irule pointerConfinedPropsTheory.pointer_use_vars_closed >>
           fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
         simp[])
     >> mp_tac (Q.SPECL [`fn`, `SET_TO_LIST roots`,
                   `set (pointer_use_vars fn' (SET_TO_LIST roots))`]
                  pointerConfinedPropsTheory.pointer_use_vars_least) >>
     simp[pointerConfinedPropsTheory.pointer_use_vars_initial] >>
     impl_tac >- (rpt strip_tac >>
       `MEM inst (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
       irule pointerConfinedPropsTheory.pointer_use_vars_closed >>
       fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
     simp[]) >>
  `fn_pv ptrs fn' = fn_pv ptrs fn` by simp[fn_pv_def] >>
  `!v. v IN fn_obs fn' ==> v IN fn_obs fn` by
    (`!g v. fn_obs g v ==> !f.
       (!i. MEM i (fn_insts g) /\ (i.inst_operands <> [] \/ i.inst_outputs <> []) ==>
            MEM i (fn_insts f)) ==> fn_obs f v` by
       (ho_match_mp_tac fn_obs_ind >> rpt strip_tac >>
        metis_tac[fn_obs_rules, MEM]) >>
     simp[IN_DEF] >> metis_tac[]) >>
  `!v. FILTER (\i. MEM v i.inst_outputs) (fn_insts fn') =
       FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` by
    (simp[Abbr `fn'`, dse_single_pass_fn_insts] >>
     `!i. MEM i (fn_insts fn) /\ i.inst_id IN ids ==> i.inst_outputs = []` by
       (rpt strip_tac >>
        `inst_wf i /\ i.inst_opcode <> DLOAD` by
          (fs[fn_inst_wf_def, EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
           metis_tac[]) >>
        `is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i` by
          metis_tac[] >>
        drule_all dse_space_effects_opcode >> simp[] >> strip_tac >>
        gvs[inst_wf_def]) >>
     gen_tac >> simp[FILTER_MAP, combinTheory.o_DEF] >>
     `FILTER (\i. MEM v (dse_inst ids sp i).inst_outputs) (fn_insts fn) =
       FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)` by
       (irule (iffRL FILTER_EQ) >> simp[] >>
        rpt strip_tac >>
        rename1 `MEM i (fn_insts fn)` >>
        Cases_on `i.inst_id IN ids /\ is_memory_def_opcode sp i.inst_opcode` >>
        fs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
     asm_rewrite_tac[] >>
     `MAP (dse_inst ids sp) (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) =
       MAP I (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))` suffices_by simp[] >>
     simp[MAP_EQ_f, MEM_FILTER] >>
     rpt strip_tac >> rename1 `MEM i (fn_insts fn)` >>
     `i.inst_id NOTIN ids` by
       (strip_tac >> `i.inst_outputs = []` by metis_tac[] >> fs[]) >>
     simp[dse_inst_def]) >>
  `pre_fmp_syntax_ok fn ==> pre_fmp_syntax_ok fn'` by
    (strip_tac >> irule fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_intro >>
     rpt strip_tac >>
     `MEM i (fn_insts fn)` by
       (qpat_x_assum `!j. MEM j (fn_insts fn') ==> _` drule >> strip_tac >>
        gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
     `i.inst_opcode = SETFMP` by metis_tac[fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode] >>
     drule_all_then strip_assume_tac fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_restore >>
     metis_tac[]) >>
  qpat_x_assum `o2_ptr_ok ptrs fn`
    (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  simp[o2_ptr_ok_def] >> rpt conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!i. MEM i (fn_insts fn') ==> _` drule >> strip_tac
      >- (qpat_x_assum `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> BUMP /\ _`
             (drule_then strip_assume_tac) >> asm_rewrite_tac[] >> gvs[]) >>
      gvs[ptr_use_o2_ok_def])
  >- (fs[pointerConfinedDefsTheory.affine_pointer_ops_def] >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `?b. MEM b fn.fn_blocks /\ MEM inst b.bb_instructions` by
        (`inst.inst_opcode <> NOP` by (strip_tac >> fs[]) >> metis_tac[]) >>
      qpat_assum `!bb i a b. MEM bb fn.fn_blocks /\ _ ==> _`
        (mp_tac o Q.SPECL [`b`, `inst`, `op1`, `op2`]) >> simp[])
  >- (fs[phi_ptr_ok_def] >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `?b. MEM b fn.fn_blocks /\ MEM inst b.bb_instructions` by
        (`inst.inst_opcode <> NOP` by simp[] >> metis_tac[]) >>
      qpat_assum `!bb i. MEM bb fn.fn_blocks /\ _ ==> _`
        (mp_tac o Q.SPECL [`b`, `inst`]) >> simp[] >> metis_tac[])
  >> rpt strip_tac >>
  qpat_assum `!i. MEM i (fn_insts fn') ==> _` drule >> strip_tac
  >- metis_tac[] >>
  gvs[mem_write_ops_def]
QED

Theorem dse_single_pass_ptr_context:
  ^dse_single_pass_ptr_context_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `C' = _` SUBST_ALL_TAC >>
  simp[EVERY_MEM, MEM_MAP, PULL_EXISTS, dse_single_pass_reachable_fn] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> rename1 `MEM fn C.ctx_functions` >>
      `fn_inst_wf fn` by
        (fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def] >> metis_tac[]) >>
      `o2_ptr_ok ptrs fn /\ o2_ptr_ok ptrs (reachable_fn fn)` by
        (fs[EVERY_MEM] >> metis_tac[]) >>
      conj_tac
      >- (irule dse_single_pass_ptr_code >> simp[EVERY_MEM] >> metis_tac[]) >>
      `fn_inst_wf (reachable_fn fn)` by
        (simp[fn_inst_wf_def] >>
         rpt strip_tac >>
         `MEM inst (fn_insts (reachable_fn fn))` by metis_tac[MEM_fn_insts] >>
         drule_then (qx_choose_then `lbl` (qx_choose_then `old` strip_assume_tac))
           reachable_fn_insts_mem >>
         `inst_wf old` by
           (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
         Cases_on `old.inst_opcode = PHI` >>
         gvs[reachable_inst_def, inst_wf_def,
             simplifyCfgStructTheory.filter_phi_ops_well_formed]) >>
      `EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts (reachable_fn fn))` by
        (simp[EVERY_MEM] >> rpt strip_tac >>
         drule_then strip_assume_tac reachable_fn_insts_mem >>
         gvs[reachable_inst_fields] >> metis_tac[]) >>
      `!i. MEM i (fn_insts (reachable_fn fn)) /\ i.inst_id IN ids fn ==>
           is_memory_def_opcode sp i.inst_opcode /\ effects_in_space sp i` by
        (rpt strip_tac >>
         drule_then (qx_choose_then `lbl` (qx_choose_then `old` strip_assume_tac))
           reachable_fn_insts_mem >>
         `(reachable_inst fn lbl old).inst_id = old.inst_id` by rw[reachable_inst_def] >>
         `is_memory_def_opcode sp old.inst_opcode /\ effects_in_space sp old` by
           metis_tac[] >>
         `old.inst_opcode <> PHI` by
           (strip_tac >> Cases_on `sp` >> gvs[is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
                             venomEffectsTheory.empty_effects_def]) >>
         gvs[reachable_inst_fields]) >>
      irule dse_single_pass_ptr_code >> simp[]) >>
  `!i selected. (dse_inst selected sp i).inst_opcode = DALLOCA <=>
                 i.inst_opcode = DALLOCA` by
    (rpt gen_tac >> Cases_on `sp` >> Cases_on `i.inst_opcode = DALLOCA` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, is_memory_def_opcode_def,
          venomEffectsTheory.write_effects_def, venomEffectsTheory.empty_effects_def] >> rw[]) >>
  simp[ctx_has_dalloca_def, EXISTS_MEM, MEM_MAP, PULL_EXISTS, dse_single_pass_fn_insts]
QED

val dse_single_pass_ptr_context = INST [``sp:addr_space`` |-> ``AddrSp_Memory``] dse_single_pass_ptr_context


val dse_pair_request_taint_statement =
  ``frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
    taint_within F D C vs /\ dead_wf D /\ inst.inst_opcode <> INVOKE /\
    step_inst_base inst s = OK s' /\
    taint_agree dyn D Fr tn s t /\ tg.t_stor SUBSET tn.t_stor /\
    tg.t_trans SUBSET tn.t_trans /\
    taint_agree dyn D Fr' tn' s' t' /\
    LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
    tg.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
      (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
    tg.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
      (t.vs_transient t.vs_call_ctx.cc_address)``

val _ =
  if type_of dse_pair_request_taint_statement = bool
  then () else raise Fail "paired request taint statement is not a bool"

Theorem dse_pair_request_taint[local]:
  ^dse_pair_request_taint_statement
Proof
  strip_tac >>
  `ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
    ld_shared_agree D s'.vs_call_ctx.cc_address tn' s' t'` by
    metis_tac[taint_agree_shared] >>
  `LENGTH s.vs_requests < LENGTH s'.vs_requests` by
    metis_tac[ld_shared_requests, LIST_REL_LENGTH] >>
  `step_inst 0 C inst s = OK s'` by simp[step_inst_non_invoke] >>
  `tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
       (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
    tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
       (s.vs_transient s.vs_call_ctx.cc_address)` by
    (fs[taint_within_def] >> metis_tac[]) >>
  drule_all_then assume_tac taint_agree_request_snapshots >>
  `t.vs_call_ctx = s.vs_call_ctx` by metis_tac[taint_agree_call_ctx] >>
  fs[accounts_agree_except_def, transient_agree_except_def, dead_wf_def] >>
  metis_tac[SUBSET_TRANS]
QED

val dse_pair_guarded_raw_mem_statement =
  ``frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
    EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
    (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids ==>
      is_memory_def_opcode AddrSp_Memory i.inst_opcode /\ effects_in_space AddrSp_Memory i) /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn ==>
    raw_mem_ok C' (dse_single_pass ids AddrSp_Memory fn) (dse_inst ids AddrSp_Memory inst) t``

val _ =
  if type_of dse_pair_guarded_raw_mem_statement = bool
  then () else raise Fail "paired guarded raw memory statement is not a bool"

Theorem dse_pair_guarded_raw_mem[local]:
  ^dse_pair_guarded_raw_mem_statement
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `active_inst fn inst s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `EVERY wf_function C.ctx_functions /\ wf_function fn /\ fn_inst_wf fn /\ no_dret fn` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM inst (fn_insts fn) /\ inst.inst_opcode <> DRET` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts, no_dret_def, EVERY_MEM] >>
  `raw_mem_ok C fn inst s` by
    (fs[src_inv_of_def] >> metis_tac[frameRawEndpointsTheory.frame_reachable_mem_inv]) >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_fmp = s.vs_fmp` by
    (drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  `t.vs_alloca_next < dimword (:256) /\ w2n t.vs_initial_fmp <= w2n t.vs_fmp` by
    fs[unitMemInvTheory.raw_mem_ok_def] >>
  qabbrev_tac `fn' = dse_single_pass ids AddrSp_Memory fn` >>
  Cases_on `inst.inst_id IN ids /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode`
  >- gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, unitMemInvTheory.raw_mem_ok_def,
         unitTransformDefsTheory.inst_mem_ok_in_fn_def, unitTransformDefsTheory.dalloca_no_wrap_def,
         unitTransformDefsTheory.inst_mem_below_frontiers_def, source_memory_read_ranges_def,
         source_memory_write_ranges_def] >>
  `dse_inst ids AddrSp_Memory inst = inst` by simp[dse_inst_def] >>
  asm_rewrite_tac[] >>
  Cases_on `decode_stop G tn fn s`
  >- (`decode_stop G tg fn' t` by
        (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`] dse_pair_decode_stop) >>
         simp[Abbr `fn'`] >> metis_tac[]) >>
      `active_inst fn' inst t` by
        metis_tac[dse_active_inst, Abbr `fn'`] >>
      `ALL_DISTINCT (fn_labels fn')` by
        metis_tac[wf_function_def, dse_single_pass_preserves_wf, Abbr `fn'`] >>
      mp_tac (Q.INST [`fn` |-> `fn'`, `s` |-> `t`]
        lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
      simp[] >> strip_tac >>
      mp_tac (Q.INST [`fn` |-> `fn'`, `s` |-> `t`, `tn` |-> `tg`]
        decode_stop_head_opcode) >>
      simp[] >> disch_then assume_tac >>
      Cases_on `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]`
      >- (`decode_read_at fn' inst t` by
            (mp_tac (Q.INST [`fn` |-> `fn'`, `s` |-> `t`, `tn` |-> `tg`]
               decode_stop_at_block) >>
             simp[decodeAbortDefsTheory.decode_read_at_def] >> metis_tac[]) >>
          fs[unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.inst_mem_ok_in_fn_def,
             unitTransformDefsTheory.dalloca_no_wrap_def, MEM]) >>
      `inst_mem_below_frontiers inst t /\ dalloca_no_wrap inst t` by
        (fs[MEM] >> metis_tac[lowerDloadCurrentSafetyTheory.ld_decode_pure_memory]) >>
      simp[unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.inst_mem_ok_in_fn_def]) >>
  `access_ok lo G fn inst s /\ taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `!op. MEM op inst.inst_operands /\
        ~MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] ==>
        eval_operand op s = eval_operand op t` by
    metis_tac[taint_ok_operand_exclusion, taint_agree_operand_clean] >>
  `dalloca_no_wrap inst t` by
    (Cases_on `inst.inst_opcode = DALLOCA` >>
     fs[unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.dalloca_no_wrap_def, MEM] >>
     metis_tac[]) >>
  simp[unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.inst_mem_ok_in_fn_def] >>
  Cases_on `in_revert_forward fn s`
  >- (disj2_tac >>
      `in_revert_forward fn' t` by
        (mp_tac dse_single_pass_revert_forward >> simp[Abbr `fn'`] >> metis_tac[]) >>
      fs[in_revert_forward_def] >> metis_tac[]) >>
  disj1_tac >>
  `source_memory_read_ranges inst t = source_memory_read_ranges inst s` by
    (Cases_on `MEM inst.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]`
     >- (fs[MEM] >> gvs[source_memory_read_ranges_def]) >>
     irule supply_read_ranges_cong >> metis_tac[]) >>
  `source_memory_write_ranges inst t = source_memory_write_ranges inst s` by
    metis_tac[taint_agree_write_ranges] >>
  `inst_mem_below_frontiers inst t = inst_mem_below_frontiers inst s` by
    simp[unitTransformDefsTheory.inst_mem_below_frontiers_def] >>
  Cases_on `inst_mem_below_frontiers inst s` >> simp[] >>
  `decode_read_at fn inst s` by
    (qpat_assum `raw_mem_ok C fn inst s` mp_tac >>
     PURE_REWRITE_TAC [unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.inst_mem_ok_in_fn_def,
                       GSYM in_revert_forward_def] >> simp[]) >>
  `source_memory_write_ranges inst s = []` by
    (fs[decodeAbortDefsTheory.decode_read_at_def, MEM] >>
     gvs[source_memory_write_ranges_def]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >>
     metis_tac[]) >>
  `inst_mem_below_frontiers inst s` suffices_by simp[] >>
  qpat_x_assum `~inst_mem_below_frontiers inst s` kall_tac >>
  simp[unitTransformDefsTheory.inst_mem_below_frontiers_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac taintAgreeReadWindowTheory.ld_frame_reachable_access_read_range >>
  simp[]
QED

val dse_raw_mem_after_decode_statement =
  ``(!stk PG G tn fn inst s.
        frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C stk PG G tn fn inst s ==> raw_mem_ok C fn inst s) /\
    frame_reachable F vs C stk PG G tn fn inst s ==> raw_mem_ok C fn inst s``

val _ =
  if type_of dse_raw_mem_after_decode_statement = bool
  then () else raise Fail "raw memory decode closure statement is not a bool"

Theorem dse_raw_mem_after_decode[local]:
  ^dse_raw_mem_after_decode_statement
Proof
  strip_tac >>
  drule_then strip_assume_tac frame_reachable_decode_stop_fields
  >- metis_tac[] >>
  `active_inst fn inst s` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[decodeStopReachTheory.active_inst_selected_block] >>
  drule_all_then (assume_tac o CONJUNCT1) decodeStopReachTheory.decode_pure_window >>
  `inst_mem_below_frontiers inst s /\ dalloca_no_wrap inst s` by
    metis_tac[lowerDloadCurrentSafetyTheory.ld_decode_pure_memory] >>
  `raw_mem_ok C fn i0 s0` by metis_tac[] >>
  fs[unitMemInvTheory.raw_mem_ok_def, unitTransformDefsTheory.inst_mem_ok_in_fn_def]
QED

val dse_pair_halt_taint_statement =
  ``frame_reachable F vs C stk PG G tn fn inst s /\
    taint_within F D C vs /\ dead_wf D /\
    taint_agree dyn D Fr tn s t /\ taint_below_free Fr tg tn /\
    taint_ok fn tn inst s /\ dse_reads_none Fr inst s /\
    step_inst_base inst s = Halt se /\ step_inst_base inst t = Halt te /\
    dead_result_rel D (Halt se) (Halt te) ==>
    (step_taint inst t te tg).t_stor SUBSET D.d_stor te.vs_call_ctx.cc_address
      (te.vs_accounts te.vs_call_ctx.cc_address).storage /\
    (step_taint inst t te tg).t_trans SUBSET D.d_trans te.vs_call_ctx.cc_address
      (te.vs_transient te.vs_call_ctx.cc_address) /\
    (step_taint inst t te tg).t_imm SUBSET D.d_imm te.vs_immutables /\
    ret_taint tg inst t SUBSET D.d_ret te.vs_returndata``

val _ =
  if type_of dse_pair_halt_taint_statement = bool
  then () else raise Fail "paired halt taint statement is not a bool"

Theorem dse_pair_halt_taint[local]:
  ^dse_pair_halt_taint_statement
Proof
  strip_tac >>
  `MEM inst.inst_opcode [STOP; RETURN; SINK; SELFDESTRUCT]` by
    (simp[MEM] >> metis_tac[opcodeClassTheory.step_inst_base_halt_opcodes]) >>
  `active_inst fn inst s /\ inst.inst_opcode <> INVOKE` by
    (fs[MEM] >> metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active]) >>
  `final_taint F vs C se (step_taint inst s se tn) (ret_taint tn inst s)` by
    metis_tac[taint_agree_final_taint] >>
  `(step_taint inst s se tn).t_stor SUBSET D.d_stor se.vs_call_ctx.cc_address
       (se.vs_accounts se.vs_call_ctx.cc_address).storage /\
    (step_taint inst s se tn).t_trans SUBSET D.d_trans se.vs_call_ctx.cc_address
       (se.vs_transient se.vs_call_ctx.cc_address) /\
    (step_taint inst s se tn).t_imm SUBSET D.d_imm se.vs_immutables /\
    ret_taint tn inst s SUBSET D.d_ret se.vs_returndata` by
    (qpat_assum `taint_within F D C vs` (mp_tac o CONJUNCT2 o REWRITE_RULE [taint_within_def]) >>
     metis_tac[]) >>
  `se.vs_call_ctx = te.vs_call_ctx` by
    (`s.vs_call_ctx = t.vs_call_ctx` by metis_tac[taint_agree_call_ctx] >>
     qpat_assum `MEM inst.inst_opcode [STOP; RETURN; SINK; SELFDESTRUCT]`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs(), halt_state_def, set_returndata_def]) >>
  `(step_taint inst t te tg).t_stor SUBSET (step_taint inst s se tn).t_stor /\
    (step_taint inst t te tg).t_trans SUBSET (step_taint inst s se tn).t_trans /\
    (step_taint inst t te tg).t_imm SUBSET (step_taint inst s se tn).t_imm` by
    (qpat_assum `MEM inst.inst_opcode [STOP; RETURN; SINK; SELFDESTRUCT]`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM]) >>
     gvs[step_taint_def, adopt_reset_def, store_taint_def, imm_taint_def]) >>
  `ret_taint tg inst t SUBSET ret_taint tn inst s` by
    (Cases_on `inst.inst_opcode = RETURN` >> simp[ret_taint_def] >>
     `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
       (rpt strip_tac >> irule taint_agree_operand_clean >>
        gvs[taint_ok_def] >> metis_tac[]) >>
     qpat_assum `inst.inst_opcode = RETURN` (fn opcode =>
       qpat_assum `step_inst_base inst s = Halt se`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [opcode, step_inst_base_opcode_eqs, AllCaseEqs()])) >>
     gvs[] >>
     rename1 `inst.inst_operands = [addr_op; size_op]` >>
     `eval_operand addr_op s = eval_operand addr_op t /\
       eval_operand size_op s = eval_operand size_op t` by metis_tac[MEM] >>
     gvs[SUBSET_DEF, source_memory_read_ranges_def, memory_range_of_operands_def] >>
     rpt strip_tac >>
     `w2n off <= x + w2n off /\ x + w2n off < w2n off + w2n sz` by decide_tac >>
     metis_tac[]) >>
  fs[dead_result_rel_def, dead_wf_def, accounts_agree_except_def, transient_agree_except_def] >>
  metis_tac[SUBSET_TRANS]
QED

val dse_single_pass_raw_mem_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    mem_inv raw_mem_ok C vs /\
    (!stk PG G tn fn inst s.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk PG G tn fn inst s ==> raw_mem_ok C' fn inst s) ==>
    mem_inv raw_mem_ok C' vs``

val _ =
  if type_of dse_single_pass_raw_mem_statement = bool
  then () else raise Fail "one-round raw memory statement is not a bool"

Theorem dse_single_pass_raw_mem:
  ^dse_single_pass_raw_mem_statement
Proof
  strip_tac >> fs[unitMemInvTheory.mem_inv_raw_reachable] >> conj_tac
  >- (qexistsl_tac [`dse_single_pass (ids fn) sp fn`, `lbl`] >>
      mp_tac (Q.SPECL [`name`, `C.ctx_functions`,
         `\f. dse_single_pass (ids f) sp f`] lookup_function_map) >>
      simp[dse_single_pass_def, function_map_transform_def] >>
      Cases_on `fn.fn_blocks` >>
      gvs[fn_entry_label_def, entry_block_def, block_map_transform_def]) >>
  rpt strip_tac >>
  drule_then strip_assume_tac concretizePtrCoverageStaticMemReachabilityTheory.ptr_raw_reachable_frame >>
  metis_tac[dse_raw_mem_after_decode]
QED

val dse_single_pass_raw_mem = INST [``sp:addr_space`` |-> ``AddrSp_Memory``] dse_single_pass_raw_mem


val dse_single_pass_dload_memory_statement =
  ``mem_inv raw_mem_ok C' vs /\ mem_inv dload_headroom_ok C vs /\
    o1_ctx_shape_at ShapeO2 C /\
    (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\
    (!fn inst. MEM fn C'.ctx_functions /\ MEM inst (fn_insts fn) ==>
       inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES) /\
    (!stk' PG' G' tn' fn' inst' t.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk' PG' G' tn' fn' inst' t ==>
       ?stk PG G tn fn inst s.
         frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
           vs C stk PG G tn fn inst s /\
         t.vs_alloca_next <= s.vs_alloca_next /\
         t.vs_initial_fmp = s.vs_initial_fmp) ==>
    mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs``

val _ =
  if type_of dse_single_pass_dload_memory_statement = bool
  then () else raise Fail "one-round DLOAD memory statement is not a bool"

Theorem dse_single_pass_dload_memory:
  ^dse_single_pass_dload_memory_statement
Proof
  strip_tac >>
  `ctx_dload_count C' = 0` by
    (simp[lowerDloadDefsTheory.ctx_dload_count_def, SUM_eq_0, MEM_MAP, PULL_EXISTS,
          FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  `EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `!stk PG G tn fn inst s.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk PG G tn fn inst s ==> dload_headroom_ok C' fn inst s` by
    (rpt strip_tac >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C' _ _ _ _ _ _ _ ==> ?a. _`
       (drule_then strip_assume_tac) >>
     rename1 `frame_reachable_while F _ vs C _ _ _ _ source_fn source_inst source_state` >>
     `dload_headroom_ok C source_fn source_inst source_state` by
       metis_tac[frameRawEndpointsTheory.frame_reachable_mem_inv,
                 frame_reachable_while_unrestricted] >>
     fs[lowerDloadDefsTheory.dload_headroom_ok_def, GSYM ctx_has_dalloca_def] >>
     strip_tac >>
     `ctx_has_dalloca C` by metis_tac[] >>
     qpat_x_assum `ctx_has_dalloca C ==> _` (drule_then assume_tac) >>
     decide_tac) >>
  fs[unitMemInvTheory.mem_inv_raw_reachable] >> conj_tac
  >- (rpt strip_tac >>
      drule_then strip_assume_tac contextRawReachableTheory.raw_reachable_members >>
      simp[lowerDloadDefsTheory.dload_offset_ok_def] >> metis_tac[]) >>
  rpt strip_tac >>
  rename1 `dload_headroom_ok C' target_fn inst s` >>
  drule_then strip_assume_tac concretizePtrCoverageStaticMemReachabilityTheory.ptr_raw_reachable_frame >>
  drule_then strip_assume_tac frame_reachable_decode_stop_fields
  >- metis_tac[] >>
  rename1 `frame_reachable_while F _ vs C' _ _ _ _ target_fn stop_inst stop_state` >>
  `dload_headroom_ok C' target_fn stop_inst stop_state` by metis_tac[] >>
  fs[lowerDloadDefsTheory.dload_headroom_ok_def] >> strip_tac >>
  qpat_x_assum `EXISTS _ C'.ctx_functions ==> _` (drule_then assume_tac) >> decide_tac
QED

val dse_single_pass_static_row_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    reserved_intervals_wf C.ctx_global_reserved /\
    fixed_region_reserved lo C /\ EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    fmp_free_ctx C /\ EVERY (o2_ptr_ok ptrs) C'.ctx_functions ==>
    reserved_intervals_wf C'.ctx_global_reserved /\
    fixed_region_reserved lo C' /\ EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\
    fmp_free_ctx C'``

val _ =
  if type_of dse_single_pass_static_row_statement = bool
  then () else raise Fail "one-round static row statement is not a bool"

Theorem dse_single_pass_static_row:
  ^dse_single_pass_static_row_statement
Proof
  strip_tac >> qpat_x_assum `C' = _` SUBST_ALL_TAC >>
  fs[fixed_region_reserved_def, fmp_free_ctx_def, EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  conj_tac
  >- (simp[dse_single_pass_def, function_map_transform_def] >> metis_tac[]) >>
  rpt strip_tac
  >- (simp[dse_single_pass_def, function_map_transform_def] >> metis_tac[]) >>
  rename1 `MEM fn C.ctx_functions` >>
  qabbrev_tac `fn' = dse_single_pass (ids fn) sp fn` >>
  `pre_fmp_syntax_ok fn /\ o2_ptr_ok ptrs fn'` by metis_tac[] >>
  Cases_on `?i. MEM i (fn_insts fn') /\ i.inst_opcode = SETFMP`
  >- (qpat_x_assum `?i. MEM i (fn_insts fn') /\ i.inst_opcode = SETFMP` strip_assume_tac >>
      fs[o2_ptr_ok_def] >> metis_tac[]) >>
  `EVERY (\i. pre_fmp_opcode i.inst_opcode) (fn_insts fn')`
  suffices_by simp[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  fs[Abbr `fn'`, dse_single_pass_fn_insts, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM i (fn_insts fn)` >>
  `pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP` by
    metis_tac[fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode] >>
  Cases_on `i.inst_id IN ids fn /\ is_memory_def_opcode sp i.inst_opcode` >>
  gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  metis_tac[]
QED

val dse_single_pass_static_row = INST [``sp:addr_space`` |-> ``AddrSp_Memory``] dse_single_pass_static_row


val dse_kept_halt_source_statement =
  ``inst_wf inst /\ taint_ok fn tn inst s /\ taint_agree dyn D Fr tn s t /\
    step_inst_base inst t = Halt te ==> ?se. step_inst_base inst s = Halt se``

val _ =
  if type_of dse_kept_halt_source_statement = bool
  then () else raise Fail "kept source halt statement is not a bool"

Theorem dse_kept_halt_source[local]:
  ^dse_kept_halt_source_statement
Proof
  strip_tac >>
  drule_then strip_assume_tac opcodeClassTheory.step_inst_base_halt_opcodes >>
  `terminates (step_inst_base inst s)` by
    (irule dse_kept_step_terminates >> simp[] >>
     qexistsl_tac [`D`, `Fr`, `dyn`, `fn`, `t`, `tn`] >>
     simp[terminates_def]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by metis_tac[taint_agree_call_ctx] >>
  qpat_x_assum `step_inst_base inst t = Halt te` mp_tac >>
  qpat_x_assum `terminates (step_inst_base inst s)` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs(), eval_operands_def] >>
  rpt strip_tac >> gvs(dse_termination_envelopes @ [eval_operands_def, AllCaseEqs()]) >>
  metis_tac[taint_agree_operand_defined, optionTheory.IS_SOME_EXISTS]
QED

val dse_taint_within_after_decode_statement =
  ``(!stk PG G tn fn inst s t.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
       inst.inst_opcode <> INVOKE /\ step_inst_base inst s = OK t /\
       LENGTH s.vs_requests < LENGTH t.vs_requests ==>
       tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
         (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
       tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
         (s.vs_transient s.vs_call_ctx.cc_address)) /\
    (!stk PG G tn fn inst s t.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
       step_inst_base inst s = Halt t ==>
       (step_taint inst s t tn).t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
         (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
       (step_taint inst s t tn).t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
         (t.vs_transient t.vs_call_ctx.cc_address) /\
       (step_taint inst s t tn).t_imm SUBSET D.d_imm t.vs_immutables /\
       ret_taint tn inst s SUBSET D.d_ret t.vs_returndata) ==>
    taint_within F D C vs``

val _ =
  if type_of dse_taint_within_after_decode_statement = bool
  then () else raise Fail "taint bounds after decode statement is not a bool"

Theorem dse_taint_within_after_decode:
  ^dse_taint_within_after_decode_statement
Proof
  strip_tac >> simp[taint_within_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `step_inst fuel C inst s = OK after` >>
      drule_all_then assume_tac lowerDloadRequestObservationTheory.ld_request_growth_external >>
      drule frame_reachable_while_not_decode_stop >>
      fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
      strip_tac >> fs[step_inst_non_invoke] >>
      qpat_x_assum `!stk PG G tn fn inst s t. _ /\ _ /\ _ /\ _ /\ _ ==> _`
        (mp_tac o Q.SPECL [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `after`]) >> simp[]) >>
  simp[final_taint_def] >> rpt gen_tac >> strip_tac >>
  `step_inst_base inst s = Halt s_h` by metis_tac[step_inst_non_invoke] >>
  drule_then strip_assume_tac opcodeClassTheory.step_inst_base_halt_opcodes >>
  drule frame_reachable_while_not_decode_stop >>
  fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
  strip_tac >> metis_tac[]
QED

val dse_pair_call_entry_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    frame_history vs C stk PG G tn caller ivk s hs h /\
    frame_history vs C' stk' PG G tg (dse_single_pass (ids caller) AddrSp_Memory caller)
      ivk t hs' h' /\
    wf_function caller /\ taint_ok caller tn ivk s /\
    ivk.inst_opcode = INVOKE /\ ivk.inst_id NOTIN ids caller /\
    decode_invoke ivk = SOME (name,ops) /\ lookup_function name C.ctx_functions = SOME callee /\
    eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
    enters_block callee cs s1 /\ active_inst callee inst s1 /\
    dse_pending_hist (cfg_analyze caller) (bp_analyze (cfg_analyze caller) caller)
      (ids caller) caller h s P /\
    EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh caller (ids caller) h s P Fr /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\ taint_below_free Fr tg tn ==>
    P = [] /\ Fr = {} /\
    ?callee' ct t1 tn1 tg1.
      callee' = dse_single_pass (ids callee) AddrSp_Memory callee /\
      lookup_function name C'.ctx_functions = SOME callee' /\
      eval_operands ops t = SOME args /\ setup_callee callee' args t = SOME ct /\
      enters_block callee' ct t1 /\
      frame_history vs C
        (<|cf_fn := caller; cf_inst := ivk; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk)
        (MAP (op_prov G) ops) FEMPTY tn1 callee inst s1 (h::hs) [(inst,s1)] /\
      frame_history vs C'
        (<|cf_fn := dse_single_pass (ids caller) AddrSp_Memory caller; cf_inst := ivk;
           cf_state := t; cf_params := PG; cf_prov := G; cf_tvar := tg.t_var|> :: stk')
        (MAP (op_prov G) ops) FEMPTY tg1 callee' (dse_inst (ids callee) AddrSp_Memory inst)
        t1 (h'::hs') [(dse_inst (ids callee) AddrSp_Memory inst,t1)] /\
      taint_agree (ctx_has_dalloca C) D {} tn1 s1 t1 /\ taint_below_free {} tg1 tn1 /\
      dse_pending_hist (cfg_analyze callee) (bp_analyze (cfg_analyze callee) callee)
        (ids callee) callee [(inst,s1)] s1 [] /\
      dse_free_fresh callee (ids callee) [(inst,s1)] s1 [] {}``

val _ =
  if type_of dse_pair_call_entry_statement = bool
  then () else raise Fail "paired call entry statement is not a bool"

Theorem dse_pair_call_entry[local]:
  ^dse_pair_call_entry_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `bp_get_read_location (dfg_build_function caller)
      (bp_analyze (cfg_analyze caller) caller) ivk AddrSp_Memory = ml_undefined` by
    simp[bp_get_read_location_def, is_raw_fmp_opcode_def] >>
  drule_all_then strip_assume_tac
    (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`]
      (Q.INST_TYPE [`:'a` |-> `:dead`, `:'b` |-> `:venom_state`] dse_pair_barrier_empty)) >>
  conj_tac >- asm_rewrite_tac[] >>
  conj_tac >- asm_rewrite_tac[] >>
  qpat_x_assum `Fr = {}` SUBST_ALL_TAC >>
  `eval_operands ops s = eval_operands ops t` by
    (irule supply_eval_operands_cong >> rpt strip_tac >>
     `MEM op ivk.inst_operands` by
       (qpat_x_assum `decode_invoke ivk = _` mp_tac >>
        simp[decode_invoke_def, AllCaseEqs()] >> metis_tac[MEM]) >>
     metis_tac[taint_ok_invoke_operand, taint_agree_operand_clean]) >>
  qabbrev_tac `callee' = dse_single_pass (ids callee) AddrSp_Memory callee` >>
  `lookup_function name C'.ctx_functions = SOME callee'` by
    (mp_tac (Q.SPECL [`name`, `C.ctx_functions`,
        `\f. dse_single_pass (ids f) AddrSp_Memory f`] lookup_function_map) >>
     simp[Abbr `callee'`, dse_single_pass_def, function_map_transform_def]) >>
  `callee'.fn_blocks <> [] /\
     (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (Cases_on `callee.fn_blocks` >>
     gvs[setup_callee_def, Abbr `callee'`, dse_single_pass_def, function_map_transform_def,
         block_map_transform_def]) >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn'` |-> `callee' : ir_function`] taint_agree_setup_callee) >>
  rename1 `setup_callee callee' args t = SOME ct` >>
  `taint_below_free {} (tg with t_var := FEMPTY) (tn with t_var := FEMPTY)` by
    fs[op_taint_def] >>
  rename1 `ivk.inst_id NOTIN select caller` >>
  `callee' = dse_single_pass (select callee) AddrSp_Memory callee` by simp[Abbr `callee'`] >>
  mp_tac (Q.INST [`s` |-> `cs`, `t` |-> `ct`, `fn` |-> `callee : ir_function`, `fn'` |-> `callee'`,
    `tn` |-> `tn with t_var := FEMPTY`, `tg` |-> `tg with t_var := FEMPTY`,
    `Fr` |-> `{}`, `dyn` |-> `ctx_has_dalloca C`, `ids` |-> `select (callee:ir_function)`]
    dse_pair_enters_block) >>
  asm_rewrite_tac[] >> strip_tac >>
  rename1 `enters_block (dse_single_pass (select callee) AddrSp_Memory callee) ct t1` >>
  `enters_block callee' ct t1` by metis_tac[] >>
  `eval_operands ops t = SOME args` by metis_tac[] >>
  `s1 = cs /\ t1 = ct` by
    metis_tac[concretizeLayoutCallEntryAnnotationsTheory.layout_setup_enters_block_identity] >>
  `active_inst callee' (dse_inst (select callee) AddrSp_Memory inst) t1` by
    (simp[Abbr `callee'`] >> irule dse_active_inst >> qexists_tac `s1` >>
     qpat_assum `taint_agree _ _ {} (tn with t_var := FEMPTY) cs ct`
       (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  qpat_x_assum `Abbrev _` kall_tac >>
  qexistsl_tac [`callee'`, `ct`, `t1`, `tn with t_var := FEMPTY`, `tg with t_var := FEMPTY`] >>
  asm_rewrite_tac[] >>
  simp[dse_pending_hist_def, dse_free_fresh_def] >>
  rpt conj_tac >>
  irule frame_history_call >> metis_tac[frame_history_active]
QED

val dse_call_entry_pullback_statement =
  ``o1_ctx_shape_at ShapeO2 C /\
    C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    ivk.inst_opcode = INVOKE /\ decode_invoke ivk = SOME (name,ops) /\
    taint_ok caller tn ivk s /\ taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    lookup_function name C'.ctx_functions = SOME callee' /\
    eval_operands ops t = SOME args /\ setup_callee callee' args t = SOME ct /\
    enters_block callee' ct t1 /\ active_inst callee' j t1 ==>
    ?callee cs inst.
      callee' = dse_single_pass (ids callee) AddrSp_Memory callee /\
      lookup_function name C.ctx_functions = SOME callee /\
      eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
      enters_block callee cs cs /\ active_inst callee inst cs /\
      j = dse_inst (ids callee) AddrSp_Memory inst /\ t1 = ct``

val _ =
  if type_of dse_call_entry_pullback_statement = bool
  then () else raise Fail "call entry pullback statement is not a bool"

Theorem dse_call_entry_pullback[local]:
  ^dse_call_entry_pullback_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?callee. lookup_function name C.ctx_functions = SOME callee /\
       callee' = dse_single_pass (ids callee) AddrSp_Memory callee` by
    (qpat_x_assum `lookup_function name C'.ctx_functions = _` mp_tac >>
     simp[lookup_function_map, dse_single_pass_def, function_map_transform_def, AllCaseEqs()] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `eval_operands ops s = SOME args` by
    (`eval_operands ops s = eval_operands ops t` suffices_by simp[] >>
     irule supply_eval_operands_cong >> rpt strip_tac >>
     `MEM op ivk.inst_operands` by
       (qpat_x_assum `decode_invoke ivk = _` mp_tac >>
        simp[decode_invoke_def, AllCaseEqs()] >> metis_tac[MEM]) >>
     metis_tac[taint_ok_invoke_operand, taint_agree_operand_clean]) >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `first_block_no_phi callee` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `t1 = ct` by
    metis_tac[concretizeLayoutCallEntryAnnotationsTheory.layout_setup_enters_block_identity] >>
  Cases_on `callee.fn_blocks`
  >- gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def] >>
  rename1 `callee.fn_blocks = bb::bbs` >>
  `?cs. setup_callee callee args s = SOME cs` by simp[setup_callee_def] >>
  pop_assum strip_assume_tac >>
  `cs.vs_current_bb = bb.bb_label /\ ct.vs_current_bb = bb.bb_label /\
    cs.vs_inst_idx = 0 /\ ct.vs_inst_idx = 0` by
    gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def,
        block_map_transform_label] >>
  `enters_block callee cs cs` by
    (qpat_x_assum `first_block_no_phi callee` mp_tac >>
     `cs with vs_inst_idx := 0 = cs` by simp[venom_state_component_equality] >>
     simp[first_block_no_phi_def, enters_block_def, lookup_block_def, FIND_thm] >>
     Cases_on `bb.bb_instructions` >> simp[eval_phis_def, phi_prefix_length_def]) >>
  `?inst. active_inst callee inst cs /\ j = dse_inst (ids callee) AddrSp_Memory inst` by
    (irule dse_active_inst_pullback >> qexists_tac `t1` >> fs[]) >>
  metis_tac[]
QED

val dse_saved_frames_agree =
  ``\ids (R:dead -> (num -> bool) -> taint -> venom_state -> venom_state -> bool) D.
    LIST_REL (\f g.
      g.cf_fn = dse_single_pass (ids f.cf_fn) AddrSp_Memory f.cf_fn /\
      g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
      ?saved saved_tg.
        R D {} saved f.cf_state g.cf_state /\ taint_below_free {} saved_tg saved /\
        saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar)``

val dse_joint_pair =
  ``\vs C C' ids R D stk' PG G tg fn' j t.
    ?stk tn fn inst s hs h hs' h' P Fr.
      fn' = dse_single_pass (ids fn) AddrSp_Memory fn /\
      j = dse_inst (ids fn) AddrSp_Memory inst /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      frame_history vs C stk PG G tn fn inst s hs h /\
      frame_history vs C' stk' PG G tg fn' j t hs' h' /\
      (^dse_saved_frames_agree) ids R D stk stk' /\
      R D Fr tn s t /\ taint_below_free Fr tg tn /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn) fn h s P /\
      EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn (ids fn) h s P Fr``

val dse_round_selection =
  ``\C ids.
    !fn bb idx inst.
      MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks /\
      idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst /\
      inst.inst_id IN ids fn ==>
      is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
      effects_in_space AddrSp_Memory inst /\
      (ml_is_fixed (bp_get_write_location (dfg_build_function fn)
                      (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory) \/
       IS_SOME (bp_get_write_location (dfg_build_function fn)
                  (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory).ml_alloca) /\
      ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
        (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
          inst AddrSp_Memory) AddrSp_Memory fn bb idx``

val dse_joint_guarded_reachability_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    (^dse_round_selection) C ids /\
    R = taint_agree (ctx_has_dalloca C) /\
    B = (^dse_joint_pair) vs C C' ids R D ==>
    !stk' PG G tg fn' j t.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C' stk' PG G tg fn' j t ==> B stk' PG G tg fn' j t``

val _ =
  if type_of dse_joint_guarded_reachability_statement = bool
  then () else raise Fail "joint guarded reachability statement is not a bool"

val dse_joint_unfold_tac =
  qpat_assum `B = _`
    (fn th => PURE_REWRITE_TAC [th] >> CONV_TAC (DEPTH_CONV BETA_CONV))

Theorem dse_joint_guarded_reachability[local]:
  ^dse_joint_guarded_reachability_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `R = _` SUBST_ALL_TAC >>
  `!Q vs0 ctx stk' PG G tg fn' j t.
      frame_reachable_while F Q vs0 ctx stk' PG G tg fn' j t ==>
      Q = (\G tn fn inst s. ~decode_stop G tn fn s) /\ vs0 = vs /\ ctx = C' ==>
      B stk' PG G tg fn' j t`
  suffices_by
    (disch_then (qspecl_then [`\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C'`] mp_tac) >>
     simp[]) >>
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV))
  >- (rename1 `C'.ctx_entry = SOME name` >>
      rename1 `lookup_function name C'.ctx_functions = SOME fn'` >>
      `?fn. lookup_function name C.ctx_functions = SOME fn /\
            fn' = dse_single_pass (ids fn) AddrSp_Memory fn` by
        (qpat_x_assum `lookup_function name C'.ctx_functions = _` mp_tac >>
         simp[lookup_function_map, dse_single_pass_def, function_map_transform_def, AllCaseEqs()] >>
         metis_tac[]) >>
      pop_assum strip_assume_tac >>
      rename1 `fn_entry_label fn' = SOME lbl` >>
      `fn_entry_label fn = SOME lbl /\ C.ctx_entry = SOME name` by
        (qpat_x_assum `fn_entry_label fn' = _` mp_tac >>
         qpat_x_assum `C'.ctx_entry = _` mp_tac >>
         Cases_on `fn.fn_blocks` >>
         simp[fn_entry_label_def, entry_block_def, dse_single_pass_def,
              function_map_transform_def, block_map_transform_def]) >>
      rename1 `enters_block fn' _ s` >>
      qabbrev_tac `s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      `enters_block fn s0 s` by
        (qpat_x_assum `enters_block fn' s0 s` mp_tac >>
         qpat_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
         simp[enters_block_def, lookup_block_dse_single_pass] >>
         Cases_on `lookup_block s0.vs_current_bb fn.fn_blocks` >>
         simp[block_map_transform_def, eval_phis_dse, phi_prefix_length_dse]) >>
      rename1 `active_inst fn' j s` >>
      `?inst. active_inst fn inst s /\ j = dse_inst (ids fn) AddrSp_Memory inst` by
        (irule dse_active_inst_pullback >> qexists_tac `s` >> fs[]) >>
      pop_assum strip_assume_tac >>
      mp_tac dse_pair_context_entry >>
      impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `s0`]]) >>
      strip_tac >>
      `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C [] [] FEMPTY entry_taint fn inst s` by
        (irule frame_reachable_while_entry >> fs[Abbr `s0`]) >>
      dse_joint_unfold_tac >>
      qexistsl_tac [`[]`, `entry_taint`, `fn`, `inst`, `s`, `[]`, `[(inst,s)]`,
                    `[]`, `[(j,s)]`, `[]`, `{}`] >>
      gvs[]) >>
  qpat_x_assum `_ ==> B _ _ _ _ _ _ _` (assume_tac o SIMP_RULE bool_ss []) >>
  qpat_x_assum `B _ _ _ _ _ _ _`
    (fn pre => qpat_assum `B = _`
      (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o
       C PURE_REWRITE_RULE pre o single)) >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  rename1 `frame_history vs C' stk' PG G tg fn' j t hs' h'` >>
  rename1 `dse_free_fresh fn (ids fn) h s P Fr` >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
    (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member) o
     MATCH_MP frame_history_erasure) >>
  `active_inst fn inst s` by metis_tac[frame_history_active] >>
  `wf_function fn /\ fn_inst_wf fn /\ no_dret fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES` by
    (qpat_assum `!f i. MEM f C.ctx_functions /\ MEM i (fn_insts f) ==> _`
       (mp_tac o Q.SPECL [`fn`, `inst`]) >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!f i. MEM f C.ctx_functions /\ MEM i (fn_insts f) ==> _`
       (mp_tac o Q.SPECL [`fn`, `i`]) >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `MEM bb fn.fn_blocks /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM]) >>
  `inst_wf inst` by
    (qpat_assum `fn_inst_wf fn`
       (mp_tac o Q.SPECL [`bb`, `inst`] o REWRITE_RULE [fn_inst_wf_def]) >>
     simp[MEM_EL] >> metis_tac[]) >>
  `inst.inst_id IN ids fn ==>
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\
    (ml_is_fixed (bp_get_write_location (dfg_build_function fn)
                    (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory) \/
     IS_SOME (bp_get_write_location (dfg_build_function fn)
                (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory).ml_alloca) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
      (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
        inst AddrSp_Memory) AddrSp_Memory fn bb s.vs_inst_idx` by
    (qpat_assum `!fn bb idx inst. _ ==> _`
       (mp_tac o Q.SPECL [`fn`, `bb`, `s.vs_inst_idx`, `inst`]) >> simp[]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_id IN ids fn /\
        is_memory_def_opcode AddrSp_Memory i.inst_opcode ==> effects_in_space AddrSp_Memory i` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     strip_tac >> rename1 `MEM i b.bb_instructions` >>
     qpat_x_assum `MEM i b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `i = EL n b.bb_instructions` >>
     qpat_assum `!f bb idx inst. _ ==> _`
       (mp_tac o Q.SPECL [`fn`, `b`, `n`, `i`]) >> simp[]) >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`]
       (INST [mk_var ("ids", Parse.Type `:num set`) |->
              ``ids (fn:ir_function) : num set``] dse_pair_decode_stop)) >>
     impl_tac >- simp[] >> fs[]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[])
  >~ [`B (_::_) _ FEMPTY _ _ _ _`] >-
    (`inst.inst_id NOTIN ids fn /\ inst.inst_opcode = INVOKE /\ j = inst` by
       (Cases_on `inst.inst_id IN ids fn` >>
        fs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
     qpat_x_assum `j = inst` SUBST_ALL_TAC >>
     `bp_get_read_location (dfg_build_function fn)
         (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory = ml_undefined` by
       simp[bp_get_read_location_def, is_raw_fmp_opcode_def] >>
     drule_all_then strip_assume_tac
       (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`]
         (Q.INST_TYPE [`:'a` |-> `:dead`, `:'b` |-> `:venom_state`] dse_pair_barrier_empty)) >>
     qpat_x_assum `Fr = {}` SUBST_ALL_TAC >>
     drule_all_then strip_assume_tac dse_call_entry_pullback >>
     rename1 `setup_callee callee' args t = SOME ct` >>
     rename1 `setup_callee callee args s = SOME cs` >>
     rename1 `active_inst callee i cs` >>
     rename1 `decode_invoke inst = SOME (name,ops)` >>
     `callee'.fn_blocks <> [] /\
       (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
       (Cases_on `callee.fn_blocks` >>
        gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def,
            block_map_transform_label]) >>
     drule_all_then strip_assume_tac (Q.INST [`fn'` |-> `callee' : ir_function`]
       taint_agree_setup_callee) >>
     dse_joint_unfold_tac >>
     qexistsl_tac [
       `<|cf_fn := fn; cf_inst := inst; cf_state := s; cf_params := PG;
          cf_prov := G; cf_tvar := tn.t_var|> :: stk`,
       `tn with t_var := FEMPTY`, `callee`, `i`, `cs`, `h::hs`, `[(i,cs)]`,
       `h'::hs'`, `[(dse_inst (ids callee) AddrSp_Memory i,ct)]`, `[]`, `{}`] >>
     gvs[dse_pending_hist_def, dse_free_fresh_def, op_taint_def] >>
     rpt conj_tac
     >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[])
     >- (irule frame_history_call >> simp[] >> metis_tac[])
     >- (irule frame_history_call >> simp[] >> metis_tac[]) >>
     qexistsl_tac [`tn`, `tg`] >> simp[])
  >~ [`B _ _ (step_prov _ _ _ _) _ _ _ _`] >-
    (`fn_inst_ids_distinct fn /\ wf_ssa fn` by fs[wf_function_def, EVERY_MEM] >>
     rename1 `step_inst fuel C' j t = OK t'` >>
     rename1 `active_inst fn' j1 (t' with vs_inst_idx := SUC t.vs_inst_idx)` >>
     `step_inst_base j t = OK t'` by
       (qpat_assum `j.inst_opcode <> INVOKE`
         (mp_tac o MATCH_MP (Q.SPECL [`fuel`, `C'`, `j`, `t`] step_inst_non_invoke)) >>
        simp[]) >>
     qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
     qabbrev_tac `dead_ids = ids fn` >>
     Cases_on `inst.inst_id IN dead_ids`
     >- (`is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
           effects_in_space AddrSp_Memory inst` by fs[Abbr `dead_ids`] >>
         `j = mk_nop_inst inst` by simp[dse_inst_def] >>
         `t' = t` by fs[step_inst_base_opcode_eqs, passSharedDefsTheory.mk_nop_inst_def] >>
         qpat_x_assum `t' = t` SUBST_ALL_TAC >>
         qabbrev_tac `t1 = t with vs_inst_idx := SUC t.vs_inst_idx` >>
         qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
         qabbrev_tac `loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory` >>
         mp_tac (Q.INST [`ids` |-> `dead_ids`, `j` |-> `j1`] dse_pair_skipped_pullback) >>
         impl_tac >- (rpt conj_tac >> gvs[Abbr `t1`, Abbr `loc`, Abbr `bp`, Abbr `dead_ids`,
                                        dse_inst_def]) >>
         strip_tac >>
         rename1 `step_inst_base inst s = OK s'` >>
         rename1 `active_inst fn inst1 s1` >>
         `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
           step_prov PG G inst s' = G` by
           (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
            gvs[inst_wf_def, is_terminator_def, step_prov_def, out_prov_def, set_prov_def, DRESTRICT_UNIV]) >>
         `step_taint j t t tg = tg` by
           (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`,
             `Fr'` |-> `(Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem`]
             dse_pair_skipped_store_agreement) >> simp[]) >>
         `step_prov PG G j t = G` by
           simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, step_prov_def, out_prov_def,
                set_prov_def, DRESTRICT_UNIV, Abbr `dead_ids`] >>
         `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
           vs C stk PG G (step_taint inst s s' tn) fn inst1 s1` by
           (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `stk`, `PG`,
              `G`, `tn`, `fn`, `inst`, `inst1`, `s`, `s'`, `0`] frame_reachable_while_next) >>
            gvs[step_inst_non_invoke]) >>
         dse_joint_unfold_tac >>
         qexistsl_tac [`stk`, `step_taint inst s s' tn`, `fn`, `inst1`, `s1`, `hs`, `h ++ [(inst1,s1)]`,
                       `hs'`, `h' ++ [(j1,t1)]`, `P'`, `Fr'`] >>
         gvs[Abbr `t1`, Abbr `dead_ids`, Abbr `bp`, dse_inst_def]) >>
     `j = inst` by simp[dse_inst_def] >>
     qpat_x_assum `j = inst` SUBST_ALL_TAC >>
     qabbrev_tac `t1 = t' with vs_inst_idx := SUC t.vs_inst_idx` >>
     mp_tac (Q.INST [`j` |-> `j1`] dse_pair_kept_pullback) >>
     impl_tac >- simp[Abbr `t1`, Abbr `dead_ids`] >>
     strip_tac >>
     rename1 `step_inst_base inst s = OK s'` >>
     rename1 `active_inst fn inst1 s1` >>
     `dse_reads_none Fr inst s` by
       (`inst.inst_opcode <> REVERT` by (strip_tac >> fs[is_terminator_def]) >>
        mp_tac dse_kept_reads_ordinary >> simp[Abbr `dead_ids`]) >>
     `taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s s' tn) s' t'` by
       (mp_tac (Q.INST [`r` |-> `OK s'`] dse_pair_kept_base) >>
        impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[terminates_def]]) >>
        simp[]) >>
     `step_prov PG G inst t' = step_prov PG G inst s'` by
       (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`,
                 `target` |-> `inst`, `Fr'` |-> `Fr`, `tn'` |-> `step_taint inst s s' tn`]
          (INST [mk_var ("ids", Parse.Type `:num set`) |->
                 ``dead_ids : num set``] dse_pair_step_prov)) >> simp[dse_inst_def]) >>
     `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn) fn inst1 s1` by
       (qpat_assum `s1 = _` SUBST_ALL_TAC >>
        irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
        simp[] >> qexists_tac `0` >> fs[step_inst_non_invoke]) >>
     dse_joint_unfold_tac >>
     qexistsl_tac [`stk`, `step_taint inst s s' tn`, `fn`, `inst1`, `s1`, `hs`, `h ++ [(inst1,s1)]`,
                   `hs'`, `h' ++ [(j1,t1)]`, `P'`, `Fr'`] >> gvs[Abbr `t1`, Abbr `dead_ids`])
  >~ [`B _ _ (entry_prov _ _ _) _ _ _ _`] >-
    (`is_terminator inst.inst_opcode` by fs[dse_inst_is_terminator] >>
     `j = inst /\ inst.inst_opcode <> INVOKE` by
       (`~is_memory_def_opcode AddrSp_Memory inst.inst_opcode` by
          (strip_tac >> drule memory_def_opcode_not_terminator >> simp[]) >>
        simp[dse_inst_def] >> strip_tac >> gvs[is_terminator_def]) >>
     qpat_x_assum `j = inst` SUBST_ALL_TAC >>
     rename1 `step_inst fuel C' inst t = OK tpost` >>
     rename1 `enters_block fn' tpost t1` >>
     rename1 `active_inst fn' j1 t1` >>
     `step_inst_base inst t = OK tpost` by fs[step_inst_non_invoke] >>
     `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
     qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
     qabbrev_tac `dead_ids = ids fn` >>
     mp_tac (Q.INST [`ids` |-> `dead_ids`, `j` |-> `j1`, `t'` |-> `tpost`,
                      `bp` |-> `bp_analyze (cfg_analyze fn) fn`] dse_pair_block_pullback) >>
     impl_tac >- (rpt conj_tac >> gvs[Abbr `dead_ids`]) >>
     strip_tac >>
     rename1 `step_inst_base inst s = OK s'` >>
     rename1 `enters_block fn s' s1` >>
     rename1 `active_inst fn inst1 s1` >>
     `entry_prov (dse_single_pass dead_ids AddrSp_Memory fn) tpost G = entry_prov fn s' G` by
       (`taint_agree (ctx_has_dalloca C) D Fr tn s' tpost` by
          (`MEM inst.inst_opcode [JMP; JNZ; DJMP]` by
             (mp_tac (Q.SPECL [`inst`, `s`, `s'`] step_inst_base_ok_terminator_jump) >> simp[MEM]) >>
           `inst.inst_outputs = []` by simp[terminator_no_outputs] >>
           drule_all_then strip_assume_tac taint_agree_jump >> gvs[step_taint_jump]) >>
        mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`, `s` |-> `s'`, `t` |-> `tpost`,
                        `fn'` |-> `dse_single_pass dead_ids AddrSp_Memory fn`]
             (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``dead_ids:num set``]
               dse_pair_enters_block)) >> simp[] >> strip_tac >> simp[]) >>
     `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn inst1 s1` by
       (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `stk`, `PG`,
          `G`, `tn`, `fn`, `inst`, `inst1`, `s`, `s'`, `s1`, `0`] frame_reachable_while_block) >>
        simp[step_inst_non_invoke]) >>
     dse_joint_unfold_tac >>
     qexistsl_tac [`stk`, `entry_taint_vars fn s' tn`, `fn`, `inst1`, `s1`, `hs`, `h ++ [(inst1,s1)]`,
                   `hs'`, `h' ++ [(j1,t1)]`, `P`, `Fr`] >> gvs[Abbr `dead_ids`]) >>
  rename1 `LIST_REL _ stk (g::stk')` >>
  rename1 `step_inst fuel C' j t = IntRet ret t_end` >>
  rename1 `bind_outputs g.cf_inst.inst_outputs _ _ = SOME resumed_t` >>
  rename1 `active_inst g.cf_fn j1 (resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx)` >>
  `MEM j.inst_opcode [RET; RETFMP; DRET]` by
    drule_then ACCEPT_TAC o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >>
  `inst.inst_id NOTIN ids fn /\ j = inst` by
    (qpat_x_assum `j = dse_inst _ _ _` SUBST_ALL_TAC >>
     Cases_on `inst.inst_id IN ids fn` >>
     gvs[MEM, dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >>
  `inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> DRET` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
     qpat_x_assum `EVERY (\fn. o2_ptr_ok _ fn /\ _) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >> simp[] >>
     strip_tac >> fs[o2_ptr_ok_def] >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (mp_tac o Q.SPEC `inst`) >> simp[] >>
     strip_tac >> gvs[]) >>
  `inst.inst_opcode = RET` by fs[MEM] >>
  `step_inst_base inst t = IntRet ret t_end` by fs[step_inst_non_invoke] >>
  Cases_on `stk` >> fs[] >>
  rename1 `frame_history vs C (f::rest) PG G tn fn inst s hs h` >>
  `hs <> [] /\ hs' <> []` by
    (qpat_assum `frame_history vs C (f::rest) PG G tn fn inst s hs h`
        (assume_tac o MATCH_MP frame_history_stack_length) >>
     qpat_assum `frame_history vs C' (g::stk') PG G tg fn' inst t hs' h'`
        (assume_tac o MATCH_MP frame_history_stack_length) >>
     Cases_on `hs` >> Cases_on `hs'` >> fs[]) >>
  Cases_on `hs` >> Cases_on `hs'` >> fs[] >>
  rename1 `frame_history vs C (f::rest) PG G tn fn inst s (caller_h::source_hs) h` >>
  rename1 `frame_history vs C' (g::stk') PG G tg fn' inst t (caller_h'::target_hs) h'` >>
  qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
  qabbrev_tac `dead_ids = ids fn` >>
  qabbrev_tac `t1 = resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx` >>
  mp_tac (Q.INST [`caller_ids` |-> `ids f.cf_fn`, `j` |-> `j1`,
    `t_end` |-> `t_end`, `hs` |-> `source_hs`, `hs'` |-> `target_hs`,
    `stk` |-> `rest`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`,
    `caller_bp` |-> `bp_analyze (cfg_analyze f.cf_fn) f.cf_fn`]
    (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``dead_ids:num set``] dse_pair_ret_pullback)) >>
  impl_tac >- (rpt conj_tac >> gvs[Abbr `t1`, Abbr `dead_ids`]) >>
  strip_tac >>
  rename1 `step_inst_base inst s = IntRet ret source_end` >>
  rename1 `bind_outputs f.cf_inst.inst_outputs _ _ = SOME resumed` >>
  rename1 `active_inst f.cf_fn inst1 s1` >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C rest f.cf_params G1 tn1 f.cf_fn inst1 s1` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `f`, `rest`,
       `PG`, `G`, `tn`, `fn`, `inst`, `s`, `ret`, `source_end`, `resumed`, `inst1`, `0`]
       frame_reachable_while_ret) >> gvs[step_inst_non_invoke]) >>
  dse_joint_unfold_tac >>
  qexistsl_tac [`rest`, `tn1`, `f.cf_fn`, `inst1`, `s1`, `source_hs`,
                `caller_h ++ [(inst1,s1)]`, `target_hs`, `caller_h' ++ [(j1,t1)]`, `[]`, `{}`] >>
  gvs[Abbr `t1`, Abbr `dead_ids`]
QED

val dse_single_pass_taint_statement =
  ``o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (^dse_round_selection) C ids /\
    R = taint_agree (ctx_has_dalloca C) /\
    B = (^dse_joint_pair) vs C C' ids R D /\
    (!stk' PG G tg fn' j t.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk' PG G tg fn' j t ==> B stk' PG G tg fn' j t) ==>
    taint_within F D C' vs``

val _ =
  if type_of dse_single_pass_taint_statement = bool
  then () else raise Fail "one-round taint bounds statement is not a bool"

Theorem dse_single_pass_taint:
  ^dse_single_pass_taint_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `R = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  irule (Q.INST [`C` |-> `C'`] dse_taint_within_after_decode) >>
  conj_tac >> rpt gen_tac >> strip_tac >>
  rename1 `frame_reachable_while F _ vs C' stk' PG G tg fn' j target` >|
  [rename1 `step_inst_base j target = OK te` >>
      rename1 `step_inst_base j t = OK te` >>
      `step_inst 0 C' j t = OK te` by simp[step_inst_non_invoke] >>
      drule_all_then assume_tac lowerDloadRequestObservationTheory.ld_request_growth_external >>
      `j.inst_opcode <> NOP /\ j.inst_opcode <> REVERT /\
        j.inst_opcode <> DRET /\ j.inst_opcode <> INVOKE` by fs[MEM],
   rename1 `step_inst_base j target = Halt te` >>
      rename1 `step_inst_base j t = Halt te` >>
      drule_then strip_assume_tac opcodeClassTheory.step_inst_base_halt_opcodes >>
      `j.inst_opcode <> NOP /\ j.inst_opcode <> REVERT /\
        j.inst_opcode <> DRET /\ j.inst_opcode <> INVOKE` by fs[]] >>
  qpat_assum `!stk PG G tg fn j t. _ ==> B stk PG G tg fn j t`
    (drule_then (fn th => qpat_assum `B = _`
      (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o
       C PURE_REWRITE_RULE th o single))) >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  `j = inst /\ inst.inst_id NOTIN ids fn` by
    (`j = inst` by
       (qpat_x_assum `j = dse_inst _ _ _` SUBST_ALL_TAC >>
        Cases_on `inst.inst_id IN ids fn /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode` >>
        gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
     `?bb. MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks /\
           s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
       (qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
          (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member) o
           MATCH_MP frame_history_erasure) >>
        qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
          (strip_assume_tac o REWRITE_RULE [active_inst_def] o MATCH_MP frame_history_active) >>
        metis_tac[lookup_block_MEM]) >>
     pop_assum strip_assume_tac >> conj_tac >- simp[] >>
     strip_tac >>
     qpat_assum `!fn bb idx inst. _ ==> _`
        (mp_tac o Q.SPECL [`fn`, `bb`, `s.vs_inst_idx`, `inst`]) >>
     impl_tac >- simp[] >>
     disch_then (fn th => assume_tac (CONJUNCT1 th) >>
                           assume_tac (CONJUNCT1 (CONJUNCT2 th))) >>
     FIRST
       [qpat_assum `MEM j.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` mp_tac >>
        drule deadStoreElimProofsTheory.effects_in_space_not_oracle_call >> fs[MEM],
        qpat_assum `step_inst_base j t = Halt te` (mp_tac o MATCH_MP
          (SPEC_ALL opcodeClassTheory.step_inst_base_halt_opcodes)) >>
        drule memory_def_opcode_not_terminator >> fs[is_terminator_def]]) >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >>
  `active_inst fn inst s /\ MEM fn C.ctx_functions` by
    metis_tac[frame_history_active, frame_history_erasure, frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `!i. MEM i (fn_insts fn) /\ i.inst_id IN ids fn /\
        is_memory_def_opcode AddrSp_Memory i.inst_opcode ==> effects_in_space AddrSp_Memory i` by
    (rpt strip_tac >>
     qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> strip_tac >>
     rename1 `MEM i bb.bb_instructions` >>
     qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qpat_assum `!fn bb idx inst. _ ==> _`
       (mp_tac o Q.SPECL [`fn`, `bb`, `n`, `i`]) >> simp[]) >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`]
       (INST [mk_var ("ids", Parse.Type `:num set`) |->
              ``ids (fn:ir_function) : num set``] dse_pair_decode_stop)) >>
     impl_tac >- (simp[EVERY_MEM] >> metis_tac[]) >> fs[]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `inst_wf inst` by metis_tac[simplifyCfgSimToolsTheory.active_inst_wf] >>
  `dse_reads_none Fr inst s` by
    (mp_tac (Q.INST [`dead_ids` |-> `ids fn`] dse_kept_reads_ordinary) >> simp[]) >>
  drule_then assume_tac frame_reachable_while_unrestricted
  >- (`terminates (step_inst_base inst s)` by
        (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`]
          (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_kept_step_terminates)) >>
         simp[terminates_def]) >>
      `?se. step_inst_base inst s = OK se /\
            taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s se tn) se te` by
        (mp_tac (Q.INST [`r` |-> `step_inst_base inst s`] dse_pair_kept_base) >>
         impl_tac >- asm_rewrite_tac[] >>
         Cases_on `step_inst_base inst s` >> gvs[terminates_def]) >>
      pop_assum strip_assume_tac >>
      drule_all_then ACCEPT_TAC dse_pair_request_taint) >>
  drule_all_then strip_assume_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`] dse_kept_halt_source) >>
  rename1 `step_inst_base inst s = Halt se` >>
  `dead_result_rel D (Halt se) (Halt te)` by
    (mp_tac (Q.INST [`r` |-> `Halt se`] dse_pair_kept_base) >>
     impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[terminates_def]]) >>
     simp[] >> strip_tac >> gvs[]) >>
  drule_all_then ACCEPT_TAC dse_pair_halt_taint
QED

val dse_active_pair =
  ``\vs C C' ids R D stk stk' PG G tn tg fn inst s t.
    ?hs h hs' h' P Fr.
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      frame_history vs C stk PG G tn fn inst s hs h /\
      frame_history vs C' stk' PG G tg (dse_single_pass (ids fn) AddrSp_Memory fn)
        (dse_inst (ids fn) AddrSp_Memory inst) t hs' h' /\
      (^dse_saved_frames_agree) ids R D stk stk' /\
      R D Fr tn s t /\ taint_below_free Fr tg tn /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn) fn h s P /\
      EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn (ids fn) h s P Fr``

val dse_block_pair =
  ``\ids (A:call_frame list -> call_frame list -> (num # num) option list ->
           (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
           venom_state -> venom_state -> bool) stk stk' PG fn s t.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?t1 G tn tg. enters_block (dse_single_pass (ids fn) AddrSp_Memory fn) t t1 /\
                  A stk stk' PG G tn tg fn inst s1 t1``

val dse_forward_base_ok_statement =
  ``o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (^dse_round_selection) C ids /\
    R = taint_agree (ctx_has_dalloca C) /\
    A = (^dse_active_pair) vs C C' ids R D /\
    A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
    inst.inst_opcode <> INVOKE /\ step_inst_base inst s = OK se ==>
    ?te. step_inst_base (dse_inst (ids fn) AddrSp_Memory inst) t = OK te /\
      (if is_terminator inst.inst_opcode then
        ~se.vs_halted /\ ~te.vs_halted /\ (^dse_block_pair) ids A stk stk' PG fn se te
       else
        !inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
          ?G1 tn1 tg1. A stk stk' PG G1 tn1 tg1 fn inst1
            (se with vs_inst_idx := SUC s.vs_inst_idx)
            (te with vs_inst_idx := SUC t.vs_inst_idx))``

val _ =
  if type_of dse_forward_base_ok_statement = bool
  then () else raise Fail "forward ordinary step statement is not a bool"

val dse_active_pair_open_tac =
  qpat_assum `A _ _ _ _ _ _ _ _ _ _`
    (fn pre => qpat_assum `A = _`
      (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o
       C PURE_REWRITE_RULE pre o single))

val dse_active_pair_close_tac =
  qpat_assum `A = _`
    (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV))

val dse_round_source_tac =
  `MEM fn C.ctx_functions /\ active_inst fn inst s` by
    (qpat_assum `frame_history vs C stk PG G tn fn inst s hs h`
       (fn hist =>
         strip_assume_tac (MATCH_MP (SPEC_ALL frame_reachable_functions_member)
           (MATCH_MP frame_history_erasure hist)) >>
         assume_tac (MATCH_MP frame_history_active hist)) >> asm_rewrite_tac[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ no_dret fn` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (strip_assume_tac o REWRITE_RULE [o1_ctx_shape_at_def]) >>
     qpat_assum `EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY wf_ssa C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >>
     simp[o1_fn_shape_at_def]) >>
  `fn_inst_ids_distinct fn /\ ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `inst_wf inst /\ MEM inst (fn_insts fn)` by
    (conj_tac >- drule_all_then ACCEPT_TAC simplifyCfgSimToolsTheory.active_inst_wf >>
     drule_then ACCEPT_TAC contextActiveInstPropsTheory.active_inst_mem_fn_insts) >>
  `inst.inst_opcode <> DLOAD /\ inst.inst_opcode <> DLOADBYTES` by
    (qpat_assum `!f i. MEM f C.ctx_functions /\ MEM i (fn_insts f) ==> _`
       (mp_tac o Q.SPECL [`fn`, `inst`]) >> simp[]) >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `MEM bb fn.fn_blocks /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst` by
    (conj_tac
     >- qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
          (ACCEPT_TAC o MATCH_MP (SPEC_ALL lookup_block_MEM)) >>
     qpat_assum `get_instruction bb s.vs_inst_idx = SOME inst`
       (mp_tac o REWRITE_RULE [get_instruction_def]) >>
     IF_CASES_TAC >> simp[]) >>
  `inst.inst_id IN ids fn ==>
    is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst /\
    (ml_is_fixed (bp_get_write_location (dfg_build_function fn)
                    (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory) \/
     IS_SOME (bp_get_write_location (dfg_build_function fn)
                (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory).ml_alloca) /\
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY (bp_analyze (cfg_analyze fn) fn)
      (bp_get_write_location (dfg_build_function fn) (bp_analyze (cfg_analyze fn) fn)
        inst AddrSp_Memory) AddrSp_Memory fn bb s.vs_inst_idx` by
    (qpat_assum `!fn bb idx inst. _ ==> _`
       (mp_tac o Q.SPECL [`fn`, `bb`, `s.vs_inst_idx`, `inst`]) >> simp[]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def])

Theorem dse_forward_base_ok[local]:
  ^dse_forward_base_ok_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `R = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  dse_active_pair_open_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  rename1 `frame_history vs C' stk' PG G tg _ _ t hs' h'` >>
  dse_round_source_tac >>
  Cases_on `inst.inst_id IN ids fn`
  >- (`is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\ effects_in_space AddrSp_Memory inst` by fs[] >>
      `~is_terminator inst.inst_opcode` by metis_tac[memory_def_opcode_not_terminator] >>
      `step_inst_base (dse_inst (ids fn) AddrSp_Memory inst) t = OK t` by
        simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def, step_inst_base_opcode_eqs] >>
      qexists_tac `t` >> simp[] >> rpt strip_tac >>
      rename1 `active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx)` >>
      qabbrev_tac `s1 = se with vs_inst_idx := SUC s.vs_inst_idx` >>
      mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`,
          `loc` |-> `bp_get_write_location (dfg_build_function fn)
                     (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory`, `s'` |-> `se`]
        (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``ids (fn:ir_function):num set``]
          dse_pair_skipped_next)) >>
      impl_tac >- gvs[Abbr `s1`] >> strip_tac >>
      `step_prov PG G inst se = G` by
        (`inst.inst_outputs = []` by
           (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
            fs[inst_wf_def]) >>
         simp[step_prov_def, set_prov_def, DRESTRICT_UNIV]) >>
      `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C stk PG G (step_taint inst s se tn) fn inst1 s1` by
        (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `stk`, `PG`,
           `G`, `tn`, `fn`, `inst`, `inst1`, `s`, `se`, `0`] frame_reachable_while_next) >>
         simp[step_inst_non_invoke, Abbr `s1`]) >>
      qexistsl_tac [`G`, `step_taint inst s se tn`, `tg`] >> dse_active_pair_close_tac >>
      qexistsl_tac [`hs`, `h ++ [(inst1,s1)]`, `hs'`,
        `h' ++ [(dse_inst (ids fn) AddrSp_Memory inst1,t1)]`, `P'`, `Fr'`] >>
      gvs[Abbr `s1`]) >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (`MEM inst.inst_opcode [JMP; JNZ; DJMP]` by
        (mp_tac (Q.SPECL [`inst`, `s`, `se`] step_inst_base_ok_terminator_jump) >> simp[MEM]) >>
      `taint_ok fn tn inst s` by
        (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
      `inst.inst_outputs = []` by simp[terminator_no_outputs] >>
      drule_all_then strip_assume_tac taint_agree_jump >>
      rename1 `step_inst_base inst t = OK te` >>
      `~se.vs_halted /\ ~te.vs_halted` by
        (`~vs.vs_halted` by
           fs[o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
         `~s.vs_halted /\ ~t.vs_halted` by
           metis_tac[reachableNonhaltedTheory.frame_reachable_not_halted, frame_history_erasure] >>
         metis_tac[step_inst_base_OK_preserves_halted]) >>
      qexists_tac `te` >> simp[dse_inst_def] >> rpt strip_tac >>
      rename1 `enters_block fn se s1` >>
      rename1 `active_inst fn inst1 s1` >>
      mp_tac (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`, `s'` |-> `se`]
        (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``ids (fn:ir_function):num set``]
          dse_pair_block_next)) >>
      impl_tac >- gvs[dse_inst_def] >> strip_tac >>
      `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
          vs C stk PG (entry_prov fn se G) (entry_taint_vars fn se tn) fn inst1 s1` by
        (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `stk`, `PG`,
           `G`, `tn`, `fn`, `inst`, `inst1`, `s`, `se`, `s1`, `0`] frame_reachable_while_block) >>
         simp[step_inst_non_invoke]) >>
      qexistsl_tac [`t1`, `entry_prov fn se G`, `entry_taint_vars fn se tn`,
        `entry_taint_vars (dse_single_pass (ids fn) AddrSp_Memory fn) te tg`] >>
      conj_tac >- gvs[] >> dse_active_pair_close_tac >>
      qexistsl_tac [`hs`, `h ++ [(inst1,s1)]`, `hs'`,
        `h' ++ [(dse_inst (ids fn) AddrSp_Memory inst1,t1)]`, `P`, `Fr`] >>
      gvs[] >> simp[GSYM dse_inst_def]) >>
  `inst.inst_opcode <> REVERT` by (strip_tac >> fs[is_terminator_def]) >>
  `dse_reads_none Fr inst s` by
    (mp_tac (Q.INST [`dead_ids` |-> `ids fn`] dse_kept_reads_ordinary) >> simp[]) >>
  mp_tac (Q.INST [`r` |-> `OK se`] dse_pair_kept_base) >>
  impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[terminates_def]]) >>
  simp[] >> strip_tac >>
  rename1 `step_inst_base inst t = OK te` >>
  qexists_tac `te` >> simp[dse_inst_def] >> rpt strip_tac >>
  rename1 `active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx)` >>
  qabbrev_tac `s1 = se with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `P' = FILTER (\(_, (b,z)).
    ~EXISTS (\(a,n). a <= b /\ b + z <= a + n) (step_writes inst s se)) P` >>
  qabbrev_tac `Fr' = (Fr DIFF range_bytes (step_writes inst s se)) DIFF
    (step_taint inst s se tn).t_mem` >>
  mp_tac (Q.INST [`dead_ids` |-> `ids fn`, `s'` |-> `se`] dse_pair_kept_next) >>
  impl_tac >- gvs[dse_inst_def, Abbr `s1`, Abbr `P'`, Abbr `Fr'`] >> strip_tac >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG (step_prov PG G inst se) (step_taint inst s se tn) fn inst1 s1` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `stk`, `PG`,
       `G`, `tn`, `fn`, `inst`, `inst1`, `s`, `se`, `0`] frame_reachable_while_next) >>
     simp[step_inst_non_invoke, Abbr `s1`]) >>
  qexistsl_tac [`step_prov PG G inst se`, `step_taint inst s se tn`, `step_taint inst t te tg`] >>
  dse_active_pair_close_tac >>
  qexistsl_tac [`hs`, `h ++ [(inst1,s1)]`, `hs'`,
    `h' ++ [(dse_inst (ids fn) AddrSp_Memory inst1,t1)]`, `P'`, `Fr'`] >>
  gvs[Abbr `s1`] >> simp[GSYM dse_inst_def]
QED

val dse_return_pair =
  ``\(A:call_frame list -> call_frame list -> (num # num) option list ->
           (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
           venom_state -> venom_state -> bool) stk stk' PG fn ret se te.
    ?G tn tg inst s t.
      A stk stk' PG G tn tg fn inst s t /\
      inst.inst_opcode = RET /\ ~decode_stop G tn fn s /\
      step_inst_base inst s = IntRet ret se /\ step_inst_base inst t = IntRet ret te``

val dse_run_result =
  ``\A D stk stk' PG fn r r'.
    case r of
      IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair) A stk stk' PG fn ret se te
    | Halt _ => dead_result_rel D r r'
    | Abort _ _ => dead_result_rel D r r'
    | OK _ => F
    | Error _ => F``

val dse_block_result =
  ``\ids A D stk stk' PG fn r r'.
    case r of
      OK se => ?te. r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
        (^dse_block_pair) ids A stk stk' PG fn se te
    | Halt _ => dead_result_rel D r r'
    | Abort _ _ => dead_result_rel D r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair) A stk stk' PG fn ret se te
    | Error _ => F``

val dse_step_result =
  ``\ids A D stk stk' PG fn inst s t r r'.
    case r of
      OK se =>
        if is_terminator inst.inst_opcode then (^dse_block_result) ids A D stk stk' PG fn r r'
        else ?te. r' = OK te /\
          !inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
            ?G1 tn1 tg1. A stk stk' PG G1 tn1 tg1 fn inst1
              (se with vs_inst_idx := SUC s.vs_inst_idx)
              (te with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt _ => dead_result_rel D r r'
    | Abort _ _ => dead_result_rel D r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair) A stk stk' PG fn ret se te
    | Error _ => F``

val dse_same_fuel_run_statement =
  ``C' = C with ctx_functions := MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (^dse_round_selection) C ids /\
    R = taint_agree (ctx_has_dalloca C) /\
    A = (^dse_active_pair) vs C C' ids R D /\
    StepRel = (^dse_step_result) ids A D /\
    BlockRel = (^dse_block_result) ids A D /\
    RunRel = (^dse_run_result) A D /\
    B = (^dse_block_pair) ids A ==>
    (!fuel ctx inst s. ctx = C ==> !stk stk' PG G tn tg fn t.
      A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
      terminates (step_inst fuel C inst s) ==>
      StepRel stk stk' PG fn inst s t (step_inst fuel C inst s)
         (step_inst fuel C' (dse_inst (ids fn) AddrSp_Memory inst) t)) /\
    (!fuel ctx bb s. ctx = C ==> !stk stk' PG G tn tg fn inst t.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb s.vs_inst_idx = SOME inst /\
      A stk stk' PG G tn tg fn inst s t /\ terminates (exec_block fuel C bb s) ==>
      BlockRel stk stk' PG fn (exec_block fuel C bb s)
         (exec_block fuel C' (block_map_transform (dse_inst (ids fn) AddrSp_Memory) bb) t)) /\
    (!fuel ctx fn s. ctx = C ==> !stk stk' PG t.
      wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks fuel C fn s) ==>
      RunRel stk stk' PG fn (run_blocks fuel C fn s)
         (run_blocks fuel C' (dse_single_pass (ids fn) AddrSp_Memory fn) t))``

val dse_context_sim_statement =
  ``C' = C with ctx_functions := MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (^dse_round_selection) C ids /\
    R = taint_agree (ctx_has_dalloca C) ==>
    ctx_sim_fuel I D C C' vs vs``

val _ =
  if List.all (fn tm => type_of tm = bool) [dse_same_fuel_run_statement, dse_context_sim_statement]
  then () else raise Fail "one-round context simulation statements are not all bool"

fun dse_bnorm tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm))

val dse_block_pair_g =
  ``\sp ids (A:call_frame list -> call_frame list -> (num # num) option list ->
           (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
           venom_state -> venom_state -> bool) stk stk' PG fn s t.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?t1 G tn tg. enters_block (dse_single_pass (ids fn) sp fn) t t1 /\
                  A stk stk' PG G tn tg fn inst s1 t1``

val dse_return_pair_g =
  ``\(A:call_frame list -> call_frame list -> (num # num) option list ->
           (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
           venom_state -> venom_state -> bool) stk stk' PG fn ret se te.
    ?G tn tg inst s t.
      A stk stk' PG G tn tg fn inst s t /\
      inst.inst_opcode = RET /\ ~decode_stop G tn fn s /\
      step_inst_base inst s = IntRet ret se /\ step_inst_base inst t = IntRet ret te``

val dse_run_result_g =
  ``\A TR stk stk' PG fn r r'.
    case r of
      IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair_g) A stk stk' PG fn ret se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | OK _ => F
    | Error _ => F``

val dse_block_result_g =
  ``\sp ids A TR stk stk' PG fn r r'.
    case r of
      OK se => ?te. r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
        (^dse_block_pair_g) sp ids A stk stk' PG fn se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val dse_step_result_g =
  ``\sp ids A TR stk stk' PG fn inst s t r r'.
    case r of
      OK se =>
        if is_terminator inst.inst_opcode then
          (^dse_block_result_g) sp ids A TR stk stk' PG fn r r'
        else ?te. r' = OK te /\
          !inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
            ?G1 tn1 tg1. A stk stk' PG G1 tn1 tg1 fn inst1
              (se with vs_inst_idx := SUC s.vs_inst_idx)
              (te with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^dse_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val dse_round_skeleton_statement =
  ``C' = C with ctx_functions := MAP (\fn. dse_single_pass (ids fn) sp fn) C.ctx_functions /\
    StepRel = (^dse_step_result_g) sp ids A TR /\
    BlockRel = (^dse_block_result_g) sp ids A TR /\
    RunRel = (^dse_run_result_g) A TR /\
    B = (^dse_block_pair_g) sp ids A /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==>
       MEM fn C.ctx_functions /\ active_inst fn inst s /\
       t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx) /\
    (!stk stk' PG G tn tg fn inst s t r.
       A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
       inst.inst_opcode <> INVOKE /\ step_inst_base inst s = r /\ (!e. r <> Error e) ==>
       StepRel stk stk' PG fn inst s t r (step_inst_base (dse_inst (ids fn) sp inst) t)) /\
    (!fuel stk stk' PG G tn tg fn bb inst s t.
       A stk stk' PG G tn tg fn inst s t /\ decode_stop G tn fn s /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst /\
       terminates (exec_block fuel C bb s) ==>
       BlockRel stk stk' PG fn (exec_block fuel C bb s)
         (exec_block fuel C' (block_map_transform (dse_inst (ids fn) sp) bb) t)) /\
    (!stk stk' PG G tn tg fn inst s t name ops callee args cs.
       A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
       inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
       lookup_function name C.ctx_functions = SOME callee /\
       eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
       dse_inst (ids fn) sp inst = inst /\ wf_function callee /\
       ?f g CP ct.
         eval_operands ops t = SOME args /\
         setup_callee (dse_single_pass (ids callee) sp callee) args t = SOME ct /\
         B (f::stk) (g::stk') CP callee cs ct /\
         !ret se te u.
           (^dse_return_pair_g) A (f::stk) (g::stk') CP callee ret se te /\
           bind_outputs inst.inst_outputs ret.iret_values
             (adopt_return_fmp ret (merge_callee_state s se)) = SOME u ==>
           ?u'. bind_outputs inst.inst_outputs ret.iret_values
                  (adopt_return_fmp ret (merge_callee_state t te)) = SOME u' /\
                StepRel stk stk' PG fn inst s t (OK u) (OK u')) ==>
    (!fuel ctx inst s. ctx = C ==> !stk stk' PG G tn tg fn t.
      A stk stk' PG G tn tg fn inst s t /\ ~decode_stop G tn fn s /\
      terminates (step_inst fuel C inst s) ==>
      StepRel stk stk' PG fn inst s t (step_inst fuel C inst s)
         (step_inst fuel C' (dse_inst (ids fn) sp inst) t)) /\
    (!fuel ctx bb s. ctx = C ==> !stk stk' PG G tn tg fn inst t.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb s.vs_inst_idx = SOME inst /\
      A stk stk' PG G tn tg fn inst s t /\ terminates (exec_block fuel C bb s) ==>
      BlockRel stk stk' PG fn (exec_block fuel C bb s)
         (exec_block fuel C' (block_map_transform (dse_inst (ids fn) sp) bb) t)) /\
    (!fuel ctx fn s. ctx = C ==> !stk stk' PG t.
      wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks fuel C fn s) ==>
      RunRel stk stk' PG fn (run_blocks fuel C fn s)
         (run_blocks fuel C' (dse_single_pass (ids fn) sp fn) t))``

Theorem dse_round_skeleton:
  ^(dse_bnorm dse_round_skeleton_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume dse_round_skeleton[step]:
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- suspend "invoke" >>
  `(dse_inst (ids fn) sp inst).inst_opcode <> INVOKE` by
    (Cases_on `inst.inst_id IN ids fn /\ is_memory_def_opcode sp inst.inst_opcode` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
  `!e. step_inst_base inst s <> Error e` by
    (fs[step_inst_non_invoke] >> Cases_on `step_inst_base inst s` >> fs[terminates_def]) >>
  simp[step_inst_non_invoke] >>
  qpat_assum `!stk stk' PG G tn tg fn inst s t r. _ ==> StepRel _ _ _ _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `inst`, `s`, `t`,
                        `step_inst_base inst s`]) >>
  simp[]
QED

Resume dse_round_skeleton[invoke]:
  `?name ops callee args cs.
      decode_invoke inst = SOME (name,ops) /\
      lookup_function name C.ctx_functions = SOME callee /\
      eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs` by
    (qpat_assum `terminates (step_inst fuel C inst s)`
       (mp_tac o ONCE_REWRITE_RULE [step_inst_def]) >>
     Cases_on `decode_invoke inst` >> simp[terminates_def] >>
     rename1 `decode_invoke inst = SOME p` >> PairCases_on `p` >>
     Cases_on `lookup_function p0 C.ctx_functions` >> simp[terminates_def] >>
     rename1 `lookup_function p0 C.ctx_functions = SOME callee` >>
     Cases_on `eval_operands p1 s` >> simp[terminates_def] >>
     rename1 `eval_operands p1 s = SOME args` >>
     Cases_on `setup_callee callee args s` >> simp[terminates_def]) >>
  pop_assum strip_assume_tac >>
  `terminates (run_blocks fuel C callee cs)` by
    (qpat_assum `terminates (step_inst fuel C inst s)`
       (mp_tac o ONCE_REWRITE_RULE [step_inst_def]) >>
     Cases_on `run_blocks fuel C callee cs` >> simp[terminates_def]) >>
  qpat_assum `!stk stk' PG G tn tg fn inst s t name ops callee args cs. _ ==> _`
    (mp_tac o Q.SPECL [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `inst`, `s`, `t`,
                        `name`, `ops`, `callee`, `args`, `cs`]) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `f` (qx_choose_then `g` (qx_choose_then `CP`
        (qx_choose_then `ct` strip_assume_tac)))))) >>
  qabbrev_tac `callee' = dse_single_pass (ids callee) sp callee` >>
  `lookup_function name C'.ctx_functions = SOME callee'` by
    (mp_tac (Q.SPECL [`name`, `C.ctx_functions`, `\f. dse_single_pass (ids f) sp f`]
      lookup_function_map) >> simp[Abbr `callee'`, dse_single_pass_def, function_map_transform_def]) >>
  `RunRel (f::stk) (g::stk') CP callee (run_blocks fuel C callee cs)
    (run_blocks fuel C' callee' ct)` by
    (qpat_assum `!p n ops c xs cs. _ ==> C = C ==> _`
       (mp_tac o Q.SPECL [`(name,ops)`, `name`, `ops`, `callee`, `args`, `cs`]) >>
     impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, REFL_TAC]) >>
     simp_tac (srw_ss()) [] >>
     disch_then (mp_tac o Q.SPECL [`f::stk`, `g::stk'`, `CP`, `ct`]) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     simp[Abbr `callee'`]) >>
  `step_inst fuel C inst s =
     (case run_blocks fuel C callee cs of
        IntRet ret se => (case bind_outputs inst.inst_outputs ret.iret_values
                     (adopt_return_fmp ret (merge_callee_state s se)) of
                  SOME u => OK u | NONE => Error "invoke: return arity mismatch")
      | Halt se => Halt se | Abort a se => Abort a se | Error e => Error e
      | OK _ => Error "invoke: callee did not return")` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [step_inst_def])) >> simp[]) >>
  `step_inst fuel C' inst t =
     (case run_blocks fuel C' callee' ct of
        IntRet ret te => (case bind_outputs inst.inst_outputs ret.iret_values
                     (adopt_return_fmp ret (merge_callee_state t te)) of
                  SOME u => OK u | NONE => Error "invoke: return arity mismatch")
      | Halt te => Halt te | Abort a te => Abort a te | Error e => Error e
      | OK _ => Error "invoke: callee did not return")` by
    (qpat_x_assum `C' = _` kall_tac >>
     qpat_x_assum `Abbrev (callee' = _)` kall_tac >>
     CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [step_inst_def])) >> simp[]) >>
  qpat_assum `StepRel = _` (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
  qpat_assum `dse_inst (ids fn) sp inst = inst` SUBST1_TAC >>
  Cases_on `run_blocks fuel C callee cs` >>
  qpat_x_assum `RunRel (f::stk) (g::stk') CP callee _ _`
    (fn th => qpat_assum `RunRel = _`
      (mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o C PURE_REWRITE_RULE th o single)) >>
  simp_tac (srw_ss()) []
  >- (strip_tac >> qpat_assum `!s r'. TR (Halt s) r' ==> _` drule >> strip_tac >> gvs[])
  >- (strip_tac >> qpat_assum `!a s r'. TR (Abort a s) r' ==> _` drule >> strip_tac >> gvs[]) >>
  rpt strip_tac >>
  rename1 `run_blocks fuel C callee cs = IntRet ret se` >>
  rename1 `run_blocks fuel C' callee' ct = IntRet ret te` >>
  `?u. bind_outputs inst.inst_outputs ret.iret_values
          (adopt_return_fmp ret (merge_callee_state s se)) = SOME u` by
    (qpat_assum `step_inst fuel C inst s = _` (fn eq =>
       qpat_x_assum `terminates (step_inst fuel C inst s)` (mp_tac o REWRITE_RULE [eq])) >>
     Cases_on `bind_outputs inst.inst_outputs ret.iret_values
          (adopt_return_fmp ret (merge_callee_state s se))` >> simp[terminates_def]) >>
  rename1 `bind_outputs inst.inst_outputs ret.iret_values _ = SOME u` >>
  qpat_assum `!ret se te u. _ ==> _` (mp_tac o Q.SPECL [`ret`, `se`, `te`, `u`]) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  qpat_assum `StepRel = _` (fn eq => PURE_REWRITE_TAC [eq] >>
    CONV_TAC (DEPTH_CONV BETA_CONV) >> DISCH_THEN (mp_tac o CONV_RULE
      (DEPTH_CONV BETA_CONV) o PURE_REWRITE_RULE [eq])) >>
  simp[is_terminator_def] >> strip_tac >>
  rename1 `bind_outputs inst.inst_outputs ret.iret_values _ = SOME u'` >>
  qexists_tac `u'` >> simp[]
QED

Resume dse_round_skeleton[block]:
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by metis_tac[] >>
  qabbrev_tac `bb' = block_map_transform (dse_inst (ids fn) sp) bb` >>
  qabbrev_tac `j = dse_inst (ids fn) sp inst` >>
  Cases_on `decode_stop G tn fn s`
  >- (qpat_assum `!fuel stk stk' PG G tn tg fn bb inst s t. _ ==> _`
        (mp_tac o Q.SPECL [`fuel`, `stk`, `stk'`, `PG`, `G`, `tn`, `tg`,
                            `fn`, `bb`, `inst`, `s`, `t`]) >>
      simp[Abbr `bb'`]) >>
  `get_instruction bb' t.vs_inst_idx = SOME j` by
    (qpat_assum `s.vs_inst_idx = t.vs_inst_idx` (SUBST1_TAC o SYM) >>
     simp[Abbr `bb'`, Abbr `j`, get_instruction_dse]) >>
  `StepRel stk stk' PG fn inst s t (step_inst fuel C inst s) (step_inst fuel C' j t)` by
    (`terminates (step_inst fuel C inst s)` by
       (qpat_assum `terminates (exec_block fuel C bb s)`
          (mp_tac o ONCE_REWRITE_RULE [exec_block_def]) >>
        asm_rewrite_tac[] >> Cases_on `step_inst fuel C inst s` >> simp[terminates_def]) >>
     qpat_assum `!i. get_instruction bb s.vs_inst_idx = SOME i ==> _`
       (mp_tac o Q.SPEC `inst`) >>
     qpat_assum `get_instruction bb s.vs_inst_idx = SOME inst`
       (fn eq => simp_tac bool_ss [eq]) >>
     disch_then (mp_tac o Q.SPECL [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `t`]) >>
     qpat_assum `Abbrev (j = _)`
       (fn eq => simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     DISCH_THEN ACCEPT_TAC) >>
  qpat_assum `StepRel stk stk' PG fn inst s t _ _`
    (fn th => qpat_assum `StepRel = _`
      (mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o C PURE_REWRITE_RULE th o single)) >>
  Cases_on `step_inst fuel C inst s`
  >- (rename1 `step_inst fuel C inst s = OK se` >> suspend "block_ok") >>
  qpat_assum `terminates (exec_block fuel C bb s)` mp_tac >>
  qpat_assum `Abbrev (bb' = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  once_rewrite_tac[exec_block_def] >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME inst` (fn ge =>
    qpat_assum `get_instruction bb' t.vs_inst_idx = SOME j` (fn ge' =>
      qpat_assum `step_inst fuel C inst s = _` (fn se =>
        simp_tac (srw_ss()) [ge, ge', se, terminates_def]))) >>
  qpat_assum `BlockRel = _`
    (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
  simp[]
  >- (strip_tac >> qpat_assum `!s r'. TR (Halt s) r' ==> _` drule >> strip_tac >> gvs[])
  >- (strip_tac >> qpat_assum `!a s r'. TR (Abort a s) r' ==> _` drule >> strip_tac >> gvs[]) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Resume dse_round_skeleton[block_ok]:
  `is_terminator j.inst_opcode = is_terminator inst.inst_opcode` by
    simp[Abbr `j`, dse_inst_is_terminator] >>
  qpat_assum `step_inst fuel C inst s = OK se` (fn eq => simp_tac (srw_ss()) [eq]) >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (qpat_assum `is_terminator inst.inst_opcode` (fn th => simp_tac (srw_ss()) [th]) >>
      strip_tac >>
      rename1 `step_inst fuel C' j t = OK te` >>
      qpat_x_assum `C' = _` kall_tac >>
      qpat_assum `Abbrev (bb' = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      once_rewrite_tac[exec_block_def] >>
      qpat_assum `BlockRel = _`
        (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
      simp[]) >>
  qpat_assum `~is_terminator inst.inst_opcode` (fn th => simp_tac (srw_ss()) [th]) >> strip_tac >>
  rename1 `step_inst fuel C' j t = OK te` >>
  qabbrev_tac `s1 = se with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `t1 = te with vs_inst_idx := SUC t.vs_inst_idx` >>
  `terminates (exec_block fuel C bb s1)` by
    (qpat_assum `terminates (exec_block fuel C bb s)`
      (mp_tac o ONCE_REWRITE_RULE [exec_block_def]) >> simp[Abbr `s1`]) >>
  `?inst1. get_instruction bb s1.vs_inst_idx = SOME inst1` by
    (qpat_assum `terminates (exec_block fuel C bb s1)`
      (mp_tac o ONCE_REWRITE_RULE [exec_block_def]) >>
     Cases_on `get_instruction bb s1.vs_inst_idx` >> simp[terminates_def]) >>
  rename1 `get_instruction bb s1.vs_inst_idx = SOME inst1` >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb` by
    (`se.vs_current_bb = s.vs_current_bb` by
       (mp_tac (Q.SPECL [`fuel`, `C`, `inst`, `s`, `se`]
          venomInstProofsTheory.step_preserves_control_flow) >> simp[]) >>
     simp[Abbr `s1`]) >>
  `active_inst fn inst1 s1` by
    (drule_then assume_tac lookup_block_MEM >>
     qpat_assum `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb`
       (assume_tac o MATCH_MP venomExecProofsTheory.lookup_block_label) >>
     fs[active_inst_def, get_instruction_def] >> qexists_tac `bb` >> gvs[AllCaseEqs()]) >>
  qpat_assum `!i. active_inst fn i _ ==> _`
    (mp_tac o Q.SPEC `inst1`) >>
  impl_tac >- (simp[Abbr `s1`]) >> strip_tac >>
  `exec_block fuel C bb s = exec_block fuel C bb s1` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[Abbr `s1`]) >>
  `exec_block fuel C' bb' t = exec_block fuel C' bb' t1` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
     qpat_assum `get_instruction bb' t.vs_inst_idx = SOME j` (fn ge =>
       qpat_assum `step_inst fuel C' j t = OK te` (fn ste =>
         qpat_assum `is_terminator j.inst_opcode = is_terminator inst.inst_opcode` (fn je =>
           qpat_assum `~is_terminator inst.inst_opcode`
             (fn nt => simp_tac (srw_ss()) [ge, ste, je, nt, Abbr `t1`]))))) >>
  qpat_assum `!i u. get_instruction bb s.vs_inst_idx = SOME i /\ _ ==> _`
    (mp_tac o Q.SPECL [`inst`, `se`]) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp_tac (srw_ss()) [] >>
  rename1 `A stk stk' PG G1 tn1 tg1 fn inst1 _ _` >>
  disch_then (mp_tac o Q.SPECL [`stk`, `stk'`, `PG`, `G1`, `tn1`, `tg1`, `fn`, `inst1`, `t1`]) >>
  qpat_x_assum `C' = _` kall_tac >>
  qpat_x_assum `BlockRel = _` kall_tac >>
  gvs[Abbr `bb'`, Abbr `s1`, Abbr `t1`]
QED

Resume dse_round_skeleton[run]:
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  Cases_on `fuel`
  >- fs[Once run_blocks_def, terminates_def] >>
  rename1 `run_blocks (SUC k) C fn s` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- fs[Once run_blocks_def, terminates_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  mp_tac (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >> strip_tac
  >~ [`eval_phis s bb.bb_instructions = Error _`]
  >- fs[Once run_blocks_def, terminates_def] >>
  rename1 `eval_phis s bb.bb_instructions = OK sphi` >>
  qabbrev_tac `s1 = sphi with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `s1.vs_current_bb = s.vs_current_bb` by
    (drule_then assume_tac venomExecProofsTheory.eval_phis_preserves_current_bb >>
     simp[Abbr `s1`]) >>
  drule_then assume_tac venomExecProofsTheory.eval_phis_preserves_current_bb >>
  `lookup_block sphi.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `sphi.vs_current_bb = s.vs_current_bb` SUBST1_TAC >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `enters_block fn s s1` by
    (simp[enters_block_def] >> qexists_tac `sphi` >> simp[Abbr `s1`]) >>
  `MEM bb fn.fn_blocks` by drule_then ACCEPT_TAC lookup_block_MEM >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `phi_prefix_length bb.bb_instructions < LENGTH bb.bb_instructions` by
    drule_then ACCEPT_TAC venomExecProofsTheory.phi_prefix_length_lt_wf >>
  qabbrev_tac `inst = EL s1.vs_inst_idx bb.bb_instructions` >>
  `active_inst fn inst s1 /\ get_instruction bb s1.vs_inst_idx = SOME inst` by
    (drule_then assume_tac venomExecProofsTheory.lookup_block_label >>
     simp[active_inst_def, get_instruction_def, Abbr `s1`, Abbr `inst`] >>
     qexists_tac `bb` >> simp[]) >>
  qpat_assum `B stk stk' PG fn s t`
    (fn th => qpat_assum `B = _`
      (mp_tac o Q.SPECL [`s1`, `inst`] o CONV_RULE (DEPTH_CONV BETA_CONV) o
       C PURE_REWRITE_RULE th o single)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `A stk stk' PG G tn tg fn inst s1 t1` >>
  `s.vs_current_bb = t.vs_current_bb` by
    (`s1.vs_current_bb = t1.vs_current_bb` by metis_tac[] >>
     qpat_assum `enters_block _ t t1` (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
     rename1 `eval_phis t _ = OK tp` >>
     qpat_assum `eval_phis t _ = OK tp`
       (assume_tac o MATCH_MP (SPEC_ALL venomExecProofsTheory.eval_phis_preserves_current_bb)) >>
     gvs[]) >>
  qabbrev_tac `fn' = dse_single_pass (ids fn) sp fn` >>
  qabbrev_tac `bb' = block_map_transform (dse_inst (ids fn) sp) bb` >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by
    (qpat_assum `s.vs_current_bb = t.vs_current_bb` (SUBST1_TAC o SYM) >>
     simp[Abbr `fn'`, Abbr `bb'`, lookup_block_dse_single_pass]) >>
  qpat_assum `enters_block _ t t1`
    (fn th => qpat_assum `Abbrev (fn' = _)` (fn eq =>
      mp_tac (REWRITE_RULE [enters_block_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)] th))) >>
  qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'`
    (fn eq => simp_tac (srw_ss()) [eq]) >>
  disch_then (qx_choose_then `tp` (map_every assume_tac o CONJUNCTS)) >>
  rename1 `eval_phis t bb'.bb_instructions = OK tp` >>
  `terminates (exec_block k C bb s1)` by
    (qpat_assum `terminates (run_blocks (SUC k) C fn s)`
      (mp_tac o ONCE_REWRITE_RULE [run_blocks_def]) >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn ge =>
       qpat_assum `eval_phis s bb.bb_instructions = OK sphi` (fn pe =>
         qpat_assum `Abbrev (s1 = _)` (fn eq =>
           simp_tac (srw_ss()) [ge, pe, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]))) >>
     Cases_on `exec_block k C bb s1` >> simp[terminates_def]) >>
  `BlockRel stk stk' PG fn (exec_block k C bb s1) (exec_block k C' bb' t1)` by
    (qpat_assum `!k1 bb1 p. _ ==> C = C ==> _` (mp_tac o Q.SPECL [`k`, `bb`, `sphi`]) >>
     impl_tac >- asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
     disch_then (mp_tac o Q.SPECL [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `inst`, `t1`]) >>
     qpat_assum `Abbrev (s1 = _)` (fn eq =>
       qpat_assum `Abbrev (bb' = _)` (fn eq' =>
         simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq),
                           GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq')])) >>
     impl_tac
     >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC,
           qpat_assum `get_instruction bb s1.vs_inst_idx = SOME inst` (fn th =>
             qpat_assum `Abbrev (s1 = _)` (fn eq =>
               ACCEPT_TAC (SIMP_RULE (srw_ss()) [REWRITE_RULE [markerTheory.Abbrev_def] eq] th)))]) >>
     DISCH_THEN ACCEPT_TAC) >>
  Cases_on `exec_block k C bb s1`
  >- (rename1 `exec_block k C bb s1 = OK se` >> suspend "run_ok") >>
  qpat_assum `BlockRel stk stk' PG fn _ _`
    (fn th => qpat_assum `BlockRel = _`
      (mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o C PURE_REWRITE_RULE th o single)) >>
  qpat_assum `Abbrev (fn' = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  once_rewrite_tac[run_blocks_def] >>
  qpat_assum `Abbrev (fn' = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn ge =>
    qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` (fn ge' =>
      qpat_assum `eval_phis s bb.bb_instructions = OK sphi` (fn pe =>
        qpat_assum `eval_phis t bb'.bb_instructions = OK tp`
          (fn pe' => simp_tac (srw_ss()) [ge, ge', pe, pe'])))) >>
  qpat_assum `Abbrev (s1 = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `t1 = tp with vs_inst_idx := _` (SUBST1_TAC o SYM) >>
  qpat_assum `RunRel = _`
    (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
  qpat_x_assum `C' = _` kall_tac >>
  simp[]
  >- (strip_tac >> qpat_assum `!s r'. TR (Halt s) r' ==> _` drule >> strip_tac >> gvs[])
  >- (strip_tac >> qpat_assum `!a s r'. TR (Abort a s) r' ==> _` drule >> strip_tac >> gvs[]) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Resume dse_round_skeleton[run_ok]:
  qpat_assum `BlockRel stk stk' PG fn _ _`
    (fn th => qpat_assum `BlockRel = _`
      (mp_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o C PURE_REWRITE_RULE th o single)) >>
  qpat_assum `exec_block k C bb s1 = OK se` (fn eq => simp_tac (srw_ss()) [eq]) >>
  strip_tac >>
  rename1 `exec_block k C' bb' t1 = OK te` >>
  `B stk stk' PG fn se te` by
    (qpat_assum `B = _`
      (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `run_blocks (SUC k) C fn s = run_blocks k C fn se` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
     qpat_assum `Abbrev (s1 = _)`
       (fn eq => qpat_assum `eval_phis s bb.bb_instructions = OK sphi`
         (fn pe => qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
           (fn ge => simp_tac (srw_ss()) [ge, pe, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]))) >>
     qpat_assum `exec_block k C bb s1 = OK se` (fn eq =>
       qpat_assum `~se.vs_halted` (fn nh => simp_tac (srw_ss()) [eq, nh]))) >>
  `run_blocks (SUC k) C' fn' t = run_blocks k C' fn' te` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [run_blocks_def])) >>
     qpat_assum `t1 = tp with vs_inst_idx := _` (fn eq =>
       qpat_assum `eval_phis t bb'.bb_instructions = OK tp` (fn pe =>
         qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'`
           (fn ge => simp_tac (srw_ss()) [ge, pe, GSYM eq]))) >>
     qpat_assum `exec_block k C' bb' t1 = OK te` (fn eq =>
       qpat_assum `~te.vs_halted` (fn nh => simp_tac (srw_ss()) [eq, nh]))) >>
  qpat_assum `!k1 bb1 p u. _ ==> C = C ==> _` (mp_tac o Q.SPECL [`k`, `bb`, `sphi`, `se`]) >>
  qpat_assum `Abbrev (s1 = _)`
    (fn eq => simp_tac (srw_ss()) [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] eq)]) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (mp_tac o Q.SPECL [`stk`, `stk'`, `PG`, `te`]) >>
  qpat_x_assum `C' = _` kall_tac >> qpat_x_assum `B = _` kall_tac >>
  qpat_x_assum `RunRel = _` kall_tac >>
  fs[]
QED

Finalise dse_round_skeleton

Theorem dse_same_fuel_run:
  ^dse_same_fuel_run_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `R = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  mp_tac (Q.INST [`sp` |-> `AddrSp_Memory`, `TR` |-> `\r r'. dead_result_rel D r r'`]
    dse_round_skeleton) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC)
      >- (rpt gen_tac >> Cases_on `r'` >> simp[dead_result_rel_def])
      >- (rpt gen_tac >> Cases_on `r'` >> simp[dead_result_rel_def])
      >- suspend "frame"
      >- suspend "step"
      >- suspend "stop"
      >> suspend "invoke") >>
  simp[]
QED

Resume dse_same_fuel_run[frame]:
  rpt gen_tac >> strip_tac >> dse_active_pair_open_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  dse_round_source_tac >>
  qpat_assum `taint_agree _ D Fr tn s t` (mp_tac o MATCH_MP taint_agree_frame) >>
  simp[venom_state_component_equality]
QED

Resume dse_same_fuel_run[step]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `step_inst_base inst s = r` (SUBST_ALL_TAC o SYM) >>
  Cases_on `step_inst_base inst s`
  >~ [`StepRel _ _ _ _ _ _ _ (Error _) _`]
  >- (rename1 `step_inst_base inst s = Error err` >>
      qpat_x_assum `!e. Error err <> Error e` (qspec_then `err` mp_tac) >> simp[] >> fs[])
  >- (rename1 `step_inst_base inst s = OK se` >>
      mp_tac (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`] dse_forward_base_ok) >>
      impl_tac >- (CONV_TAC (DEPTH_CONV BETA_CONV) >> asm_rewrite_tac[]) >>
      qpat_assum `StepRel = _` (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
      Cases_on `is_terminator inst.inst_opcode` >> simp[] >> strip_tac >>
      gvs[]) >>
  dse_active_pair_open_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  dse_round_source_tac >>
  `inst.inst_id NOTIN ids fn` by
    (strip_tac >>
     `is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
       effects_in_space AddrSp_Memory inst` by fs[] >>
     drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     FIRST
       [qpat_assum `step_inst_base inst s = Halt _`
           (mp_tac o MATCH_MP (SPEC_ALL opcodeClassTheory.step_inst_base_halt_opcodes)),
        qpat_assum `step_inst_base inst s = Abort _ _`
           (mp_tac o MATCH_MP (SPEC_ALL opcodeClassTheory.step_inst_base_abort_opcodes)),
        qpat_assum `step_inst_base inst s = IntRet _ _`
           (mp_tac o MATCH_MP (SPEC_ALL opcodeClassTheory.step_inst_base_intret_opcodes))] >>
     simp[]) >>
  `dse_inst (ids fn) AddrSp_Memory inst = inst` by simp[dse_inst_def] >>
  qpat_assum `StepRel = _` (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
  simp[]
  >- (rename1 `step_inst_base inst s = Halt se` >>
      mp_tac (Q.INST [`dead_ids` |-> `ids fn`] dse_pair_kept_halt) >>
      simp[] >> strip_tac >> simp[])
  >- (rename1 `step_inst_base inst s = Abort reason se` >>
      mp_tac (Q.INST [`dead_ids` |-> `ids fn`] dse_pair_kept_abort) >>
      simp[] >> strip_tac >> simp[dead_result_rel_def]) >>
  rename1 `step_inst_base inst s = IntRet ret se` >>
  `inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> DRET` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
     qpat_x_assum `EVERY (\fn. o2_ptr_ok _ fn /\ _) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >> simp[] >>
     strip_tac >> fs[o2_ptr_ok_def] >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (mp_tac o Q.SPEC `inst`) >> simp[] >>
     strip_tac >> gvs[]) >>
  `inst.inst_opcode = RET` by
    (drule opcodeClassTheory.step_inst_base_intret_opcodes >> simp[]) >>
  `dse_reads_none Fr inst s` by
    (mp_tac (Q.INST [`dead_ids` |-> `ids fn`] dse_kept_reads_ordinary) >> simp[]) >>
  mp_tac (Q.INST [`r` |-> `IntRet ret se`] dse_pair_kept_base) >>
  impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[terminates_def]]) >>
  simp[] >> strip_tac >>
  rename1 `step_inst_base inst t = IntRet ret te` >>
  qexists_tac `te` >> simp[] >>
  qexistsl_tac [`G`, `tn`, `tg`, `inst`, `s`, `t`] >>
  simp[] >> qexistsl_tac [`hs`, `h`, `hs'`, `h'`, `P`, `Fr`] >> gvs[]
QED

Resume dse_same_fuel_run[stop]:
  rpt gen_tac >> strip_tac >>
  dse_active_pair_open_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (qpat_assum `taint_agree _ D Fr tn s t` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  qabbrev_tac `bb' = block_map_transform (dse_inst (ids fn) AddrSp_Memory) bb` >>
  drule_all_then strip_assume_tac decode_stop_at_block >>
      mp_tac (Q.INST [`fuel` |-> `fuel`, `ctx` |-> `C`]
        decodeAbortBlockTheory.decode_abort_prefix_exec_block) >>
      simp[] >> strip_tac >>
      rename1 `exec_block fuel C bb s = Abort Revert_abort se` >>
      mp_tac (Q.INST [`k` |-> `fuel`, `k'` |-> `fuel`, `dyn` |-> `ctx_has_dalloca C`]
        (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``ids (fn:ir_function):num set``]
          dse_decode_abort_payload)) >>
      impl_tac >- simp[Abbr `bb'`] >> strip_tac >>
      qpat_assum `BlockRel = _`
        (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
      gvs[Abbr `bb'`, dead_result_rel_def]

QED

Resume dse_same_fuel_run[invoke]:
  rpt gen_tac >> strip_tac >>
  dse_active_pair_open_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  dse_round_source_tac >>
  `inst.inst_id NOTIN ids fn` by
    (strip_tac >>
     `is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\ effects_in_space AddrSp_Memory inst` by fs[] >>
     mp_tac (Q.INST [`sp` |-> `AddrSp_Memory`, `inst` |-> `inst`]
      deadStoreElimBarrierStepsTheory.dse_barrier_effects_exclusion) >>
     simp[deadStoreElimBarrierStepsTheory.dse_barrier_case_def]) >>
  `dse_inst (ids fn) AddrSp_Memory inst = inst /\ ~is_terminator inst.inst_opcode` by
    simp[dse_inst_def, is_terminator_def] >>
  `taint_ok fn tn inst s` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `MEM callee C.ctx_functions` by drule_then ACCEPT_TAC lookup_function_MEM >>
  `wf_function callee /\ first_block_no_phi callee` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (strip_assume_tac o REWRITE_RULE [o1_ctx_shape_at_def]) >>
     qpat_assum `EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions`
       (mp_tac o Q.SPEC `callee` o REWRITE_RULE [EVERY_MEM]) >>
     simp[o1_fn_shape_at_def]) >>
  `enters_block callee cs cs /\ ?i. active_inst callee i cs` by
    (Cases_on `callee.fn_blocks` >- gvs[setup_callee_def] >>
     rename1 `callee.fn_blocks = b::bs` >>
     `cs.vs_current_bb = b.bb_label /\ cs.vs_inst_idx = 0` by gvs[setup_callee_def] >>
     `cs with vs_inst_idx := 0 = cs` by simp[venom_state_component_equality] >>
     `bb_well_formed b` by fs[wf_function_def] >>
     fs[first_block_no_phi_def] >>
     Cases_on `b.bb_instructions` >> gvs[bb_well_formed_def] >>
     simp[enters_block_def, lookup_block_def, FIND_thm, eval_phis_def, phi_prefix_length_def] >>
     simp[active_inst_def] >> qexists_tac `b` >> simp[]) >>
  pop_assum strip_assume_tac >>
  rename1 `active_inst callee ci cs` >>
  qpat_assum `dse_inst (ids fn) AddrSp_Memory inst = inst` (fn eq =>
    qpat_assum `frame_history vs C' stk' PG G tg _ (dse_inst (ids fn) AddrSp_Memory inst) t _ _`
      (assume_tac o REWRITE_RULE [eq])) >>
  mp_tac (Q.INST [`ivk` |-> `inst`, `caller` |-> `fn`, `inst` |-> `ci`, `s1` |-> `cs`]
    dse_pair_call_entry) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> strip_tac >>
  rename1 `setup_callee callee' args t = SOME ct` >>
  rename1 `enters_block callee' ct c1` >>
  qpat_x_assum `Fr = {}` SUBST_ALL_TAC >>
  qabbrev_tac `f = <|cf_fn := fn; cf_inst := inst; cf_state := s;
                      cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `g = <|cf_fn := dse_single_pass (ids fn) AddrSp_Memory fn; cf_inst := inst;
                      cf_state := t; cf_params := PG; cf_prov := G; cf_tvar := tg.t_var|>` >>
  qabbrev_tac `CP = MAP (op_prov G) ops` >>
  `c1 = ct` by drule_all_then ACCEPT_TAC
    concretizeLayoutCallEntryAnnotationsTheory.layout_setup_enters_block_identity >>
  qpat_x_assum `c1 = ct` SUBST_ALL_TAC >>
  `callee'.fn_blocks <> [] /\
     (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (Cases_on `callee.fn_blocks` >>
     gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def, block_map_transform_label]) >>
  `taint_agree (ctx_has_dalloca C) D {} (tn with t_var := FEMPTY) cs ct` by
    (drule_all_then strip_assume_tac (Q.INST [`fn'` |-> `callee' : ir_function`]
        taint_agree_setup_callee) >> gvs[]) >>
  `taint_below_free {} (tg with t_var := FEMPTY) (tn with t_var := FEMPTY)` by
    fs[op_taint_def] >>
  `active_inst callee' (dse_inst (ids callee) AddrSp_Memory ci) ct` by
    (qpat_assum `frame_history vs C' (g::stk') _ _ _ callee' _ ct _ _`
      (ACCEPT_TAC o MATCH_MP frame_history_active)) >>
  `active_inst (dse_single_pass (ids fn) AddrSp_Memory fn) inst t` by
    (qpat_assum `frame_history vs C' stk' PG G tg _ inst t _ _`
      (ACCEPT_TAC o MATCH_MP frame_history_active)) >>
  `B (f::stk) (g::stk') CP callee cs ct` by
    (qpat_assum `B = _` (fn eq => PURE_REWRITE_TAC [eq] >> CONV_TAC (DEPTH_CONV BETA_CONV)) >>
     rpt strip_tac >>
     rename1 `active_inst callee i u` >>
     `u = cs` by drule_all_then ACCEPT_TAC
       concretizeLayoutCallEntryAnnotationsTheory.layout_setup_enters_block_identity >>
     qpat_x_assum `u = cs` SUBST_ALL_TAC >>
     `i = ci` by
       (`ALL_DISTINCT (fn_labels callee)` by fs[wf_function_def] >>
        mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `cs`, `fn` |-> `callee`]
          lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
        mp_tac (Q.INST [`inst` |-> `ci`, `s` |-> `cs`, `fn` |-> `callee`]
          lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
        rpt (impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
        gvs[]) >>
     qpat_x_assum `i = ci` SUBST_ALL_TAC >>
     qexistsl_tac [`ct`, `FEMPTY`, `tn with t_var := FEMPTY`, `tg with t_var := FEMPTY`] >>
     conj_tac >- gvs[] >> dse_active_pair_close_tac >>
     qexistsl_tac [`h::hs`, `[(ci,cs)]`, `h'::hs'`,
       `[(dse_inst (ids callee) AddrSp_Memory ci,ct)]`, `[]`, `{}`] >>
     asm_rewrite_tac[] >> simp[Abbr `f`, Abbr `g`, Abbr `CP`] >>
     rpt conj_tac
     >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[])
     >- (irule frame_history_call >> simp[] >> metis_tac[])
     >- (irule frame_history_call >> gvs[] >> qexists_tac `ct` >> simp[]) >>
     qexistsl_tac [`tn`, `tg`] >> fs[]) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qexistsl_tac [`f`, `g`, `CP`, `ct`] >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- (qpat_assum `callee' = dse_single_pass _ _ callee` (SUBST1_TAC o SYM) >> FIRST_ASSUM ACCEPT_TAC) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  rename1 `bind_outputs inst.inst_outputs ret.iret_values _ = SOME u` >>
  qpat_assum `A (f::stk) (g::stk') CP _ _ _ callee _ _ _`
    (fn pre => qpat_assum `A = _`
      (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o C PURE_REWRITE_RULE pre o single)) >>
  rename1 `frame_history vs C (f::stk) CP Gr tr callee ri sr rhs rh` >>
  rename1 `frame_history vs C' (g::stk') CP Gr trg _ _ tt rhs' rh'` >>
  rename1 `dse_free_fresh callee (ids callee) rh sr RP RF` >>
  `u.vs_current_bb = s.vs_current_bb` by
    (mp_tac (Q.ISPEC `\(u:venom_state). u.vs_current_bb` venomInstProofs1Theory.bind_outputs_preserves) >>
     simp[update_var_def] >> disch_then drule >>
     Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (`bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
     fs[bb_well_formed_def] >>
     spose_not_then assume_tac >>
     `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     `LAST bb.bb_instructions = inst` by
       (simp[LAST_EL] >>
        qpat_assum `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)`
          (fn eq => qpat_assum `EL s.vs_inst_idx bb.bb_instructions = inst`
            (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
     qpat_assum `LAST bb.bb_instructions = inst` (fn eq =>
       qpat_assum `is_terminator (LAST bb.bb_instructions).inst_opcode`
         (mp_tac o PURE_REWRITE_RULE [eq])) >> simp[]) >>
  qabbrev_tac `i0 = EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  `active_inst fn i0 (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (drule_then assume_tac venomExecProofsTheory.lookup_block_label >>
     simp[active_inst_def, Abbr `i0`] >> qexists_tac `bb` >> simp[]) >>
  qabbrev_tac `u1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `active_inst callee ri sr` by
    (qpat_assum `frame_history vs C (f::stk) CP Gr tr callee ri sr rhs rh`
      (ACCEPT_TAC o MATCH_MP frame_history_active)) >>
  `ri.inst_id NOTIN ids callee` by
    (`ALL_DISTINCT (fn_labels callee)` by fs[wf_function_def] >>
     drule_all_then strip_assume_tac (Q.INST [`s` |-> `sr`, `inst` |-> `ri`, `fn` |-> `callee`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     rename1 `lookup_block sr.vs_current_bb callee.fn_blocks = SOME rbb` >>
     `MEM rbb callee.fn_blocks` by drule_then ACCEPT_TAC lookup_block_MEM >>
     qpat_assum `get_instruction rbb sr.vs_inst_idx = SOME ri`
       (mp_tac o REWRITE_RULE [get_instruction_def]) >>
     IF_CASES_TAC >> simp[] >> strip_tac >>
     qpat_assum `!f bb idx i. _ ==> _` (mp_tac o Q.SPECL [`callee`, `rbb`, `sr.vs_inst_idx`, `ri`]) >>
     simp[is_memory_def_opcode_def, is_terminator_def]) >>
  `dse_inst (ids callee) AddrSp_Memory ri = ri /\ step_inst 0 C ri sr = IntRet ret se` by
    simp[dse_inst_def, step_inst_non_invoke] >>
  qpat_assum `dse_inst (ids callee) AddrSp_Memory ri = ri` (fn eq =>
    qpat_assum `frame_history vs C' (g::stk') CP Gr trg _ (dse_inst _ _ ri) tt rhs' rh'`
      (assume_tac o REWRITE_RULE [eq])) >>
  Cases_on `rhs`
  >- (qpat_assum `frame_history vs C (f::stk) CP Gr tr callee ri sr [] rh`
       (mp_tac o MATCH_MP frame_history_stack_length) >> simp[]) >>
  Cases_on `rhs'`
  >- (qpat_assum `frame_history vs C' (g::stk') CP Gr trg _ ri tt [] rh'`
       (mp_tac o MATCH_MP frame_history_stack_length) >> simp[]) >>
  rename1 `frame_history vs C (f::stk) CP Gr tr callee ri sr (caller_h::rrest) rh` >>
  rename1 `frame_history vs C' (g::stk') CP Gr trg _ ri tt (caller_h'::rrest') rh'` >>
  `g.cf_fn = dse_single_pass (ids f.cf_fn) AddrSp_Memory f.cf_fn /\
    g.cf_inst = f.cf_inst /\ g.cf_params = f.cf_params /\ g.cf_prov = f.cf_prov /\
    ?saved saved_tg. taint_agree (ctx_has_dalloca C) D {} saved f.cf_state g.cf_state /\
      taint_below_free {} saved_tg saved /\ saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar` by
    (simp[Abbr `f`, Abbr `g`] >>
     qexistsl_tac [`tn`, `tg`] >> fs[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`stk` |-> `stk`, `stk'` |-> `stk'`, `PG` |-> `CP`,
      `G` |-> `Gr`, `tn` |-> `tr`, `tg` |-> `trg`, `fn` |-> `callee`,
      `inst` |-> `ri`, `s` |-> `sr`, `t` |-> `tt`,
      `hs` |-> `rrest`, `hs'` |-> `rrest'`, `h` |-> `rh`, `h'` |-> `rh'`,
      `P` |-> `RP`, `Fr` |-> `RF`, `s_end` |-> `se`,
      `resumed` |-> `u`, `fuel` |-> `0`, `s1` |-> `u1`, `inst1` |-> `i0`,
      `bp` |-> `bp_analyze (cfg_analyze callee) callee`,
      `caller_bp` |-> `bp_analyze (cfg_analyze fn) fn`, `caller_ids` |-> `ids (fn:ir_function)`]
    (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``ids (callee:ir_function):num set``]
      dse_pair_ret_next)) >>
  impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `f`, Abbr `u1`]]) >>
  strip_tac >>
  rename1 `bind_outputs g.cf_inst.inst_outputs _ _ = SOME ut` >>
  rename1 `frame_history vs C stk f.cf_params G1 tn2 f.cf_fn i0 u1 _ _` >>
  rename1 `frame_history vs C' stk' f.cf_params G1 tg2 _ _ ut1 _ _` >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk f.cf_params G1 tn2 f.cf_fn i0 u1` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `f`, `stk`,
      `CP`, `Gr`, `tr`, `callee`, `ri`, `sr`, `ret`, `se`, `u`, `i0`, `0`]
       frame_reachable_while_ret) >>
     simp[Abbr `f`, Abbr `u1`] >> gvs[]) >>
  qpat_assum `StepRel = _` (fn eq => PURE_REWRITE_TAC [eq] >>
    CONV_TAC (DEPTH_CONV BETA_CONV)) >>
  qexists_tac `ut` >> conj_tac
  >- (qpat_assum `bind_outputs g.cf_inst.inst_outputs _ _ = SOME ut` mp_tac >>
      gvs[Abbr `g`]) >>
  qpat_assum `~is_terminator inst.inst_opcode` (fn nt => simp_tac (srw_ss()) [nt]) >>
  qx_gen_tac `i1` >> strip_tac >>
  `i1 = i0` by
    (mp_tac (Q.INST [`inst` |-> `i1`, `s` |-> `u1`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     mp_tac (Q.INST [`inst` |-> `i0`, `s` |-> `u1`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     rpt (impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> strip_tac) >> gvs[]) >>
  qpat_x_assum `i1 = i0` SUBST_ALL_TAC >>
  qexistsl_tac [`G1`, `tn2`, `tg2`] >> dse_active_pair_close_tac >>
  qexistsl_tac [`rrest`, `caller_h ++ [(i0,u1)]`, `rrest'`,
    `caller_h' ++ [(dse_inst (ids fn) AddrSp_Memory i0,ut1)]`, `[]`, `{}`] >>
  qpat_x_assum `C' = _` kall_tac >> qpat_x_assum `A = _` kall_tac >>
  qpat_assum `Abbrev (f = _)` (fn fe =>
    qpat_assum `Abbrev (g = _)` (fn ge =>
      qpat_assum `Abbrev (u1 = _)` (fn ue =>
        let val eqs = map (REWRITE_RULE [markerTheory.Abbrev_def]) [fe, ge, ue] in
          RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) eqs) >> PURE_REWRITE_TAC eqs
        end))) >>
  qpat_assum `ut1 = _` (fn ue =>
    qpat_assum `G1 = _` (fn pe =>
      qpat_assum `tn2 = _` (fn te =>
        qpat_assum `tg2 = _` (fn te' =>
          RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [ue, pe, te, te']) >>
          simp_tac (srw_ss()) [ue, pe, te, te'])))) >>
  simp[]
QED

Finalise dse_same_fuel_run[local]


Theorem dse_context_sim[local]:
  ^dse_context_sim_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `R = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  simp_tac (srw_ss()) [ctx_sim_fuel_def] >> rpt strip_tac >>
  `!ret se. run_context fuel C vs <> IntRet ret se` by
    (rpt gen_tac >> irule venomRetPropsTheory.run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def, entry_fn_no_return_def] >>
     metis_tac[]) >>
  Cases_on `C.ctx_entry` >- gvs[run_context_def, terminates_def] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >- gvs[run_context_def, terminates_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >- gvs[run_context_def, run_function_def, terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `fn' = dse_single_pass (ids fn) AddrSp_Memory fn` >>
  `C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl` by
    (conj_tac >- simp[] >> conj_tac
     >- (mp_tac (Q.SPECL [`name`, `C.ctx_functions`,
          `\f. dse_single_pass (ids f) AddrSp_Memory f`] lookup_function_map) >>
         simp[Abbr `fn'`, dse_single_pass_def, function_map_transform_def]) >>
     Cases_on `fn.fn_blocks` >>
     gvs[Abbr `fn'`, fn_entry_label_def, entry_block_def, dse_single_pass_def,
         function_map_transform_def, block_map_transform_def]) >>
  `run_context fuel C vs = run_blocks fuel C fn s0` by
    simp[run_context_def, run_function_def, Abbr `s0`] >>
  `run_context fuel C' vs = run_blocks fuel C' fn' s0` by
    (qpat_x_assum `C' = _` kall_tac >>
     simp[run_context_def, run_function_def, Abbr `s0`]) >>
  `wf_function fn` by
    (qpat_assum `lookup_function name C.ctx_functions = SOME fn`
       (assume_tac o MATCH_MP (SPEC_ALL lookup_function_MEM)) >>
     qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (strip_assume_tac o REWRITE_RULE [o1_ctx_shape_at_def]) >>
     qpat_assum `EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >> simp[o1_fn_shape_at_def]) >>
  qabbrev_tac `A = (^dse_active_pair) vs C C' ids (taint_agree (ctx_has_dalloca C)) D` >>
  qpat_x_assum `Abbrev (A = _)`
    (assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `(^dse_block_pair) ids A [] [] [] fn s0 s0` by
    (BETA_TAC >> rpt strip_tac >>
     rename1 `active_inst fn inst s` >>
     mp_tac (Q.INST [`fn'` |-> `fn'`] dse_pair_context_entry) >>
     impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `s0`, Abbr `fn'`]]) >>
     strip_tac >>
     `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C [] [] FEMPTY entry_taint fn inst s` by
       (irule frame_reachable_while_entry >> fs[Abbr `s0`]) >>
     qexistsl_tac [`s`, `FEMPTY`, `entry_taint`, `entry_taint`] >>
     conj_tac >- gvs[Abbr `fn'`] >> dse_active_pair_close_tac >>
     qexistsl_tac [`[]`, `[(inst,s)]`, `[]`, `[(dse_inst (ids fn) AddrSp_Memory inst,s)]`, `[]`, `{}`] >>
     gvs[Abbr `fn'`, op_taint_def]) >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  mp_tac (Q.INST [
    `A` |-> `A`, `R` |-> `taint_agree (ctx_has_dalloca C)`,
    `StepRel` |-> `(^dse_step_result) ids A D`,
    `BlockRel` |-> `(^dse_block_result) ids A D`,
    `RunRel` |-> `(^dse_run_result) A D`,
    `B` |-> `(^dse_block_pair) ids A`] dse_same_fuel_run) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, REFL_TAC]) >>
  disch_then (mp_tac o Q.SPECL [`fuel`, `C`, `fn`, `s0`] o CONJUNCT2 o CONJUNCT2) >>
  simp_tac bool_ss [] >>
  disch_then (mp_tac o Q.SPECL [`[]`, `[]`, `[]`, `s0`]) >>
  impl_tac >-
    (BETA_TAC >> rpt conj_tac >>
     FIRST [FIRST_ASSUM ACCEPT_TAC,
       qpat_assum `terminates (run_context fuel C vs)` (fn th =>
         qpat_assum `run_context fuel C vs = _` (fn eq => ACCEPT_TAC (REWRITE_RULE [eq] th)))]) >>
  qpat_assum `Abbrev (fn' = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `run_context fuel C vs = _` (SUBST1_TAC o SYM) >>
  qpat_assum `run_context fuel C' vs = _` (SUBST1_TAC o SYM) >>
  BETA_TAC >> Cases_on `run_context fuel C vs` >> fs[terminates_def]
QED

val dse_round_boundary =
  ``\vs C C' ids R D stk PG G tn fn inst s stk' PG' G' tg fn' j t.
    PG' = PG /\ G' = G /\
    fn' = dse_single_pass (ids fn) AddrSp_Memory fn /\
    j = dse_inst (ids fn) AddrSp_Memory inst /\
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C' stk' PG G tg fn' j t /\
    ?hs h P Fr.
      frame_history vs C stk PG G tn fn inst s hs h /\
      (^dse_saved_frames_agree) ids R D stk stk' /\
      R D Fr tn s t /\ taint_below_free Fr tg tn /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn) fn h s P /\
      EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn (ids fn) h s P Fr``

val dse_one_round_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    (^dse_round_selection) C ids /\
    R = taint_agree (ctx_has_dalloca C) /\
    B = (^dse_round_boundary) vs C C' ids R D ==>
    pulls_back F vs vs C C' B /\
    (!lo. ptr_discipline_of F o2_ptr_ok lo C vs ==> boundary_run_ok F lo vs C B) /\
    ctx_sim_fuel I D C C' vs vs /\ src_inv_of F o2_ptr_ok D C' vs /\
    o1_ctx_shape_at ShapeO2 C' /\ EVERY wf_ssa C'.ctx_functions /\
    (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)``

val _ =
  if type_of dse_one_round_statement = bool
  then () else raise Fail "dead-store one-round statement is not a bool"

val dse_round_joint_tac =
  qpat_assum `!stk PG G tg fn j t. _ ==> A stk PG G tg fn j t`
    (drule_then (fn th => qpat_assum `Abbrev (A = _)`
      (strip_assume_tac o BETA_RULE o C PURE_REWRITE_RULE th o single o
       REWRITE_RULE [markerTheory.Abbrev_def])))


Theorem dse_one_round:
  ^dse_one_round_statement
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `R = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  `!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       i.inst_id IN ids fn ==>
       is_memory_def_opcode AddrSp_Memory i.inst_opcode /\ effects_in_space AddrSp_Memory i` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `MEM i (fn_insts fn)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> strip_tac >>
     rename1 `MEM i b.bb_instructions` >>
     qpat_x_assum `MEM i b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `i = EL n b.bb_instructions` >>
     qpat_assum `!f bb idx inst. _ ==> _`
       (mp_tac o Q.SPECL [`fn`, `b`, `n`, `i`]) >> simp[]) >>
  `!fn. MEM fn C.ctx_functions ==>
       wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
       EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts fn) /\
       (!i. MEM i (fn_insts fn) /\ i.inst_id IN ids fn ==>
            is_memory_def_opcode AddrSp_Memory i.inst_opcode /\ effects_in_space AddrSp_Memory i)` by
    (rpt strip_tac >> fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[]) >>
  qabbrev_tac `A = (^dse_joint_pair) vs C C' ids (taint_agree (ctx_has_dalloca C)) D` >>
  `!stk' PG G tg fn' j t.
       frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
         vs C' stk' PG G tg fn' j t ==> A stk' PG G tg fn' j t` by
    (mp_tac (BETA_RULE (Q.INST [`B` |-> `A`, `R` |-> `taint_agree (ctx_has_dalloca C)`]
       dse_joint_guarded_reachability)) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `A`]]) >>
     simp[]) >>
  `o1_ctx_shape_at ShapeO2 C' /\ EVERY wf_ssa C'.ctx_functions /\
    (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)` by
    (mp_tac dse_single_pass_context_shape >>
     impl_tac >-
       (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC,
         rpt strip_tac >> metis_tac[]]) >>
     disch_then ACCEPT_TAC) >>
  `ctx_sim_fuel I D C C' vs vs` by
    (mp_tac (BETA_RULE (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`] dse_context_sim)) >>
     impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, REFL_TAC]) >>
     simp[]) >>
  `pulls_back F vs vs C C' B` by
    (simp_tac bool_ss [pulls_back_def, pullback_or_stopped_def] >>
     rpt gen_tac >> strip_tac >>
     rename1 `frame_reachable_while F _ vs C' stk' PG G tg fn' j t` >>
     dse_round_joint_tac >>
     rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
     Cases_on `decode_stop G tn fn s`
     >- (DISJ2_TAC >> conj_tac
         >- (`active_inst fn inst s /\ MEM fn C.ctx_functions` by
               metis_tac[frame_history_active, frame_history_erasure, frame_reachable_functions_member] >>
             qpat_assum `!fn. MEM fn C.ctx_functions ==> _` (drule_then strip_assume_tac) >>
             qabbrev_tac `dead_ids = ids fn` >>
             mp_tac (Q.INST [`ids` |-> `dead_ids`, `dyn` |-> `ctx_has_dalloca C`] dse_pair_decode_stop) >>
             impl_tac >- fs[Abbr `dead_ids`] >> simp[Abbr `dead_ids`]) >>
         qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`] >>
         drule taint_agree_frame >>
         simp[venom_state_component_equality, alloc_bound_ok_def,
              allocas_from_def, allocas_below_fmp_def] >>
         rpt strip_tac >> res_tac) >>
     DISJ1_TAC >> simp_tac bool_ss [pullback_at_def] >>
     qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`] >>
     gvs[] >> qexistsl_tac [`hs`, `h`, `P`, `Fr`] >> simp[]) >>
  `!lo. ptr_discipline_of F o2_ptr_ok lo C vs ==> boundary_run_ok F lo vs C B` by
    (gen_tac >> strip_tac >> simp_tac (srw_ss()) [boundary_run_ok_def] >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `B _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (fn th => qpat_assum `B = _` (fn eq =>
         strip_assume_tac (CONV_RULE (DEPTH_CONV BETA_CONV)
           (PURE_REWRITE_RULE [eq] th)))) >>
     rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
     rename1 `frame_reachable_while F _ vs C' stk' PG G tg fn' j t` >>
     `MEM fn C.ctx_functions` by
       metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
     qpat_assum `!fn. MEM fn C.ctx_functions ==> _` (drule_then strip_assume_tac) >>
     `frame_reachable F vs C' stk' PG G tg fn' j t` by
       (qpat_assum `frame_reachable_while F _ vs C' stk' PG G tg fn' j t`
          (ACCEPT_TAC o MATCH_MP (SPEC_ALL frame_reachable_while_unrestricted))) >>
     qabbrev_tac `dead_ids = ids fn` >>
     mp_tac (Q.INST [`ids` |-> `dead_ids`] dse_pair_boundary_state) >>
     impl_tac >- fs[Abbr `dead_ids`] >>
     simp[Abbr `dead_ids`, alloc_bound_ok_def, allocas_from_def, allocas_below_fmp_def] >>
     rpt strip_tac >> res_tac) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
  `EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn)) C'.ctx_functions /\
     (ctx_has_dalloca C' <=> ctx_has_dalloca C)` by
    (mp_tac (Q.INST [`ptrs` |-> `P`] dse_single_pass_ptr_context) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, rpt strip_tac >> metis_tac[]]) >>
     disch_then ACCEPT_TAC) >>
  `EVERY (o2_ptr_ok P) C'.ctx_functions` by fs[EVERY_MEM] >>
  `reserved_intervals_wf C'.ctx_global_reserved /\ fixed_region_reserved lo C' /\
    EVERY (\fn. fn.fn_eom = NONE) C'.ctx_functions /\ fmp_free_ctx C'` by
    (mp_tac (Q.INST [`ptrs` |-> `P`] dse_single_pass_static_row) >> simp[]) >>
  `ptr_run_ok F lo C' vs` by
    (irule driver_ptr_run_carry >> conj_tac
     >- fs[ptr_run_ok_def] >>
     qexistsl_tac [`B`, `C`, `vs`] >>
     rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC,
       qpat_assum `!lo. ptr_discipline_of F o2_ptr_ok lo C vs ==> _`
         (drule_then ACCEPT_TAC), fs[]]) >>
  `taint_within F D C' vs` by
    (mp_tac (BETA_RULE (Q.INST [`B` |-> `A`, `R` |-> `taint_agree (ctx_has_dalloca C)`]
       dse_single_pass_taint)) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `A`]]) >>
     simp[]) >>
  `mem_inv raw_mem_ok C' vs` by
    (mp_tac dse_single_pass_raw_mem >> impl_tac >-
       (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
        rpt gen_tac >> strip_tac >>
        rename1 `frame_reachable_while F _ vs C' stk' PG G tg fn' j t` >>
        dse_round_joint_tac >>
        rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
        `MEM fn C.ctx_functions` by
          metis_tac[frame_history_erasure, frame_reachable_functions_member] >>
        qpat_assum `!fn. MEM fn C.ctx_functions ==> _` (drule_then strip_assume_tac) >>
        qabbrev_tac `dead_ids = ids fn` >>
        mp_tac (Q.INST [`ids` |-> `dead_ids`] dse_pair_guarded_raw_mem) >>
        impl_tac >- fs[Abbr `dead_ids`] >> simp[Abbr `dead_ids`]) >>
     simp[]) >>
  `mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs` by
    (mp_tac dse_single_pass_dload_memory >> impl_tac >-
       (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC)
        >- fs[] >>
        rpt gen_tac >> strip_tac >>
        rename1 `frame_reachable_while F _ vs C' stk' PG G tg fn' j t` >>
        dse_round_joint_tac >>
        rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
        qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`] >>
        drule taint_agree_frame >> simp[venom_state_component_equality]) >>
     simp[]) >>
  rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  PURE_REWRITE_TAC [src_inv_of_def, ptr_discipline_of_run_ok] >>
  rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  qexists_tac `lo` >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  qexists_tac `P` >> FIRST_ASSUM ACCEPT_TAC
QED

(* ===== Stale carry: one round keeps both run facts ===== *)

val dse_one_round_stale_carry_statement =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    (^dse_round_selection) C ids ==>
    o2_stale_run_ok C' vs /\
    (o2_setfmp_run_ok C vs ==> o2_setfmp_run_ok C' vs)``

val _ =
  if type_of dse_one_round_stale_carry_statement = bool
  then () else raise Fail "stale carry statement is not a bool"


(* A kept instruction retains its operands, and a deleted store is a NOP.
   The local stale sets agree. *)
val dse_round_hist_boundary =
  ``\(fn,PG,h,i,s : venom_state) (fn',PG',h',j,t : venom_state).
    (j = mk_nop_inst i \/ j = i) /\
    dse_stale_vars fn' PG' h' = dse_stale_vars fn PG h``

val dse_round_hist_premises =
  ``C' = C with ctx_functions :=
      MAP (\fn. dse_single_pass (ids fn) AddrSp_Memory fn) C.ctx_functions /\
    o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\ EVERY wf_ssa C.ctx_functions /\
    o2_stale_run_ok C vs /\
    (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
    (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
       MEM (Label l) (inst_value_operands i) ==> IS_SOME (FLOOKUP vs.vs_labels l)) /\
    (^dse_round_selection) C ids``

(* The pull-back's walk invariant at every target history point: an earlier
   point of the frame is in a decode-abort prefix, or the point is guarded
   and paired as in dse_joint_pair, now with the given target history and
   equal stale sets in the frame and at every saved caller. *)
val dse_hist_pair =
  ``\vs C C' ids R D stk' PG G tg fn' j t hs' h'.
    (?k. SUC k < LENGTH h' /\ in_decode_abort_prefix fn' (SND (EL k h'))) \/
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C' stk' PG G tg fn' j t /\
    ?stk tn fn inst s hs h P Fr.
      fn' = dse_single_pass (ids fn) AddrSp_Memory fn /\
      j = dse_inst (ids fn) AddrSp_Memory inst /\
      frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn inst s /\
      frame_history vs C stk PG G tn fn inst s hs h /\
      (^dse_saved_frames_agree) ids R D stk stk' /\
      R D Fr tn s t /\ taint_below_free Fr tg tn /\
      dse_pending_hist (cfg_analyze fn) (bp_analyze (cfg_analyze fn) fn) (ids fn) fn h s P /\
      EVERY (\(_,(_,z)). 0 < z) P /\ dse_free_fresh fn (ids fn) h s P Fr /\
      dse_stale_vars fn' PG h' = dse_stale_vars fn PG h /\
      LIST_REL (\(f',h0') (f,h0).
          dse_stale_vars f'.cf_fn f'.cf_params h0' =
          dse_stale_vars f.cf_fn f.cf_params h0)
        (ZIP (stk',hs')) (ZIP (stk,hs))``

Triviality dse_history_window_opcode:
  frame_history vs C stk PG G tn fn j t hs h /\
  EVERY wf_function C.ctx_functions /\
  SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h)) ==>
  pure_decode_opcode j.inst_opcode \/ j.inst_opcode = ASSERT \/ j.inst_opcode = NOP
Proof
  strip_tac >> drule frame_history_current_endpoint >> strip_tac >>
  `k < PRE (LENGTH h) /\ PRE (LENGTH h) < LENGTH h` by decide_tac >>
  `EL (PRE (LENGTH h)) h = (j,t)` by metis_tac[LAST_EL] >>
  mp_tac (Q.INST [`i` |-> `k`, `k` |-> `PRE (LENGTH h)`,
                  `inst` |-> `j`, `s` |-> `t`] decode_prefix_history_tail) >>
  simp[]
QED

Triviality dse_stale_phis_mapped:
  !is. dse_stale_phis prev stale (MAP (dse_inst ids AddrSp_Memory) is) =
       dse_stale_phis prev stale is
Proof
  Induct >> simp[] >> qx_gen_tac `i` >>
  Cases_on `i.inst_opcode = PHI`
  >- simp[o2DseStaleTheory.dse_stale_phis_def, dse_inst_phi] >>
  simp[dse_inst_def] >> IF_CASES_TAC >>
  fs[o2DseStaleTheory.dse_stale_phis_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality dse_stale_kept_step:
  s.vs_initial_fmp = t.vs_initial_fmp /\ s.vs_fmp = t.vs_fmp ==>
  dse_stale_step G stale i t = dse_stale_step G stale i s
Proof
  simp[o2DseStaleTheory.dse_stale_step_def]
QED

Triviality dse_stale_deleted_step:
  inst_wf i /\ is_memory_def_opcode AddrSp_Memory i.inst_opcode /\
  effects_in_space AddrSp_Memory i /\ i.inst_opcode <> DLOAD ==>
  dse_stale_step G stale (mk_nop_inst i) t = dse_stale_step G stale i s
Proof
  strip_tac >> drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
  fs[inst_wf_def, o2DseStaleTheory.dse_stale_step_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Theorem dse_hist_prior_stop:
  frame_history vs C stk PG G tn fn j t hs h /\
  (decode_stop G tn fn t \/
   EVERY wf_function C.ctx_functions /\
   ?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))) ==>
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE
Proof
  strip_tac
  >- (drule_then assume_tac frame_history_active >>
      mp_tac (Q.INST [`inst` |-> `j`, `s` |-> `t`] decode_frame_window) >> simp[]) >>
  drule_all_then strip_assume_tac dse_history_window_opcode >>
  metis_tac[decode_opcode_silent]
QED

val dse_hist_shapes_tac =
  `!f. MEM f C.ctx_functions ==>
        wf_function f /\ fn_inst_wf f /\ fn_inst_ids_distinct f /\ wf_ssa f /\
        EVERY (\i. i.inst_opcode <> DLOAD) (fn_insts f)` by
    (rpt strip_tac >> fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
     metis_tac[]) >>
  `EVERY wf_function C'.ctx_functions` by
    (qpat_assum `C' = _` (pure_once_rewrite_tac o single) >>
     simp[EVERY_MEM, MEM_MAP] >> metis_tac[dse_single_pass_preserves_wf]) >>
  `!f i. MEM f C.ctx_functions /\ MEM i (fn_insts f) /\ i.inst_id IN ids f ==>
        is_memory_def_opcode AddrSp_Memory i.inst_opcode /\ effects_in_space AddrSp_Memory i` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `MEM i (fn_insts f)` mp_tac >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> strip_tac >>
     rename1 `MEM i b.bb_instructions` >>
     qpat_x_assum `MEM i b.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     rename1 `i = EL n b.bb_instructions` >>
     qpat_assum `!f b idx i. _ ==> _` (qspecl_then [`f`, `b`, `n`, `i`] mp_tac) >>
     simp[])

Theorem dse_hist_walk:
  ^dse_round_hist_premises ==>
  !stk' PG G tg fn' j t hs' h'.
    frame_history vs C' stk' PG G tg fn' j t hs' h' ==>
    (^dse_hist_pair) vs C C' ids (taint_agree (ctx_has_dalloca C)) D
      stk' PG G tg fn' j t hs' h'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  RULE_ASSUM_TAC BETA_RULE >>
  qabbrev_tac `H = (^dse_hist_pair) vs C C' ids (taint_agree (ctx_has_dalloca C)) D` >>
  dse_hist_shapes_tac >>
  `!vs0 ctx stk PG G tn fn inst s hs h.
       frame_history vs0 ctx stk PG G tn fn inst s hs h ==>
       vs0 = vs /\ ctx = C' ==> H stk PG G tn fn inst s hs h` suffices_by
    (disch_then (qspecl_then [`vs`, `C'`] mp_tac) >> simp[]) >>
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >- suspend "return"
QED

val dse_hist_induct_tac =
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS)

val dse_hist_unfold_tac =
  qpat_assum `Abbrev (H = _)`
    (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th] >> BETA_TAC)

val dse_hist_pair_tac =
  FIRST [
    rename1 `frame_history vs C' (g::stk') PG G tg fn' j t (caller_h'::target_hs) h'`,
    rename1 `frame_history vs C' stk' PG G tg fn' j t hs' h'`] >>
  qpat_x_assum `vs = vs /\ C' = C' ==> H _ _ _ _ _ _ _ _ _`
    (mp_tac o SIMP_RULE bool_ss []) >>
  dse_hist_unfold_tac >> BETA_TAC

val dse_hist_step_tac = dse_hist_induct_tac >> dse_hist_pair_tac

val dse_hist_source_tac =
  rpt strip_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  rename1 `taint_agree _ D Fr tn s t` >>
  rename1 `dse_free_fresh fn (ids fn) h s P Fr` >>
  `taint_below_free Fr tg tn` by simp[] >>
  qpat_assum `frame_history vs C stk PG G tn fn inst s hs h` (fn th =>
    assume_tac (MATCH_MP frame_history_active th) >>
    strip_assume_tac (MATCH_MP (SPEC_ALL frame_reachable_functions_member)
      (MATCH_MP frame_history_erasure th))) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> wf_function f /\ _` (drule_then strip_assume_tac) >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     qpat_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
     `!i. MEM i (fn_insts fn) /\ i.inst_id IN ids fn /\
           is_memory_def_opcode AddrSp_Memory i.inst_opcode ==> effects_in_space AddrSp_Memory i` by
       (rpt strip_tac >> res_tac) >>
     mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`]
       (INST [mk_var ("ids", Parse.Type `:num set`) |->
          ``ids (fn:ir_function) : num set``] dse_pair_decode_stop)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  `taint_ok fn tn inst s` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
     fs[ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[])

val dse_hist_window_control_tac =
  qpat_assum `frame_history vs C' _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP (CONV_RULE (REWR_CONV (GSYM AND_IMP_INTRO))
      (SPEC_ALL dse_hist_prior_stop))) >>
  impl_tac >- (FIRST [
    disj1_tac >> first_assum ACCEPT_TAC,
    disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `k` >> simp[]]) >>
  strip_tac >> fs[]

val dse_hist_advance_tac =
  disj1_tac >> qexists_tac `k` >> simp[EL_APPEND1]

Resume dse_hist_walk[entry]:
  dse_hist_induct_tac >>
  rename1 `lookup_function name C'.ctx_functions = SOME fn'` >>
  rename1 `fn_entry_label fn' = SOME lbl` >>
  rename1 `active_inst fn' j t` >>
  `?fn. lookup_function name C.ctx_functions = SOME fn /\
        fn' = dse_single_pass (ids fn) AddrSp_Memory fn` by
    (qpat_x_assum `lookup_function name C'.ctx_functions = _` mp_tac >>
     simp[lookup_function_map, dse_single_pass_def, function_map_transform_def, AllCaseEqs()] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_label fn = SOME lbl /\ C.ctx_entry = SOME name` by
    (conj_tac
     >- (qpat_x_assum `fn_entry_label fn' = _` mp_tac >>
         Cases_on `fn.fn_blocks` >>
         simp[fn_entry_label_def, entry_block_def, dse_single_pass_def,
              function_map_transform_def, block_map_transform_def]) >>
     qpat_assum `C'.ctx_entry = _` mp_tac >>
     qpat_assum `C' = _` (pure_once_rewrite_tac o single) >> simp[]) >>
  `enters_block fn s0 t` by
    (qpat_assum `enters_block fn' s0 t` mp_tac >>
     qpat_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
     PURE_REWRITE_TAC [enters_block_def, lookup_block_dse_single_pass] >>
     Cases_on `lookup_block s0.vs_current_bb fn.fn_blocks` >>
     fs[block_map_transform_def, eval_phis_dse, phi_prefix_length_dse]) >>
  `?inst. active_inst fn inst t /\ j = dse_inst (ids fn) AddrSp_Memory inst` by
    (irule dse_active_inst_pullback >> qexists_tac `t` >> fs[]) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`s` |-> `t`] dse_pair_context_entry) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `s0`]]) >>
  strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C [] [] FEMPTY entry_taint fn inst t` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`,
      `vs`, `C`, `name`, `fn`, `lbl`, `inst`, `t`] frame_reachable_while_entry) >>
     simp[Abbr `s0`]) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C' [] [] FEMPTY entry_taint fn' j t` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`,
      `vs`, `C'`, `name`, `fn'`, `lbl`, `j`, `t`] frame_reachable_while_entry) >>
     simp[Abbr `s0`]) >>
  dse_hist_unfold_tac >> disj2_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`[]`, `entry_taint`, `fn`, `inst`, `t`, `[]`, `[(inst,t)]`, `[]`, `{}`] >>
  simp[o2DseStaleTheory.dse_stale_vars_def, o2DseStaleTheory.dse_stale_observe_def,
       frame_prov_observe_def]
QED

Resume dse_hist_walk[next]:
  dse_hist_step_tac >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))
  >- dse_hist_advance_tac >>
  Cases_on `decode_stop G tg fn' t`
  >- (qpat_assum `frame_history vs C' _ _ _ _ _ _ _ _ h'`
        (strip_assume_tac o MATCH_MP frame_history_current_endpoint) >>
      disj1_tac >> qexists_tac `PRE (LENGTH h')` >>
      `PRE (LENGTH h') < LENGTH h'` by (Cases_on `h'` >> fs[]) >>
      `EL (PRE (LENGTH h')) h' = (j,t)` by metis_tac[LAST_EL] >>
      gvs[EL_APPEND1, decode_stop_def] >> decide_tac) >>
  dse_hist_source_tac >>
  rename1 `step_inst fuel C' j t = OK post` >>
  rename1 `active_inst fn' j1 (post with vs_inst_idx := SUC t.vs_inst_idx)` >>
  disj2_tac >>
  conj_tac
  >- (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
      simp[] >> metis_tac[]) >>
  `step_inst_base j t = OK post` by
    (qpat_x_assum `step_inst fuel C' j t = OK post` mp_tac >>
     qpat_assum `j.inst_opcode <> INVOKE` (fn th =>
       PURE_REWRITE_TAC [MATCH_MP
         (Q.SPECL [`fuel`, `C'`, `j`, `t`] step_inst_non_invoke) th]) >>
     simp_tac bool_ss []) >>
  `MEM inst (fn_insts fn) /\ inst_wf inst` by
    (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[EL_MEM, MEM_fn_insts]) >>
  `inst.inst_opcode <> DLOAD` by fs[EVERY_MEM] >>
  qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
  qabbrev_tac `dead_ids = ids fn` >>
  qabbrev_tac `t1 = post with vs_inst_idx := SUC t.vs_inst_idx` >>
  Cases_on `inst.inst_id IN dead_ids`
  >- suspend "deleted" >>
  `j = inst` by simp[dse_inst_def] >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`j` |-> `j1`, `t'` |-> `post`] dse_pair_kept_pullback) >>
  impl_tac >- simp[Abbr `t1`, Abbr `dead_ids`] >>
  strip_tac >>
  rename1 `step_inst_base inst s = OK s'` >>
  rename1 `active_inst fn inst1 s1` >>
  `step_prov PG G inst post = step_prov PG G inst s'` by
    (`frame_history vs C' stk' PG (step_prov PG G inst post) (step_taint inst t post tg)
        (dse_single_pass dead_ids AddrSp_Memory fn) j1 t1 hs' (h' ++ [(j1,t1)])` by
       (simp[Abbr `t1`] >> irule frame_history_next >> simp[] >> metis_tac[]) >>
     imp_res_tac frame_history_provenance_replay >> gvs[]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn) fn inst1 s1` by
    (qpat_assum `s1 = _` SUBST_ALL_TAC >>
     irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     simp[] >> qexists_tac `0` >>
     fs[step_inst_non_invoke]) >>
  `dse_stale_vars (dse_single_pass dead_ids AddrSp_Memory fn) PG (h' ++ [(j1,t1)]) =
    dse_stale_vars fn PG (h ++ [(inst1,s1)])` by
    (imp_res_tac o2DseStaleTheory.dse_stale_vars_append >>
     `s.vs_initial_fmp = t.vs_initial_fmp /\ s.vs_fmp = t.vs_fmp` by
       (qpat_assum `taint_agree _ D Fr tn s t` (mp_tac o MATCH_MP taint_agree_frame) >>
        simp[venom_state_component_equality]) >>
     fs[dse_stale_kept_step]) >>
  qexistsl_tac [`stk`, `step_taint inst s s' tn`, `fn`, `inst1`, `s1`, `hs`,
                `h ++ [(inst1,s1)]`, `P'`, `Fr'`] >>
  gvs[Abbr `t1`, Abbr `dead_ids`]
QED

Resume dse_hist_walk[deleted]:
  `is_memory_def_opcode AddrSp_Memory inst.inst_opcode /\
    effects_in_space AddrSp_Memory inst` by
    (qpat_assum `!f i. _ ==> is_memory_def_opcode _ _ /\ _`
       (qspecl_then [`fn`, `inst`] mp_tac) >> fs[Abbr `dead_ids`]) >>
  `j = mk_nop_inst inst` by simp[dse_inst_def] >>
  `post = t` by fs[step_inst_base_opcode_eqs, passSharedDefsTheory.mk_nop_inst_def] >>
  qpat_x_assum `post = t` SUBST_ALL_TAC >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn` |-> `fn`, `inst` |-> `inst`, `s` |-> `s`]
      lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `MEM bb fn.fn_blocks /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM]) >>
  `inst.inst_id IN ids fn` by fs[Abbr `dead_ids`] >>
  qpat_assum `!f b idx i. _ ==> _` (qspecl_then [`fn`, `bb`, `s.vs_inst_idx`, `inst`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 kall_tac
    (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory` >>
  mp_tac (Q.INST [`ids` |-> `dead_ids`, `j` |-> `j1`]
    dse_pair_skipped_pullback) >>
  impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       gvs[Abbr `t1`, Abbr `dead_ids`, Abbr `loc`, Abbr `bp`, dse_inst_def]]) >>
  disch_then (qx_choosel_then [`a`, `n`, `P'`, `Fr'`, `s'`, `s1`, `inst1`] strip_assume_tac) >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    step_prov PG G inst s' = G` by
    (drule_all_then strip_assume_tac is_memory_def_opcode_memory_effects_in_space >>
     fs[inst_wf_def, is_terminator_def, step_prov_def, out_prov_def, set_prov_def, DRESTRICT_UNIV]) >>
  `step_taint j t t tg = tg` by
    (mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`,
       `Fr'` |-> `(Fr UNION range_bytes (step_writes inst s s')) DIFF (step_taint inst s s' tn).t_mem`]
       dse_pair_skipped_store_agreement) >> simp[]) >>
  `step_prov PG G j t = G` by
    (qpat_assum `j = mk_nop_inst inst` (pure_once_rewrite_tac o single) >>
     simp[passSharedDefsTheory.mk_nop_inst_def, step_prov_def, out_prov_def,
          set_prov_def, DRESTRICT_UNIV]) >>
  `dse_stale_vars (dse_single_pass dead_ids AddrSp_Memory fn) PG (h' ++ [(j1,t1)]) =
    dse_stale_vars fn PG (h ++ [(inst1,s1)])` by
    (imp_res_tac o2DseStaleTheory.dse_stale_vars_append >>
     fs[dse_inst_def, dse_stale_deleted_step]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG (step_prov PG G inst s') (step_taint inst s s' tn) fn inst1 s1` by
    (qpat_assum `s1 = _` SUBST_ALL_TAC >>
     irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     simp[] >> qexists_tac `0` >>
     fs[step_inst_non_invoke]) >>
  qexistsl_tac [`stk`, `step_taint inst s s' tn`, `fn`, `inst1`, `s1`, `hs`,
                `h ++ [(inst1,s1)]`, `P'`, `Fr'`] >>
  simp[] >> gvs[Abbr `t1`, Abbr `dead_ids`, Abbr `bp`, Abbr `loc`]
QED

Resume dse_hist_walk[block]:
  dse_hist_step_tac >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))
  >- dse_hist_window_control_tac >>
  Cases_on `decode_stop G tg fn' t` >- dse_hist_window_control_tac >>
  dse_hist_source_tac >>
  `is_terminator inst.inst_opcode` by fs[dse_inst_is_terminator] >>
  `j = inst /\ inst.inst_opcode <> INVOKE` by
    (`~is_memory_def_opcode AddrSp_Memory inst.inst_opcode` by
       (strip_tac >> drule memory_def_opcode_not_terminator >> simp[]) >>
     simp[dse_inst_def] >> strip_tac >> fs[is_terminator_def]) >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >>
  rename1 `step_inst fuel C' inst t = OK tpost` >>
  rename1 `enters_block fn' tpost t1` >>
  rename1 `active_inst fn' j1 t1` >>
  `step_inst_base inst t = OK tpost` by fs[step_inst_non_invoke] >>
  `inst_wf inst` by (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
  disj2_tac >>
  conj_tac >- (irule frame_reachable_while_block >> simp[] >> metis_tac[]) >>
  qpat_x_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac dse_pair_block_pullback >>
  rename1 `step_inst_base inst s = OK s'` >>
  rename1 `enters_block fn s' s1` >>
  rename1 `active_inst fn inst1 s1` >>
  `entry_prov (dse_single_pass (ids fn) AddrSp_Memory fn) tpost G = entry_prov fn s' G` by
    (`frame_history vs C' stk' PG
        (entry_prov (dse_single_pass (ids fn) AddrSp_Memory fn) tpost G)
        (entry_taint_vars (dse_single_pass (ids fn) AddrSp_Memory fn) tpost tg)
        (dse_single_pass (ids fn) AddrSp_Memory fn) j1 t1 hs' (h' ++ [(j1,t1)])` by
       (irule frame_history_block >> simp[] >> metis_tac[]) >>
     imp_res_tac frame_history_provenance_replay >> gvs[]) >>
  `s1.vs_current_bb = t1.vs_current_bb /\ s1.vs_prev_bb = t1.vs_prev_bb` by
    (qpat_assum `taint_agree _ D Fr _ s1 t1` (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality]) >>
  `dse_stale_vars (dse_single_pass (ids fn) AddrSp_Memory fn) PG (h' ++ [(j1,t1)]) =
    dse_stale_vars fn PG (h ++ [(inst1,s1)])` by
    (imp_res_tac o2DseStaleTheory.dse_stale_vars_append >>
     Cases_on `lookup_block t1.vs_current_bb fn.fn_blocks` >>
     fs[lookup_block_dse_single_pass, block_map_transform_def, dse_stale_phis_mapped]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG (entry_prov fn s' G) (entry_taint_vars fn s' tn) fn inst1 s1` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `stk`, `PG`,
       `G`, `tn`, `fn`, `inst`, `inst1`, `s`, `s'`, `s1`, `0`] frame_reachable_while_block) >>
     simp[step_inst_non_invoke]) >>
  qexistsl_tac [`stk`, `entry_taint_vars fn s' tn`, `fn`, `inst1`, `s1`, `hs`,
                `h ++ [(inst1,s1)]`, `P`, `Fr`] >> fs[]
QED

Resume dse_hist_walk[call]:
  dse_hist_induct_tac >>
  rename1 `lookup_function name C'.ctx_functions = SOME callee'` >>
  rename1 `setup_callee callee' args _ = SOME ct` >>
  dse_hist_pair_tac >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))
  >- dse_hist_window_control_tac >>
  Cases_on `decode_stop G tg fn' t` >- dse_hist_window_control_tac >>
  dse_hist_source_tac >>
  `inst.inst_id NOTIN ids fn /\ inst.inst_opcode = INVOKE /\ j = inst` by
    (qpat_assum `j = dse_inst _ _ _` SUBST_ALL_TAC >>
     Cases_on `inst.inst_id IN ids fn` >>
     Cases_on `is_memory_def_opcode AddrSp_Memory inst.inst_opcode` >>
     gvs[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def,
         is_memory_def_opcode_def, venomEffectsTheory.write_effects_def,
         venomEffectsTheory.all_effects_def, is_terminator_def]) >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >>
  disj2_tac >>
  conj_tac >-
    (qpat_assum `C' = _` SUBST_ALL_TAC >>
     qpat_assum `fn' = dse_single_pass _ _ _` SUBST_ALL_TAC >>
     irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >>
     qpat_assum `lookup_function _ _ = SOME callee'` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  `bp_get_read_location (dfg_build_function fn)
     (bp_analyze (cfg_analyze fn) fn) inst AddrSp_Memory = ml_undefined` by
    simp[bp_get_read_location_def, is_raw_fmp_opcode_def] >>
  drule_all_then strip_assume_tac
    (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`]
      (Q.INST_TYPE [`:'a` |-> `:dead`, `:'b` |-> `:venom_state`] dse_pair_barrier_empty)) >>
  qpat_x_assum `Fr = {}` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac dse_call_entry_pullback >>
  rename1 `setup_callee callee' args t = SOME ct` >>
  rename1 `setup_callee callee args s = SOME cs` >>
  rename1 `active_inst callee i cs` >>
  rename1 `decode_invoke inst = SOME (name,ops)` >>
  `callee'.fn_blocks <> [] /\
    (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (Cases_on `callee.fn_blocks` >>
     gvs[setup_callee_def, dse_single_pass_def, function_map_transform_def,
         block_map_transform_label]) >>
  drule_all_then strip_assume_tac (Q.INST [`fn'` |-> `callee' : ir_function`]
    taint_agree_setup_callee) >>
  qexistsl_tac [
    `<|cf_fn := fn; cf_inst := inst; cf_state := s; cf_params := PG;
       cf_prov := G; cf_tvar := tn.t_var|> :: stk`,
    `tn with t_var := FEMPTY`, `callee`, `i`, `cs`, `h::hs`, `[(i,cs)]`, `[]`, `{}`] >>
  gvs[dse_pending_hist_def, dse_free_fresh_def, op_taint_def,
      o2DseStaleTheory.dse_stale_vars_def, o2DseStaleTheory.dse_stale_observe_def,
      frame_prov_observe_def] >>
  rpt conj_tac
  >- (irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> simp[] >> metis_tac[])
  >- (irule frame_history_call >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`tn`, `tg`] >> simp[]
QED

Resume dse_hist_walk[return]:
  dse_hist_step_tac >>
  rename1 `step_inst fuel C' j t = IntRet ret t_end` >>
  `MEM j.inst_opcode [RET; RETFMP; DRET]` by
    drule_then ACCEPT_TAC o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >>
  `is_terminator j.inst_opcode` by fs[is_terminator_def] >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))
  >- dse_hist_window_control_tac >>
  Cases_on `decode_stop G tg fn' t` >- dse_hist_window_control_tac >>
  dse_hist_source_tac >>
  `is_terminator inst.inst_opcode` by fs[dse_inst_is_terminator] >>
  `MEM inst (fn_insts fn)` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `inst.inst_id NOTIN ids fn /\ j = inst` by
    (conj_tac
     >- (strip_tac >> res_tac >> fs[is_memory_def_opcode_def]) >>
     fs[dse_inst_def, is_memory_def_opcode_def]) >>
  qpat_x_assum `j = inst` SUBST_ALL_TAC >>
  `inst.inst_opcode = RET` by
    (qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
       (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
     qpat_x_assum `EVERY (\fn. o2_ptr_ok _ fn /\ _) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [EVERY_MEM]) >> simp[] >>
     strip_tac >> fs[o2_ptr_ok_def] >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` (mp_tac o Q.SPEC `inst`) >>
     simp[] >> strip_tac >> gvs[]) >>
  `step_inst_base inst t = IntRet ret t_end` by fs[step_inst_non_invoke] >>
  disj2_tac >>
  conj_tac >- (irule frame_reachable_while_ret >> simp[] >> metis_tac[]) >>
  Cases_on `stk` >> fs[] >>
  rename1 `frame_history vs C (f::rest) PG G tn fn inst s hs h` >>
  `LENGTH hs = LENGTH (f::rest)` by metis_tac[frame_history_stack_length] >>
  Cases_on `hs` >> fs[] >>
  rename1 `frame_history vs C (f::rest) PG G tn fn inst s (caller_h::source_hs) h` >>
  rename1 `bind_outputs f.cf_inst.inst_outputs _ _ = SOME resumed_t` >>
  rename1 `active_inst _ j1 (resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx)` >>
  qabbrev_tac `t1 = resumed_t with vs_inst_idx := SUC g.cf_state.vs_inst_idx` >>
  mp_tac (Q.INST [`caller_ids` |-> `ids f.cf_fn`, `j` |-> `j1`,
    `t_end` |-> `t_end`, `hs` |-> `source_hs`, `hs'` |-> `target_hs`,
    `stk` |-> `rest`, `bp` |-> `bp_analyze (cfg_analyze fn) fn`,
    `caller_bp` |-> `bp_analyze (cfg_analyze f.cf_fn) f.cf_fn`]
    (INST [mk_var ("ids", Parse.Type `:num set`) |-> ``ids (fn:ir_function):num set``]
      dse_pair_ret_pullback)) >>
  impl_tac >- (rpt conj_tac >> gvs[Abbr `t1`]) >>
  strip_tac >>
  rename1 `active_inst f.cf_fn inst1 s1` >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C rest f.cf_params G1 tn1 f.cf_fn inst1 s1` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn inst s. ~decode_stop G tn fn s`, `vs`, `C`, `f`, `rest`,
       `PG`, `G`, `tn`, `fn`, `inst`, `s`, `ret`, `s_end`, `resumed`, `inst1`, `0`]
       frame_reachable_while_ret) >> gvs[step_inst_non_invoke]) >>
  `dse_stale_vars g.cf_fn g.cf_params (caller_h' ++ [(j1,t1)]) =
    dse_stale_vars f.cf_fn f.cf_params (caller_h ++ [(inst1,s1)])` by
    (imp_res_tac o2DseStaleTheory.dse_stale_vars_resume >> gvs[]) >>
  qexistsl_tac [`rest`, `tn1`, `f.cf_fn`, `inst1`, `s1`, `source_hs`,
                `caller_h ++ [(inst1,s1)]`, `[]`, `{}`] >>
  gvs[Abbr `t1`]
QED

Finalise dse_hist_walk

Theorem dse_round_hist_pulls_back:
  ^dse_round_hist_premises ==>
  hist_pulls_back vs vs C C' (^dse_round_hist_boundary)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac dse_hist_walk >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [hist_pulls_back_def] >>
  disch_then (fn walk =>
    rpt gen_tac >> strip_tac >>
    rename1 `frame_history vs C' stk' PG G tg fn' j t hs' h'` >>
    mp_tac (Q.SPECL [`stk'`, `PG`, `G`, `tg`, `fn'`, `j`, `t`, `hs'`, `h'`] walk)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  BETA_TAC >>
  RULE_ASSUM_TAC BETA_RULE >>
  dse_hist_shapes_tac >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))
  >- (disj1_tac >> gen_tac >> irule dse_stale_access_ok_window >>
      drule_all_then ACCEPT_TAC dse_history_window_opcode) >>
  disj2_tac >>
  rename1 `frame_history vs C stk PG G tn fn inst s hs h` >>
  qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `hs`, `h`] >>
  qpat_assum `fn' = dse_single_pass _ _ fn` SUBST_ALL_TAC >>
  simp[] >>
  Cases_on `inst.inst_id IN ids fn /\ is_memory_def_opcode AddrSp_Memory inst.inst_opcode` >>
  fs[dse_inst_def]
QED

Theorem dse_round_stale_boundary_ok:
  stale_boundary_ok (^dse_round_hist_boundary)
Proof
  simp[stale_boundary_ok_def] >> rpt gen_tac >> strip_tac
  >- gvs[o2DseStaleTheory.dse_stale_access_ok_def,
         passSharedDefsTheory.mk_nop_inst_def, mem_read_ops_def, mem_write_ops_def] >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  qpat_assum `dse_stale_vars fn' PG' h' = _` (once_rewrite_tac o single) >>
  qpat_x_assum `dse_stale_access_ok _ i s` mp_tac >>
  simp[o2DseStaleTheory.dse_stale_access_ok_def]
QED

Theorem dse_round_setfmp_boundary:
  ptr_run_ok F lo C vs /\ R = taint_agree (ctx_has_dalloca C) /\
  B = (^dse_round_boundary) vs C C' ids R D ==>
  setfmp_boundary_ok vs C C' B
Proof
  strip_tac >> qpat_x_assum `R = _` SUBST_ALL_TAC >>
  qpat_x_assum `B = _` SUBST_ALL_TAC >>
  simp[setfmp_boundary_ok_def] >> rpt gen_tac >> strip_tac >>
  `dse_inst (ids fn) AddrSp_Memory i = i` by
    (qpat_x_assum `(dse_inst _ _ _).inst_opcode = SETFMP` mp_tac >>
     Cases_on `i.inst_id IN ids fn /\ is_memory_def_opcode AddrSp_Memory i.inst_opcode` >>
     simp[dse_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
  fs[] >>
  `taint_ok fn tn i s` by
    (qpat_assum `ptr_run_ok F lo C vs`
       (mp_tac o Q.SPECL [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] o
        CONJUNCT2 o REWRITE_RULE [ptr_run_ok_def]) >>
     simp[ptr_state_ok_def]) >>
  simp[] >>
  `?op w. i.inst_operands = [op] /\ i.inst_outputs = [] /\
          eval_operand op t = SOME w /\ t2 = t with vs_fmp := w` by
    (qpat_x_assum `step_inst fuel C' i t = OK t2` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
     strip_tac >> qexistsl_tac [`op`, `value`] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `op_taint tn op = {}` by
    (mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `s`]
       (Q.INST_TYPE [`:'a` |-> `:ir_function`] taint_ok_operand_exclusion)) >> simp[]) >>
  `eval_operand op s = SOME w` by metis_tac[taint_agree_operand_clean] >>
  qexistsl_tac [`0`, `s with vs_fmp := w`] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs]
QED

Theorem dse_one_round_stale_carry:
  ^dse_one_round_stale_carry_statement
Proof
  strip_tac >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs`
    (strip_assume_tac o REWRITE_RULE [ptr_discipline_of_run_ok]) >>
  qabbrev_tac `B = (^dse_round_boundary) vs C C' ids (taint_agree (ctx_has_dalloca C)) D` >>
  mp_tac (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`] dse_one_round) >>
  impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `B`]]) >>
  strip_tac >>
  `boundary_run_ok F lo vs C B` by
    (qpat_x_assum `!lo. ptr_discipline_of F o2_ptr_ok lo C vs ==> _` irule >>
     FIRST_ASSUM ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac dse_round_hist_pulls_back >>
      impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      strip_tac >> assume_tac dse_round_stale_boundary_ok >>
      drule_all driver_stale_run_carry >> disch_then ACCEPT_TAC) >>
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `taint_agree (ctx_has_dalloca C)`] dse_round_setfmp_boundary) >>
  impl_tac >- (rpt conj_tac >> FIRST [FIRST_ASSUM ACCEPT_TAC, simp[Abbr `B`]]) >>
  strip_tac >>
  drule_all driver_setfmp_run_carry >> disch_then ACCEPT_TAC
QED

Theorem dse_pair_kept_base_empty_allocas:
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ vs.vs_allocas = FEMPTY /\
    src_inv_of F o2_ptr_ok D C vs /\ dead_wf D /\
    inst.inst_opcode <> INVOKE /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    dse_reads_none Fr inst s /\ step_inst_base inst s = r /\ terminates r ==>
    (!s'. r = OK s' ==>
          ?t'. step_inst_base inst t = OK t' /\
               taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s s' tn) s' t') /\
    (!ret s'. r = IntRet ret s' ==>
          ?t'. step_inst_base inst t = IntRet ret t' /\
               taint_agree (ctx_has_dalloca C) D Fr tn s' t') /\
    (!s'. r = Halt s' ==>
          ?t'. step_inst_base inst t = Halt t' /\
               dead_result_rel D (Halt s') (Halt t')) /\
    (!a s'. r = Abort a s' ==>
          ?t'. step_inst_base inst t = Abort a t')
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `active_inst fn inst s` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  `wf_function fn /\ fn_inst_wf fn` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,
       o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
  fs[src_inv_of_def] >>
  `taintAgreeReadWindow$ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def] >> metis_tac[]) >>
  `taint_agree_ptr_policy o2_ptr_ok` by
    (rw[taintAgreeReadWindowTheory.taint_agree_ptr_policy_def] >>
     fs[o2_ptr_ok_def] >> metis_tac[]) >>
  irule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`] taint_agree_step_base) >>
  simp[] >>
  conj_tac >- metis_tac[ADD_COMM] >>
  qexistsl_tac [`G`, `o2_ptr_ok`, `PG`, `fn`, `lo`, `stk`, `vs`] >>
  asm_rewrite_tac[]
QED

Theorem dse_single_pass_taint_projected:
  taint_within F D C vs /\ dead_wf D /\
  (!fn t. (project fn t).vs_requests = t.vs_requests /\
          (project fn t).vs_call_ctx = t.vs_call_ctx /\
          (project fn t).vs_accounts = t.vs_accounts /\
          (project fn t).vs_transient = t.vs_transient /\
          (project fn t).vs_immutables = t.vs_immutables /\
          (project fn t).vs_returndata = t.vs_returndata) /\
  (!stk' PG' G' tg fn' j t te.
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs C' stk' PG' G' tg fn' j t /\
     ~decode_stop G' tg fn' t /\ j.inst_opcode <> INVOKE /\
     step_inst_base j t = OK te /\ LENGTH t.vs_requests < LENGTH te.vs_requests ==>
     ?stk PG G tn fn i s se X X' tn'.
       frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
       i.inst_opcode <> INVOKE /\ step_inst_base i s = OK se /\
       taint_agree (ctx_has_dalloca C) D X tn s (project fn t) /\
       taint_agree (ctx_has_dalloca C) D X' tn' se (project fn te) /\
       tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans) /\
  (!stk' PG' G' tg fn' j t te.
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs C' stk' PG' G' tg fn' j t /\
     ~decode_stop G' tg fn' t /\ step_inst_base j t = Halt te ==>
     ?stk PG G tn fn i s se.
       frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
       i.inst_opcode <> INVOKE /\ step_inst_base i s = Halt se /\
       se.vs_call_ctx = (project fn te).vs_call_ctx /\
       dead_result_rel D (Halt se) (Halt (project fn te)) /\
       (step_taint j t te tg).t_stor SUBSET (step_taint i s se tn).t_stor /\
       (step_taint j t te tg).t_trans SUBSET (step_taint i s se tn).t_trans /\
       (step_taint j t te tg).t_imm SUBSET (step_taint i s se tn).t_imm /\
       ret_taint tg j t SUBSET ret_taint tn i s) ==>
  taint_within F D C' vs
Proof
  strip_tac >> irule (Q.INST [`C` |-> `C'`] dse_taint_within_after_decode) >>
  conj_tac >> rpt gen_tac >> strip_tac
  >- (rename1 `step_inst_base _ target = OK target_after` >>
      qpat_assum `!stk' PG' G' tg fn' j t te. _ ==> ?stk PG G tn fn i s se X X' tn'. _`
        drule_all >> strip_tac >>
      rename1 `taint_agree _ _ _ _ _ (project source_fn target)` >>
      `LENGTH (project source_fn target).vs_requests <
       LENGTH (project source_fn target_after).vs_requests` by simp[] >>
      drule_all_then mp_tac dse_pair_request_taint >> simp[]) >>
  qpat_assum `!stk' PG' G' tg fn' j t te. _ ==> ?stk PG G tn fn i s se. _`
    drule_all >> strip_tac >>
  drule_all_then assume_tac taint_agree_final_taint >>
  qpat_assum `taint_within F D C vs`
    (drule_then strip_assume_tac o CONJUNCT2 o REWRITE_RULE [taint_within_def]) >>
  fs[dead_result_rel_def, dead_wf_def, accounts_agree_except_def, transient_agree_except_def] >>
  metis_tac[SUBSET_TRANS]
QED
