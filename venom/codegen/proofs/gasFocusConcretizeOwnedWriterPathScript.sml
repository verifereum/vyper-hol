Theory gasFocusConcretizeOwnedWriterPath
Ancestors
  o2ConcretizeSharedPilotScratch
  o1SafeUptoOf
  concretizePtrRow
  o2PassContract[qualified]
  concretizeAnalysisMetadataSchedule[qualified]
  concretizePtrStagePlacements concretizePtrDemandWriteExclusion concretizePtrOwnerDemand[qualified]
  concretizePtrImportOrigins concretizePtrPairedFields
  o1PassContract venomWf venomInst concretizeMemLocDefs
  venomPassDispatcher
  gasFocusConcretizeEndpointCut gasFocusChronologicalCut
  concretizePtrPlacementBounds memLocDefs dfgDefs
  concretizeAnalysisLivenessTransfer staticLayoutAllocatorProofs
  concretizePtrOwnedReadAudit concretizePtrPairedPrefix concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrChronologicalHistory
  concretizePtrHistoricalWriteExclusion concretizePtrOperationalOpcodes
  gasFocusConcretizeHistoricalCut concretizePtrPrefixLedger
  gasFocusConcretizeWriterSeed gasFocusConcretizeOwnedSeed concretizePtrOwnedActualInitializer
  rich_list
  concretizePtrStageReserved concretizePtrStageBounds
  concretizePtrChronologicalDemand
  ptrDiscipline
  concretizePtrOwnerPath concretizePtrAllocationOwnership
  ptrDisciplineEmptyTaint
  concretizePtrRevertHistory
  concretizePtrEventEmbedding concretizePtrActiveWriteOwner concretizePtrSourceOwnership
  concretizePtrActivationBirths concretizePtrActivationChronology
  concretizePtrTokenInterval
  concretizeAnalysisSafeKill concretizeAnalysisSuccessfulWrites
  concretizeAnalysisTemporalDemand concretizePtrReadCoverage
  concretizePtrOwnerConflict concretizePtrHistoryCfg concretizeStageLookup
  concretizePtrAllocationSize concretizePtrExecutedCoverage staticLayoutAllocatorProofs
  concretizePtrCallSeparation concretizePtrTaggedCallLiveness concretizePtrLayoutOutput
  concretizePtrRetrospectiveLocal concretizePtrStackImports
  concretizePtrTaggedOrigins concretizePtrProductionCoverage
  concretizeAnalysisScanCoverage concretizeAnalysisBoundary concretizeAnalysisWriteSafety
  basePtrDefs staticLayoutDefs
  concretizePtrDallocaChronoJoint frameJointTrace frameJointTransition
  concretizePtrLifetime frameOriginHistory frameOriginReachable
  codegenRel unitTransformDefs
  o1LowerDloadPtrDiscipline list finite_map arithmetic words pred_set
  gasFocusConcretizeCutActualWrite

(* The allocation whose byte is read stays active from the actual source
   initializer through the endpoint, possibly in a suspended caller. *)
(* An active owner cannot be killed by a chronological edge that misses
   its protected byte. Only this edge's access fact is needed. *)
Theorem ptr_cut_active_owner_no_kill[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  callee_first names C.ctx_functions /\ ctx_inst_ids_distinct C /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  EVERY (fn_concretize_ptr_ok P) C.ctx_functions /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  ptr_chrono_history vs C h endpoint /\ SUC k < LENGTH h /\ a = EL k h /\
  view C' a.po_fn observed /\ access_ok lo a.po_prov a.po_fn a.po_inst a.po_state /\
  ~in_revert_forward a.po_fn a.po_state /\ FLOOKUP a.po_state.vs_allocas aid = SOME (b,sz) /\
  b <= x /\ x < b + sz /\ x NOTIN range_bytes (step_writes a.po_inst a.po_state (EL (SUC k) h).po_state) ==>
  ~ptr_ml_can_kill (Allocation aid)
    (ml_static_ptrs (dfg_build_function a.po_fn)
      (bp_analyze_fuel (concretize_memloc_fuel a.po_fn) (cfg_analyze a.po_fn) a.po_fn))
    (\p. if context_alloca_size a.po_fn (imported_mems_used observed.cu_context a.po_fn) p = 0
          then NONE else SOME (context_alloca_size a.po_fn (imported_mems_used observed.cu_context a.po_fn) p))
    a.po_inst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
  `k < LENGTH h` by decide_tac >>
  `ptr_chrono_history vs C (TAKE (SUC k) h) a` by
    (simp[] >> drule ptr_chrono_history_prefix >> simp[]) >>
  qpat_assum `ptr_chrono_history vs C (TAKE _ _) a`
    (mp_then Any strip_assume_tac ptr_dalloca_chrono_joint_lift) >>
  rename1 `a = ptr_dalloca_joint_observe q` >>
  drule joint_trace_reachable >> strip_tac >>
  `?oms om hs hist. joint_origin_history vs C a.po_stack a.po_params a.po_prov
    a.po_taint a.po_fn a.po_inst a.po_state oms om hs hist` by
    (qpat_x_assum `a = EL k h` kall_tac >> Cases_on `q` >>
     gvs[joint_config_reachable_def, ptr_dalloca_joint_observe_def, ptr_observe_def] >>
     goal_assum (drule_at Any)) >>
  `MEM a.po_fn C.ctx_functions` by
    (drule joint_origin_history_erasure >> strip_tac >>
     drule origin_frame_erasure >> strip_tac >> drule ptr_frame_context_membership >> simp[]) >>
  `all_reachable a.po_fn /\ pre_fmp_syntax_ok a.po_fn` by
    fs[EVERY_MEM] >>
  drule kill_has_variable_write >> strip_tac >>
  `?n. inst_write_size a.po_inst = SOME n` by metis_tac[ptr_ml_can_kill_def] >>
  `ptr_chrono_step C a (EL (SUC k) h)` by
    (qpat_assum `a = EL k h` SUBST1_TAC >>
     qpat_assum `ptr_chrono_history vs C h endpoint`
       (mp_then Any (qspec_then `k` mp_tac) ptr_chrono_history_adjacent) >> simp[]) >>
  drule_all ptr_chrono_ordinary_step_success >> strip_tac >>
  `x NOTIN range_bytes (step_writes a.po_inst a.po_state s')` by
    metis_tac[literal_write_step_ranges] >>
  qmatch_asmsub_abbrev_tac `ptr_ml_can_kill (Allocation aid) bp sizes a.po_inst` >>
  `bp = ml_static_ptrs (dfg_build_function a.po_fn)
    (bp_analyze_fuel (concretize_memloc_fuel a.po_fn) (cfg_analyze a.po_fn) a.po_fn)` by
    simp[Abbr `bp`] >>
  `sizes = (\p. if context_alloca_size a.po_fn (imported_mems_used observed.cu_context a.po_fn) p = 0
         then NONE else SOME (context_alloca_size a.po_fn (imported_mems_used observed.cu_context a.po_fn) p))` by
    simp[Abbr `sizes`] >>
  drule_all concretize_protected_cached_byte_no_kill_static >> simp[]
QED

Theorem ptr_cut_owner_interval_no_kill[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  callee_first names C.ctx_functions /\ ctx_inst_ids_distinct C /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\ gas_cut n vs endpoint.po_state /\
  ptr_chrono_history vs C h endpoint /\ i <= j /\ j < LENGTH h /\
  (ptr_owner_view d (EL i h)).cf_fn = fn /\
  view C' fn observed /\ b <= x /\ x < b + sz /\
  (!k. i <= k /\ k <= j ==> d <= LENGTH (EL k h).po_stack /\
    FLOOKUP (ptr_owner_view d (EL k h)).cf_state.vs_allocas aid = SOME (b,sz)) /\
  (!k. i <= k /\ k < j ==> ~in_revert_forward (EL k h).po_fn (EL k h).po_state /\
    x NOTIN range_bytes (step_writes (EL k h).po_inst (EL k h).po_state (EL (SUC k) h).po_state)) ==>
  !k. i <= k /\ k < j ==>
    ~ptr_ml_can_kill (Allocation aid)
      (ml_static_ptrs (dfg_build_function fn)
        (bp_analyze_fuel (concretize_memloc_fuel fn) (cfg_analyze fn) fn))
      (\p. if context_alloca_size fn (imported_mems_used observed.cu_context fn) p = 0
            then NONE else SOME (context_alloca_size fn (imported_mems_used observed.cu_context fn) p))
      (ptr_owner_view d (EL k h)).cf_inst
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gen_tac >> strip_tac >>
  `k < LENGTH h /\ SUC k < LENGTH h /\ k <= j` by decide_tac >>
  `d <= LENGTH (EL k h).po_stack /\
    FLOOKUP (ptr_owner_view d (EL k h)).cf_state.vs_allocas aid = SOME (b,sz)` by simp[] >>
  `ptr_observation_reachable vs C (EL k h)` by
    (drule ptr_chrono_history_reachable >> simp[EVERY_EL]) >>
  Cases_on `d < LENGTH (EL k h).po_stack`
  >- metis_tac[concretizePtrOwnerDemandTheory.ptr_suspended_owner_no_kill] >>
  `d = LENGTH (EL k h).po_stack` by decide_tac >>
  `(ptr_owner_view d (EL k h)).cf_fn = fn` by
    (`(ptr_owner_view d (EL i h)).cf_fn = (ptr_owner_view d (EL k h)).cf_fn`
       suffices_by metis_tac[] >>
     irule ptr_owner_view_interval_function >> simp[] >>
     qexistsl [`C`,`endpoint`,`vs`] >> simp[] >> rpt strip_tac >>
     `k' <= j` by decide_tac >> simp[]) >>
  `(EL k h).po_fn = fn /\
    FLOOKUP (EL k h).po_state.vs_allocas aid = SOME (b,sz)` by
    ((qpat_assum `d = LENGTH (EL k h).po_stack` (fn eq =>
       qpat_assum `(ptr_owner_view d (EL k h)).cf_fn = fn` mp_tac >>
       qpat_assum `FLOOKUP (ptr_owner_view d (EL k h)).cf_state.vs_allocas aid = _` mp_tac >>
       simp[eq,ptr_owner_view_def])) >> (gvs[ptr_owner_view_def])) >>
  `gas_cut n vs (EL k h).po_state` by
    (`EVERY (\a. gas_cut n vs a.po_state) h` by
       (irule ptr_chrono_history_cut >> metis_tac[]) >> fs[EVERY_EL]) >>
  Cases_on `mem_write_ops (EL k h).po_inst`
  >- simp[ptr_owner_view_def, ptr_ml_can_kill_def, inst_write_size_def] >>
  drule o2ConcretizeSharedPilotScratchTheory.ptr_discipline_upto_fn_ptr_ok_weak >> strip_tac >>
  `access_ok lo (EL k h).po_prov (EL k h).po_fn (EL k h).po_inst (EL k h).po_state` by
    (qpat_assum `ptr_observation_reachable vs C (EL k h)`
       (strip_assume_tac o REWRITE_RULE [ptr_observation_reachable_def]) >>
     `~MEM (EL k h).po_inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
      ~decodeAbortDefs$pure_decode_opcode (EL k h).po_inst.inst_opcode /\
      (EL k h).po_inst.inst_opcode <> ASSERT /\ (EL k h).po_inst.inst_opcode <> NOP` by
       (qpat_assum `mem_write_ops _ = SOME _` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        Cases_on `(EL k h).po_inst.inst_opcode` >>
        simp[memLocDefsTheory.mem_write_ops_def, MEM,
            decodeAbortDefsTheory.pure_decode_opcode_def,
            decodeAbortDefsTheory.operand_only_opcode_def]) >>
     drule_all (cj 1 o2ConcretizeSharedPilotScratchTheory.ptr_discipline_upto_nonwindow_weak) >> simp[]) >>
  simp[ptr_owner_view_def] >> metis_tac[ptr_cut_active_owner_no_kill]
QED

(* A clean demanded source byte cannot come from the fresh or initial
   boundary: it has an actual writer within the retained owner's lifetime. *)
Theorem focus_cut_owned_writer_path:
  ptr_paired_prefix R lp positions lo vs C C'
    h endpoint ht at done tokens registry births PT TG saved entries H calls ws /\
  i < LENGTH h /\ qi <= LENGTH done /\
  (qi = 0 \/ EL (qi-1) done < i) /\ i <= EL qi (done ++ [LENGTH h-1]) /\
  EL i H = (tsi,ri,bi,PTi,TGi,si,ei) /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY all_reachable C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  alloca_frontier_upto n C vs /\ fixed_region_reserved lo C /\
  ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\ gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  ~in_revert_forward (EL i h).po_fn (EL i h).po_state /\
  (EL i h).po_inst.inst_opcode <> ASSIGN /\
  d <= LENGTH (EL i h).po_stack /\ EL (LENGTH (EL i h).po_stack - d) tsi = token /\
  FLOOKUP TGi v = SOME (token,aid) /\ MEM (Var v) (EL i h).po_inst.inst_operands /\
  (inst_read_op (EL i h).po_inst = SOME (Var v) \/ (EL i h).po_inst.inst_opcode = INVOKE) /\
  FLOOKUP (ptr_owner_view d (EL i h)).cf_state.vs_allocas aid = SOME (b,sz) /\
  FLOOKUP positions (Allocation aid) = SOME (pa,sz) /\
  b <= x /\ x < b + sz /\ lo <= x /\ x < dyn_floor C vs /\
  x NOTIN (EL i h).po_taint.t_mem ==>
  ?w q reloc.
    q < qi /\ q < LENGTH done /\ EL q done = w /\ w < i /\
    MEM (w,q,reloc) ws /\ reloc x = pa + (x-b) /\
    ptr_ledger_write_pair C C' reloc (EL w h) (EL (SUC w) h)
      (EL q ht) (EL (SUC q) ht) /\
    x IN range_bytes (step_writes (EL w h).po_inst
      (EL w h).po_state (EL (SUC w) h).po_state) /\
    x NOTIN (EL (SUC w) h).po_taint.t_mem /\
    (!k. w <= k /\ k <= i ==> d <= LENGTH (EL k h).po_stack /\
      FLOOKUP (ptr_owner_view d (EL k h)).cf_state.vs_allocas aid = SOME (b,sz)) /\
    (!k. SUC w <= k /\ k < i ==>
      x NOTIN range_bytes (step_writes (EL k h).po_inst
        (EL k h).po_state (EL (SUC k) h).po_state)) /\
    (!k. SUC q <= k /\ k < qi ==>
      pa + (x-b) NOTIN range_bytes (step_writes (EL k ht).po_inst
        (EL k ht).po_state (EL (SUC k) ht).po_state))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_endpoint_cut_safety >> strip_tac >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  `ptr_chrono_history vs C (TAKE (SUC i) h) (EL i h)` by
    (drule ptr_chrono_history_prefix >> simp[]) >>
  `ptr_source_ownership vs C (TAKE (SUC i) h) (EL i h) tsi ri bi PTi TGi si` by
    (drule ptr_structural_transcript_ownership >>
     disch_then (qspec_then `i` mp_tac) >> simp[ptr_snapshot_ownership_def]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `LENGTH (TAKE (SUC i) h) = SUC i` by simp[LENGTH_TAKE] >>
  drule_all (Q.INST [`h` |-> `TAKE (SUC i) h`]
    (SPEC_ALL ptr_endpoint_owned_actual_initializer)) >>
  disch_then (qx_choose_then `w` (map_every assume_tac o CONJUNCTS)) >>
  `w < i /\ SUC w <= i /\ SUC w < LENGTH h` by decide_tac >>
  `x IN range_bytes (step_writes (EL w h).po_inst
      (EL w h).po_state (EL (SUC w) h).po_state) /\
   x NOTIN (EL (SUC w) h).po_taint.t_mem` by fs[EL_TAKE] >>
  `!k. SUC w <= k /\ k < i ==> x NOTIN range_bytes
    (step_writes (EL k h).po_inst (EL k h).po_state (EL (SUC k) h).po_state)` by
    ((gen_tac >> strip_tac >>
     `w < k /\ SUC k < SUC i /\ k < SUC i` by decide_tac >>
     qpat_assum `!k. w < k /\ SUC k < LENGTH (TAKE _ _) ==> _`
       (qspec_then `k` mp_tac) >> simp[EL_TAKE] >> (gvs[EL_TAKE]))) >>
  `!k. w <= k /\ k <= i ==> d <= LENGTH (EL k h).po_stack /\
      FLOOKUP (ptr_owner_view d (EL k h)).cf_state.vs_allocas aid = SOME (b,sz)` by
    (gen_tac >> strip_tac >> `k < SUC i` by decide_tac >>
     qpat_assum `!k. w <= k /\ k < LENGTH (TAKE _ _) ==> _`
       (qspec_then `k` mp_tac) >> gvs[listTheory.EL_TAKE]) >>
  drule_all (Q.INST [`h` |-> `TAKE (SUC i) h`]
    (SPEC_ALL ptr_chrono_ordinary_non_revert)) >>
  disch_then (mp_tac o REWRITE_RULE [EVERY_EL]) >>
  strip_tac >>
  `!k. k <= i ==> ~in_revert_forward (EL k h).po_fn (EL k h).po_state` by
    (gen_tac >> strip_tac >> `k < SUC i` by decide_tac >>
     qpat_assum `!k. k < LENGTH (TAKE _ _) ==> _`
       (qspec_then `k` mp_tac) >> gvs[listTheory.EL_TAKE]) >>
  `w < LENGTH h` by decide_tac >>
  `d <= LENGTH (EL w h).po_stack /\
   FLOOKUP (ptr_owner_view d (EL w h)).cf_state.vs_allocas aid = SOME (b,sz)` by simp[] >>
  `~in_revert_forward (EL w h).po_fn (EL w h).po_state` by simp[] >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule ptr_paired_memory_placements >> strip_tac >>
  qabbrev_tac `writer = EL w H` >> PairCases_on `writer` >>
  `!mems. ml_used_gen (Allocation aid)
    (bp_analyze_fuel (concretize_memloc_fuel (ptr_owner_view d (EL w h)).cf_fn)
      (cfg_analyze (ptr_owner_view d (EL w h)).cf_fn) (ptr_owner_view d (EL w h)).cf_fn)
    mems (ptr_owner_view d (EL w h)).cf_inst` by
    (gen_tac >> irule ptr_cut_actual_writer_seed >>
     (metis_tac[])) >>
  drule o2ConcretizeSharedPilotScratchTheory.ptr_discipline_upto_fn_ptr_ok_weak >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ EVERY fn_inst_wf C.ctx_functions` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C` mp_tac >>
     simp[NoAsms, o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
     disch_then (mp_tac o cj 3) >> metis_tac[]) >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    (qpat_assum `EVERY fn_inst_wf C.ctx_functions` mp_tac >>
     simp[NoAsms, EVERY_MEM, ptr_fn_inst_wf_flat]) >>
  `!mems. ml_read_gen (Allocation aid)
    (bp_analyze_fuel (concretize_memloc_fuel (ptr_owner_view d (EL i h)).cf_fn)
      (cfg_analyze (ptr_owner_view d (EL i h)).cf_fn) (ptr_owner_view d (EL i h)).cf_fn)
    mems (ptr_owner_view d (EL i h)).cf_inst` by
    (gen_tac >> irule ptr_source_owned_read_seed >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  suspend "interval"
QED

Resume focus_cut_owned_writer_path[interval]:
  `(ptr_owner_view d (EL w h)).cf_fn = (ptr_owner_view d (EL i h)).cf_fn` by
    (irule ptr_owner_view_interval_function >> simp[] >>
     qexistsl [`C`,`endpoint`,`vs`] >> simp[]) >>
  drule ptr_structural_trace_actual_writer_retained >>
  disch_then (qspecl_then [`w`,`x`] mp_tac) >> simp[] >> strip_tac >>
  `!j. j < LENGTH h ==> ptr_observation_reachable vs C (EL j h) /\
    gas_cut n vs (EL j h).po_state` by
    (qpat_assum `ptr_chrono_history vs C h endpoint`
       (mp_then Any strip_assume_tac ptr_chrono_history_reachable) >>
     `EVERY (\a. gas_cut n vs a.po_state) h` by
       (irule ptr_chrono_history_cut >> metis_tac[]) >>
     fs[EVERY_EL]) >>
  `(EL w h).po_inst.inst_opcode <> DRET /\
   dyn_floor C (EL w h).po_state = dyn_floor C vs` by
    (qpat_assum `!j. j < LENGTH h ==> _` (qspec_then `w` mp_tac) >>
     (impl_tac >- simp[]) >>
     pure_rewrite_tac[ptr_observation_reachable_def] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `frame_reachable F vs C (EL w h).po_stack _ _ _ _ _ _`
       (fn th => map_every (assume_tac o cj 1 o (fn lem => MATCH_MP lem th))
         [ptr_frame_operand_instructions, ptr_frame_context_membership,
          frame_reachable_initial_fmp]) >>
     simp[dyn_floor_def] >>
     `fn_concretize_ptr_ok P (EL w h).po_fn` by fs[EVERY_MEM] >>
     Cases_on `(EL w h).po_inst.inst_opcode = SETFMP` >> simp[] >>
     drule_all (cj 2 fn_concretize_ptr_ok_non_setfmp) >> simp[]) >>
  `~is_terminator (EL w h).po_inst.inst_opcode /\
   (EL w h).po_inst.inst_opcode <> INVOKE` by metis_tac[ptr_actual_write_ordinary] >>
  drule ptr_paired_prefix_writes >> strip_tac >>
  `range_bytes (step_writes (EL w h).po_inst (EL w h).po_state
    (EL (SUC w) h).po_state) <> {}` by metis_tac[NOT_IN_EMPTY] >>
  drule_all ptr_retained_ordinary_write_ledger >> strip_tac >>
  suspend "post_write"
QED

Resume focus_cut_owned_writer_path[post_write]:
  rename1 `ptr_ledger_write_pair C C' reloc _ _ _ _` >>
  drule_all ptr_retained_writer_caches >> strip_tac >>
  qpat_x_assum `EL (SUC w) H = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  `d <= LENGTH (EL (SUC w) h).po_stack /\
   FLOOKUP (ptr_owner_view d (EL (SUC w) h)).cf_state.vs_allocas aid = SOME (b,sz)` by simp[] >>
  `reloc x = pa + (x-b)` by
    (drule_at (Pat `ptr_paired_write_owner _ _ _ _ _ _`)
       ptr_paired_write_owner_relocation >>
     disch_then (irule_at (Pat `reloc _ = _`)) >> simp[] >>
     goal_assum (drule_at (Pat `ptr_birth_slices _ _ _`)) >>
     qexists `sz` >> qexistsl [`d`,`aid`] >> simp[]) >>
  drule ptr_structural_trace_target >> strip_tac >>
  drule ptr_structural_trace_embedding >> strip_tac >>
  `LENGTH ht = SUC (LENGTH done) /\
   !j k. j < k /\ k <= LENGTH done ==>
     EL j (done ++ [LENGTH h-1]) < EL k (done ++ [LENGTH h-1])` by
    gvs[ptr_event_embedding_def] >>
  `q < qi` by
    (spose_not_then assume_tac >>
     `qi <= q /\ qi < LENGTH done` by decide_tac >>
     Cases_on `qi = q` >- gvs[EL_APPEND_EQN] >>
     `qi < q /\ q <= LENGTH done` by decide_tac >>
     `i <= EL qi done` by gvs[EL_APPEND_EQN] >>
     `EL qi done < w` by
       (qpat_assum `!j k. j < k /\ k <= LENGTH done ==> _`
          (qspecl_then [`qi`,`q`] mp_tac) >> gvs[EL_APPEND_EQN]) >>
     decide_tac) >>
  `!j. j < qi ==> EL j done < i` by
    (gen_tac >> strip_tac >> `0 < qi /\ j <= qi-1 /\ qi-1 < LENGTH done` by decide_tac >>
     Cases_on `j = qi-1` >- gvs[] >>
     `j < qi-1 /\ j < LENGTH done /\ qi-1 <= LENGTH done` by decide_tac >>
     `EL j done < EL (qi-1) done` by
       (map_every (fn bound => qpat_assum bound mp_tac)
          [`j < qi-1`, `qi-1 <= LENGTH done`, `j < LENGTH done`,
           `qi-1 < LENGTH done`] >>
        qpat_assum `!j k. j < k /\ k <= LENGTH done ==> _`
          (qspecl_then [`j`,`qi-1`] mp_tac) >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[EL_APPEND_EQN]) >>
     `EL (qi-1) done < i` by gvs[] >> decide_tac) >>
  `!j. SUC q <= j /\ j < qi ==>
    pa + (x-b) NOTIN range_bytes (step_writes (EL j ht).po_inst
      (EL j ht).po_state (EL (SUC j) ht).po_state)` by
    (qx_gen_tac `j` >> strip_tac >>
     `j < LENGTH done /\ j <= LENGTH done /\ q < j` by decide_tac >>
     `w < EL j done` by
       (qpat_assum `!j k. j < k /\ k <= LENGTH done ==> _`
          (qspecl_then [`q`,`j`] mp_tac) >> gvs[EL_APPEND_EQN]) >>
     `EL j done < i` by simp[] >>
     `SUC w <= EL j done /\ SUC (EL j done) < LENGTH h /\ EL j done < LENGTH h` by decide_tac >>
     `x NOTIN range_bytes (step_writes (EL (EL j done) h).po_inst
       (EL (EL j done) h).po_state (EL (SUC (EL j done)) h).po_state)` by simp[] >>
     `EL j done <= i` by decide_tac >>
     `~in_revert_forward (EL (EL j done) h).po_fn (EL (EL j done) h).po_state` by simp[] >>
     strip_tac >>
     drule_all ptr_paired_actual_write_origin_upto >>
     disch_then (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) strip_assume_tac)
     >- (`x-b < sz` by decide_tac >>
         `lo <= pa + (x-b)` by
           (irule ptr_stage_placements_reserved_prefix >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
         `pa + sz <= eom` by
           (irule ptr_stage_placements_endpoint_bound >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
         `pa + sz < dimword (:256)` by
           (drule_all concretizePtrPlacementBoundsTheory.ptr_stage_placements_strict_bound >> simp[]) >>
         Cases_on `ctx_has_dalloca C` >> fs[dyn_floor_def] >> decide_tac) >>
     `w <= i /\ w <= EL j done` by decide_tac >>
     `!k. w <= k /\ k <= i ==> d <= LENGTH (EL k h).po_stack` by simp[] >>
     `EL (LENGTH (EL (EL j done) h).po_stack - d) tsj = token` by
       (drule_all (Q.INST [`i` |-> `w`, `j` |-> `i`]
          (SPEC_ALL ptr_transcript_bottom_token_interval)) >>
        simp[]) >>
     `d <= LENGTH (EL (EL j done) h).po_stack /\
      FLOOKUP (ptr_owner_view d (EL (EL j done) h)).cf_state.vs_allocas aid = SOME (b,sz)` by simp[] >>
     `ptr_source_ownership vs C (TAKE (SUC (EL j done)) h) (EL (EL j done) h) tsj rj bj PTj TGj sj` by
       (drule ptr_structural_transcript_ownership >>
        disch_then (qspec_then `EL j done` mp_tac) >> simp[ptr_snapshot_ownership_def]) >>
     `ptr_birth_slices (EL (EL j done) h) tsj bj` by
       (irule ptr_source_birth_caches_slices >>
        map_every qexists [`C`,`TAKE (SUC (EL j done)) h`,`rj`,`vs`] >>
        irule ptr_source_ownership_caches >> goal_assum (drule_at Any)) >>
     `FLOOKUP bj (token,aid) = SOME (b,sz)` by
       (qpat_assum `ptr_birth_slices (EL (EL j done) h) tsj bj` mp_tac >>
        pure_rewrite_tac[ptr_birth_slices_def] >>
        disch_then (qspecl_then [`d`,`aid`] mp_tac) >> simp[]) >>
     `FLOOKUP bj (tok,bid) = SOME (db,sb)` by
       (`ptr_ledger_erases (dyn_floor C vs) bj TGj (EL (EL j done) h).po_prov` by
          (irule (cj 2 ptr_source_ownership_erases_upto) >>
           simp[] >> metis_tac[]) >>
        pop_assum (mp_tac o REWRITE_RULE [ptr_ledger_erases_def]) >>
        disch_then (CONJUNCTS_THEN2 (qspec_then `dv` mp_tac) kall_tac) >>
        simp[ptr_owner_erases_def, EQ_SYM_EQ]) >>
     Cases_on `tok = token /\ bid = aid`
     >- (`db = b /\ pb = pa` by gvs[] >>
         `db + (pa + (x-b) - pb) = x` by
           (qpat_assum `db = b` SUBST1_TAC >>
            qpat_assum `pb = pa` SUBST1_TAC >>
            pure_rewrite_tac[arithmeticTheory.ADD_SUB2] >>
            pure_once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
            irule arithmeticTheory.SUB_ADD >> first_assum ACCEPT_TAC) >>
         fs[]) >>
     `?e owner output.
       e <= LENGTH (EL (EL j done) h).po_stack /\
       EL (LENGTH (EL (EL j done) h).po_stack - e) tsj = tok /\
       FLOOKUP rj tok = SOME owner /\
       owner = (ptr_owner_view e (EL (EL j done) h)).cf_fn /\
       FLOOKUP (ptr_owner_view e (EL (EL j done) h)).cf_state.vs_allocas bid = SOME (db,sb) /\
       lookup_function owner.fn_name C'.ctx_functions = SOME output /\
       MEM (Allocation bid,pb,sb) output.fn_mems_used` by
       (`EL j done <= EL j done` by simp[] >>
        drule_all (Q.INST [`i` |-> `EL j done`, `j` |-> `EL j done`]
          (SPEC_ALL ptr_transcript_historical_placement_upto)) >>
        simp[] >> metis_tac[]) >>
     qabbrev_tac `t = EL j done` >> qabbrev_tac `r = i` >>
     qabbrev_tac `fn = (ptr_owner_view d (EL t h)).cf_fn` >>
     `MEM fn C.ctx_functions` by
       (`ptr_observation_reachable vs C (EL t h)` by metis_tac[] >>
        qpat_x_assum `ptr_observation_reachable vs C (EL t h)`
          (strip_assume_tac o REWRITE_RULE [ptr_observation_reachable_def]) >>
        drule ptr_frame_context_membership >> strip_tac >>
        Cases_on `d = LENGTH (EL t h).po_stack` >>
        simp[Abbr `fn`, ptr_owner_view_def] >>
        `LENGTH (EL t h).po_stack - (d+1) < LENGTH (EL t h).po_stack` by
          (irule arithmeticTheory.SUB_LESS >> simp[arithmeticTheory.ADD1, arithmeticTheory.LESS_EQ]) >>
        qpat_assum `EVERY (\f. MEM f.cf_fn C.ctx_functions) (EL t h).po_stack`
          (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        disch_then (qspec_then `LENGTH (EL t h).po_stack - (d+1)` mp_tac) >> simp[]) >>
     `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
       ((irule venomInstPropsTheory.lookup_function_self >>
        simp[] >>
        qpat_assum `o1_ctx_shape_at ShapeO2 C` mp_tac >>
        simp[o2PassContractTheory.o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def] >> (gvs[o2PassContractTheory.o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def, venomInstPropsTheory.lookup_function_self]))) >>
     drule_all ctx_pass_stage_lookup >> strip_tac >>
     rename1 `view C' fn observed` >>
     `wf_function fn /\ all_reachable fn` by fs[EVERY_MEM] >>
     `ptr_history_cfg_ok fn (cfg_analyze fn)` by simp[ptr_history_cfg_analyze_ok] >>
     `(ptr_owner_view d (EL t h)).cf_fn = (ptr_owner_view d (EL r h)).cf_fn` by
       (irule ptr_owner_view_interval_function >> simp[] >>
        qexistsl [`C`,`endpoint`,`vs`] >> simp[]) >>
     `(ptr_owner_view d (EL w h)).cf_fn = fn /\
      (ptr_owner_view d (EL i h)).cf_fn = fn` by
       (qpat_assum `(ptr_owner_view d (EL t h)).cf_fn = _` mp_tac >>
        simp[Abbr `fn`, EQ_SYM_EQ]) >>
     qabbrev_tac `bp = bp_analyze_fuel (concretize_memloc_fuel fn) (cfg_analyze fn) fn` >>
     qabbrev_tac `mems = \nm. incr_ssort alloc_to (MAP FST (callee_mems_used observed.cu_context nm))` >>
     qabbrev_tac `sizes = \p. if context_alloca_size fn (imported_mems_used observed.cu_context fn) p = 0
          then NONE else SOME (context_alloca_size fn (imported_mems_used observed.cu_context fn) p)` >>
     `!k. t <= k /\ k < r ==>
        ~ptr_ml_can_kill (Allocation aid) (ml_static_ptrs (dfg_build_function fn) bp) sizes (ptr_owner_view d (EL k h)).cf_inst` by
       (`!k. t <= k /\ k <= r ==> d <= LENGTH (EL k h).po_stack /\
            FLOOKUP (ptr_owner_view d (EL k h)).cf_state.vs_allocas aid = SOME (b,sz)` by
          (rpt strip_tac >>
           `w <= k /\ k < LENGTH h` by
             (map_every (fn bound => qpat_assum bound mp_tac)
                [`w < t`, `t <= k`, `k <= r`, `r < LENGTH h`] >>
              POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
           simp[]) >>
        `!k. t <= k /\ k < r ==> ~in_revert_forward (EL k h).po_fn (EL k h).po_state /\
            x NOTIN range_bytes (step_writes (EL k h).po_inst (EL k h).po_state (EL (SUC k) h).po_state)` by
          (gen_tac >> strip_tac >>
           `SUC w <= k /\ k <= r` by
             (map_every (fn bound => qpat_assum bound mp_tac)
                [`w < t`, `t <= k`, `k < r`] >>
              POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
           simp[]) >>
        mp_tac (Q.INST [`i` |-> `t`, `j` |-> `r`, `aid` |-> `aid`, `d` |-> `d`,
                        `fn` |-> `fn`, `x` |-> `x`, `n` |-> `n`]
                 (SPEC_ALL ptr_cut_owner_interval_no_kill)) >>
        simp[Abbr `bp`, Abbr `sizes`] >> metis_tac[]) >>
     `~allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` by
       (`?inst. MEM inst (fn_insts (ptr_owner_view d (EL r h)).cf_fn) /\
          inst.inst_opcode = ALLOCA /\ inst.inst_id = aid` by
          (irule concretizePtrOwnerDemandTheory.ptr_chrono_owner_allocation_inst >>
           simp[] >> qexistsl_tac [`C`,`endpoint`,`vs`] >> simp[]) >>
        fs[Abbr `fn`] >> metis_tac[alloca_inst_not_dynamic]) >>
     `ml_used_gen (Allocation aid) (ml_static_ptrs (dfg_build_function fn) bp)
        mems (ptr_owner_view d (EL w h)).cf_inst /\
      ml_read_gen (Allocation aid) (ml_static_ptrs (dfg_build_function fn) bp)
        mems (ptr_owner_view d (EL r h)).cf_inst` by
       (simp[Abbr `bp`, ml_static_ptrs_generators] >> metis_tac[]) >>
     `?xs. FLOOKUP (context_mem_livesets (concretize_memloc_fuel fn)
             observed.cu_context fn bp (cfg_analyze fn)) (Allocation aid) = SOME xs /\
           MEM ((ptr_owner_view d (EL t h)).cf_state.vs_current_bb,
                (ptr_owner_view d (EL t h)).cf_state.vs_inst_idx) xs` by
       (irule ptr_owner_context_liveset >>
        simp[Abbr `bp`] >>
        conj_tac
        >- (qexistsl [`r`,`w`] >> simp[]) >>
        qexistsl [`C`,`endpoint`,`vs`] >> simp[]) >>
     `0 < sz /\ 0 < sb /\ pa <= pa+(x-b) /\ pa+(x-b) < pa+sz` by
       (map_every (fn bound => qpat_assum bound mp_tac)
          [`b <= x`, `x < b + sz`, `pb <= pa + (x-b)`, `pa + (x-b) < pb + sb`] >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     `ptr_observation_reachable vs C (EL t h)` by simp[] >>
     `lookup_function fn.fn_name C'.ctx_functions = SOME out.fpo_function` by simp[] >>
     `fn = (ptr_owner_view d (EL t h)).cf_fn` by simp[Abbr `fn`] >>
     drule_all (Q.INST [`A` |-> `EL t h`,`d` |-> `d`,`aid` |-> `aid`,
                        `fn` |-> `fn`,`p` |-> `pa`] (SPEC_ALL ptr_owner_layout_row)) >>
     strip_tac >>
     rename1 `static_alloca_items fn = SOME itemsA` >>
     `MEM owner C.ctx_functions` by
       (qpat_assum `ptr_observation_reachable vs C (EL t h)`
          (mp_tac o REWRITE_RULE [ptr_observation_reachable_def]) >>
        disch_then (strip_assume_tac o MATCH_MP ptr_frame_context_membership) >>
        qpat_assum `owner = (ptr_owner_view e (EL t h)).cf_fn` SUBST1_TAC >>
        Cases_on `e = LENGTH (EL t h).po_stack` >> simp[ptr_owner_view_def] >>
        `LENGTH (EL t h).po_stack - (e+1) < LENGTH (EL t h).po_stack` by
          (irule arithmeticTheory.SUB_LESS >> simp[arithmeticTheory.ADD1, arithmeticTheory.LESS_EQ]) >>
        qpat_assum `EVERY (\f. MEM f.cf_fn C.ctx_functions) (EL t h).po_stack`
          (mp_tac o REWRITE_RULE [EVERY_EL]) >>
        disch_then (qspec_then `LENGTH (EL t h).po_stack - (e+1)` mp_tac) >> simp[]) >>
     `lookup_function owner.fn_name C.ctx_functions = SOME owner` by
       (irule venomInstPropsTheory.lookup_function_self >>
        metis_tac[o2PassContractTheory.o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
     drule_all (Q.INST [`fn` |-> `owner`, `name` |-> `owner.fn_name`]
         (SPEC_ALL ctx_pass_stage_lookup)) >> strip_tac >>
     rename1 `view C' owner observedB` >>
     rename1 `fn_pass_step rpolicy _ observedB supplyB owner outB` >>
     `lookup_function owner.fn_name C'.ctx_functions = SOME outB.fpo_function` by metis_tac[] >>
     drule_all (Q.INST [`A` |-> `EL t h`,`d` |-> `e`,`aid` |-> `bid`,
                        `fn` |-> `owner`,`p` |-> `pb`] (SPEC_ALL ptr_owner_layout_row)) >>
     strip_tac >>
     rename1 `static_alloca_items owner = SOME itemsB` >>
     `fn_concretize_ptr_ok P fn /\ fn_concretize_ptr_ok P owner /\ wf_function owner /\
      all_reachable owner /\ ssa_form owner /\ fn_inst_wf owner /\ EVERY inst_wf (fn_insts owner)` by
       (rpt (conj_tac >-
          (irule (iffLR EVERY_MEM) >> qexists `C.ctx_functions` >>
           conj_tac >> first_assum ACCEPT_TAC)) >>
        qpat_assum `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions`
          (qspec_then `owner` mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >>
        BETA_TAC >> (impl_tac >- first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     `ptr_history_cfg_ok owner (cfg_analyze owner)` by simp[ptr_history_cfg_analyze_ok] >>
     `LENGTH tsj = SUC (LENGTH (EL t h).po_stack)` by
       (qpat_assum `ptr_source_ownership vs C (TAKE (SUC t) h) (EL t h) tsj rj bj PTj TGj sj`
          (assume_tac o MATCH_MP (SPEC_ALL ptr_source_ownership_caches)) >>
        drule ptr_source_birth_caches_activations >> strip_tac >>
        drule ptr_source_activations_length >> simp[]) >>
     `ssa_form fn /\ fn_inst_wf fn /\ EVERY inst_wf (fn_insts fn)` by
       (qpat_assum `MEM fn C.ctx_functions` (fn member =>
          map_every (fn fact => qpat_assum fact
            (assume_tac o (fn th => MATCH_MP th member) o BETA_RULE o Q.SPEC `fn` o
             ONCE_REWRITE_RULE [EVERY_MEM]))
            [`EVERY ssa_form C.ctx_functions`, `EVERY fn_inst_wf C.ctx_functions`,
             `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions`]) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `pre_fmp_syntax_ok fn /\ pre_fmp_syntax_ok owner` by
       (qpat_assum `EVERY pre_fmp_syntax_ok C.ctx_functions` (fn th =>
          let val syntax = ONCE_REWRITE_RULE [EVERY_MEM] th in
            conj_tac >- (irule (Q.SPEC `fn` syntax) >> first_assum ACCEPT_TAC) >>
            irule (Q.SPEC `owner` syntax) >> first_assum ACCEPT_TAC
          end)) >>
     `reserved_intervals_disjoint (pa,sz) (pb,sb)` by
       (mp_tac (Q.INST [`A` |-> `EL t h`, `j` |-> `t`, `tokB` |-> `tok`,
          `observed'` |-> `observedB`, `s'` |-> `supplyB`, `out'` |-> `outB`,
          `reservedA` |-> `reserved`, `reservedB` |-> `reserved'`]
          ptr_other_owner_separation_from_liveset) >>
        impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          simp[Abbr `bp`, EQ_SYM_EQ] >> metis_tac[]) >>
        disch_then ACCEPT_TAC) >>
     qpat_x_assum `reserved_intervals_disjoint _ _`
       (mp_tac o REWRITE_RULE [reserved_intervals_disjoint_def]) >>
     qpat_assum `pa <= pa+(x-b)` mp_tac >>
     qpat_assum `pa+(x-b) < pa+sz` mp_tac >>
     qpat_assum `pb <= pa+(x-b)` mp_tac >>
     qpat_assum `pa+(x-b) < pb+sb` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  qexistsl [`q`,`reloc`] >> gvs[]
QED

Finalise focus_cut_owned_writer_path
