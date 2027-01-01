Theory gasFocusConcretizeCutTaintWithin
Ancestors
  ptrStaticDiscipline
  o1SafeUptoOf
  concretizePtrRow
  o2UnitShapeDefs[qualified]
  o2PassContract[qualified]
  o2ConcretizeSharedPilotScratch
  concretizeAnalysisMetadataSchedule[qualified]
  ptrSafeRun[qualified]
  decodeStopReach[qualified]
  gasFocusConcretizeCutCoverage o1SafeUpto concretizeLayoutCutSafe
  lowerDloadPtrRawReachable lowerDloadRevertSuffix lowerDloadReachability
  frameAllocationOwnership concretizePtrChronologicalHistory
  gasFocusConcretizeGhostCutHistory gasFocusConcretizeGhostCutHalt
  concretizePtrDallocaPairedObservation concretizePtrDallocaGhostInterface
  concretizePtrPairedPrefix concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrHistoricalWriteExclusion concretizePtrParamSupport concretizePtrOwnerPath
  o1LowerDloadPtrDiscipline gasFocusConcretizeHistoricalCut gasFocusConcretizeTaggedSupport
  o1PassContract unitShapeDefs list finite_map ptrDiscipline
  lowerDloadRequestObservation concretizeLayoutLocalReturn opcodeClass
  concretizeStepShape concretizePtrOpaqueRetpc pred_set
  concretizeMemLocDefs concretizePtrPrefixLedger concretizePtrValueTransport
  venomState venomInst venomExecSemantics

Theorem ptr_cut_window_taint_steps[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ i < s.vs_inst_idx /\ s.vs_inst_idx <= j ==>
  step_inst fuel ctx inst s <> Halt post /\
  (step_inst fuel ctx inst s = OK post ==> post.vs_requests = s.vs_requests)
Proof
  strip_tac >>
  drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
  drule_all ld_revert_pair_suffix_step >> simp[next_inst_def] >> metis_tac[]
QED

Theorem focus_concretize_cut_taint_within:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\ o1_initial_state_ok vs /\
  vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\
  mem_inv (\ctx fn inst s. gas_cut n vs s ==> dload_headroom_ok ctx fn inst s) C vs /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
    raw_mem_ok C fn inst s /\ dload_offset_ok C fn inst s) /\
  alloca_frontier_upto n C vs /\
  EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\ dead_wf D ==>
  taint_within_upto F D n C' vs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all focus_concretize_cut_fields_cut_headroom >> strip_tac >>
  `taint_within_upto F D n C vs /\ ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs /\
   fixed_region_reserved lo C /\ EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions` by
     fs[o1_ptr_safe_upto_of_def] >>
  rewrite_tac[taint_within_upto_def] >> conj_tac >>
  map_every qx_gen_tac [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`,`fuel`,`post`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM fn C'.ctx_functions` by (drule ptrSafeRunTheory.frame_reachable_functions_member >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_distinct_block_labels_weak >>
     simp[listTheory.EVERY_MEM, fn_labels_def]) >>
  drule ptr_reachable_has_chrono_history >> strip_tac >>
  qmatch_asmsub_abbrev_tac `ptr_chrono_history vs C' ht at` >>
  `gas_cut n vs at.po_state` by simp[Abbr `at`, ptr_observe_def] >>
  `active_inst at.po_fn at.po_inst at.po_state` by simp[Abbr `at`, ptr_observe_def] >>
  `MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2;
                          STOP;RETURN;SINK;SELFDESTRUCT]` by
    (FIRST [drule_all ld_request_growth_external, drule step_inst_halt_opcodes] >>
     simp[MEM] >> strip_tac >> simp[]) >>
  (qpat_assum `!ht at. ptr_chrono_history vs C' ht at /\ _ ==> _`
     (drule_all_then strip_assume_tac)
   >| [
     ALL_TAC,
     fs[Abbr `at`, ptr_observe_def] >> drule_all ptr_cut_window_taint_steps >>
     metis_tac[prim_recTheory.LESS_REFL],
     qpat_x_assum `MEM inst.inst_opcode _`
       (fn ops => fs[Abbr `at`, ptr_observe_def] >>
         drule_all frameJointRevertTheory.forwarding_active_lookup >> strip_tac >>
         drule_all decodeStopReachTheory.decode_suffix_pure_head >>
         mp_tac ops >> POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> strip_tac >>
         simp[decodeAbortDefsTheory.pure_decode_opcode_def,
              decodeAbortDefsTheory.operand_only_opcode_def])]) >>
  `at.po_inst = a.po_inst` by
    (qpat_assum `at.po_inst = concretize_inst_with_positions _ _`
       (fn th => once_rewrite_tac[th] >> irule concretize_positions_other_opcode >>
         rewrite_tac[GSYM th] >> fs[Abbr `at`, ptr_observe_def, MEM])) >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  `~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
    (qpat_assum `frame_reachable F vs C _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          decodeStopReachTheory.frame_reachable_while_not_decode_stop)) >>
     `MEM a.po_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2;
                               STOP;RETURN;SINK;SELFDESTRUCT]` by
       (qpat_assum `at.po_inst = a.po_inst` (fn th => once_rewrite_tac[GSYM th]) >>
        qpat_assum `MEM inst.inst_opcode _` mp_tac >>
        simp[NoAsms, Abbr `at`, ptr_observe_def]) >>
     qpat_assum `MEM a.po_inst.inst_opcode _`
       (strip_assume_tac o REWRITE_RULE [MEM]) >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  qpat_assum `~decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==> _`
    (drule_then strip_assume_tac) >>
  drule_all focus_concretize_cut_ghost_endpoint_ptr_safe >> strip_tac >>
  drule ptr_paired_prefix_endpoint >> strip_tac >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    (fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[ptr_fn_inst_wf_flat, EVERY_MEM]) >>
  drule_all ptr_source_ownership_erases_upto >> strip_tac >>
  drule o2ConcretizeSharedPilotScratchTheory.ptr_discipline_upto_fn_ptr_ok_weak >> strip_tac >>
  drule_all ptr_frame_current_static >> strip_tac >>
  drule_all ptr_focus_source_tagged_support >> strip_tac >>
  `MEM a.po_inst (fn_insts a.po_fn)` by
    (drule concretizePtrChronologicalDemandTheory.ptr_frame_operand_instructions >> simp[]) >>
  rename1 `ptr_static_support P a.po_fn TG` >>
  `fn_concretize_ptr_ok P a.po_fn /\ inst_wf a.po_inst /\ opaque_use_ok a.po_fn` by
    (fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def, o2UnitShapeDefsTheory.inst_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[]) >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C` (mp_tac o MATCH_MP
       o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_distinct_block_labels_weak) >>
     simp[listTheory.EVERY_MEM, fn_labels_def]) >>
  `ptr_observation_reachable vs C a` by simp[ptr_observation_reachable_def] >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (drule ptr_owner_frame_active >> simp[]) >>
  `ptr_mixed_vars births positions TG a.po_taint a.po_fn at.po_fn a.po_state at.po_state /\
   ptr_history_content a.po_taint a.po_state at.po_state` by fs[ptr_paired_sample_def] >>
  qpat_x_assum `ptr_dalloca_ghost_sample _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o
     REWRITE_RULE [ptr_dalloca_ghost_sample_def, ptr_dalloca_ghost_compare_def])
  >- suspend "request" >> suspend "halt"
QED

Resume focus_concretize_cut_taint_within[request]:
  `at.po_inst.inst_opcode <> INVOKE /\ step_inst fuel C' at.po_inst at.po_state = OK post /\
   LENGTH at.po_state.vs_requests < LENGTH post.vs_requests` by
    (qpat_assum `Abbrev (at = ptr_observe stk PG G tn fn inst s)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     simp[NoAsms, ptr_observe_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all ld_request_growth_external >> strip_tac >>
  `~in_revert_forward a.po_fn a.po_state` by
    (irule active_inst_not_revert_forward >>
     qpat_assum `active_inst a.po_fn a.po_inst a.po_state` (irule_at Any) >>
     simp[] >>
     qpat_assum `at.po_inst = a.po_inst` (fn eq =>
       qpat_assum `MEM at.po_inst.inst_opcode _` (mp_tac o REWRITE_RULE [eq])) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> strip_tac >> simp[]) >>
  `EVERY bb_well_formed at.po_fn.fn_blocks` by
    (`wf_function fn` by (irule o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_function_wf_weak >> simp[] >> qexists `C'` >> simp[]) >>
     pop_assum mp_tac >>
     simp[Abbr `at`, ptr_observe_def, venomWfTheory.wf_function_def, EVERY_MEM]) >>
  `!v tag. FLOOKUP TG v = SOME tag ==> v IN fn_pv P a.po_fn` by
    fs[ptr_static_support_def] >>
  `!srcpost. a.po_inst.inst_opcode <> INVOKE /\
    step_inst 0 C a.po_inst a.po_state = OK srcpost /\
    LENGTH a.po_state.vs_requests < LENGTH srcpost.vs_requests ==>
      a.po_taint.t_stor SUBSET D.d_stor a.po_state.vs_call_ctx.cc_address
        (a.po_state.vs_accounts a.po_state.vs_call_ctx.cc_address).storage /\
      a.po_taint.t_trans SUBSET D.d_trans a.po_state.vs_call_ctx.cc_address
        (a.po_state.vs_transient a.po_state.vs_call_ctx.cc_address)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `taint_within_upto F D n C vs`
       (drule_all_then ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [taint_within_upto_def])) >>
  `!ops x y len j.
    mem_read_ops a.po_inst = SOME ops /\ eval_operand ops.iao_ofst a.po_state = SOME x /\
    eval_operand ops.iao_ofst at.po_state = SOME y /\
    MEM (w2n x,len) (source_memory_read_ranges a.po_inst a.po_state) /\
    ptr_lookup_transport births positions (op_prov TG ops.iao_ofst) {} (SOME x) (SOME y) /\
    j < len /\ w2n x + j NOTIN a.po_taint.t_mem ==>
    read_byte (w2n x+j) a.po_state.vs_memory = read_byte (w2n y+j) at.po_state.vs_memory` by
    (rpt gen_tac >> strip_tac >> drule_all focus_cut_paired_read_bytes_ptr_safe >> simp[]) >>
  drule_all focus_cut_paired_request_observation >>
  qpat_x_assum `at.po_inst = a.po_inst` kall_tac >>
  simp[Abbr `at`, ptr_observe_def]
QED

Resume focus_concretize_cut_taint_within[halt]:
  `at.po_inst.inst_opcode <> INVOKE /\ step_inst fuel C' at.po_inst at.po_state = Halt post` by
    (qpat_assum `Abbrev (at = ptr_observe stk PG G tn fn inst s)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     simp[NoAsms, ptr_observe_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `MEM at.po_inst.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by
    (drule step_inst_halt_opcodes >> simp[MEM]) >>
  `MEM a.po_inst.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by
    (qpat_assum `at.po_inst = a.po_inst` (fn th => rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `~in_revert_forward a.po_fn a.po_state` by
    (irule active_inst_not_revert_forward >>
     qpat_assum `active_inst a.po_fn a.po_inst a.po_state` (irule_at Any) >>
     qpat_assum `MEM a.po_inst.inst_opcode _`
       (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]) >>
  `EVERY (ptr_nonopaque_operand a.po_fn) a.po_inst.inst_operands` by
    ((simp[EVERY_MEM] >> Cases >> simp[ptr_nonopaque_operand_def] >>
     qpat_assum `opaque_use_ok a.po_fn`
       (mp_tac o REWRITE_RULE [opaque_use_ok_def]) >>
     disch_then drule >>
     qpat_assum `MEM a.po_inst.inst_opcode _`
       (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[retpc_use_ok_def] >> (metis_tac[EVERY_MEM, ptr_nonopaque_operand_def, retpc_use_ok_def]))) >>
  `ptr_use_static_o2_ok P (fn_pv P a.po_fn) a.po_inst` by
    (irule (cj 7 fn_concretize_ptr_ok_non_setfmp) >> fs[MEM]) >>
  `FDOM a.po_prov SUBSET fn_pv P a.po_fn` by
    (simp[SUBSET_DEF, venomExecProofsTheory.FDOM_FLOOKUP] >> rpt strip_tac >>
     qpat_assum `ptr_static_support P a.po_fn a.po_prov`
       (drule_all_then ACCEPT_TAC o REWRITE_RULE [ptr_static_support_def])) >>
  `!addr x y len.
    a.po_inst.inst_opcode = RETURN /\ inst_read_op a.po_inst = SOME addr /\
    eval_operand addr a.po_state = SOME x /\ eval_operand addr at.po_state = SOME y /\
    MEM (w2n x,len) (source_memory_read_ranges a.po_inst a.po_state) /\
    ptr_lookup_transport births positions (op_prov TG addr) {} (SOME x) (SOME y) ==>
    (0 < len ==>
      (x = y /\ (w2n x + len <= lo \/ dyn_floor C vs <= w2n x)) \/
      (?v token aid b sz p.
        addr = Var v /\ FLOOKUP TG v = SOME (token,aid) /\
        FLOOKUP a.po_prov v = SOME (b,sz) /\ FLOOKUP births (token,aid) = SOME (b,sz) /\
        FLOOKUP positions (Allocation aid) = SOME (p,sz) /\
        b <= w2n x /\ w2n x + len <= b + sz /\ w2n y = p + (w2n x - b))) /\
    (!k. k < len /\ w2n x + k NOTIN a.po_taint.t_mem ==>
      read_byte (w2n x + k) a.po_state.vs_memory = read_byte (w2n y + k) at.po_state.vs_memory)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `?ops. mem_read_ops a.po_inst = SOME ops /\ ops.iao_ofst = addr` by
       (qpat_x_assum `inst_read_op a.po_inst = _` mp_tac >>
        Cases_on `mem_read_ops a.po_inst` >> simp[inst_read_op_def]) >>
     `eval_operand ops.iao_ofst a.po_state = SOME x /\
      eval_operand ops.iao_ofst at.po_state = SOME y /\
      ptr_lookup_transport births positions (op_prov TG ops.iao_ofst) {} (SOME x) (SOME y)` by simp[] >>
     reverse conj_tac
     >- (gen_tac >> strip_tac >> drule_all focus_cut_paired_read_bytes_ptr_safe >> simp[]) >>
     strip_tac >>
     `!aid pa sz. FLOOKUP positions (Allocation aid) = SOME (pa,sz) ==>
         pa + sz < dimword (:256)` by
       (rpt strip_tac >> drule_all concretizePtrPlacementBoundsTheory.ptr_stage_placements_strict_bound >>
        simp[]) >>
     mp_tac (Q.INST [`G` |-> `a.po_prov`, `fn` |-> `a.po_fn`,
                     `inst` |-> `a.po_inst`, `s` |-> `a.po_state`,
                     `dyn` |-> `dyn_floor C vs`,
                     `ranges` |-> `source_memory_read_ranges a.po_inst a.po_state`,
                     `mops` |-> `mem_read_ops a.po_inst`] ptr_cut_range_geometry) >>
     simp[NoAsms] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >| [
       disj1_tac >> simp[] >> decide_tac,
       disj1_tac >> simp[] >> decide_tac,
       `FLOOKUP a.po_prov v = SOME (b,sz)` by
         (drule concretizePtrOwnershipErasureTheory.ptr_owner_op_projection >>
          disch_then (qspec_then `Var v` mp_tac) >>
          simp[op_prov_def, concretizePtrPrefixLedgerTheory.ptr_owner_erases_def]) >>
       `addr = Var v` by
         (qpat_assum `ops.iao_ofst = addr` mp_tac >>
          qpat_assum `ops.iao_ofst = Var v` (fn th => REWRITE_TAC [th]) >>
          simp[]) >>
       disj2_tac >> qexistsl_tac [`v`,`token`,`aid`,`b`,`sz`,`pa`] >> simp[]]) >>
  `!sh. step_inst 0 C a.po_inst a.po_state = Halt sh ==>
    (step_taint a.po_inst a.po_state sh a.po_taint).t_stor SUBSET
      D.d_stor sh.vs_call_ctx.cc_address (sh.vs_accounts sh.vs_call_ctx.cc_address).storage /\
    (step_taint a.po_inst a.po_state sh a.po_taint).t_trans SUBSET
      D.d_trans sh.vs_call_ctx.cc_address (sh.vs_transient sh.vs_call_ctx.cc_address) /\
    (step_taint a.po_inst a.po_state sh a.po_taint).t_imm SUBSET D.d_imm sh.vs_immutables /\
    ret_taint a.po_taint a.po_inst a.po_state SUBSET D.d_ret sh.vs_returndata` by
    (gen_tac >> disch_tac >>
     `a.po_inst.inst_opcode <> INVOKE` by
       (qpat_assum `MEM a.po_inst.inst_opcode _`
          (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]) >>
     qpat_assum `taint_within_upto F D n C vs`
       (drule_all_then ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE [taint_within_upto_def])) >>
  `!v token aid b sz p j.
    inst_read_op a.po_inst = SOME (Var v) /\
    FLOOKUP TG v = SOME (token,aid) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    FLOOKUP births (token,aid) = SOME (b,sz) /\
    FLOOKUP positions (Allocation aid) = SOME (p,sz) /\ j < sz /\
    p + j IN at.po_taint.t_mem ==> b + j IN a.po_taint.t_mem` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     drule_then assume_tac concretizePtrReadOriginTheory.ptr_read_op_operand >>
     `a.po_inst.inst_opcode <> ASSIGN` by fs[MEM] >>
     qpat_assum `!v token aid base size pos ix. _ /\ _ /\ MEM (Var v) _ /\ _ ==> _`
       (qspecl_then [`v`,`token`,`aid`,`b`,`sz`,`p`,`j`] mp_tac) >> simp[]) >>
  drule_all focus_cut_paired_halt_observation >>
  qpat_x_assum `at.po_inst = concretize_inst_with_positions _ _` kall_tac >>
  qpat_x_assum `at.po_inst = a.po_inst` kall_tac >>
  simp[Abbr `at`, ptr_observe_def]
QED

Finalise focus_concretize_cut_taint_within
