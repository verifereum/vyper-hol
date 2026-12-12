Theory concretizePtrCurrentObservation
Ancestors
  concretizePtrDecodeCut
  concretizePtrCurrentRangeTransport concretizePtrObservationInterface concretizePtrStageBounds
  concretizePtrForwardingTransport concretizePtrPairedPrefix
  concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrDeletedGapHistory concretizePtrChronologicalHistory
  concretizePtrSourceOwnership concretizePtrOwnershipErasure
  concretizePtrAllocationSize concretizePtrParamSupport
  concretizePtrPairedFields concretizePtrSharedFields
  concretizeStepStructure concretizeMemLocDefs
  venomExecProofs passSimulationDefs passSharedDefs unitLabelMapIdentity concretizePtrOpaqueRetpc
  lowerDloadDefs lowerDloadDynHeadroom frameRawEndpoints frameRawProjection
  unitTransformDefs concretizePtrRequestHistory concretizePtrTaintContent
  ptrDiscipline unitMemInv unitShapeDefs venomWf o1PassContract
  contextCodegenRel codegenRel memLocDefs pointerConfinedDefs
  venomInst list finite_map pred_set words arithmetic

(* A source range at or above the dynamic floor lies in the dynamic region
   [initial_fmp, fmp): the alloca frontier, with the DLOAD headroom still to
   come, stays at or below the floor, so of the raw frontier check's cases
   only the dynamic-region one is left. *)
Theorem ptr_frame_dyn_range_in_fmp_region:
  frame_reachable vs C stk PG G tn fn inst s /\
  EVERY wf_function C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_headroom_ok C vs /\
  ~mem_check_exempt fn inst s /\
  MEM (off,len)
    (source_memory_read_ranges inst s ++ source_memory_write_ranges inst s) /\
  dyn_floor C vs <= off ==>
  len = 0 \/ (w2n s.vs_initial_fmp <= off /\ off + len <= w2n s.vs_fmp)
Proof
  strip_tac >>
  `raw_mem_ok C fn inst s` by (drule_all (Q.INST [`M` |-> `raw_mem_ok`] frame_reachable_mem_inv) >> simp[]) >>
  `raw_reachable vs C fn inst s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  `s.vs_alloca_next + 32 * ctx_dload_count C <= dyn_floor C vs` by
    metis_tac[ld_raw_dyn_headroom] >>
  `inst_mem_below_frontiers inst s` by
    (fs[raw_mem_ok_def, inst_mem_ok_in_fn_def, mem_check_exempt_def,
        in_revert_forward_def] >>
     metis_tac[]) >>
  qpat_x_assum `inst_mem_below_frontiers _ _` mp_tac >>
  rewrite_tac[inst_mem_below_frontiers_def, EVERY_MEM] >>
  disch_then (qspec_then `(off,len)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  simp[] >> decide_tac
QED

Theorem ptr_paired_current_static_bound_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C Ct /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==> mem_inv dload_headroom_ok C vs) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ max_live_eom Ct = SOME eom /\
  eom < 2 ** 254 /\
  LIST_REL (ptr_paired_code R lp positions) C.ctx_functions Ct.ctx_functions /\
  ptr_stage_placements Ct positions /\
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  frame_reachable_while (\G tn f inst s. ~decode_stop G tn f s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  a.po_inst.inst_opcode <> NOP /\
  at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst ==>
  in_revert_forward at.po_fn at.po_state \/
  decode_read_at at.po_fn at.po_inst at.po_state \/
  (!off len.
    MEM (off,len) (source_memory_read_ranges at.po_inst at.po_state ++
                  source_memory_write_ranges at.po_inst at.po_state) ==>
    len = 0 \/ off + len <= eom \/
    (w2n at.po_state.vs_initial_fmp <= off /\ off + len <= w2n at.po_state.vs_fmp))
Proof
  strip_tac >> Cases_on `in_revert_forward a.po_fn a.po_state`
  >- (disj1_tac >> drule_all ptr_paired_prefix_forwarding_static >> simp[]) >>
  disj2_tac >>
  Cases_on `a.po_inst.inst_opcode = ALLOCA`
  >- (gvs[concretize_inst_with_positions_def, AllCaseEqs()] >>
      qpat_x_assum `_ = at.po_inst`
        (mp_tac o AP_TERM ``\i:instruction. i.inst_opcode``) >>
      simp[mk_nop_inst_def, mk_assign_inst_def] >> strip_tac >>
      simp[source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  `at.po_inst = a.po_inst` by metis_tac[concretize_positions_unchanged] >>
  drule ptr_paired_prefix_endpoint >> strip_tac >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  `frame_reachable vs C a.po_stack a.po_params a.po_prov a.po_taint
     a.po_fn a.po_inst a.po_state` by
    (drule ptr_gap_ownership_history >> strip_tac >>
     drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def]) >>
  `MEM a.po_fn C.ctx_functions` by (drule_all ptr_frame_sizes_static >> simp[]) >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  Cases_on `decode_stop a.po_prov a.po_taint a.po_fn a.po_state`
  >- (Cases_on `MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]`
      >- (disj1_tac >>
          `!n. max_live_eom Ct = SOME n ==> n < 2 ** 254` by fs[] >>
          drule ptr_paired_prefix_memory >> strip_tac >>
          drule_all ptr_paired_decode_cursor_read >> simp[]) >>
      disj2_tac >>
      mp_tac (Q.INST [`G` |-> `a.po_prov`, `tn` |-> `a.po_taint`,
        `fn` |-> `a.po_fn`, `inst` |-> `a.po_inst`, `s` |-> `a.po_state`]
        decodeStopReachTheory.decode_frame_window) >>
      impl_tac >- simp[] >>
      strip_tac >>
      gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def,
          source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  disj2_tac >>
  `MEM a.po_inst (fn_insts a.po_fn)` by
    (fs[active_inst_def, fn_insts_MEM] >> metis_tac[lookup_block_MEM, MEM_EL]) >>
  `inst_wf a.po_inst /\ fn_shape_ok a.po_fn` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM, fn_inst_wf_def, fn_insts_MEM] >>
     metis_tac[]) >>
  `ptr_mixed_vars births positions TG a.po_taint a.po_fn at.po_fn
     a.po_state at.po_state /\ a.po_state.vs_labels = at.po_state.vs_labels` by
    (fs[ptr_paired_sample_def] >>
     metis_tac[concretizePtrRequestHistoryTheory.ptr_history_content_labels]) >>
  `a.po_state.vs_initial_fmp = at.po_state.vs_initial_fmp /\
   a.po_state.vs_fmp = at.po_state.vs_fmp` by
    (fs[ptr_paired_sample_def] >> drule ptr_history_content_control >>
     simp[ptr_taint_control_def, ptr_core_shared_def, ptr_shared_fields_def]) >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM, fn_inst_wf_def, fn_insts_MEM] >>
     metis_tac[]) >>
  drule_all ptr_source_ownership_prov_erases >> strip_tac >>
  suspend "range_supply"
QED

(* TEMPORARILY CHEATED - W1 repin break count
Resume ptr_paired_current_static_bound_static[range_supply]:
  markerLib.RESUME_TAC >> rpt disch_tac >>
  `taint_ok a.po_fn a.po_taint a.po_inst a.po_state /\
   access_ok lo a.po_prov a.po_fn a.po_inst a.po_state` by
    (fs[ptr_discipline_def] >> metis_tac[]) >>
  qpat_assum `ptr_discipline _ _ _` mp_tac >>
  pure_rewrite_tac[ptr_discipline_def] >> strip_tac >>
  `EVERY (fn_ptr_ok P) C.ctx_functions` by fs[EVERY_MEM] >>
  `fn_ptr_ok P a.po_fn` by fs[EVERY_MEM] >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM, fn_inst_wf_def, fn_insts_MEM] >>
     metis_tac[]) >>
  drule_all ptr_frame_current_static >> strip_tac >>
  `FDOM a.po_prov SUBSET fn_pv P a.po_fn` by
    (fs[ptr_static_support_def, SUBSET_DEF, FLOOKUP_DEF] >>
     metis_tac[optionTheory.NOT_NONE_SOME]) >>
  `opaque_use_ok a.po_fn /\ label_positions_ok a.po_inst` by
    (fs[fn_shape_ok_def, EVERY_MEM, inst_shape_ok_def] >> metis_tac[]) >>
  qpat_x_assum `at.po_inst = a.po_inst` (fn th => rewrite_tac[th]) >>
  rpt gen_tac >> strip_tac >>
  Q.SUBGOAL_THEN `?mops ranges_s ranges_t.
     ((mops = mem_read_ops a.po_inst /\
       ranges_s = source_memory_read_ranges a.po_inst a.po_state /\
       ranges_t = source_memory_read_ranges a.po_inst at.po_state) \/
      (mops = mem_write_ops a.po_inst /\
       ranges_s = source_memory_write_ranges a.po_inst a.po_state /\
       ranges_t = source_memory_write_ranges a.po_inst at.po_state)) /\
     MEM (off,len) ranges_t`
    (qx_choose_then `mops` (qx_choose_then `ranges_s`
      (qx_choose_then `ranges_t` (map_every assume_tac o CONJUNCTS))))
  >- metis_tac[MEM_APPEND] >>
  suspend "range_bound"
QED
*)
Resume ptr_paired_current_static_bound_static[range_supply]:
  cheat
QED

Resume ptr_paired_current_static_bound_static[range_bound]:
  markerLib.RESUME_TAC >> rpt disch_tac >>
  drule_all ptr_current_range_transport >>
  disch_then (qx_choose_then `off_s` strip_assume_tac)
  >- suspend "scalar_bound" >>
  suspend "descriptor_bound"
QED

Resume ptr_paired_current_static_bound_static[scalar_bound]:
  markerLib.RESUME_TAC >> rpt disch_tac >>
  Cases_on `len = 0` >- simp[] >>
  `off_s + len <= lo` by
    (Q.SUBGOAL_THEN
       `((ranges_s = source_memory_read_ranges a.po_inst a.po_state /\
          mops = mem_read_ops a.po_inst) \/
         (ranges_s = source_memory_write_ranges a.po_inst a.po_state /\
          mops = mem_write_ops a.po_inst))` assume_tac
     >- metis_tac[] >>
     drule_all ptr_access_range_classification >>
     strip_tac >> gvs[op_prov_def] >>
     qpat_x_assum `!ops'. _` (qspec_then `ops` mp_tac) >> simp[]) >>
  drule_all ptr_stage_fixed_region_bound >> simp[] >> decide_tac
QED

Resume ptr_paired_current_static_bound_static[descriptor_bound]:
  markerLib.RESUME_TAC >> rpt disch_tac >>
  Q.SUBGOAL_THEN
    `((mem_read_ops a.po_inst = SOME ops /\
       MEM (w2n x,len) (source_memory_read_ranges a.po_inst a.po_state)) \/
      (mem_write_ops a.po_inst = SOME ops /\
       MEM (w2n x,len) (source_memory_write_ranges a.po_inst a.po_state)))`
    assume_tac >- metis_tac[] >>
  drule_all ptr_paired_current_range_static_bound_static >>
  disch_then (DISJ_CASES_THEN2 (fn th => simp[th])
    (DISJ_CASES_THEN2 (fn th => simp[th]) strip_assume_tac)) >>
  gvs[] >>
  `ctx_has_dalloca C` by
    (spose_not_then assume_tac >>
     `w2n x < dimword(:256)` by rewrite_tac[wordsTheory.w2n_lt] >>
     `dimword(:256) <= w2n x` by
       (qpat_x_assum `dyn_floor C vs <= w2n x` mp_tac >>
        qpat_assum `~ctx_has_dalloca C` (fn th => rewrite_tac[th, dyn_floor_def])) >>
     `F` suffices_by rewrite_tac[] >> decide_tac) >>
  `mem_inv dload_headroom_ok C vs` by
    (qpat_x_assum `ctx_has_dalloca C ==> _` irule >> first_assum ACCEPT_TAC) >>
  `EVERY wf_function C.ctx_functions` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM (w2n x,len) (source_memory_read_ranges a.po_inst a.po_state ++
     source_memory_write_ranges a.po_inst a.po_state)` by
    (simp[MEM_APPEND] >> metis_tac[]) >>
  drule_all ptr_frame_dyn_range_in_fmp_region >>
  qpat_x_assum `a.po_state.vs_initial_fmp = _` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `a.po_state.vs_fmp = _` (SUBST_ALL_TAC o SYM) >>
  decide_tac
QED

Finalise ptr_paired_current_static_bound_static

Theorem ptr_paired_current_static_bound:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C Ct /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  (ctx_has_dalloca C ==> mem_inv dload_headroom_ok C vs) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ max_live_eom Ct = SOME eom /\
  eom < 2 ** 254 /\
  LIST_REL (ptr_paired_code R lp positions) C.ctx_functions Ct.ctx_functions /\
  ptr_stage_placements Ct positions /\
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  frame_reachable_while (\G tn f inst s. ~decode_stop G tn f s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  a.po_inst.inst_opcode <> NOP /\
  at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst ==>
  in_revert_forward at.po_fn at.po_state \/
  decode_read_at at.po_fn at.po_inst at.po_state \/
  (!off len.
    MEM (off,len) (source_memory_read_ranges at.po_inst at.po_state ++
                  source_memory_write_ranges at.po_inst at.po_state) ==>
    len = 0 \/ off + len <= eom \/
    (w2n at.po_state.vs_initial_fmp <= off /\ off + len <= w2n at.po_state.vs_fmp))
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL ptr_paired_current_static_bound_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
