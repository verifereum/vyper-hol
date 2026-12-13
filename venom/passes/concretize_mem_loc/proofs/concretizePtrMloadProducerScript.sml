Theory concretizePtrMloadProducer
Ancestors concretizePtrOrdinaryNext concretizePtrMloadExecution concretizePtrMstoreProducer
  concretizePtrPairedNextAttach
  concretizePtrMloadEndpoint concretizePtrPairedPrefix concretizePtrPairedFields
  concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrSourceOwnership concretizePtrChronologicalHistory
  concretizePtrActivationChronology
  concretizePtrAllocationSize concretizePtrDeletedGapHistory
  concretizePtrTaggedSupport concretizePtrLedgerProbe concretizePtrLedgerAlignment
  concretizePtrPrefixLedger concretizePtrSharedFields concretizePtrEventEmbedding
  concretizePtrStagePlacements concretizePtrDeletedGaps concretizePtrExecutedCoverage
  concretizeStepStructure concretizeStepShape
  concretizeStepRetpc concretizeStageShape ptrDiscipline o1PassContract
  o1ScheduleDecomp unitShapeDefs passSimulationDefs venomExecProofs
  unitLabelMapIdentity contextCodegenRel codegenRel
  venomWf cfgWf venomExecSemantics venomState venomInst
  concretizePtrValueTransport concretizePtrOpaqueRetpc
  concretizePtrComparisonTransport finite_map list arithmetic

Theorem ptr_paired_prefix_mload_static:
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                         (EL n h).po_fn (EL n h).po_state) done /\
  frame_reachable_while (\G tn f inst s. ~decode_stop G tn f s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  a.po_inst.inst_opcode = MLOAD /\ ptr_chrono_step C' at zt ==>
  ?z TG'.
    TG' = step_prov PT TG a.po_inst z.po_state /\
    ptr_paired_prefix R lp positions lo vs C C'
      (h ++ [z]) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
      tokens registry births PT TG' saved entries
      (H ++ [(tokens,registry,births,PT,TG',saved,entries)]) calls ws
Proof
  strip_tac >>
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
  `at.po_inst = a.po_inst` by
    (qpat_x_assum `ptr_paired_cursor lp a at` mp_tac >>
     simp[ptr_paired_cursor_def] >> strip_tac >>
     `a.po_state.vs_inst_idx = EL at.po_state.vs_inst_idx indices` by
       (spose_not_then assume_tac >>
        `a.po_state.vs_inst_idx < EL at.po_state.vs_inst_idx indices` by decide_tac >>
        qpat_x_assum `!k. _ ==> _.inst_opcode = NOP`
          (qspec_then `a.po_state.vs_inst_idx` mp_tac) >> simp[] >>
        qpat_x_assum `a.po_inst = _` SUBST_ALL_TAC >> gvs[]) >>
     drule ptr_ledger_alignment_cursor >> strip_tac >>
     first_x_assum (qspec_then `at.po_state.vs_inst_idx` mp_tac) >> simp[] >>
     strip_tac >> gvs[concretize_positions_unchanged]) >>
  qpat_assum `ptr_chrono_step C' at zt` mp_tac >>
  once_rewrite_tac[ptr_chrono_step_cases] >>
  simp[ptr_observe_def, ptr_observation_component_equality] >>
  strip_tac >> gvs[is_terminator_def]
  >- suspend "successor"
  >> qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac
  >> simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def, AllCaseEqs()]
QED

Resume ptr_paired_prefix_mload_static[successor]:
  `?post. step_inst 0 C a.po_inst a.po_state = OK post /\
     ptr_mixed_vars births positions (step_prov PT TG a.po_inst post)
       (step_taint a.po_inst a.po_state post a.po_taint)
       a.po_fn at.po_fn post s'` by
    (drule ptr_paired_mload_execution_back_static >> simp[] >>
     disch_then (qspecl_then [`zt`,`rpolicy`,`names`,`0`,`s'`] mp_tac) >>
     (impl_tac >-
       (qpat_x_assum `step_inst fuel C' _ _ = OK _` mp_tac >>
        simp[step_inst_non_invoke])) >> simp[]) >>
  `?i. active_inst a.po_fn i (post with vs_inst_idx := SUC a.po_state.vs_inst_idx)` by
    suspend "source_cursor" >>
  qabbrev_tac `z = ptr_ledger_next a i post` >>
  qabbrev_tac `TG' = step_prov PT TG a.po_inst z.po_state` >>
  qexists_tac `z` >> qunabbrev_tac `TG'` >>
  suspend "assembly"
QED

Resume ptr_paired_prefix_mload_static[source_cursor]:
  `EVERY bb_well_formed a.po_fn.fn_blocks` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `post.vs_current_bb = a.po_state.vs_current_bb` by
    (qpat_x_assum `step_inst 0 C _ _ = OK post` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def, AllCaseEqs()] >>
     strip_tac >> gvs[update_var_def]) >>
  qpat_assum `active_inst a.po_fn a.po_inst a.po_state`
    (mp_then Any mp_tac ptr_ordinary_next_active) >>
  disch_then irule >> simp[is_terminator_def]
QED
Resume ptr_paired_prefix_mload_static[assembly]:
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels at.po_fn)` by
    (fs[ptr_paired_code_def] >> metis_tac[fn_labels_def, concretize_positions_labels]) >>
  drule ptr_paired_stage_local_allocas >>
  disch_then (qspecl_then [`o1_walk_view rpolicy 2`,`rpolicy`] mp_tac) >>
  simp[] >> strip_tac >>
  `ptr_paired_sample positions z zt
     (tokens,registry,births,PT,step_prov PT TG a.po_inst z.po_state,saved,entries)` by
    suspend "sample" >>
  `ptr_paired_params positions z zt
     (tokens,registry,births,PT,step_prov PT TG a.po_inst z.po_state,saved,entries)` by
    suspend "params" >>
  drule ptr_paired_prefix_ordinary_nonwrite >> disch_then irule >>
  simp[Abbr `z`, ptr_ledger_next_def, ptr_observe_def, is_terminator_def,
       ptr_tagged_step_def, step_prov_def, out_prov_def,
       step_writes_def, source_memory_write_ranges_def, fixed_source_write_range_def,
       range_bytes_def] >>
  qpat_x_assum `step_inst 0 C _ _ = OK post` mp_tac >>
  qpat_x_assum `step_inst fuel C' _ _ = OK s'` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[update_var_def]
QED

Resume ptr_paired_prefix_mload_static[sample]:
  qpat_x_assum `step_inst 0 C _ _ = OK post` mp_tac >>
  qpat_x_assum `step_inst fuel C' _ _ = OK s'` mp_tac >>
  simp[step_inst_non_invoke] >>
  PURE_REWRITE_TAC[step_inst_base_def] >> ASM_REWRITE_TAC[] >>
  simp[exec_read1_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  simp[ptr_paired_sample_def, Abbr `z`, ptr_ledger_next_def, ptr_observe_def] >>
  reverse conj_tac
  >- (fs[ptr_paired_sample_def] >>
      irule concretizePtrRequestHistoryTheory.ptr_history_content_masks >>
      qexists_tac `a.po_taint` >>
      simp[step_taint_def, set_var_taint_def, store_taint_def,
           adopt_reset_def, imm_taint_def]) >>
  qpat_x_assum `ptr_mixed_vars _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `_.inst_opcode = MLOAD` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> strip_tac >>
  qmatch_goalsub_abbrev_tac `step_prov PT TG _ ps` >>
  qmatch_goalsub_abbrev_tac `ptr_mixed_vars _ _ _ _ _ _ ps pt` >>
  simp[ptr_mixed_vars_def, ptr_opaque_env_def, lookup_var_def,
       step_prov_def, out_prov_def] >> metis_tac[]
QED
Resume ptr_paired_prefix_mload_static[params]:
  qpat_x_assum `step_inst 0 C _ _ = OK post` mp_tac >>
  qpat_x_assum `step_inst fuel C' _ _ = OK s'` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, exec_read1_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  fs[ptr_paired_params_def, Abbr `z`, ptr_ledger_next_def, ptr_observe_def,
     update_var_def]
QED
Finalise ptr_paired_prefix_mload_static

Theorem ptr_paired_prefix_mload:
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                         (EL n h).po_fn (EL n h).po_state) done /\
  frame_reachable_while (\G tn f inst s. ~decode_stop G tn f s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  a.po_inst.inst_opcode = MLOAD /\ ptr_chrono_step C' at zt ==>
  ?z TG'.
    TG' = step_prov PT TG a.po_inst z.po_state /\
    ptr_paired_prefix R lp positions lo vs C C'
      (h ++ [z]) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
      tokens registry births PT TG' saved entries
      (H ++ [(tokens,registry,births,PT,TG',saved,entries)]) calls ws
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL ptr_paired_prefix_mload_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
