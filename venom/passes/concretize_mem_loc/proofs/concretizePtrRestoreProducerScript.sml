Theory concretizePtrRestoreProducer
Ancestors
  o2ConcretizeSharedPilotScratch
  o2UnitShapeDefs[qualified]
  o2PassContract[qualified]
  concretizeAnalysisMetadataSchedule[qualified]
  decodeStopReach decodeAbortDefs
  concretizePtrRestoreOwnership concretizePtrDallocaProducer concretizePtrOrdinaryNext
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrStructuralTranscript
  concretizePtrStructuralTrace concretizePtrChronologicalHistory concretizePtrDeletedGapHistory
  concretizePtrSourceOwnership concretizePtrOpaqueRetpc concretizePtrReturnTransport
  concretizePtrRequestHistory concretizePtrPairedNextAttach concretizePtrLedgerProbe
  concretizePtrExecutedCoverage concretizePtrStagePlacements concretizePtrOperationalOpcodes
  fmpRestoreEraseProps fmpRestoreRuntime frameRelocationCleanOperands o1PassContract o1ScheduleDecomp
  contextActiveInstProps ptrDiscipline unitShapeDefs concretizeStepStructure codegenRel opcodeClass cfgWf
  venomWf venomState venomInst venomExecSemantics memLocDefs finite_map list

Theorem ptr_paired_prefix_restore:
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  pre_fmp_syntax_ok a.po_fn /\ a.po_inst.inst_opcode = SETFMP /\
  taint_ok a.po_fn a.po_taint a.po_inst a.po_state /\
  at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
  ptr_chrono_step C' at zt ==>
  ?z. ptr_paired_prefix R lp positions lo vs C C'
    (h ++ [z]) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
    tokens registry births PT TG saved entries
    (H ++ [(tokens,registry,births,PT,TG,saved,entries)]) calls ws
Proof
  strip_tac >>
  drule ptr_paired_prefix_endpoint >> strip_tac >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  `frame_reachable F vs C a.po_stack a.po_params a.po_prov a.po_taint
    a.po_fn a.po_inst a.po_state` by
    (drule ptr_gap_ownership_history >> strip_tac >>
     drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def]) >>
  drule ptr_frame_context_membership >> strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_x_assum `frame_reachable F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `FLOOKUP TG v = NONE` by (drule_all ptr_source_ownership_dalloca_untagged >> simp[]) >>
  `opaque_use_ok a.po_fn` by
    (fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[]) >>
  `op_taint a.po_taint (Var v) = {}` by
    (qpat_assum `taint_ok _ _ _ _`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
     disch_then (qspec_then `Var v` mp_tac) >> simp[]) >>
  `EVERY (ptr_nonopaque_operand a.po_fn) a.po_inst.inst_operands` by
    (irule ptr_nonopaque_instruction_operands >> simp[]) >>
  `EVERY (\op. ptr_nonopaque_operand a.po_fn op /\ op_prov TG op = NONE /\
       op_taint a.po_taint op = {}) a.po_inst.inst_operands` by
    (qpat_x_assum `EVERY (ptr_nonopaque_operand _) _` mp_tac >> simp[op_prov_def]) >>
  `a.po_state.vs_labels = at.po_state.vs_labels` by
    (fs[ptr_paired_sample_def] >> metis_tac[ptr_history_content_labels]) >>
  `lookup_var v a.po_state = lookup_var v at.po_state` by
    (fs[ptr_paired_sample_def] >>
     drule_all ptr_mixed_scalar_operands_equal >>
     Cases_on `lookup_var v a.po_state` >> Cases_on `lookup_var v at.po_state` >>
     simp[eval_operands_def, eval_operand_def]) >>
  `at.po_inst = a.po_inst` by simp[concretize_positions_unchanged] >>
  qpat_assum `ptr_chrono_step C' at zt` mp_tac >>
  once_rewrite_tac[ptr_chrono_step_cases] >>
  simp[ptr_observe_def, ptr_observation_component_equality, is_terminator_def] >>
  strip_tac >> gvs[Excl "MEM"]
  >>~- ([`step_inst _ _ _ _ = IntRet _ _`],
    qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac >>
    simp[step_inst_non_invoke] >> strip_tac >>
    drule step_inst_base_intret_opcodes >> fs[]) >>
  suspend "advance"
QED

Resume ptr_paired_prefix_restore[advance]:
  `?w. lookup_var v at.po_state = SOME w /\ s' = at.po_state with vs_fmp := w` by
    (`step_inst_base a.po_inst at.po_state = OK s'` by
       (qpat_x_assum `step_inst _ _ _ _ = OK s'` mp_tac >> simp[step_inst_non_invoke]) >>
     drule_all setfmp_var_execution >> disch_then (fn eq => fs[eq])) >>
  qabbrev_tac `post = a.po_state with vs_fmp := w` >>
  `step_inst 0 C a.po_inst a.po_state = OK post` by
    (drule_all setfmp_var_execution >>
     disch_then (fn eq => simp[step_inst_non_invoke, eq, Abbr `post`]) >>
     qexists_tac `w` >> fs[]) >>
  `?i. active_inst a.po_fn i (post with vs_inst_idx := SUC a.po_state.vs_inst_idx)` by
    (`EVERY bb_well_formed a.po_fn.fn_blocks` by
       (fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
     qpat_assum `active_inst a.po_fn a.po_inst a.po_state`
       (mp_then Any mp_tac ptr_ordinary_next_active) >>
     disch_then irule >> simp[Abbr `post`, is_terminator_def]) >>
  qabbrev_tac `z = ptr_ledger_next a i post` >>
  qexists_tac `z` >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    (fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels at.po_fn)` by
    (fs[ptr_paired_code_def] >> metis_tac[fn_labels_def, concretize_positions_labels]) >>
  drule ptr_paired_stage_local_allocas >>
  disch_then (qspecl_then [`view`, `rpolicy`] mp_tac) >>
  simp[] >> strip_tac >>
  `ptr_paired_sample positions z zt (tokens,registry,births,PT,TG,saved,entries)` by
    (simp[ptr_paired_sample_def, Abbr `z`, Abbr `post`, ptr_ledger_next_def,
          ptr_observe_def, setfmp_var_taint] >>
     fs[ptr_paired_sample_def] >>
     conj_tac
     >- (irule ptr_mixed_vars_fields >> rpt (goal_assum (drule_at Any)) >> simp[]) >>
     irule ptr_history_content_masks >> qexists_tac `a.po_taint` >> simp[] >>
     irule ptr_history_content_fmp >> simp[]) >>
  `ptr_paired_params positions z zt (tokens,registry,births,PT,TG,saved,entries)` by
    fs[ptr_paired_params_def, Abbr `z`, Abbr `post`, ptr_ledger_next_def,
       ptr_observe_def, setfmp_var_taint] >>
  drule ptr_paired_prefix_ordinary_nonwrite >> disch_then irule >>
  simp[Abbr `z`, Abbr `post`, ptr_ledger_next_def, ptr_observe_def, ptr_tagged_step_def,
       step_prov_def, set_prov_def, DRESTRICT_UNIV, step_writes_def, is_terminator_def,
       source_memory_write_ranges_def, fixed_source_write_range_def, range_bytes_def] >>
  reverse conj_tac >- fs[] >>
  qexistsl_tac [`0`, `a.po_state with vs_fmp := w`] >> fs[]
QED
Finalise ptr_paired_prefix_restore

Theorem ptr_paired_prefix_restore_whole:
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  pre_fmp_syntax_ok a.po_fn /\ a.po_inst.inst_opcode = SETFMP /\
  ptr_discipline F lo C vs /\
  at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst /\
  ptr_chrono_step C' at zt ==>
  ?z. ptr_paired_prefix R lp positions lo vs C C'
    (h ++ [z]) z (ht ++ [zt]) zt (done ++ [LENGTH h - 1])
    tokens registry births PT TG saved entries
    (H ++ [(tokens,registry,births,PT,TG,saved,entries)]) calls ws
Proof
  assume_tac concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept >>
  strip_tac >>
  `frame_reachable F vs C a.po_stack a.po_params a.po_prov a.po_taint
    a.po_fn a.po_inst a.po_state` by
    (drule ptr_paired_prefix_transcript >> strip_tac >>
     drule ptr_structural_transcript_erasure >> strip_tac >>
     drule ptr_structural_trace_source >> strip_tac >>
     drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
    ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
    (irule decodeStopReachTheory.frame_reachable_while_not_decode_stop >> gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def] >>
     metis_tac[]) >>
  `taint_ok a.po_fn a.po_taint a.po_inst a.po_state` by
    metis_tac[ptr_discipline_def, ptr_state_ok_def] >>
  imp_res_tac o1_ctx_shape_implies_o2 >>
  drule_all ptr_paired_prefix_restore >> simp[]
QED
