Theory functionInlinerScopedTerminal
Ancestors
  functionInlinerScopedBoundary functionInlinerSiteReplayTerminalCut
  o2FunctionInlinerContract frameJointTransition
  functionInlinerSiteReplayExit functionInlinerSiteRun functionInlinerSiteInv
  functionInlinerSiteShape functionInlinerRestoreDiscipline
  functionInlinerContract functionInlinerDecodeHeadroom functionInlinerScopedRoom
  loweringCallBudgetHistory pointerConfinedDefs
  frameRawProjection contextRawReachable o1LowerDloadOccurrence
  decodeAbortDefs ptrDiscipline venomWf reachableNonhalted o1PassContract unitTransformDefs

Theorem inl_scoped_terminal_decode_replay:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ptr_discipline F lo C vs /\ wf_function fn /\ fn_inst_wf fn /\
  o1_run_state_ok vs /\ cut_safe_decode_stop G tn fn s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_decode_forward_room sites dyn f a.ia_state /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `vs.vs_allocas = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_site_forward_projected_decode_prefix >> disch_tac >>
  fs[inl_site_boundary_projected_def] >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  `EVERY wf_function C.ctx_functions` by
    metis_tac[inliner_shape_context_functions] >>
  drule occ_frame_reachable_projection >> disch_tac >>
  `active_inst fn i s /\ ~s.vs_halted` by
    metis_tac[frame_reachable_raw, raw_reachable_active, frame_reachable_not_halted] >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
    fs[wf_function_def] >>
  mp_tac (Q.INST [`w` |-> `path`] inl_site_replay_decode_exit) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_scoped_terminal_restore_history_replay:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ptr_discipline F lo C vs /\ wf_function fn /\ fn_inst_wf fn /\
  o1_run_state_ok vs /\ cut_safe_decode_stop G tn fn s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_decode_forward_room sites dyn f a.ia_state /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  q.bp_fn = fn /\ q.bp_state = s /\
  inl_room_history_restore history pair q occurrence opening alloc mids closing restore /\
  extend_decode_window_ok fn opening alloc mids closing restore /\
  (EL alloc opening.bb_instructions).inst_outputs = [root] /\
  discarded owner SUBSET pointer_derived_vars fn {root} ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `extend_decode_window_ok q.bp_fn opening alloc mids closing restore /\
   discarded owner SUBSET pointer_derived_vars q.bp_fn {root}` by simp[] >>
  drule_all inl_room_history_restore_walk >> strip_tac >>
  `!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)` by
    metis_tac[optionTheory.SOME_11] >>
  drule_all inl_scoped_terminal_decode_replay >> simp[]
QED

Theorem inl_scoped_splice_result_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  run_context fuel C vs = r /\ terminates r /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ dead_wf D /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    C' vs ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (assume_tac o CONJUNCT1 o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inl_context_result_cases_at >>
  drule_all_then (qx_choosel_then [`start`,`path`,`qe`] (MAP_EVERY assume_tac o CONJUNCTS))
    inl_terminating_context_path_at >>
  drule_all_then (qx_choosel_then [`pre`,`suffix`,`qc`] (MAP_EVERY assume_tac o CONJUNCTS))
    inl_first_terminal_path >>
  namedCases_on `qc` ["stk PG G tn fn i s oms om hs h"] >>
  RULE_ASSUM_TAC (SIMP_RULE pure_ss [joint_config_case_def]) >>
  mp_tac (SPEC_ALL inl_scoped_terminal_prefix_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `cut_safe_decode_stop G tn fn s \/ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
