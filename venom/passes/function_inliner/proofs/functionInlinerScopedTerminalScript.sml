Theory functionInlinerScopedTerminal
Ancestors
  functionInlinerTerminalPath functionInlinerScopedBoundary functionInlinerSiteGuard
  decodeStopReach lowerDloadPtrRawReachable unitMemInv frameJointTransition list pred_set
  functionInlinerSiteReplayExit functionInlinerSiteRun functionInlinerSiteInv
  functionInlinerSiteShape functionInlinerRestoreDiscipline
  functionInlinerRestoreContract functionInlinerSiteLayout
  functionInlinerContract functionInlinerDecodeHeadroom functionInlinerScopedRoom
  loweringCallBudgetHistory pointerConfinedDefs
  frameRawProjection contextRawReachable o1LowerDloadOccurrence
  decodeAbortDefs ptrDiscipline venomWf reachableNonhalted o1PassContract unitTransformDefs

Theorem inl_scoped_terminal_decode_replay:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ptr_discipline lo C vs /\ wf_function fn /\ fn_inst_wf fn /\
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

Theorem inl_scoped_terminal_outside_decode_replay:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ptr_discipline lo C vs /\ wf_function fn /\ fn_inst_wf fn /\
  o1_run_state_ok vs /\ cut_safe_decode_stop G tn fn s /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  ~inl_restore_interior_at a.ia_fn a.ia_state /\
  inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
    C' a.ia_fn a.ia_inst a.ia_state /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_site_frame_position site f fs a /\ f.if_fn = fn /\ f.if_state = s` by
    fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
  drule_then assume_tac inl_cut_safe_decode_stop_position >>
  `inl_room_decoder_position a.ia_fn a.ia_state` by
    (mp_tac (SPEC_ALL inl_room_decoder_position_splice) >> simp[]) >>
  `a.ia_state.vs_alloca_next < 2 ** 254 /\ (ctx_has_dalloca C ==> w2n a.ia_state.vs_fmp < 2 ** 254)` by
    (fs[inl_scoped_headroom_at_def, inl_room_fmp_position_def] >>
     metis_tac[inl_site_layout_has_dalloca]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then assume_tac inl_projected_decode_room_from_headroom >>
  drule_all inl_scoped_terminal_decode_replay >> simp[]
QED

Theorem inl_scoped_terminal_restore_history_replay:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  ptr_discipline lo C vs /\ wf_function fn /\ fn_inst_wf fn /\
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

Triviality inl_terminal_source_lookup:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inliner_shape_ok C /\ mem_inv raw_mem_ok C vs ==>
  wf_function fn /\ fn_inst_wf fn /\
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME i
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac inliner_shape_context_functions >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  drule_then assume_tac occ_frame_reachable_projection >>
  drule_all_then assume_tac frame_reachable_inliner_ctx >>
  `o1_fn_shape (reachable_ctx C) fn` by
    fs[inliner_shape_ok_def, o1_ctx_shape_def, EVERY_MEM] >>
  fs[o1_fn_shape_def, wf_function_def] >>
  drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  drule_then assume_tac raw_reachable_active >>
  metis_tac[active_inst_block_lookup]
QED

Theorem inl_scoped_splice_result_at:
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

Theorem inl_scoped_splice_result:
  run_context fuel C vs = r /\ terminates r /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ dead_wf D /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    C' vs ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inliner_site_inv`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_site_inv_def]) >>
  mp_tac (SPEC_ALL inl_boundary_checked_sources) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  drule_then assume_tac inliner_site_inv_wf >>
  drule_all_then assume_tac inl_context_result_cases >>
  drule_all inl_terminating_context_path >> strip_tac >>
  drule_all inl_first_terminal_path >>
  disch_then (qx_choosel_then [`pre`, `suffix`, `qc`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  namedCases_on `qc` ["stk PG G tn fn i s oms om hs h"] >>
  RULE_ASSUM_TAC (SIMP_RULE pure_ss [joint_config_case_def]) >>
  Cases_on `cut_safe_decode_stop G tn fn s`
  >- (`!fn i s. raw_reachable vs C' fn i s ==>
        inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s` by
        fs[mem_inv_raw_reachable] >>
      mp_tac (Q.INST [`start` |-> `q`] (SPEC_ALL inl_projected_prefix_decoder)) >>
      impl_tac >- (asm_rewrite_tac[] >> qexistsl_tac [`P`, `W'`] >> simp[]) >>
      strip_tac >>
      drule_all inl_terminal_source_lookup >> strip_tac >>
      drule_all inl_scoped_terminal_decode_replay >> simp[]) >>
  mp_tac (Q.INST [`start` |-> `q`] (SPEC_ALL inl_projected_prefix_boundary)) >>
  impl_tac >- (asm_rewrite_tac[] >> qexistsl_tac [`P`, `W'`] >> simp[]) >>
  strip_tac >>
  drule_all inl_terminal_source_lookup >> strip_tac >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by metis_tac[] >>
  qpat_x_assum `cut_safe_decode_stop _ _ _ _ \/ _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac
  >- (fs[] >>
      mp_tac (Q.INST [`inst` |-> `i`, `w` |-> `suffix`, `bb` |-> `bb'`]
        (SPEC_ALL inl_site_replay_projected_forward_exit)) >>
      simp[]) >>
  qpat_x_assum `JointConfig _ _ _ _ _ _ _ _ _ _ _ = qe` (SUBST_ALL_TAC o SYM) >>
  mp_tac (SPEC_ALL inl_site_replay_projected_exit) >>
  simp[]
QED
