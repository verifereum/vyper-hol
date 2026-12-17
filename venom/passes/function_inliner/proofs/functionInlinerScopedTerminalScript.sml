Theory functionInlinerScopedTerminal
Ancestors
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
