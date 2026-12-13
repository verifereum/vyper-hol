Theory functionInlinerScopedTerminal
Ancestors
  functionInlinerSiteReplayExit functionInlinerSiteRun functionInlinerSiteInv
  functionInlinerSiteShape functionInlinerRestoreDiscipline
  functionInlinerContract functionInlinerDecodeHeadroom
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
