Theory functionInlinerScopedRoom
Ancestors
  functionInlinerSiteFitHistory functionInlinerSiteFitStatic
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteRel
  functionInlinerSiteInv functionInlinerRestoreDiscipline
  functionInlinerDecodeHeadroom functionInlinerContract functionInlinerSiteGuard
  loweringCallBudgetHistory decodeAbortDefs decodeStopReach ptrDiscipline
  unitMemInv unitTransformDefs contextRawReachable frameRawProjection
  venomInst venomState venomWf list arithmetic words

Definition inl_room_decoder_position_def:
  inl_room_decoder_position fn s <=>
    ?bb m.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = ASSERT /\
      !k. s.vs_inst_idx <= k /\ k < m ==>
        inl_decode_suffix_opcode (EL k bb.bb_instructions) \/
        (k = s.vs_inst_idx /\
         MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])
End

Definition inl_room_restore_interior_def:
  inl_room_restore_interior fn s <=>
    ?bb opening a mids closing r.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      extend_restore_ok fn.fn_blocks opening a mids closing r /\
      inl_restore_inside opening a mids closing r bb s.vs_inst_idx
End

Definition inl_room_fmp_position_def:
  inl_room_fmp_position fn inst s <=>
    inst.inst_opcode = DALLOCA \/
    (inl_room_decoder_position fn s /\ ~inl_room_restore_interior fn s)
End

Definition inl_scoped_headroom_at_def:
  inl_scoped_headroom_at C fn inst s <=>
    s.vs_alloca_next < 2 ** 254 /\
    (ctx_has_dalloca C /\ inl_room_fmp_position fn inst s ==>
     w2n s.vs_fmp < 2 ** 254)
End

Theorem inl_room_decoder_position_splice:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  inl_room_decoder_position f.if_fn f.if_state ==>
  inl_room_decoder_position a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_room_decoder_position_def] >>
  `!k. f.if_state.vs_inst_idx <= k /\ k <= m ==>
      (pure_decode_opcode (EL k bb.bb_instructions).inst_opcode \/
       MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) \/
      ((EL k bb.bb_instructions).inst_opcode = NOP /\
       (EL k bb.bb_instructions).inst_operands = [] /\
       (EL k bb.bb_instructions).inst_outputs = [])` by
    (rpt strip_tac >> Cases_on `k = m` >> simp[] >>
     `k < m` by decide_tac >>
     qpat_x_assum `!k. _ ==> _` (qspec_then `k` mp_tac) >>
     simp[inl_decode_suffix_opcode_def] >> metis_tac[]) >>
  drule_all inl_site_decode_window_layout >> strip_tac >>
  qexistsl_tac [`tb`, `m - cut`] >>
  `m - cut < LENGTH tb.bb_instructions /\
    (EL (m - cut) tb.bb_instructions).inst_opcode = ASSERT` by
    (qpat_assum `!k. cut <= k /\ k <= m ==> _` (qspec_then `m` mp_tac) >>
     simp[] >> `cut <= m` by decide_tac >> simp[]) >>
  `a.ia_state.vs_inst_idx <= m - cut` by decide_tac >>
  simp[] >>
  rpt strip_tac >>
  qabbrev_tac `j = k + cut` >>
  `f.if_state.vs_inst_idx <= j /\ j < m /\ j - cut = k` by
    (fs[Abbr `j`] >> decide_tac) >>
  `inl_decode_suffix_opcode (EL j bb.bb_instructions) \/
    (j = f.if_state.vs_inst_idx /\
     MEM (EL j bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])` by
    (qpat_assum `!k. f.if_state.vs_inst_idx <= k /\ k < m ==> _`
       (qspec_then `j` mp_tac) >> simp[]) >>
  qpat_assum `!k. cut <= k /\ k <= m ==> _` (qspec_then `j` mp_tac) >>
  `cut <= j /\ j <= m` by decide_tac >>
  simp[inl_decode_suffix_opcode_def, inl_operands_mapped_def] >>
  fs[inl_decode_suffix_opcode_def, inl_operands_mapped_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality inl_scoped_headroom_monotone:
  s.vs_alloca_next <= t.vs_alloca_next /\ w2n s.vs_fmp <= w2n t.vs_fmp /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  (inl_room_fmp_position fn inst s ==> inl_room_fmp_position tfn ti t) /\
  inl_scoped_headroom_at C' tfn ti t ==>
  inl_scoped_headroom_at C fn inst s
Proof
  simp[inl_scoped_headroom_at_def] >> metis_tac[LESS_EQ_LESS_TRANS]
QED

Theorem inl_scoped_headroom_boundary:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ wf_function fn /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (inl_room_restore_interior a.ia_fn a.ia_state ==> inl_room_restore_interior fn s) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_scoped_headroom_at C' a.ia_fn a.ia_inst a.ia_state ==>
  inl_scoped_headroom_at C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inl_site_boundary_frontier >> strip_tac >>
  `f.if_fn = fn /\ f.if_state = s /\ inl_site_frame_position site f fs a /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    fs[inl_site_boundary_def] >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
    (qpat_assum `f.if_state = s` (SUBST1_TAC o SYM) >>
     fs[inl_R_def, LET_THM]) >>
  `i.inst_opcode = DALLOCA ==> a.ia_inst.inst_opcode = DALLOCA` by
    (strip_tac >>
     `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\
       ~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
     drule_all inl_fit_boundary_value_inst >> simp[]) >>
  `inl_room_decoder_position fn s ==>
    inl_room_decoder_position a.ia_fn a.ia_state` by
    (strip_tac >>
     mp_tac (Q.INST [`f` |-> `f`, `a` |-> `a`, `fs` |-> `fs`]
       (SPEC_ALL inl_room_decoder_position_splice)) >> simp[]) >>
  irule inl_scoped_headroom_monotone >>
  qexistsl_tac [`C'`, `a.ia_state`, `a.ia_fn`, `a.ia_inst`] >>
  fs[inl_room_fmp_position_def] >> metis_tac[]
QED

Theorem inl_fit_scoped_headroom:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ wf_function fn /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (inl_room_restore_interior a.ia_fn a.ia_state ==> inl_room_restore_interior fn s) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  mem_inv inl_scoped_headroom_at C' vs ==>
  inl_scoped_headroom_at C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_fit_at_def] >>
  drule inl_site_boundary_frontier >> strip_tac >>
  `inl_scoped_headroom_at C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[mem_inv_raw_reachable] >> metis_tac[]) >>
  drule_all inl_scoped_headroom_boundary >> simp[]
QED

Theorem inl_reach_aligned_scoped_headroom:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ wf_function s.rc_fn /\
  inl_reach_aligned vs C C' lo D site s t w /\
  (inl_room_restore_interior t.rc_fn t.rc_state ==>
   inl_room_restore_interior s.rc_fn s.rc_state) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_scoped_headroom_at C' t.rc_fn t.rc_inst t.rc_state ==>
  inl_scoped_headroom_at C s.rc_fn s.rc_inst s.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_reach_aligned_def] >>
  `inl_room_restore_interior w.rw_activation.ia_fn w.rw_activation.ia_state ==>
   inl_room_restore_interior s.rc_fn s.rc_state` by simp[] >>
  `inl_scoped_headroom_at C' w.rw_activation.ia_fn w.rw_activation.ia_inst
     w.rw_activation.ia_state` by simp[] >>
  drule_all inl_scoped_headroom_boundary >> simp[]
QED

Definition inl_scoped_checked_reachable_def:
  inl_scoped_checked_reachable vs C stk PG G tn fn i s <=>
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    frame_reachable_while
      (\G tn fn inst s. inliner_allocation_fits vs C inst s /\
        inl_scoped_headroom_at C fn inst s /\ ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s
End

Triviality inl_scoped_while_strengthen:
  !Q vs C stk PG G tn fn inst s.
    frame_reachable_while Q vs C stk PG G tn fn inst s ==>
    (!stk PG G tn fn inst s.
       frame_reachable vs C stk PG G tn fn inst s /\ Q G tn fn inst s ==>
       R G tn fn inst s) ==>
    frame_reachable_while R vs C stk PG G tn fn inst s
Proof
  ho_match_mp_tac frame_reachable_while_strongind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >- (irule frame_reachable_while_entry >> metis_tac[])
  >- (irule frame_reachable_while_next >> simp[] >>
      metis_tac[frame_reachable_while_unrestricted])
  >- (irule frame_reachable_while_block >> simp[] >>
      metis_tac[frame_reachable_while_unrestricted])
  >- (irule frame_reachable_while_call >> simp[] >>
      metis_tac[frame_reachable_while_unrestricted]) >>
  irule frame_reachable_while_ret >> simp[] >>
  metis_tac[frame_reachable_while_unrestricted]
QED

Theorem inl_scoped_checked_reachable_from_fits:
  EVERY wf_function C.ctx_functions /\ inlined_frames_fit vs C /\
  inlined_dallocas_fit vs C /\ mem_inv inl_scoped_headroom_at C vs /\
  frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s ==>
  inl_scoped_checked_reachable vs C stk PG G tn fn i s /\
  inl_scoped_headroom_at C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!a b c d f j t. frame_reachable vs C a b c d f j t ==>
      raw_reachable vs C f j t` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  `raw_reachable vs C fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `!f j t. raw_reachable vs C f j t ==>
      inliner_allocation_fits vs C j t /\ inl_scoped_headroom_at C f j t` by
    (fs[inlined_frames_fit_def, inlined_dallocas_fit_def, inliner_allocation_fits_def,
        mem_inv_raw_reachable] >> metis_tac[]) >>
  `vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (fs[inlined_frames_fit_def] >> metis_tac[]) >>
  simp[inl_scoped_checked_reachable_def] >>
  drule inl_scoped_while_strengthen >> disch_then irule >> metis_tac[]
QED
