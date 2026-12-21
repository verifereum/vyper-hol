Theory o2StaleRunCarry
Ancestors
  o2DseStale o2PtrRunDriver o1FrameLockstep frameExecutionHistory
  ptrDiscipline decodeStopReach decodeAbortDefs contextCodegenRel
  venomExecSemantics venomExecProofs venomInst venomState ptrSafeRun
  frameHistoryDefinitions o2PtrProvenance memLocDefs list rich_list

(* ===== Run driver: the stale fact ===== *)

(* Every target history at a guarded point either ends at an instruction
   with no memory access or pulls back to a source history, related by H. *)
Definition hist_pulls_back_def:
  hist_pulls_back vs vs' C C' H <=>
    !stk' PG' G' tn' fn' j t hs' h'.
      frame_history vs' C' stk' PG' G' tn' fn' j t hs' h' /\
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        vs' C' stk' PG' G' tn' fn' j t /\ ~decode_stop G' tn' fn' t ==>
      (!stale. dse_stale_access_ok stale j t) \/
      ?stk PG G tn fn i s hs h.
        frame_history vs C stk PG G tn fn i s hs h /\
        frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
          vs C stk PG G tn fn i s /\ ~decode_stop G tn fn s /\
        H (fn,PG,h,i,s) (fn',PG',h',j,t)
End

Definition stale_boundary_ok_def:
  stale_boundary_ok H <=>
    !fn PG h i s fn' PG' h' j t.
      H (fn,PG,h,i,s) (fn',PG',h',j,t) /\
      dse_stale_access_ok (dse_stale_vars fn PG h) i s ==>
      dse_stale_access_ok (dse_stale_vars fn' PG' h') j t
End

Theorem driver_stale_run_carry:
  o2_stale_run_ok C vs /\ hist_pulls_back vs vs' C C' H /\ stale_boundary_ok H ==>
  o2_stale_run_ok C' vs'
Proof
  simp[o2_stale_run_ok_def, hist_pulls_back_def, stale_boundary_ok_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!stk' PG' G' tn' fn' j t hs' h'. _ ==> _`
    (drule_all_then (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) >>
  metis_tac[]
QED

(* ===== Run driver: the SETFMP fact ===== *)

Definition setfmp_boundary_ok_def:
  setfmp_boundary_ok vs C C' B <=>
    !stk PG G tn fn i s stk' PG' G' tn' fn' j t fuel t2.
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        vs C stk PG G tn fn i s /\ ~decode_stop G tn fn s /\
      B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
      j.inst_opcode = SETFMP /\ step_inst fuel C' j t = OK t2 ==>
      i.inst_opcode = SETFMP /\
      ?fuel0 s2. step_inst fuel0 C i s = OK s2 /\ s2.vs_fmp = t2.vs_fmp
End

Theorem driver_setfmp_run_carry:
  o2_setfmp_run_ok C vs /\ ptr_run_ok F lo C vs /\
  boundary_run_ok F lo vs C B /\ pulls_back F vs vs' C C' B /\
  setfmp_boundary_ok vs C C' B ==>
  o2_setfmp_run_ok C' vs'
Proof
  simp[o2_setfmp_run_ok_def, ptr_run_ok_def, boundary_run_ok_def,
       pulls_back_def, setfmp_boundary_ok_def] >>
  qabbrev_tac `Q = \G tn fn (i:instruction) s. ~decode_stop G tn fn s` >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `frame_reachable_while F Q vs' C' stk' PG' G' tn' fn' j t` >>
  rename1 `step_inst fuel C' j t = OK t2` >>
  qpat_assum `!stk PG G tn fn i s. _ ==> pullback_or_stopped F _ _ _ _ _ _ _ _ _ _ _`
    (fn th => qpat_assum `frame_reachable_while F Q vs' C' _ _ _ _ _ _ _`
      (mp_tac o MATCH_MP (SPEC_ALL th))) >>
  PURE_REWRITE_TAC [pullback_or_stopped_def, pullback_at_def] >> BETA_TAC >>
  disch_then (DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) >>
  rename1 `B stk PG G tn fn i s stk' PG' G' tn' fn' j t` >>
  `ptr_state_ok lo G tn fn i s` by
    (qpat_assum `!stk PG G tn fn inst s. _ ==> _ /\ _` drule >>
     simp[]) >>
  `alloc_bound_ok s t` by
    (qpat_assum `!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
          _ ==> _ /\ alloc_bound_ok s t`
        (drule_all_then (ACCEPT_TAC o CONJUNCT2))) >>
  `t.vs_fmp = s.vs_fmp` by fs[alloc_bound_ok_def] >>
  qpat_assum `!stk PG G tn fn i s stk' PG' G' tn' fn' j t fuel t2. _ ==> _`
    (drule_all_then strip_assume_tac) >>
  metis_tac[]
QED

(* ===== Decode-abort windows ===== *)

Triviality decode_prefix_active_window:
  wf_function fn /\ active_inst fn inst s /\ in_decode_abort_prefix fn s ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  (!fuel C t. step_inst fuel C inst s = OK t ==>
    ?bb. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
         pure_decode_run (DROP (SUC s.vs_inst_idx) bb.bb_instructions)
           (t with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  simp[in_decode_abort_prefix_def] >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (irule active_inst_selected_block >> simp[] >>
     metis_tac[wf_lookup_block]) >>
  drule_all_then strip_assume_tac decode_abort_prefix_step >>
  simp[] >> rpt strip_tac >>
  drule_all_then strip_assume_tac decode_abort_prefix_step_ok >>
  qexists_tac `bb` >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `t = _ with vs_vars := _` (pure_once_rewrite_tac o single) >> simp[]
QED

Triviality decode_history_prefix_at_endpoint:
  frame_history vs C stk PG G tn fn inst s hs h /\
  ((!p. MEM p (FRONT h) ==> ~in_decode_abort_prefix fn (SND p)) \/
   in_decode_abort_prefix fn s) /\
  MEM p h /\ in_decode_abort_prefix fn (SND p) ==>
  in_decode_abort_prefix fn s
Proof
  strip_tac >> drule frame_history_current_endpoint >> strip_tac >>
  `MEM p (FRONT h) \/ p = (inst,s)` by
    (qpat_x_assum `MEM p h` (fn th =>
       qpat_assum `h <> []` (fn ne =>
         mp_tac (PURE_ONCE_REWRITE_RULE [GSYM (MATCH_MP (SPEC_ALL APPEND_FRONT_LAST) ne)] th))) >>
     simp[]) >>
  metis_tac[pairTheory.SND]
QED

Triviality decode_history_window:
  !vs C stk PG G tn fn inst s hs h.
    frame_history vs C stk PG G tn fn inst s hs h ==>
    EVERY wf_function C.ctx_functions ==>
    ((!p. MEM p (FRONT h) ==> ~in_decode_abort_prefix fn (SND p)) \/
     ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s) /\
    LIST_REL (\f h. EVERY (\p. ~in_decode_abort_prefix f.cf_fn (SND p)) h) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac
  >- simp[FRONT_DEF]
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >- simp[FRONT_APPEND, FRONT_DEF, EVERY_MEM]
QED

val decode_history_input_tac =
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `EVERY wf_function _.ctx_functions ==> _`
    (fn th => mp_tac th >> impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  drule frame_history_erasure >>
  disch_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member)) >>
  fs[EVERY_MEM] >>
  qpat_assum `!e. MEM e _ ==> wf_function e` (drule_then assume_tac)

Resume decode_history_window[next]:
  decode_history_input_tac >> simp[FRONT_APPEND, FRONT_DEF] >>
  simp[DISJ_EQ_IMP] >> strip_tac >>
  `in_decode_abort_prefix fn s` by
    (irule decode_history_prefix_at_endpoint >>
     metis_tac[decode_pure_suffix_abort_prefix]) >>
  drule_all_then strip_assume_tac decode_prefix_active_window >>
  first_x_assum drule >> simp[]
QED

Resume decode_history_window[block]:
  decode_history_input_tac >> simp[FRONT_APPEND, FRONT_DEF] >>
  disj1_tac >> rpt strip_tac >>
  `in_decode_abort_prefix fn s` by
    (irule decode_history_prefix_at_endpoint >>
     metis_tac[decode_pure_suffix_abort_prefix]) >>
  drule_all_then strip_assume_tac decode_prefix_active_window >> fs[]
QED

Resume decode_history_window[call]:
  decode_history_input_tac >> simp[FRONT_DEF, EVERY_MEM] >>
  rpt strip_tac >>
  rename1 `frame_history _ _ _ _ _ _ caller _ s _ h` >>
  `in_decode_abort_prefix caller s` by
    (irule decode_history_prefix_at_endpoint >>
     metis_tac[decode_pure_suffix_abort_prefix]) >>
  drule_all_then strip_assume_tac decode_prefix_active_window >> fs[]
QED

Finalise decode_history_window[local]

(* After a point in a decode-abort prefix the frame runs only the window:
   pure operand-only steps, ASSERT and NOP. *)
Theorem decode_prefix_history_tail:
  frame_history vs C stk PG G tn fn inst s hs h /\ EVERY wf_function C.ctx_functions /\
  i < k /\ k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL i h)) ==>
  pure_decode_opcode (FST (EL k h)).inst_opcode \/
  (FST (EL k h)).inst_opcode = ASSERT \/ (FST (EL k h)).inst_opcode = NOP
Proof
  strip_tac >>
  Cases_on `EL k h` >>
  rename1 `EL k h = (j,t)` >>
  drule_all_then strip_assume_tac frame_history_prefix >>
  qpat_assum `frame_history _ _ _ _ _ _ _ _ _ _ (TAKE _ _)`
    (mp_tac o MATCH_MP (SPEC_ALL decode_history_window)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC kall_tac) >>
  `MEM (EL i h) (FRONT (TAKE (SUC k) h))` by
    (simp[FRONT_TAKE, MEM_EL] >> qexists_tac `i` >> simp[EL_TAKE]) >>
  `wf_function fn /\ active_inst fn j t` by
    (qpat_assum `frame_history _ _ _ _ _ _ _ j t _ (TAKE _ _)` (fn th =>
       assume_tac (MATCH_MP frame_history_active th) >>
       assume_tac (MATCH_MP (SPEC_ALL frame_reachable_functions_member)
         (MATCH_MP frame_history_erasure th))) >>
     fs[EVERY_MEM]) >>
  `?bb. get_instruction bb t.vs_inst_idx = SOME j /\
        pure_decode_run (DROP t.vs_inst_idx bb.bb_instructions) t` by
    (metis_tac[active_inst_selected_block, wf_lookup_block]) >>
  drule_all_then strip_assume_tac decode_suffix_pure_head >> fs[]
QED

Theorem dse_stale_access_ok_window:
  pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT \/
  inst.inst_opcode = NOP ==>
  dse_stale_access_ok stale inst s
Proof
  Cases_on `inst.inst_opcode` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def,
       dse_stale_access_ok_def, mem_read_ops_def, mem_write_ops_def]
QED
