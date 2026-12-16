Theory requestCutEventAbort
Ancestors
  requestCutNativeEventCover dftGasInvReachSlice dftGasInvPrefixRun
  dftGasToListReachBoundary[qualified] dftWf[qualified]
  dftGasOracleDefs venomExecSemantics venomInst venomState venomWf list arithmetic

Theorem inv_ev_prefix_split_at[local]:
  !m n s t. inv_ev_prefix orc p d ctx bb (m + n) s t ==>
    ?u. inv_ev_prefix orc p d ctx bb m s u /\ inv_ev_prefix orc p d ctx bb n u t
Proof
  Induct >> simp[ADD_CLAUSES, inv_ev_prefix_suc] >> metis_tac[]
QED

Theorem event_visit_ordered_prefix:
  EVERY wf_function C.ctx_functions /\
  ev_reachable orc initial C p d fn x s /\
  ev_reachable orc initial C p d fn i t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx <= t.vs_inst_idx ==>
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME x /\
    inv_ev_prefix orc p d C bb (t.vs_inst_idx - s.vs_inst_idx) s t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function fn` by metis_tac[dftGasToListReachBoundaryTheory.ev_reachable_wf_function] >>
  `EVERY (\f. EVERY (\b. ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions))
      f.fn_blocks) C.ctx_functions` by
    (fs[EVERY_MEM] >> metis_tac[dftWfTheory.wf_fn_block_inst_ids_distinct]) >>
  qpat_assum `ev_reachable orc initial C p d fn x s`
    (mp_tac o MATCH_MP inv_ev_reachable_slice) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`before`, `entry`, `first`, `bb`, `m`] strip_assume_tac) >>
  qpat_assum `ev_reachable orc initial C p d fn i t`
    (mp_tac o MATCH_MP inv_ev_reachable_slice) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`before'`, `entry'`, `first'`, `bb'`, `n`] strip_assume_tac) >>
  `entry.vs_current_bb = entry'.vs_current_bb` by metis_tac[] >>
  `bb = bb'` by gvs[] >>
  `first = first'` by gvs[] >>
  `entry = entry'` by metis_tac[request_cut_event_visit_unique] >>
  `m <= n` by gvs[] >>
  `m + (n - m) = n` by decide_tac >>
  `?u. inv_ev_prefix orc p d C bb m entry u /\
       inv_ev_prefix orc p d C bb (n - m) u t` by
    (irule inv_ev_prefix_split_at >> gvs[]) >>
  `u = s` by metis_tac[inv_ev_prefix_unique] >>
  qexists_tac `bb` >> gvs[]
QED

Theorem event_visit_after_abort_impossible:
  EVERY wf_function C.ctx_functions /\
  EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
    f.fn_blocks) C.ctx_functions /\ wf_function fn /\
  ev_reachable orc initial C p d fn x s /\
  ev_reachable orc initial C p d fn i t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx < t.vs_inst_idx /\
  (!fuel. ev_step orc p d fuel C x s = Abort ab post) ==> F
Proof
  strip_tac >>
  `s.vs_inst_idx <= t.vs_inst_idx` by decide_tac >>
  drule_all event_visit_ordered_prefix >> strip_tac >>
  Cases_on `t.vs_inst_idx - s.vs_inst_idx` >> gvs[inv_ev_prefix_suc] >>
  metis_tac[]
QED
