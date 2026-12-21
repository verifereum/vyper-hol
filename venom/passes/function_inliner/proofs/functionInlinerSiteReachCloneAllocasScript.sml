Theory functionInlinerSiteReachCloneAllocas
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteRel
  functionInlinerSiteCall functionInlinerSiteGuard frameAllocationHistory
  o1PassContract unitTransformDefs o1LowerDloadOccurrence ptrDiscipline
  venomWf finite_map pred_set

Theorem inl_reach_clone_allocas:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [g] ==>
  w.rw_frame.if_state.vs_alloca_next = g.if_state.vs_alloca_next +
    inl_alloca_bytes w.rw_frame.if_state.vs_allocas /\
  INJ w.rw_frame.if_alloca_id (FDOM w.rw_frame.if_state.vs_allocas) UNIV /\
  DISJOINT (IMAGE w.rw_frame.if_alloca_id (FDOM w.rw_frame.if_state.vs_allocas))
    (inl_paid_allocas [g]) /\
  IMAGE w.rw_frame.if_alloca_id (FDOM w.rw_frame.if_state.vs_allocas)
    SUBSET inl_site_clone_ids site
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `?cf stk ofr U. s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
     inl_saved_frame g cf ofr` by fs[inl_reach_aligned_def] >>
  `occ_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state w.rw_next w.rw_owner (ofr::U) w.rw_births w.rw_occ_params w.rw_occ /\
   w.rw_frame.if_state = s.rc_state /\ w.rw_frame.if_fn = s.rc_fn /\
   inl_reach_guarded vs C s /\ inl_site_frame_position site w.rw_frame [g] w.rw_activation` by
    fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `frame_reachable F vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state` by
    (fs[inl_reach_guarded_def] >> metis_tac[guarded_frame_reachable_plain]) >>
  drule_all inl_reachable_stack_frontier >> simp[inl_stack_frontier_def] >> strip_tac >>
  drule_all occ_frame_reachable_allocation_syntax >> strip_tac >>
  fs[inl_saved_frame_def, inl_site_frame_position_def] >>
  `FDOM s.rc_state.vs_allocas SUBSET
      {i.inst_id | MEM i (fn_insts site.site_callee) /\ i.inst_opcode = ALLOCA}` by
    (simp[SUBSET_DEF] >> gen_tac >> strip_tac >>
     Cases_on `FLOOKUP s.rc_state.vs_allocas x` >> fs[flookup_thm] >>
     PairCases_on `x'` >> metis_tac[]) >>
  `FDOM cf.cf_state.vs_allocas SUBSET
      {i.inst_id | MEM i (fn_insts site.site_caller) /\ i.inst_opcode = ALLOCA}` by
    (simp[SUBSET_DEF] >> gen_tac >> strip_tac >>
     Cases_on `FLOOKUP cf.cf_state.vs_allocas x` >> fs[flookup_thm] >>
     PairCases_on `x'` >> metis_tac[]) >>
  fs[inl_site_layout_def, LET_THM] >>
  conj_tac >-
    (irule INJ_SUBSET >> simp[] >>
     qexists_tac `{i.inst_id | MEM i (fn_insts s.rc_fn) /\ i.inst_opcode = ALLOCA}` >>
     metis_tac[]) >>
  `IMAGE site.site_alloca (FDOM s.rc_state.vs_allocas) SUBSET inl_site_clone_ids site` by
    (simp[inl_site_clone_ids_def] >> irule IMAGE_SUBSET >> metis_tac[]) >>
  simp[inl_paid_allocas_cons, inl_paid_allocas_def, IMAGE_I] >>
  irule DISJOINT_SUBSET >>
  qexists_tac `{i.inst_id | MEM i (fn_insts cf.cf_fn) /\ i.inst_opcode = ALLOCA}` >>
  conj_tac >- metis_tac[DISJOINT_SUBSET, DISJOINT_SYM] >> metis_tac[]
QED
