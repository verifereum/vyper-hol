Theory functionInlinerSiteReplayEntry
Ancestors
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerContract
  frameFiniteJointTrace frameDecoratedEndpoints frameJointTransition
  contextRawReachable ptrDiscipline o1PassContract unitTransformDefs
  passSimulationDefs finite_map

(* Error is excluded by terminates, so even a run that aborts on its first
   instruction has a root joint configuration. The segment may be empty. *)
Theorem inl_site_replay_entry:
  run_context fuel C vs = res /\ terminates res /\
  inl_site_layout C C' id ist ist' site /\
  inliner_site_inv D C vs ist /\ o1_run_state_ok vs /\
  ptr_discipline lo C vs /\ inlined_frames_fit vs C ==>
  ?q w qe f a.
    joint_initial vs C q /\ joint_segment C q w qe /\
    decoration_finish C res qe /\
    inl_site_boundary vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
      f [] a [] FEMPTY FEMPTY
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_all inl_terminating_context_path >> strip_tac >>
  `?fn i s. raw_reachable vs C fn i s` by
    (qpat_x_assum `joint_initial vs C q` mp_tac >>
     simp[Once joint_initial_cases] >> strip_tac >>
     irule_at Any raw_reachable_entry >> metis_tac[]) >>
  `ctx_has_dalloca C ==> lo <= dyn_floor C vs` by
    (fs[inlined_frames_fit_def, ptr_discipline_def, dyn_floor_def] >>
     rpt strip_tac >> res_tac >> decide_tac) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  qexistsl_tac [`q`, `w`, `qe`] >> asm_rewrite_tac[] >>
  Cases_on `site` >>
  qmatch_goalsub_rename_tac `inl_site caller callee dst bb idx pref ret aid` >>
  fs[inl_site_layout_def, LET_THM] >>
  irule inl_site_boundary_initial >> simp[inl_site_component_equality] >>
  qexistsl_tac [`ist`, `ist'`, `id`] >> gvs[]
QED
