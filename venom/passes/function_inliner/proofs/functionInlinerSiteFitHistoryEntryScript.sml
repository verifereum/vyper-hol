Theory functionInlinerSiteFitHistoryEntry
Ancestors
  functionInlinerSiteFitEntry functionInlinerSiteFitHistory frameJointTransition
  finite_map words

Theorem inl_fit_live_history_initial:
  joint_initial vs C q /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  inl_fit_live_history vs C C' lo D site q /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >> drule_all inl_fit_initial_at >>
  disch_then (qspec_then `D` strip_assume_tac) >> simp[] >>
  qpat_x_assum `joint_initial _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >> strip_tac >>
  gvs[inl_fit_live_history_def] >>
  qexistsl_tac [`1`,`0`,`[]`,`FEMPTY`,`[]`,`FEMPTY`,`f`,`[]`,`a`,`[]`,
                `FEMPTY`,`FEMPTY`] >>
  simp[inl_fit_history_empty]
QED
