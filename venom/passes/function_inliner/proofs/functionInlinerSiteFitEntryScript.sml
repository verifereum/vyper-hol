Theory functionInlinerSiteFitEntry
Ancestors
  functionInlinerSiteFitBoundary functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerSiteInv o1PassContract unitTransformDefs frameJointTransition
  contextRawReachable ptrDiscipline o1LowerDloadOccurrence allocaFrontierBound
  venomInst venomState finite_map words functionInlinerSiteFitHistory

(* Establish target reachability from the actual source entry, without yet
   asking for the allocation bounds needed by the guarded entry rule. *)
Triviality inl_fit_target_entry:
  joint_initial vs C q /\ inl_site_layout C C' id ist ist' site ==>
  ?fn j s. raw_reachable vs C' fn j s
Proof
  simp[inl_site_layout_def, LET_THM] >>
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >>
  strip_tac >>
  rename1 `lookup_function name C.ctx_functions = SOME src` >>
  Cases_on `name = site.site_caller.fn_name`
  >- (`src = site.site_caller` by fs[] >>
      `lookup_function name C'.ctx_functions = SOME site.site_target` by simp[] >>
      qpat_x_assum `src = _` SUBST_ALL_TAC >>
      `?j. raw_reachable vs C' site.site_target j s1`
        suffices_by metis_tac[] >>
      `fn_entry_label site.site_target = SOME lbl /\
       enters_block site.site_target
         (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s1 /\
       ?j. active_inst site.site_target j s1` by
        (drule inl_site_caller_entry >> simp[] >>
         disch_then (qspecl_then
           [`s1`, `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
           mp_tac) >>
         qpat_x_assum `~MEM site.site_return _` mp_tac >> simp[]) >>
      metis_tac[raw_reachable_entry]) >>
  `lookup_function name C'.ctx_functions = SOME src` by simp[] >>
  metis_tac[raw_reachable_entry]
QED

Theorem inl_fit_initial_at:
  joint_initial vs C q /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  (?f a. inl_fit_at vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
           f [] a [] FEMPTY FEMPTY) /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >>
  drule_all inl_fit_target_entry >> strip_tac >>
  `vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (qpat_x_assum `inlined_frames_fit _ _` mp_tac >>
     simp[inlined_frames_fit_def] >> metis_tac[]) >>
  simp[] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `(ctx_has_dalloca C ==> lo <= dyn_floor C vs)` by
    (fs[inliner_guarded_access_def, dyn_floor_def] >> strip_tac >>
     irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `vs.vs_alloca_next` >> simp[]) >>
  `?f a. inl_site_boundary vs C C' lo D site q 1 0 [] FEMPTY [] FEMPTY
    f [] a [] FEMPTY FEMPTY` by
    (Cases_on `site` >> rename1 `inl_site caller callee dst bb idx p r aid` >>
     gvs[inl_site_layout_def, LET_THM] >>
     rename1 `inline_one_site caller callee call.inst_id ist = SOME (dst,ist')` >>
     irule inl_site_boundary_initial >> simp[inl_site_component_equality] >>
     qexistsl_tac [`ist`,`ist'`,`call.inst_id`] >> simp[]) >>
  qpat_x_assum `joint_initial _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >> strip_tac >>
  gvs[inl_fit_at_def] >>
  qexistsl_tac [`f`,`a`] >> simp[] >>
  conj_tac >- metis_tac[guarded_frame_reachable_entry] >>
  drule enters_block_alloca_fields >> simp[] >> strip_tac >>
  simp[occurrence_annotation_ok_def, occurrence_allocas_ok_def,
       occurrence_env_ok_def, occurrence_saved_ok_def]
QED

Theorem inl_fit_live_initial:
  joint_initial vs C q /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inlined_frames_fit vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  inl_fit_live vs C C' lo D site q /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >> drule_all inl_fit_initial_at >> strip_tac >> simp[] >>
  Cases_on `q` >> gvs[inl_fit_at_def, inl_fit_live_def] >> metis_tac[]
QED
