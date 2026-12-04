Theory functionInlinerSiteCorrect
Ancestors
  functionInlinerSiteFit functionInlinerSiteDiscipline
  functionInlinerSiteInv functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs venomExecSemantics list
  functionInlinerSiteReplayEntry functionInlinerSiteReplayTerminalCut
  functionInlinerSiteReplayPrefix functionInlinerSiteReplayAdvance
  functionInlinerSiteReplayResume functionInlinerSiteRun functionInlinerSiteGuard
  frameSelectedDecoration frameJointTransition frameFiniteJointDecoration
  frameDecoratedEndpoints passSimulationDefs unitTransformDefs stateEquiv
  finite_map

(* Traverse the cut's prefix using the original path and the actual
   no-head fact at each ordinary or block edge. *)
Triviality inl_replay_cut_prefix:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inlined_frames_fit vs C /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  joint_initial vs C q0 /\ joint_segment C q0 path qe /\ decoration_finish C r qe /\
  selected_segment C q0 path 0 q0 pre qc /\
  (!k. k < LENGTH pre ==>
    ~(case EL k (q0::MAP SND path) of JointConfig stk PG G tn fn i s oms om hs h =>
       ?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
         rfp_cut_safe_at fn s)) /\
  inl_site_boundary vs C C' lo D site q0 1 0 [] FEMPTY [] FEMPTY
    f [] a [] FEMPTY FEMPTY ==>
  ?n owner U B HP H f fs a ss sites dyn.
    inl_site_boundary vs C C' lo D site qc n owner U B HP H f fs a ss sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_joint_resume vs C C' lo D site q0 [] a [] [] FEMPTY FEMPTY` by
    (qpat_assum `joint_initial _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [Once joint_initial_cases]) >>
     gvs[inl_joint_resume_def, inl_replay_resume_def]) >>
  `?n owner U B HP H f fs a ss sites dyn.
     inl_site_boundary vs C C' lo D site qc n owner U B HP H f fs a ss sites dyn /\
     inl_joint_resume vs C C' lo D site qc U a fs ss sites dyn`
    suffices_by (strip_tac >> goal_assum (drule_at Any)) >>
  irule (SIMP_RULE pure_ss [markerTheory.Abbrev_def, UNWIND_FORALL_THM2, BETA_THM]
    inl_site_replay_selected_prefix) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist /\
   mem_inv raw_mem_ok C vs /\ fmp_free_ctx C` by fs[inliner_site_inv_def] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  asm_rewrite_tac[] >> conj_tac >- (qexistsl_tac [`id`,`ist`,`ist'`] >> simp[]) >>
  qexistsl_tac [`0`,`path`,`q0`,`q0`,`qe`,`r`,`pre`] >>
  asm_rewrite_tac[] >> conj_tac
  >- (goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `k < LENGTH pre` by fs[] >>
  qpat_assum `!k. k < LENGTH pre ==> _`
    (qspec_then `k` (drule_then assume_tac)) >>
  qpat_x_assum `EL k (q0::MAP SND path) = p` SUBST_ALL_TAC >>
  Cases_on `p` >> rule_assum_tac (SIMP_RULE pure_ss [joint_config_case_def, BETA_THM]) >>
  qpat_x_assum `(?fuel post. ev = SOME (OriginOrdinary fuel post)) \/ _`
    (assume_tac o PURE_REWRITE_RULE [Once DISJ_COMM]) >>
  drule_all inl_site_replay_advance >> strip_tac >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]
QED

Triviality inl_replay_splice_result:
  run_context fuel C vs = r /\ terminates r /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?lo. ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs` by
    (fs[inliner_site_inv_def] >> qexists_tac `lo` >> simp[]) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_all inl_context_result_cases >> disch_tac >>
  drule_all inl_site_replay_entry >> strip_tac >>
  rename1 `joint_segment C q0 path qe` >>
  drule_all inl_site_replay_terminal_cut >>
  disch_then (qx_choose_then `pre` (qx_choose_then `suffix` (qx_choose_then `qc`
    (fn th => MAP_EVERY assume_tac (CONJUNCTS th))))) >>
  `selected_segment C q0 path 0 q0 pre qc` by
    (pure_rewrite_tac[selected_segment_def] >> qexistsl_tac [`[]`,`suffix`] >>
     asm_rewrite_tac[joint_segment_def, APPEND, LENGTH]) >>
  drule_all inl_replay_cut_prefix >> disch_tac >>
  qpat_x_assum `_ ==> inl_target_result _ _ _ _` (drule_then ACCEPT_TAC)
QED

Theorem inline_site_correct:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    ctx_sim D C (C with ctx_functions := fns) vs vs /\
    inliner_site_inv D (C with ctx_functions := fns) vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t.
        run_context fuel' (C with ctx_functions := fns) vs =
          Abort Revert_abort t /\
        t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_guarded_site_inv D C vs ist` by metis_tac[inliner_site_inv_guarded] >>
  `inliner_site_inv D (C with ctx_functions := fns) vs ist'` by
    (drule_all inline_site_guarded_inv >> strip_tac >>
     irule inliner_guarded_site_inv_full >> simp[]) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `!fuel. terminates (run_context fuel C vs) ==>
     inl_target_result D (C with ctx_functions := fns) vs (run_context fuel C vs)` by
    (gen_tac >> disch_tac >> drule_all inl_site_layout >> strip_tac
     >- (gvs[inl_target_result_def] >> qexists_tac `fuel` >> conj_tac
         >- (`(?post. run_context fuel C vs = Halt post) \/
               (?tag post. run_context fuel C vs = Abort tag post)` by
               (irule inl_context_result_cases >> simp[] >>
                qexistsl_tac [`C`,`fuel`,`vs`] >> simp[]) >>
             irule unit_result_rel_dead_result_rel >>
             simp[unit_result_rel_def, observable_equiv_def]) >>
         metis_tac[]) >>
     drule_all inline_site_fit_back >> strip_tac >>
     irule inl_replay_splice_result >> simp[] >>
     qexistsl_tac [`C`,`fuel`,`site_id`,`ist`,`ist'`,`site`] >> simp[]) >>
  simp[ctx_sim_def] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp[inl_target_result_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[terminates_def, inl_target_result_def] >> metis_tac[]
QED
