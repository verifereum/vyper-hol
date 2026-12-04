Theory functionInlinerSiteCorrect
Ancestors
  functionInlinerSiteDiscipline functionInlinerSiteShape
  functionInlinerSiteInv functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs venomExecSemantics list arithmetic
  functionInlinerSiteReplayTerminalCut functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerSiteFitPrefix functionInlinerSiteFitHistoryEntry
  functionInlinerSiteFitHistory functionInlinerSiteFitBoundary
  frameJointTransition frameFiniteJointDecoration frameJointRevert
  contextCodegenRel venomInst passSimulationDefs unitTransformDefs stateEquiv

Triviality inl_fit_cut_head:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s ==>
  ?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz)
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >> strip_tac >>
  drule_all forwarding_active_lookup >> strip_tac
  >- (rename1 `revert_forward_pair bb s.vs_inst_idx j` >>
      qexistsl_tac [`bb`, `j - s.vs_inst_idx`] >>
      `s.vs_inst_idx < j` by fs[revert_forward_pair_def] >>
      `s.vs_inst_idx + (j - s.vs_inst_idx) = j` by decide_tac >> simp[]) >>
  gvs[revert_forward_pair_def]
QED

Triviality inl_fit_cut_prefix:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_shape_ok C /\ inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  !pre q qc suffix.
    joint_segment C q pre qc /\ inl_fit_live_history vs C C' lo D site q /\
    (!k. k < LENGTH pre ==>
      ~(case EL k (q::MAP SND (pre ++ suffix)) of JointConfig stk PG G tn fn i s oms om hs h =>
         ?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
           revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
           rfp_cut_safe_at fn s)) ==>
    inl_fit_live_history vs C C' lo D site qc
Proof
  strip_tac >> Induct >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  map_every qx_gen_tac [`q`, `qc`, `suffix`] >>
  simp[joint_segment_def] >> strip_tac >>
  rename1 `joint_transition C q ev dst` >>
  `inl_fit_live_history vs C C' lo D site dst` by
    (namedCases_on `q` ["stk PG G tn fn i s oms om hs hist"] >>
     `ALL_DISTINCT (fn_labels fn)` by metis_tac[inl_fit_live_labels] >>
     `active_inst fn i s` by
       (qhdtm_assum `joint_transition` (mp_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
        rpt strip_tac >> gvs[]) >>
     `~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)` by
       (spose_not_then strip_assume_tac >>
        drule_all inl_fit_cut_head >> strip_tac >>
        qpat_x_assum `!k. k < SUC (LENGTH _) ==> _` (qspec_then `0` mp_tac) >>
        simp_tac (srw_ss()) [] >>
        qexistsl_tac [`bb`, `sz`] >> fs[ADD_COMM]) >>
     drule_all inl_fit_live_history_step >> simp[]) >>
  qpat_x_assum `!q qc suffix. _` (qspecl_then [`dst`, `qc`, `suffix`] mp_tac) >>
  simp[] >> disch_then irule >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!k. k < SUC (LENGTH _) ==> _` (qspec_then `SUC k` mp_tac) >>
  simp[EL]
QED

Triviality inl_fit_splice_result:
  run_context fuel C vs = r /\ terminates r /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?lo. ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs` by
    (fs[inliner_site_inv_def] >> qexists_tac `lo` >> simp[]) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_then assume_tac inliner_site_inv_wf >>
  `inliner_guarded_access lo C vs` by
    (fs[ptr_discipline_def, inliner_uncut_rfp_checked_def] >>
     simp[inliner_guarded_access_def] >> rpt gen_tac >> strip_tac >>
     drule_then assume_tac guarded_frame_reachable_plain >> metis_tac[]) >>
  drule_then assume_tac inliner_site_inv_guarded >>
  drule_all inl_context_result_cases >> disch_tac >>
  drule_all inl_terminating_context_path >>
  disch_then (qx_choose_then `q0` (qx_choose_then `path` (qx_choose_then `qe` strip_assume_tac))) >>
  drule_all inl_fit_live_history_initial >>
  disch_then (qspec_then `D` strip_assume_tac) >>
  drule_all inl_site_replay_terminal_cut >>
  disch_then (qx_choose_then `pre` (qx_choose_then `suffix` (qx_choose_then `qc`
    (fn th => MAP_EVERY assume_tac (CONJUNCTS th))))) >>
  `inl_fit_live_history vs C C' lo D site qc` by
    (qpat_x_assum `path = pre ++ suffix` SUBST_ALL_TAC >>
     drule_all inl_fit_cut_prefix >> simp[]) >>
  qpat_x_assum `inl_fit_live_history vs C C' lo D site qc`
    (assume_tac o MATCH_MP inl_fit_live_history_weak) >>
  qpat_x_assum `_ ==> inl_target_result _ _ _ _` irule >>
  Cases_on `qc` >> qhdtm_x_assum `inl_fit_live` mp_tac >>
  simp[inl_fit_live_def] >> metis_tac[]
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
     drule inline_at_site_has_dalloca >> strip_tac >>
     irule inl_fit_splice_result >> simp[] >>
     qexistsl_tac [`C`,`fuel`,`site_id`,`ist`,`ist'`,`site`] >> simp[]) >>
  simp[ctx_sim_def] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp[inl_target_result_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[terminates_def, inl_target_result_def] >> metis_tac[]
QED
