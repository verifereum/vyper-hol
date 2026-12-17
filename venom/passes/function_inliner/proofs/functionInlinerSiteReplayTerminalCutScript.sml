Theory functionInlinerSiteReplayTerminalCut
Ancestors
  functionInlinerTerminalPath
  functionInlinerSiteFitPrefix functionInlinerSiteFitHistoryEntry
  functionInlinerSiteFitHistory functionInlinerSiteFitBoundary functionInlinerSiteGuard passSimulationDefs finite_map
  lowerDloadPtrForward
  functionInlinerSiteReplayExit frameSelectedDecoration frameJointRevert
  functionInlinerSiteInv functionInlinerContract functionInlinerSiteRun functionInlinerSiteShape
  o1LowerDloadOccurrence frameRawProjection contextRawReachable ptrDiscipline
  o1PassContract unitTransformDefs reachableNonhalted
  frameFiniteJointDecoration frameJointTrace frameJointTransition
  frameOriginHistory frameHistoryCfg frameCfgBoundary fnBlockStepHelpers
  venomExecProps venomInstProps venomInst contextCodegenRel venomWf list arithmetic
  concretizeLayoutStageSimulation[qualified]

Overload cut_head[local] = ``\q. case q of
  JointConfig stk PG G tn fn inst s oms om hs h =>
    ?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
      rfp_cut_safe_at fn s``

Overload terminal_cut_head[local] = ``\q. case q of
  JointConfig stk PG G tn fn inst s oms om hs h =>
    cut_safe_decode_stop G tn fn s \/ cut_head q``

Overload cut_ordinary[local] = ``\q. case q of
  JointConfig stk PG G tn fn inst s oms om hs h =>
    inst.inst_opcode = REVERT ==>
      ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s``

Triviality inl_cut_replay_decode:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) suffix qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_headroom_ok vs C' /\
  cut_safe_decode_stop G tn fn s /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [inl_site_boundary_def]) >>
  `wf_function fn` by
    (drule inliner_site_inv_wf >> drule occ_frame_reachable_annotation >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  drule_then assume_tac inliner_site_inv_wf >>
  `inliner_shape_ok C /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted` by
    fs[inliner_site_inv_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    metis_tac[inl_site_layout_has_dalloca] >>
  drule_all inl_site_forward_decode_prefix >> disch_tac >>
  `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
  drule occ_frame_reachable_projection >> disch_tac >>
  `active_inst fn i s /\ ~s.vs_halted` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw, raw_reachable_active,
              frame_reachable_not_halted] >>
  irule inl_site_replay_decode_exit >>
  goal_assum (drule_at Any) >> conj_tac
  >- (qexists_tac `a` >> fs[wf_function_def]) >>
  qexistsl_tac [`C`, `G`, `PG`, `fn`, `h`, `hs`, `i`, `om`, `oms`,
                `qe`, `s`, `stk`, `tn`, `suffix`] >> fs[wf_function_def]
QED

Theorem inl_site_replay_terminal_cut:
  joint_initial vs C q0 /\ joint_segment C q0 path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inliner_headroom_ok vs C' ==>
  ?pre suffix qc. path = pre ++ suffix /\
    joint_segment C q0 pre qc /\ joint_segment C qc suffix qe /\
    (!k. k < LENGTH pre ==> ~terminal_cut_head (EL k (q0::MAP SND path))) /\
    (terminal_cut_head qc \/ (suffix = [] /\ qc = qe /\ cut_ordinary qc)) /\
    ((?n owner U B HP H f fs a suspended sites dyn.
       inl_site_boundary vs C C' lo D site qc n owner U B HP H f fs a suspended sites dyn) ==>
     inl_target_result D C' vs r)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `?k. k <= LENGTH path /\ terminal_cut_head (EL k (q0::MAP SND path))`
  >- (drule_all inl_cut_split_first >> strip_tac >>
      qexistsl_tac [`pre`, `suffix`, `qc`] >> asm_rewrite_tac[] >>
      namedCases_on `qc` ["stk PG G tn fn i s oms om hs h"] >>
      RULE_ASSUM_TAC (SIMP_RULE pure_ss [joint_config_case_def]) >>
      disch_then strip_assume_tac >>
      Cases_on `cut_safe_decode_stop G tn fn s`
      >- (drule_all inl_cut_replay_decode >> simp[]) >>
      qpat_x_assum `cut_safe_decode_stop _ _ _ _ \/ _` mp_tac >>
      asm_rewrite_tac [] >> strip_tac >>
      irule inl_site_replay_forward_exit >> goal_assum (drule_at Any) >>
      simp[] >> metis_tac[ADD_COMM]) >>
  `!q. cut_head q ==> terminal_cut_head q` by
    (Cases >> simp[joint_config_case_def] >> metis_tac[]) >>
  `!k. k <= LENGTH path ==> ~cut_head (EL k (q0::MAP SND path))` by metis_tac[] >>
  `case q0 of JointConfig stk PG G tn fn inst s oms om hs h =>
     frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
       vs C stk PG G tn fn inst s` by
    (qpat_assum `joint_initial _ _ _` mp_tac >>
     PURE_ONCE_REWRITE_TAC[joint_initial_cases] >> strip_tac >> gvs[] >>
     irule frame_reachable_while_entry >> metis_tac[]) >>
  `!k. k <= LENGTH path ==> ~terminal_cut_head (EL k (q0::MAP SND path))` by
    metis_tac[] >>
  drule_all_then assume_tac inl_cut_replay_reachable >>
  drule_then assume_tac inliner_site_inv_wf >>
  `cut_ordinary qe` by (irule inl_cut_no_head_ordinary >> metis_tac[]) >>
  qexistsl_tac [`path`, `[]`, `qe`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[joint_segment_def] >>
  conj_tac >- (rpt strip_tac >> `k <= LENGTH path` by decide_tac >> metis_tac[]) >>
  conj_tac >- simp[] >> Cases_on `qe` >> gvs[] >> strip_tac >>
  irule inl_site_replay_exit >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem inl_site_replay_scoped_terminal_cut:
  joint_initial vs C q0 /\ joint_segment C q0 path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  (!stk PG G tn fn i s oms om hs h suffix n owner U B HP H f fs a suspended sites dyn.
      joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) suffix qe /\
      cut_safe_decode_stop G tn fn s /\
      inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
        n owner U B HP H f fs a suspended sites dyn ==>
      in_decode_abort_prefix a.ia_fn a.ia_state) ==>
  ?pre suffix qc. path = pre ++ suffix /\
    joint_segment C q0 pre qc /\ joint_segment C qc suffix qe /\
    (!k. k < LENGTH pre ==> ~terminal_cut_head (EL k (q0::MAP SND path))) /\
    (terminal_cut_head qc \/ (suffix = [] /\ qc = qe /\ cut_ordinary qc)) /\
    ((?n owner U B HP H f fs a suspended sites dyn.
       inl_site_boundary vs C C' lo D site qc n owner U B HP H f fs a suspended sites dyn) ==>
     inl_target_result D C' vs r)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `?k. k <= LENGTH path /\ terminal_cut_head (EL k (q0::MAP SND path))`
  >- (drule_all inl_cut_split_first >> strip_tac >>
      qexistsl_tac [`pre`, `suffix`, `qc`] >> asm_rewrite_tac[] >>
      namedCases_on `qc` ["stk PG G tn fn i s oms om hs h"] >>
      RULE_ASSUM_TAC (SIMP_RULE pure_ss [joint_config_case_def]) >>
      disch_then strip_assume_tac >>
      Cases_on `cut_safe_decode_stop G tn fn s`
      >- (`in_decode_abort_prefix a.ia_fn a.ia_state` by metis_tac[] >>
          qhdtm_assum `inl_site_boundary`
            (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [inl_site_boundary_def]) >>
          `wf_function fn` by
            (drule inliner_site_inv_wf >> drule occ_frame_reachable_annotation >>
             simp[EVERY_MEM] >> metis_tac[]) >>
          `inliner_shape_ok C /\ ~vs.vs_halted` by
            fs[inliner_site_inv_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
          `wf_function a.ia_fn` by metis_tac[inl_site_position_wf] >>
          `EVERY wf_function C.ctx_functions` by
            metis_tac[inliner_shape_context_functions] >>
          drule occ_frame_reachable_projection >> disch_tac >>
          `active_inst fn i s /\ ~s.vs_halted` by
            metis_tac[frameRawProjectionTheory.frame_reachable_raw, raw_reachable_active,
                      frame_reachable_not_halted] >>
          irule inl_site_replay_decode_exit >>
          goal_assum (drule_at Any) >> conj_tac
          >- (qexists_tac `a` >> fs[wf_function_def]) >>
          qexistsl_tac [`C`, `G`, `PG`, `fn`, `h`, `hs`, `i`, `om`, `oms`,
                        `qe`, `s`, `stk`, `tn`, `suffix`] >> fs[wf_function_def]) >>
      qpat_x_assum `cut_safe_decode_stop _ _ _ _ \/ _` mp_tac >>
      asm_rewrite_tac [] >> strip_tac >>
      irule inl_site_replay_forward_exit >> goal_assum (drule_at Any) >>
      simp[] >> metis_tac[ADD_COMM]) >>
  `!q. cut_head q ==> terminal_cut_head q` by
    (Cases >> simp[joint_config_case_def] >> metis_tac[]) >>
  `!k. k <= LENGTH path ==> ~cut_head (EL k (q0::MAP SND path))` by metis_tac[] >>
  `case q0 of JointConfig stk PG G tn fn inst s oms om hs h =>
     frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
       vs C stk PG G tn fn inst s` by
    (qpat_assum `joint_initial _ _ _` mp_tac >>
     PURE_ONCE_REWRITE_TAC[joint_initial_cases] >> strip_tac >> gvs[] >>
     irule frame_reachable_while_entry >> metis_tac[]) >>
  `!k. k <= LENGTH path ==> ~terminal_cut_head (EL k (q0::MAP SND path))` by
    metis_tac[] >>
  drule_all_then assume_tac inl_cut_replay_reachable >>
  drule_then assume_tac inliner_site_inv_wf >>
  `cut_ordinary qe` by (irule inl_cut_no_head_ordinary >> metis_tac[]) >>
  qexistsl_tac [`path`, `[]`, `qe`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[joint_segment_def] >>
  conj_tac >- (rpt strip_tac >> `k <= LENGTH path` by decide_tac >> metis_tac[]) >>
  conj_tac >- simp[] >> Cases_on `qe` >> gvs[] >> strip_tac >>
  irule inl_site_replay_exit >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Triviality inl_fit_cut_prefix:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_shape_ok C /\ inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  !pre q qc suffix.
    joint_segment C q pre qc /\ inl_fit_live_history vs C C' lo D site q /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       inliner_checked_reachable vs C stk PG G tn fn i s) /\
    (!k. k < LENGTH pre ==> ~terminal_cut_head (EL k (q::MAP SND (pre ++ suffix)))) ==>
    inl_fit_live_history vs C C' lo D site qc
Proof
  strip_tac >> drule inliner_guarded_shape_ptr >> strip_tac >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  Induct >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  map_every qx_gen_tac [`q`, `qc`, `suffix`] >>
  simp[joint_segment_def] >> strip_tac >>
  rename1 `joint_transition C q ev dst` >>
  namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
  RULE_ASSUM_TAC (SIMP_RULE pure_ss [joint_config_case_def]) >>
  `~terminal_cut_head (JointConfig stk PG G tn fn i s oms om hs h)` by
    (qpat_assum `!k. k < SUC (LENGTH _) ==> _`
       (qspec_then `0` (assume_tac o SIMP_RULE (srw_ss()) [EL, joint_config_case_def])) >>
     fs[] >> metis_tac[ADD_COMM]) >>
  `~cut_safe_decode_stop G tn fn s` by fs[] >>
  `~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)` by
    (strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by metis_tac[inl_fit_live_labels] >>
     `active_inst fn i s` by
       (qhdtm_assum `joint_transition`
          (mp_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >> rpt strip_tac >> gvs[]) >>
     drule_all inl_fit_cut_head >> fs[] >> metis_tac[ADD_COMM]) >>
  drule_all_then assume_tac inl_fit_live_headroom >>
  drule_all_then assume_tac inl_fit_live_pending >>
  drule_all_then assume_tac inl_fit_checked_next >>
  drule_all_then assume_tac inl_fit_live_history_step >>
  qpat_x_assum `!q qc suffix. _` (qspecl_then [`dst`, `qc`, `suffix`] mp_tac) >>
  simp[] >> disch_then irule >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!k. k < SUC (LENGTH _) ==> _` (qspec_then `SUC k` mp_tac) >>
  simp[EL]
QED

Theorem inl_fit_splice_result:
  run_context fuel C vs = r /\ terminates r /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?lo. ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
    (!stk PG G tn fn inst s.
       frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn inst s /\ ~cut_safe_decode_stop G tn fn s ==>
       ptr_state_ok lo G tn fn inst s)` by
    (fs[inliner_site_inv_def] >> qexists_tac `lo` >> simp[] >> first_assum ACCEPT_TAC) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  `inliner_guarded_access lo C vs` by metis_tac[inliner_guarded_access_from_discipline] >>
  drule_then assume_tac inliner_site_inv_guarded >>
  drule_all inl_context_result_cases >> disch_tac >>
  drule_all inl_terminating_context_path >>
  disch_then (qx_choose_then `q0` (qx_choose_then `path` (qx_choose_then `qe` strip_assume_tac))) >>
  drule_all inl_fit_live_history_initial >>
  disch_then (qspec_then `D` strip_assume_tac) >>
  drule_all_then assume_tac inl_fit_checked_initial >>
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
