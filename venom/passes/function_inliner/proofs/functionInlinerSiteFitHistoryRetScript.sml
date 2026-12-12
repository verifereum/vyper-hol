Theory functionInlinerSiteFitHistoryRet
Ancestors
  functionInlinerSiteFitHistoryRetainedPop functionInlinerSiteFitHistoryClonePop
  functionInlinerSiteFitCloneReturnSide functionInlinerSiteFitRet
  functionInlinerSiteFitHistory functionInlinerSiteRun functionInlinerSiteGuard
  frameJointTransition o1ContractSimplifyCfgSrcFrame o1PassContract unitTransformDefs list

Theorem inl_fit_live_history_ret:
  inl_fit_live_history vs C C' lo D site q /\
  joint_transition C q (SOME (OriginResume fuel fn i s ret send post)) q' /\
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs ==>
  inl_fit_live_history vs C C' lo D site q'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_return]) >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  qhdtm_x_assum `inl_fit_live_history`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_live_history_def]) >>
  rename1 `inl_fit_at _ _ _ _ _ _ (JointConfig (cf::stk) PG G tn fn i s _ _ _ _)
    n owner U B HP H head fs a ss sites dyn` >>
  Cases_on `U` >- fs[inl_fit_history_def] >>
  rename1 `inl_fit_history _ _ _ _ _ _ a fs ss (cf::stk) (u::U) sites dyn` >>
  `fmp_free_ctx C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  drule inliner_guarded_shape_ptr >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def,o1_initial_state_ok_def] >>
  qhdtm_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
  Cases_on `fs`
  >- (`taint_ok fn tn i s` by
        (drule_then assume_tac guarded_frame_reachable_plain >>
         drule_then strip_assume_tac step_inst_intret_opcodes >>
         `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
          ~decodeAbortDefs$pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT` by
           gvs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
               decodeAbortDefsTheory.operand_only_opcode_def] >>
         drule_all inliner_nonwindow_checked_reach >> strip_tac >>
         drule_all_then (ACCEPT_TAC o CONJUNCT2) inliner_guarded_frame_access) >>
      irule (SIMP_RULE bool_ss [LET_THM] inl_fit_history_pop_retained_at) >>
      qhdtm_assum `inl_fit_at` (irule_at Any) >>
      simp[] >> metis_tac[]) >>
  rename1 `inl_fit_history _ _ _ _ _ _ a (g::gs) ss (cf::stk) (u::U) sites dyn` >>
  Cases_on `gs` >- (
    qhdtm_assum `inl_site_boundary`
      (assume_tac o CONJUNCT1 o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
    drule_all inl_fit_ret_source >> strip_tac >>
    drule_all inl_fit_clone_return_side >>
    disch_then (strip_assume_tac o Q.SPEC `ops`) >>
    irule inl_fit_history_pop_clone_at >>
    qhdtm_assum `inl_fit_at` (irule_at Any) >>
    simp[] >> metis_tac[]) >>
  fs[Once inl_fit_history_def]
QED
