Theory functionInlinerSiteFitPrefix
Ancestors
  functionInlinerSiteFitHistoryEntry functionInlinerSiteFitHistoryAlloc
  functionInlinerSiteFitHistoryBlock functionInlinerSiteFitHistoryCall
  functionInlinerSiteFitHistoryRet functionInlinerSiteFitOrdinaryNext
  functionInlinerSiteFitStatic functionInlinerSiteFitDynamic
  functionInlinerSiteFitRevert functionInlinerSiteFitHistory functionInlinerSiteFitBoundary
  functionInlinerSiteRun o1LowerDloadOccurrence ptrDiscipline contextCodegenRel
  jointRequestCut frameFiniteJointDecoration frameJointTrace frameJointTransition
  frameJointRevert frameRawProjection contextRawReachable memSafeRun
  venomExecProofs venomInst venomWf o1PassContract unitTransformDefs
  functionInlinerSiteGuard functionInlinerContract decodeAbortDefs decodeStopReach
  o1ContractSimplifyCfgSrcFrame finite_map list words

Triviality inl_fit_chain_segment:
  !es q qs qe. joint_chain C q es qs qe ==>
    joint_segment C q (ZIP (es,qs)) qe
Proof
  Induct >> Cases_on `qs` >> simp[joint_chain_def, joint_segment_def]
QED

Triviality inl_fit_live_pending:
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_guarded_access lo C vs /\ EVERY (fn_ptr_ok P) C.ctx_functions /\
  vs.vs_allocas = FEMPTY /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  inliner_allocation_fits vs C i s
Proof
  strip_tac >> drule inl_fit_live_history_weak >> simp[inl_fit_live_def] >> strip_tac >>
  simp[inliner_allocation_fits_def] >> conj_tac
  >- (strip_tac >> drule_all inl_fit_static_pending >> simp[]) >>
  drule_all inl_fit_dynamic_pending >> simp[]
QED

Triviality inl_fit_prefix_alloc_edge:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ o1_run_state_ok vs /\
  inliner_shape_ok C /\ EVERY (fn_ptr_ok P) C.ctx_functions /\ vs.vs_allocas = FEMPTY /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  inl_fit_live_history vs C C' lo D site q'
Proof
  strip_tac >> drule_all inl_fit_live_pending >> strip_tac >>
  irule inl_fit_live_history_alloc_next >> simp[] >> conj_tac
  >- (qexistsl_tac [`id`,`ist`,`ist'`] >> simp[]) >>
  qexistsl_tac [`G`,`PG`,`fn`,`fuel`,`h`,`hs`,`i`,`om`,`oms`,`s`,`post`,`stk`,`tn`] >>
  simp[] >> conj_tac
  >- (`guarded_frame_reachable vs C stk PG G tn fn i s` by
        (drule inl_fit_live_history_weak >> simp[inl_fit_live_def]) >>
      rpt strip_tac >> drule_all inl_fit_dynamic_size >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all inl_fit_static_cache_credit >> simp[]) >>
  fs[]
QED

Theorem inl_fit_live_labels:
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  inliner_shape_ok C ==> ALL_DISTINCT (fn_labels fn)
Proof
  strip_tac >> drule inl_fit_live_history_weak >>
  simp[inl_fit_live_def] >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  fs[EVERY_MEM, wf_function_def]
QED

Triviality inl_fit_prefix_forward_opcode:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ in_revert_forward fn s ==>
  i.inst_opcode = RETURNDATACOPY \/ i.inst_opcode = REVERT
Proof
  simp[in_revert_forward_def] >> strip_tac >>
  drule_all forwarding_active_lookup >> strip_tac >>
  drule_all revert_forward_at_opcode >> simp[]
QED

Theorem inl_fit_live_history_step:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev q' /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s) ==>
  inl_fit_live_history vs C C' lo D site q'
Proof
  strip_tac >>
  `inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  drule inliner_guarded_shape_ptr >> strip_tac >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule joint_transition_label_cases >> strip_tac
  >- (gvs[] >> drule_all (SIMP_RULE (srw_ss()) []
       (Q.INST [`q` |-> `JointConfig stk PG G tn fn i s oms om hs h`]
          inl_fit_live_history_call)) >> simp[])
  >- (gvs[] >> Cases_on `MEM i.inst_opcode [ALLOCA;DALLOCA]`
      >- (drule_all inl_fit_prefix_alloc_edge >> simp[]) >>
      qhdtm_assum `joint_transition`
        (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
      `~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s` by
        (spose_not_then strip_assume_tac >>
         `ALL_DISTINCT (fn_labels fn)` by metis_tac[inl_fit_live_labels] >>
         drule_all inl_fit_prefix_forward_opcode >> strip_tac >> fs[is_terminator_def]) >>
      fs[] >> irule inl_fit_live_history_ordinary_next >> simp[] >> metis_tac[])
  >- (gvs[] >> qhdtm_x_assum `joint_transition`
        (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
      qpat_x_assum `q' = _` SUBST_ALL_TAC >>
      irule inl_fit_live_history_block >> simp[] >> metis_tac[]) >>
  gvs[] >> drule_all (SIMP_RULE (srw_ss()) []
       (Q.INST [`q` |-> `JointConfig stk PG G tn curfn curi curstate oms om hs h`]
          inl_fit_live_history_ret)) >> simp[]
QED

Theorem inl_fit_checked_initial:
  joint_initial vs C q /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  case q of JointConfig stk PG G tn fn i s oms om hs h =>
    inliner_checked_reachable vs C stk PG G tn fn i s
Proof
  simp[Once joint_initial_cases] >> rpt strip_tac >>
  gvs[inliner_checked_reachable_def] >>
  irule frame_reachable_while_entry >> metis_tac[]
QED

Theorem inl_fit_checked_next:
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev q' /\
  inliner_checked_reachable vs C stk PG G tn fn i s /\
  inliner_allocation_fits vs C i s /\ inliner_headroom_at C s /\
  ~cut_safe_decode_stop G tn fn s ==>
  case q' of JointConfig stk' PG' G' tn' fn' i' s' oms' om' hs' h' =>
    inliner_checked_reachable vs C stk' PG' G' tn' fn' i' s'
Proof
  simp[Once joint_transition_cases, inliner_checked_reachable_def] >>
  rpt strip_tac >> gvs[inliner_checked_reachable_def]
  >- (irule frame_reachable_while_next >> simp[] >> metis_tac[])
  >- (irule frame_reachable_while_block >> simp[] >> metis_tac[])
  >- (irule frame_reachable_while_call >> simp[] >> metis_tac[])
  >> irule frame_reachable_while_ret >> simp[] >> metis_tac[]
QED

Triviality inl_fit_decode_tail:
  !path q.
    joint_segment C q path (JointConfig estk ePG eG etn ef ei es eoms eom ehs eh) /\
    active_inst ef ei es /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       active_inst fn i s /\ inliner_headroom_at C s /\
       (cut_safe_decode_stop G tn fn s \/
        ?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
           (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
                lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
           pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s)) ==>
    inliner_allocation_fits vs C ei es /\ inliner_headroom_at C es
Proof
  Induct
  >- (gen_tac >> simp[joint_segment_def] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_x_assum `JointConfig _ _ _ _ _ _ _ _ _ _ _ = q` (SUBST_ALL_TAC o SYM) >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
      mp_tac (Q.INST [`G` |-> `eG`, `tn` |-> `etn`, `fn` |-> `ef`,
        `inst` |-> `ei`, `s` |-> `es`] decode_frame_window) >>
      impl_tac >- metis_tac[cut_safe_decode_stop_def] >>
      simp[pure_decode_opcode_def, operand_only_opcode_def,
           inliner_allocation_fits_def, dalloca_no_wrap_def, MEM] >>
      strip_tac >> gvs[]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  qx_gen_tac `cur` >>
  namedCases_on `cur` ["stk PG G tn fn i s oms om hs h"] >>
  simp[joint_segment_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`inst` |-> `i`] decode_frame_window) >>
  impl_tac >- metis_tac[cut_safe_decode_stop_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!fuel ret post. step_inst fuel C i s <> IntRet ret post` by
    (rpt strip_tac >> drule step_inst_intret_opcodes >>
     fs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >> gvs[]) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
  gvs[] >>
  first_x_assum irule >>
  qmatch_asmsub_abbrev_tac `joint_segment C dst path _` >>
  qexists_tac `dst` >> simp[Abbr `dst`] >>
  rename1 `step_inst fuel C j st = OK post` >>
  (conj_tac
  >- (`inliner_headroom_at C post` by
        (irule inliner_headroom_step >> simp[] >>
         qexistsl_tac [`fuel`, `j`, `st`] >>
         fs[pure_decode_opcode_def, operand_only_opcode_def, MEM] >> gvs[]) >>
      fs[functionInlinerSiteInvTheory.inliner_headroom_at_def]) >>
  disj2_tac >>
  qpat_x_assum `!ctx fuel t. step_inst fuel ctx _ _ = OK t ==> _`
    (qspecl_then [`C`, `fuel`, `post`] mp_tac) >> simp[])
QED

(* Progress needs to preserve the live packet only until a safe cut. *)
Triviality inl_fit_segment_pending:
  !w q. joint_segment C q w (JointConfig estk ePG eG etn ef ei es eoms eom ehs eh) /\
    inl_fit_live_history vs C C' lo D site q /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       inliner_checked_reachable vs C stk PG G tn fn i s) /\
    inliner_shape_ok C /\ active_inst ef ei es /\
  inliner_headroom_ok vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  (!stk PG G tn fn i s oms om hs h.
    inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
    inliner_checked_reachable vs C stk PG G tn fn i s /\
    inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s ==>
    inliner_allocation_fits vs C i s) /\
  (!stk PG G tn fn i s oms om hs h ev q'.
    inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
    joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev q' /\
    inliner_checked_reachable vs C stk PG G tn fn i s /\
    inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
    ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s) ==>
    inl_fit_live_history vs C C' lo D site q') ==>
  inliner_allocation_fits vs C ei es /\ inliner_headroom_at C es
Proof
  Induct
  >- (simp[joint_segment_def] >> rpt strip_tac >> gvs[] >>
      drule_all_then assume_tac inl_fit_live_headroom >> simp[] >>
      Cases_on `cut_safe_decode_stop eG etn ef es`
      >- (qspecl_then [`[]`, `JointConfig estk ePG eG etn ef ei es eoms eom ehs eh`]
            mp_tac inl_fit_decode_tail >> simp[joint_segment_def]) >>
      metis_tac[]) >>
  qx_gen_tac `edge` >> qx_gen_tac `cur` >> Cases_on `cur` >> Cases_on `edge` >>
  rewrite_tac[joint_segment_def, joint_config_case_def] >> BETA_TAC >>
  strip_tac >> strip_tac >>
  rename1 `joint_transition _ (JointConfig stk PG G tn fn curi s oms om hs h) ev dst` >>
  drule_all_then assume_tac inl_fit_live_headroom >>
  Cases_on `cut_safe_decode_stop G tn fn s`
  >- (qspecl_then [`(ev,dst)::w`, `JointConfig stk PG G tn fn curi s oms om hs h`]
        mp_tac inl_fit_decode_tail >>
      simp[joint_segment_def] >>
      qhdtm_x_assum `joint_transition`
        (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
      gvs[]) >>
  Cases_on `curi.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s`
  >- (fs[] >>
      `ALL_DISTINCT (fn_labels fn)` by metis_tac[inl_fit_live_labels] >>
      `active_inst fn curi s` by
        (qhdtm_assum `joint_transition` (mp_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
         rpt strip_tac >> gvs[]) >>
      drule_all inl_fit_safe_head_suffix >>
      disch_then (qspecl_then [`tn`, `stk`, `oms`, `om`, `hs`, `h`, `PG`, `G`]
        strip_assume_tac) >>
      mp_tac (Q.SPECL [`(ev,dst)::w`, `JointConfig stk PG G tn fn curi s oms om hs h`]
        (Q.INST [`G` |-> `eG`, `PG` |-> `ePG`, `current` |-> `ef`,
                 `h` |-> `eh`, `hs` |-> `ehs`, `i` |-> `s.vs_inst_idx`,
                 `inst` |-> `ei`, `om` |-> `eom`, `oms` |-> `eoms`,
                 `s` |-> `es`, `stk` |-> `estk`, `tn` |-> `etn`]
          inl_fit_revert_tail_allocation_fits)) >>
      simp[joint_segment_def]) >>
  qpat_x_assum `!u. joint_segment _ u _ _ /\ _ ==> _`
    (qspec_then `dst` mp_tac) >>
  `inl_fit_live_history vs C C' lo D site dst` by metis_tac[] >>
  `inliner_allocation_fits vs C curi s` by metis_tac[] >>
  drule_all inl_fit_checked_next >> strip_tac >>
  impl_tac >- simp[] >>
  disch_then irule >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_fit_raw_prefix:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  raw_reachable vs C ef ei es ==>
  inliner_allocation_fits vs C ei es /\ inliner_headroom_at C es /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >> drule raw_reachable_joint_trace >> simp[joint_trace_def] >> strip_tac >>
  drule_all inl_fit_live_history_initial >>
  disch_then (qspec_then `D` strip_assume_tac) >> simp[] >>
  drule_all_then assume_tac inl_fit_checked_initial >>
  `active_inst ef ei es` by metis_tac[raw_reachable_active] >>
  drule inliner_guarded_shape_ptr >> strip_tac >>
  `vs.vs_allocas = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule inl_fit_chain_segment >> strip_tac >>
  drule inl_fit_segment_pending >>
  disch_then (qspecl_then [`vs`,`site`,`lo`,`D`,`C'`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      conj_tac >- (rpt strip_tac >> drule_all inl_fit_live_pending >> simp[]) >>
      rpt strip_tac >> drule_all inl_fit_live_history_step >> simp[]) >>
  simp[]
QED
