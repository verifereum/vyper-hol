Theory functionInlinerSiteReplayTerminalCut
Ancestors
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

Overload cut_pc[local] = ``\q. case q of
  JointConfig stk PG G tn fn inst s oms om hs h => s.vs_inst_idx``

Triviality inl_cut_pair_ends:
  revert_forward_pair bb i j ==>
  i < j /\ ?x y. get_instruction bb i = SOME x /\
                get_instruction bb j = SOME y /\
                x.inst_opcode = RETURNDATACOPY /\ y.inst_opcode = REVERT
Proof
  simp[revert_forward_pair_def] >> metis_tac[]
QED

Triviality inl_cut_pair_tail_order:
  revert_forward_pair bb i j /\ revert_forward_pair bb i k ==> ~(j < k)
Proof
  strip_tac >> qpat_assum `revert_forward_pair bb i j`
    (strip_assume_tac o MATCH_MP inl_cut_pair_ends) >>
  qpat_x_assum `revert_forward_pair bb i k`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  strip_tac >> `y.inst_opcode = ASSIGN` by metis_tac[] >> gvs[]
QED

Triviality inl_cut_pair_same_head:
  revert_forward_pair bb i j /\ revert_forward_pair bb i k ==> j = k
Proof
  strip_tac >> `~(j < k) /\ ~(k < j)` by metis_tac[inl_cut_pair_tail_order] >>
  decide_tac
QED

Triviality inl_cut_pair_head_safe:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j /\
  revert_forward_pair (bb with bb_instructions := DROP s.vs_inst_idx bb.bb_instructions)
    0 (j - s.vs_inst_idx) ==>
  rfp_cut_safe_at fn s
Proof
  simp[rfp_cut_safe_at_def] >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- metis_tac[inl_cut_pair_same_head] >>
  qpat_assum `revert_forward_pair bb s.vs_inst_idx j`
    (strip_assume_tac o MATCH_MP inl_cut_pair_ends) >>
  qpat_x_assum `revert_forward_pair bb _ s.vs_inst_idx`
    (strip_assume_tac o MATCH_MP inl_cut_pair_ends) >> gvs[]
QED

Triviality inl_cut_head_at_pc:
  joint_revert_suffix fn bb i j q /\ cut_pc q = i /\
  revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i) ==>
  cut_head q
Proof
  Cases_on `q` >> simp[joint_revert_suffix_def] >> strip_tac >>
  qpat_assum `revert_forward_pair bb i j`
    (strip_assume_tac o MATCH_MP inl_cut_pair_ends) >>
  qexists_tac `j-i` >>
  `i + (j-i) = j` by decide_tac >> simp[] >>
  irule inl_cut_pair_head_safe >> metis_tac[]
QED

(* This control invariant comes from rooted history, not an arbitrary
   return transition (which can carry an arbitrary saved frame). *)
Triviality inl_cut_history_control:
  !vs C stk PG G tn fn inst s oms om hs h.
  joint_origin_history vs C stk PG G tn fn inst s oms om hs h ==>
  MEM fn C.ctx_functions /\ active_inst fn inst s /\
  EVERY (\f. MEM f.cf_fn C.ctx_functions /\
              active_inst f.cf_fn f.cf_inst f.cf_state /\
              f.cf_inst.inst_opcode = INVOKE) stk
Proof
  ho_match_mp_tac joint_origin_history_ind >> simp[] >>
  metis_tac[lookup_function_MEM]
QED

Triviality inl_cut_entry_index:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ t.vs_inst_idx <= j ==> t.vs_inst_idx <= i
Proof
  strip_tac >> drule enters_block_control_labels >> strip_tac >>
  fs[enters_block_def] >> gvs[] >>
  drule revert_forward_pair_past_phis >> decide_tac
QED

Triviality inl_cut_initial_at_head:
  joint_initial vs C q /\ joint_revert_suffix fn bb i j q ==> cut_pc q = i
Proof
  simp[Once joint_initial_cases] >> strip_tac >> gvs[joint_revert_suffix_def] >>
  drule_all inl_cut_entry_index >> decide_tac
QED

Triviality inl_cut_window_predecessor:
  joint_config_reachable vs C p /\ joint_transition C p ev q /\
  ALL_DISTINCT (fn_labels fn) /\ joint_revert_suffix fn bb i j q /\
  i < cut_pc q ==> joint_revert_suffix fn bb i j p
Proof
  simp[Once joint_transition_cases] >> strip_tac >>
  gvs[joint_revert_suffix_def, joint_config_reachable_def]
  >- (drule_all step_preserves_control_flow >> strip_tac >> gvs[] >> decide_tac)
  >- (drule_all inl_cut_entry_index >> strip_tac >> `F` suffices_by simp[] >> decide_tac)
  >- (drule_all inl_cut_entry_index >> strip_tac >> `F` suffices_by simp[] >> decide_tac) >>
  drule inl_cut_history_control >> strip_tac >> gvs[] >>
  drule return_binding_current_bb >> strip_tac >> gvs[] >>
  drule_all forwarding_active_lookup >> strip_tac >>
  `i <= f.cf_state.vs_inst_idx /\ f.cf_state.vs_inst_idx < j` by decide_tac >>
  `f.cf_state.vs_inst_idx <= j` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> simp[]
QED

Triviality inl_cut_trace_head:
  joint_trace vs C q0 es qs qe /\ ALL_DISTINCT (fn_labels fn) /\
  revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i) ==>
  !k. k <= LENGTH es /\ joint_revert_suffix fn bb i j (EL k (q0::qs)) ==>
      ?m. m <= k /\ cut_head (EL m (q0::qs))
Proof
  strip_tac >> Induct
  >- (simp[] >> strip_tac >>
      `cut_pc q0 = i` by (irule inl_cut_initial_at_head >> fs[joint_trace_def] >> metis_tac[]) >>
      drule_all inl_cut_head_at_pc >> simp[]) >>
  strip_tac >> Cases_on `cut_pc (EL (SUC k) (q0::qs)) = i`
  >- (qexists_tac `SUC k` >> drule_all inl_cut_head_at_pc >> simp[]) >>
  `i < cut_pc (EL (SUC k) (q0::qs))` by
    (Cases_on `EL (SUC k) (q0::qs)` >> gvs[joint_revert_suffix_def] >> decide_tac) >>
  `k < LENGTH es` by decide_tac >>
  drule_all joint_trace_edge_at >> strip_tac >>
  `joint_revert_suffix fn bb i j (EL k (q0::qs))` by
    (irule inl_cut_window_predecessor >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `_ /\ joint_revert_suffix _ _ _ _ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  strip_tac >> qexists_tac `m` >> simp[] >> decide_tac
QED

Triviality inl_cut_revert_tail:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn inst s /\
  inst.inst_opcode = REVERT /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s ==>
  ?bb i. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         revert_forward_pair bb i s.vs_inst_idx /\
         revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions)
           0 (s.vs_inst_idx-i)
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >> strip_tac
  >- (drule_all forwarding_active_lookup >> strip_tac >>
      drule inl_cut_pair_ends >> strip_tac >> gvs[]) >>
  fs[rfp_cut_safe_at_def] >> metis_tac[]
QED

Triviality inl_cut_no_head_ordinary:
  joint_initial vs C q0 /\ joint_segment C q0 path qe /\
  EVERY wf_function C.ctx_functions /\
  (!k. k <= LENGTH path ==> ~cut_head (EL k (q0::MAP SND path))) ==>
  cut_ordinary qe
Proof
  namedCases_on `qe` ["stk PG G tn fn inst s oms om hs h"] >>
  simp[] >> strip_tac >> strip_tac >> spose_not_then strip_assume_tac >>
  `joint_trace vs C q0 (MAP FST path) (MAP SND path)
     (JointConfig stk PG G tn fn inst s oms om hs h)` by
    (simp[joint_trace_def] >> metis_tac[concretizeLayoutStageSimulationTheory.layout_segment_chain]) >>
  drule joint_trace_reachable >> simp[joint_config_reachable_def] >> strip_tac >>
  drule inl_cut_history_control >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, wf_function_def] >>
  drule_all inl_cut_revert_tail >> strip_tac >>
  `joint_revert_suffix fn bb i s.vs_inst_idx
     (EL (LENGTH path) (q0::MAP SND path))` by
    (`EL (LENGTH path) (q0::MAP SND path) = JointConfig stk PG G tn fn inst s oms om hs h` by
       (drule joint_trace_endpoint >> simp[]) >>
     simp[joint_revert_suffix_def] >> drule inl_cut_pair_ends >> simp[]) >>
  `LENGTH path <= LENGTH (MAP FST path)` by simp[] >>
  drule_all inl_cut_trace_head >> simp[] >> metis_tac[]
QED

Triviality inl_cut_split_first:
  joint_segment C q0 path qe /\ (?k. k <= LENGTH path /\ terminal_cut_head (EL k (q0::MAP SND path))) ==>
  ?pre suffix qc. path = pre ++ suffix /\
    joint_segment C q0 pre qc /\ joint_segment C qc suffix qe /\
    (!k. k < LENGTH pre ==> ~terminal_cut_head (EL k (q0::MAP SND path))) /\
    terminal_cut_head qc
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qspec_then `\k. k <= LENGTH path /\ terminal_cut_head (EL k (q0::MAP SND path))` mp_tac WOP >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac >- (pop_assum mp_tac >> simp[]) >> strip_tac >>
  `path = TAKE n path ++ DROP n path` by simp[TAKE_DROP] >>
  `?qc. joint_segment C q0 (TAKE n path) qc /\ joint_segment C qc (DROP n path) qe` by
    metis_tac[joint_segment_split] >>
  pop_assum strip_assume_tac >> qexistsl_tac [`TAKE n path`, `DROP n path`, `qc`] >>
  `LENGTH (TAKE n path) = n` by simp[LENGTH_TAKE] >>
  conj_tac >- simp[TAKE_DROP] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac
  >- (qpat_assum `LENGTH (TAKE n path) = n` (pure_once_rewrite_tac o single) >>
      rpt strip_tac >> `k <= LENGTH path` by decide_tac >> metis_tac[]) >>
  `EL n (q0::MAP SND path) = qc` by metis_tac[joint_segment_endpoint_index] >>
  metis_tac[]
QED

Triviality inl_cut_replay_decode:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) suffix qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\ inliner_headroom_ok vs C' /\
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
  irule (DISCH_ALL (CONJUNCT1 (UNDISCH inl_site_replay_decode_exit))) >>
  goal_assum (drule_at Any) >> conj_tac
  >- (qexists_tac `a` >> fs[wf_function_def]) >>
  qexistsl_tac [`C`, `G`, `PG`, `fn`, `h`, `hs`, `i`, `om`, `oms`,
                `qe`, `s`, `stk`, `tn`, `suffix`] >> fs[wf_function_def]
QED

Triviality inl_cut_replay_reachable:
  !path q qe.
    joint_segment C q path qe /\
    (!k. k <= LENGTH path ==> ~terminal_cut_head (EL k (q::MAP SND path))) /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s) ==>
    case qe of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s
Proof
  Induct
  >- (simp[joint_segment_def] >> Cases >> simp[] >> metis_tac[]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[joint_segment_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`edge1`, `qe`] match_mp_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!k. k <= _ ==> _` (qspec_then `SUC k` mp_tac) >>
      simp[EL]) >>
  qpat_x_assum `!k. k <= _ ==> _` (qspec_then `0` mp_tac) >>
  simp[EL] >> strip_tac >>
  irule (BETA_RULE (Q.INST [`Q` |-> `\G tn fn i s. ~cut_safe_decode_stop G tn fn s`]
    joint_transition_frame_reachable_while)) >>
  qexistsl_tac [`edge0`, `q`] >> asm_rewrite_tac[] >>
  Cases_on `q` >> gvs[]
QED

Theorem inl_site_replay_terminal_cut:
  joint_initial vs C q0 /\ joint_segment C q0 path qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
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
     frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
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
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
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
          irule (DISCH_ALL (CONJUNCT1 (UNDISCH inl_site_replay_decode_exit))) >>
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
     frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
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

Triviality inl_cut_prefix_safe:
  joint_initial vs C start /\ joint_segment C start pre qc /\
  EVERY wf_function C.ctx_functions /\
  (!k. k < LENGTH pre ==> ~terminal_cut_head (EL k (start::MAP SND pre))) ==>
  !k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
    JointConfig stk PG G tn fn i s oms om hs h =>
      ~cut_safe_decode_stop G tn fn s /\
      ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `joint_trace vs C start (MAP FST pre) (MAP SND pre) qc` by
    (simp[joint_trace_def] >> metis_tac[concretizeLayoutStageSimulationTheory.layout_segment_chain]) >>
  gen_tac >> disch_tac >>
  `k <= LENGTH (MAP FST pre)` by simp[] >>
  drule_all joint_trace_reachable_at >> strip_tac >>
  qpat_x_assum `!k. k < LENGTH pre ==> _` (qspec_then `k` mp_tac) >>
  namedCases_on `EL k (start::MAP SND pre)` ["stk PG G tn fn i s oms om hs h"] >>
  fs[joint_config_reachable_def] >>
  strip_tac >> drule inl_cut_history_control >> strip_tac >> simp[] >>
  spose_not_then strip_assume_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, wf_function_def] >>
  drule_all inl_fit_cut_head >> metis_tac[ADD_COMM]
QED

Theorem inl_first_terminal_path_append:
  joint_initial vs C start /\ joint_segment C start path qe /\
  EVERY wf_function C.ctx_functions ==>
  ?pre suffix qc. path = pre ++ suffix /\
    joint_segment C start pre qc /\ joint_segment C qc suffix qe /\
    (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
      JointConfig stk PG G tn fn i s oms om hs h =>
        ~cut_safe_decode_stop G tn fn s /\
        ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)) /\
    (case qc of JointConfig stk PG G tn fn i s oms om hs h =>
      cut_safe_decode_stop G tn fn s \/ cut_head qc \/
      (suffix = [] /\ qc = qe /\ cut_ordinary qc /\
       frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `?k. k <= LENGTH path /\ terminal_cut_head (EL k (start::MAP SND path))`
  >- (drule_all inl_cut_split_first >> strip_tac >>
      `!k. k < LENGTH pre ==> ~terminal_cut_head (EL k (start::MAP SND pre))` by
        (rpt strip_tac >>
         qpat_x_assum `!k. k < LENGTH pre ==> _` (qspec_then `k` mp_tac) >>
         simp[MAP_APPEND] >> Cases_on `k` >> fs[EL_APPEND_EQN] >> decide_tac) >>
      qexistsl_tac [`pre`, `suffix`, `qc`] >> asm_rewrite_tac[] >>
      conj_tac >- metis_tac[inl_cut_prefix_safe] >>
      Cases_on `qc` >> gvs[] >> metis_tac[]) >>
  `!k. k <= LENGTH path ==> ~terminal_cut_head (EL k (start::MAP SND path))` by
    metis_tac[] >>
  `!k. k <= LENGTH path ==> ~cut_head (EL k (start::MAP SND path))` by
    (`!q. cut_head q ==> terminal_cut_head q` suffices_by metis_tac[] >>
     Cases >> simp[joint_config_case_def] >> metis_tac[]) >>
  `case start of JointConfig stk PG G tn fn i s oms om hs h =>
      frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn i s` by
    (qpat_assum `joint_initial _ _ _` mp_tac >>
     PURE_ONCE_REWRITE_TAC[joint_initial_cases] >> strip_tac >> gvs[] >>
     irule frame_reachable_while_entry >> metis_tac[]) >>
  drule_all_then assume_tac inl_cut_replay_reachable >>
  `cut_ordinary qe` by (irule inl_cut_no_head_ordinary >> metis_tac[]) >>
  qexistsl_tac [`path`, `[]`, `qe`] >> simp[joint_segment_def] >>
  conj_tac
  >- (mp_tac (Q.INST [`pre` |-> `path`, `qc` |-> `qe`] (SPEC_ALL inl_cut_prefix_safe)) >>
      simp[] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  Cases_on `qe` >> gvs[]
QED

Theorem inl_first_terminal_path:
  joint_initial vs C start /\ joint_segment C start path qe /\
  EVERY wf_function C.ctx_functions ==>
  ?pre suffix qc. joint_segment C start pre qc /\ joint_segment C qc suffix qe /\
    (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
      JointConfig stk PG G tn fn i s oms om hs h =>
        ~cut_safe_decode_stop G tn fn s /\
        ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)) /\
    (case qc of JointConfig stk PG G tn fn i s oms om hs h =>
      cut_safe_decode_stop G tn fn s \/ cut_head qc \/
      (suffix = [] /\ qc = qe /\ cut_ordinary qc /\
       frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
         vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s))
Proof
  strip_tac >> drule_all inl_first_terminal_path_append >> metis_tac[]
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
  `?lo. ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
    (!stk PG G tn fn inst s.
       frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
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
