Theory functionInlinerScopedFitCuts
Ancestors
  functionInlinerScopedCountDefs
  functionInlinerScopedRoom functionInlinerSiteGuard functionInlinerRestoreContract
  functionInlinerSiteFitRevert frameRawProjection contextRawReachable frameJointTrace
  frameFiniteJointDecoration frameJointTransition frameJointRevert jointRequestCut
  extendRestoreGeometry
  loweringCallBudgetHistory decodeStopReach decodeAbortDefs opcodeClass
  functionInlinerContract unitTransformDefs contextCodegenRel venomExecSemantics venomState venomInst
  venomMemProps venomInstProofs1 venomWf list words arithmetic

Triviality restore_interior_next:
  inl_restore_interior_at fn s /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = SUC s.vs_inst_idx /\
  active_inst fn i t /\ i.inst_opcode <> SETFMP /\
  (!b. MEM b fn.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
       lookup_block t.vs_current_bb fn.fn_blocks = SOME b) ==>
  inl_restore_interior_at fn t
Proof
  simp[inl_restore_interior_at_def, active_inst_def] >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb'` by metis_tac[] >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb' = bb` SUBST_ALL_TAC >>
  qexistsl_tac [`opening`,`a`,`mids`,`closing`,`r`,`bb`] >> simp[] >>
  `(EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  fs[inl_restore_inside_def] >>
  Cases_on `opening = closing` >> gvs[] >> rpt strip_tac >> gvs[] >>
  Cases_on `SUC s.vs_inst_idx = r` >> gvs[] >> decide_tac
QED

Triviality scoped_decode_suffix:
  !path q.
    joint_segment C q path (JointConfig estk ePG eG etn ef ei es eoms eom ehs eh) /\
    active_inst ef ei es /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       active_inst fn i s /\ s.vs_alloca_next < 2 ** 254 /\
       (ctx_has_dalloca C /\ ~inl_restore_interior_at fn s ==> w2n s.vs_fmp < 2 ** 254) /\
       (decode_stop G tn fn s \/
        ?bb n. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
          (!b. MEM b fn.fn_blocks /\ b.bb_label = s.vs_current_bb ==>
               lookup_block s.vs_current_bb fn.fn_blocks = SOME b) /\
          pure_decode_run (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) s)) ==>
    inliner_allocation_fits vs C ei es /\
    inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es
Proof
  Induct
  >- (gen_tac >> simp[joint_segment_def] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_x_assum `JointConfig _ _ _ _ _ _ _ _ _ _ _ = q` (SUBST_ALL_TAC o SYM) >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
      qpat_x_assum `active_inst _ _ _ /\ _` (MAP_EVERY assume_tac o CONJUNCTS) >>
      drule_all decode_frame_window >> strip_tac >>
      fs[MEM, pure_decode_opcode_def, operand_only_opcode_def,
        inl_scoped_headroom_at_def, inl_room_fmp_position_def,
        inliner_allocation_fits_def, dalloca_no_wrap_def] >> metis_tac[]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  qx_gen_tac `cur` >> namedCases_on `cur` ["stk PG G tn fn i s oms om hs h"] >>
  simp[joint_segment_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all decode_frame_window >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!ret post. step_inst_base i s <> IntRet ret post` by
    metis_tac[step_inst_base_no_intret] >>
  mp_tac (Q.INST [`inst` |-> `i`, `ev` |-> `edge0`, `q` |-> `edge1`]
    joint_transition_straight) >> simp[] >> strip_tac >>
  qpat_x_assum `edge0 = SOME _` SUBST_ALL_TAC >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  simp_tac bool_ss [joint_transition_ordinary] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?j. active_inst _ j _ /\ edge1 = _`
    (qx_choose_then `ni` (CONJUNCTS_THEN2 assume_tac SUBST_ALL_TAC)) >>
  rename1 `step_inst fuel C i s = OK post` >>
  `post.vs_current_bb = s.vs_current_bb /\
   post.vs_alloca_next = s.vs_alloca_next /\ post.vs_fmp = s.vs_fmp` by
    (mp_tac (Q.INST [`inst` |-> `i`,`t` |-> `post`] decode_window_step_vars) >>
     impl_tac >- (conj_tac >- metis_tac[] >> metis_tac[step_inst_non_invoke]) >>
     disch_then (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
  qpat_x_assum `!ctx fuel t. step_inst fuel ctx _ _ = OK t ==> _`
    (qspecl_then [`C`, `fuel`, `post`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`bb`,`n`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `next = post with vs_inst_idx := SUC s.vs_inst_idx` >>
  `next.vs_current_bb = post.vs_current_bb /\ next.vs_inst_idx = SUC s.vs_inst_idx` by
    simp[Abbr `next`] >>
  `ni.inst_opcode <> SETFMP` by
    (`get_instruction bb next.vs_inst_idx = SOME ni` by
       (irule active_inst_selected_block >>
        qexists_tac `fn` >> metis_tac[]) >>
     mp_tac (Q.INST [`s` |-> `next`, `inst` |-> `ni`] decode_pure_window) >>
     impl_tac >- simp[] >>
     disch_then (assume_tac o CONJUNCT1) >>
     CCONTR_TAC >> gvs[pure_decode_opcode_def,operand_only_opcode_def]) >>
  `inl_restore_interior_at fn s ==> inl_restore_interior_at fn next` by
    (disch_tac >> mp_tac (Q.INST [`i` |-> `ni`, `t` |-> `next`] restore_interior_next) >>
     impl_tac >- metis_tac[] >> disch_then ACCEPT_TAC) >>
  qmatch_asmsub_abbrev_tac `joint_segment C dst path _` >>
  first_x_assum (qspec_then `dst` mp_tac) >>
  impl_tac
  >- (simp[Abbr `dst`] >> rpt conj_tac
      >- fs[Abbr `next`]
      >- (strip_tac >> fs[Abbr `next`] >> metis_tac[]) >>
      disj2_tac >> qexistsl_tac [`bb`,`n`] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_scoped_fit_decode_tail:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) path
    (JointConfig estk ePG eG etn ef ei es eoms eom ehs eh) /\
  active_inst fn i s /\ active_inst ef ei es /\ cut_safe_decode_stop G tn fn s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s ==>
  inliner_allocation_fits vs C ei es /\
  inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac inl_cut_safe_decode_stop_position >>
  mp_tac (Q.SPECL [`path`,`JointConfig stk PG G tn fn i s oms om hs h`] scoped_decode_suffix) >>
  impl_tac >-
    (fs[inl_scoped_headroom_at_def, inl_room_fmp_position_def, cut_safe_decode_stop_def] >>
     metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Triviality revert_suffix_not_decoder:
  joint_revert_suffix fn bb i r (JointConfig stk PG G tn fn inst s oms om hs h) ==>
  ~inl_room_decoder_position fn s
Proof
  simp[joint_revert_suffix_def, inl_room_decoder_position_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gen_tac >> disch_tac >> Cases_on `s.vs_inst_idx <= m` >> simp[] >>
  qpat_assum `revert_forward_pair bb i r`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  `r < LENGTH bb.bb_instructions /\ (EL r bb.bb_instructions).inst_opcode = REVERT` by
    fs[get_instruction_def] >>
  Cases_on `r < m`
  >- (disj2_tac >> qexists_tac `r` >>
      simp[pure_decode_opcode_def,operand_only_opcode_def] >>
      strip_tac >> gvs[]) >>
  `m <= r` by decide_tac >>
  Cases_on `m = r` >- gvs[] >>
  Cases_on `m = i` >- gvs[get_instruction_def] >>
  `get_instruction bb m = SOME (EL m bb.bb_instructions)` by (simp[get_instruction_def] >> decide_tac) >>
  `i < m /\ m < r` by decide_tac >>
  res_tac >> gvs[]
QED

Theorem inl_scoped_fit_revert_tail:
  !path q.
    joint_segment C q path (JointConfig estk ePG eG etn ef ei es eoms eom ehs eh) /\
    ALL_DISTINCT (fn_labels fn) /\ joint_revert_suffix fn bb i r q /\
    (case q of JointConfig stk PG G tn current inst s oms om hs h =>
       s.vs_alloca_next < 2 ** 254) /\ active_inst ef ei es ==>
    inliner_allocation_fits vs C ei es /\
    inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es
Proof
  Induct
  >- (gen_tac >> simp[joint_segment_def] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_x_assum `JointConfig _ _ _ _ _ _ _ _ _ _ _ = q` (SUBST_ALL_TAC o SYM) >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [joint_config_case_def]) >>
      `ef = fn` by fs[joint_revert_suffix_def] >> gvs[] >>
      drule_all_then assume_tac revert_suffix_not_decoder >>
      drule_all joint_revert_suffix_opcode >> strip_tac >>
      gvs[inliner_allocation_fits_def, dalloca_no_wrap_def,
           inl_scoped_headroom_at_def, inl_room_fmp_position_def]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  qx_gen_tac `q` >> namedCases_on `q` ["stk PG G tn current inst s oms om hs h"] >>
  simp[joint_segment_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac joint_revert_suffix_step >>
  `active_inst current inst s` by
    (qpat_assum `joint_transition _ _ _ _` (mp_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
     simp[] >> metis_tac[]) >>
  drule_all_then assume_tac joint_revert_suffix_opcode >>
  `!fuel post. step_inst fuel C inst s = OK post ==>
     post.vs_alloca_next = s.vs_alloca_next` by
    (fs[] >> simp[step_inst_non_invoke] >> rpt strip_tac >>
     irule step_inst_base_preserves_alloca_next >>
     qexists_tac `inst` >> simp[]) >>
  first_x_assum (qspec_then `edge1` mp_tac) >>
  impl_tac >-
    (simp[] >> qpat_x_assum `MEM inst.inst_opcode _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
     qpat_x_assum `joint_transition _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [joint_transition_cases]) >>
     gvs[is_terminator_def] >>
     FIRST [
       first_x_assum (drule_then SUBST1_TAC) >> simp[] >> NO_TAC,
       qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
       simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >> NO_TAC,
       qpat_x_assum `step_inst _ _ _ _ = IntRet _ _` mp_tac >>
       simp[step_inst_non_invoke] >> strip_tac >>
       drule step_inst_base_intret_opcodes >> simp[]
     ]) >>
  simp[]
QED

Triviality inl_joint_segment_first_cut:
  !path q qend. joint_segment C q path qend ==>
    ?pre cut suffix. path = pre ++ suffix /\
      joint_segment C q pre cut /\ joint_segment C cut suffix qend /\
      (!k. k < LENGTH pre ==> ok (EL k (q::MAP SND pre))) /\
      (pre = path \/ ~ok cut)
Proof
  Induct
  >- (simp[joint_segment_def] >>
      rpt strip_tac >> qexistsl_tac [`[]`,`qend`,`[]`] >> simp[joint_segment_def]) >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  rpt gen_tac >> simp[joint_segment_def] >> strip_tac >>
  Cases_on `ok q`
  >- (first_x_assum drule >>
      disch_then (qx_choosel_then [`pre`,`cut`,`suffix`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`(edge0,edge1)::pre`,`cut`,`suffix`] >>
      simp_tac (srw_ss()) [joint_segment_def] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      gen_tac >> Cases_on `k` >> simp_tac (srw_ss()) [EL]
      >- first_assum ACCEPT_TAC >>
      first_assum (qspec_then `n` ACCEPT_TAC)) >>
  qexistsl_tac [`[]`,`q`,`(edge0,edge1)::path`] >> simp[joint_segment_def]
QED

Theorem inl_fit_chain_segment:
  !es q qs qe. joint_chain C q es qs qe ==>
    joint_segment C q (ZIP (es,qs)) qe
Proof
  Induct >> Cases_on `qs` >> simp[joint_chain_def, joint_segment_def]
QED

Theorem inl_boundary_segment_reachable:
  !pre q qe. joint_segment C q pre qe /\ joint_config_reachable vs C q ==>
    joint_config_reachable vs C qe
Proof
  Induct >> simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >> simp[joint_segment_def] >>
  metis_tac[joint_transition_reachable]
QED

Theorem inl_scoped_fit_from_cut_prefix:
  EVERY wf_function C.ctx_functions /\
  (!start pre stk PG G tn fn i s oms om hs h.
    joint_initial vs C start /\
    joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h) /\
    (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
       JointConfig ks KP prov kt kfn ki st kos ko khs kh =>
         ~cut_safe_decode_stop prov kt kfn st /\
         ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
           rfp_cut_safe_at kfn st)) ==>
    inliner_allocation_fits vs C i s /\
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s) /\
  raw_reachable vs C ef ei es ==>
  inliner_allocation_fits vs C ei es /\
  inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then (qx_choosel_then [`start`,`events`,`states`,`estk`,`ePG`,`eG`,
     `etn`,`eoms`,`eom`,`ehs`,`eh`]
       (MAP_EVERY assume_tac o CONJUNCTS) o REWRITE_RULE [joint_trace_def])
    raw_reachable_joint_trace >>
  drule_then assume_tac inl_fit_chain_segment >>
  drule_then (mp_tac o BETA_RULE o Q.SPEC
    `\q. case q of JointConfig stk PG G tn fn i s oms om hs h =>
         ~cut_safe_decode_stop G tn fn s /\
         ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)`)
    inl_joint_segment_first_cut >>
  disch_then (qx_choosel_then [`pre`,`cut`,`suffix`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  Cases_on `pre = ZIP (events,states)`
  >- (`suffix = []` by metis_tac[APPEND_NIL, APPEND_11] >>
      qpat_x_assum `joint_segment _ cut suffix _` mp_tac >>
      simp_tac bool_ss [ASSUME ``suffix:(origin_event option # joint_config) list = []``,
                        joint_segment_def] >>
      disch_then (SUBST_ALL_TAC o SYM) >>
      first_x_assum (qspecl_then [`start`,`pre`,`estk`,`ePG`,`eG`,`etn`,`ef`,`ei`,`es`,
        `eoms`,`eom`,`ehs`,`eh`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  namedCases_on `cut` ["stk PG G tn fn i s oms om hs h"] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [joint_config_case_def]) >>
  `inliner_allocation_fits vs C i s /\
   inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (first_x_assum (qspecl_then [`start`,`pre`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
      `oms`,`om`,`hs`,`h`] mp_tac) >> simp[]) >>
  `joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h)` by
    (drule_then assume_tac joint_initial_reachable >>
     drule_all_then ACCEPT_TAC inl_boundary_segment_reachable) >>
  drule_all_then assume_tac joint_config_raw >>
  `active_inst fn i s /\ active_inst ef ei es` by metis_tac[raw_reachable_active] >>
  Cases_on `cut_safe_decode_stop G tn fn s`
  >- (mp_tac (Q.INST [`path` |-> `suffix`] (SPEC_ALL inl_scoped_fit_decode_tail)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule raw_reachable_members >> fs[EVERY_MEM, wf_function_def] >> metis_tac[]) >>
  `i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s` by fs[] >>
  drule_all inl_fit_safe_head_suffix >>
  disch_then (qspecl_then [`tn`,`stk`,`oms`,`om`,`hs`,`h`,`PG`,`G`]
    (qx_choosel_then [`bb`,`r`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  mp_tac (Q.SPECL [`suffix`,`JointConfig stk PG G tn fn i s oms om hs h`]
    (Q.INST [`i` |-> `s.vs_inst_idx`] inl_scoped_fit_revert_tail)) >>
  fs[inl_scoped_headroom_at_def]
QED
