Theory functionInlinerSiteReachForward
Ancestors
  o2FunctionInlinerContract
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteInv
  lowerDloadPtrForward frameJointRevert opcodeClass stepWriteFootprintForward
  o1ContractSimplifyCfgSrcFrame contextCodegenRel venomInstProps
  venomExecSemantics venomInst venomWf venomState pred_set string list rich_list arithmetic

(* Only one corridor can use a given instruction as an endpoint. *)
Theorem inl_reach_pair_endpoint_unique[local]:
  revert_forward_pair bb i j /\ revert_forward_pair bb p q /\
  (k = i \/ k = j) /\ (k = p \/ k = q) ==> i = p /\ j = q
Proof
  simp_tac (srw_ss()) [revert_forward_pair_def] >>
  rpt strip_tac >>
  `(i = p /\ j = q) \/ i = q \/ j = p \/
   (i < q /\ q < j) \/ (p < j /\ j < q) \/
   (i < p /\ p < j) \/ (p < i /\ i < q)` by decide_tac >>
  gvs[] >> metis_tac[EVAL ``REVERT <> ASSIGN /\ RETURNDATACOPY <> ASSIGN /\ RETURNDATACOPY <> REVERT``]
QED

Theorem inl_reach_forward_next[local]:
  lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\
  revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i) /\
  i <= t.rc_state.vs_inst_idx /\ t.rc_state.vs_inst_idx < j /\
  ~is_terminator t.rc_inst.inst_opcode /\
  step_inst fuel C t.rc_inst t.rc_state = OK post /\
  u.rc_fn = t.rc_fn /\
  u.rc_state = post with vs_inst_idx := SUC t.rc_state.vs_inst_idx ==>
  inliner_cut_safe_window u.rc_fn u.rc_state
Proof
  strip_tac >> drule_all venomInstPropsTheory.step_preserves_control_flow >>
  strip_tac >> simp[inliner_cut_safe_window_def] >>
  qexistsl_tac [`i`, `j`] >> simp[] >> decide_tac
QED

Theorem inl_reach_forward_closed:
  inliner_cut_safe_window t.rc_fn t.rc_state /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inl_reach_active t ==>
  (?bb i j. lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\ i < t.rc_state.vs_inst_idx /\
    t.rc_state.vs_inst_idx <= j /\
    revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i)) /\
  t.rc_inst.inst_opcode <> INVOKE /\
  (!fuel post. step_inst fuel C t.rc_inst t.rc_state <> Halt post) /\
  (!fuel ret post. step_inst fuel C t.rc_inst t.rc_state <> IntRet ret post) /\
  (!fuel post. step_inst fuel C t.rc_inst t.rc_state = OK post ==>
    ~is_terminator t.rc_inst.inst_opcode /\
    !u. u.rc_fn = t.rc_fn /\
      u.rc_state = post with vs_inst_idx := SUC t.rc_state.vs_inst_idx ==>
      inliner_cut_safe_window u.rc_fn u.rc_state)
Proof
  simp[inl_reach_active_def] >> strip_tac >>
  qpat_x_assum `inliner_cut_safe_window t.rc_fn t.rc_state`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_cut_safe_window_def]) >>
  conj_tac >- (qexistsl_tac [`bb`, `i`, `j`] >> simp[]) >>
  drule_all forwarding_active_lookup >> strip_tac >>
  `i <= t.rc_state.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >> gvs[] >>
  (conj_tac >- (rpt strip_tac >> drule step_inst_halt_opcodes >> simp[])) >>
  (conj_tac
   >- (simp[step_inst_non_invoke] >> rpt strip_tac >>
       drule step_inst_base_intret_opcodes >> simp[])) >>
  simp[is_terminator_def] >> rpt strip_tac
  >~ [`F`] >- metis_tac[step_revert_no_normal] >>
  `~is_terminator t.rc_inst.inst_opcode` by simp[is_terminator_def] >>
  `i <= t.rc_state.vs_inst_idx` by decide_tac >>
  drule_all inl_reach_forward_next >> simp[]
QED

(* An inlining split cannot bisect a forwarding corridor: the only
   instructions in it are the copy, the ASSIGNs, and the final REVERT. *)
Theorem inl_reach_forward_no_split[local]:
  inl_site_layout C C' id ist ist' site /\
  lookup_block site.site_block.bb_label site.site_caller.fn_blocks = SOME bb /\
  revert_forward_pair bb i j ==>
  ~(i <= site.site_index /\ site.site_index <= j)
Proof
  strip_tac >> strip_tac >>
  drule inl_revert_forward_ops >> strip_tac >>
  qpat_x_assum `!k. i <= k /\ k <= j ==> _`
    (qspec_then `site.site_index` mp_tac) >> simp[] >> strip_tac >>
  fs[inl_site_layout_def, LET_THM] >> gvs[] >> strip_tac >> gvs[]
QED

(* Rewind just the program counters. The records are not meant to be
   reachable states at the earlier instruction. *)
Theorem inl_reach_forward_rewind[local]:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f fs a /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ i <= f.if_state.vs_inst_idx /\ f.if_state.vs_inst_idx <= j ==>
  a.ia_state.vs_inst_idx = (a.ia_state.vs_inst_idx - (f.if_state.vs_inst_idx - i)) + (f.if_state.vs_inst_idx - i) /\
  inl_site_frame_position site
    (f with if_state := f.if_state with vs_inst_idx := i) fs
    (a with ia_state := a.ia_state with vs_inst_idx := (a.ia_state.vs_inst_idx - (f.if_state.vs_inst_idx - i)))
Proof
  Cases_on `fs` >>
  simp[inl_site_frame_position_def, inl_clone_pc_def, LET_THM] >> strip_tac
  >- (Cases_on `f.if_fn = site.site_caller` >> fs[]
      >- (Cases_on `f.if_state.vs_current_bb = site.site_block.bb_label` >> fs[]
          >- (`~(i <= site.site_index /\ site.site_index <= j)` by
                metis_tac[inl_reach_forward_no_split] >>
              `site.site_index < f.if_state.vs_inst_idx <=> site.site_index < i` by
                decide_tac >>
              Cases_on `site.site_index < i` >> fs[inl_caller_pc_def, LET_THM] >>
              decide_tac) >>
          fs[inl_caller_pc_def, LET_THM] >> decide_tac) >>
      decide_tac) >>
  decide_tac
QED

Theorem inl_reach_forward_restore[local]:
  revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 sz ==>
  revert_forward_pair bb i (i + sz)
Proof
  strip_tac >>
  `i < LENGTH bb.bb_instructions` by
    (qpat_assum `revert_forward_pair _ _ _` mp_tac >>
     PURE_REWRITE_TAC [revert_forward_pair_def] >> strip_tac >>
     gvs[get_instruction_def, AllCaseEqs()] >> decide_tac) >>
  drule scfg_revert_forward_pair_prefix >>
  disch_then (qspec_then `TAKE i bb.bb_instructions` mp_tac) >>
  simp[TAKE_DROP, LENGTH_TAKE_EQ, LESS_IMP_LESS_OR_EQ]
QED

Triviality inl_reach_forward_map_pair_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ i <= f.if_state.vs_inst_idx /\ f.if_state.vs_inst_idx <= j /\
  revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i) ==>
  ?tb ti. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    a.ia_state.vs_inst_idx = ti + (f.if_state.vs_inst_idx - i) /\
    revert_forward_pair tb ti (ti + (j-i)) /\
    revert_forward_pair (tb with bb_instructions := DROP ti tb.bb_instructions) 0 (j-i)
Proof
  strip_tac >>
  `INJ f.if_var UNIV UNIV` by (drule_all inl_site_position_wf >> simp[]) >>
  qabbrev_tac `ti = a.ia_state.vs_inst_idx - (f.if_state.vs_inst_idx - i)` >>
  qabbrev_tac `f0 = f with if_state := f.if_state with vs_inst_idx := i` >>
  qabbrev_tac `a0 = a with ia_state := a.ia_state with vs_inst_idx := ti` >>
  `a.ia_state.vs_inst_idx = ti + (f.if_state.vs_inst_idx - i) /\
   inl_site_frame_position site f0 fs a0` by
    (drule_all inl_reach_forward_rewind >>
     simp[LET_THM, Abbr`ti`, Abbr`f0`, Abbr`a0`]) >>
  `f0.if_fn = f.if_fn /\ f0.if_var = f.if_var /\
   f0.if_state.vs_current_bb = f.if_state.vs_current_bb /\ f0.if_state.vs_inst_idx = i /\
   a0.ia_fn = a.ia_fn /\ a0.ia_state.vs_current_bb = a.ia_state.vs_current_bb /\
   a0.ia_state.vs_inst_idx = ti` by simp[Abbr`f0`, Abbr`a0`] >>
  `f0.if_state.vs_inst_idx + (j-i) = j` by decide_tac >>
  `wf_function f0.if_fn /\
   lookup_block f0.if_state.vs_current_bb f0.if_fn.fn_blocks = SOME bb /\
   revert_forward_pair bb f0.if_state.vs_inst_idx (f0.if_state.vs_inst_idx + (j-i))` by
    simp[] >>
  `?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    !k. k < SUC (j-i) ==> ?x y.
      get_instruction bb (i+k) = SOME x /\ get_instruction tb (ti+k) = SOME y /\
      y.inst_opcode = x.inst_opcode /\ inl_operands_mapped f.if_var x y /\
      y.inst_outputs = MAP f.if_var x.inst_outputs` by
    (drule_all inl_site_forward_window_at >> simp[ADD_COMM]) >>
  pop_assum strip_assume_tac >>
  `revert_forward_pair (tb with bb_instructions := DROP ti tb.bb_instructions) 0 (j-i)` by
    (drule_all inl_revert_forward_pair_window >> strip_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`tb`, `ti`] >> simp[inl_reach_forward_restore]
QED

Triviality inl_reach_forward_map_pair:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ i <= f.if_state.vs_inst_idx /\ f.if_state.vs_inst_idx <= j /\
  revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i) ==>
  ?tb ti. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
    a.ia_state.vs_inst_idx = ti + (f.if_state.vs_inst_idx - i) /\
    revert_forward_pair tb ti (ti + (j-i)) /\
    revert_forward_pair (tb with bb_instructions := DROP ti tb.bb_instructions) 0 (j-i)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_forward_map_pair_at))
QED

(* Transport the two-point access exemption. The quantified cut check in
   the destination is discharged using uniqueness of the covering pair. *)
Theorem inl_reach_forward_access_guard:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  in_revert_forward f.if_fn f.if_state /\ rfp_cut_safe_at f.if_fn f.if_state ==>
  in_revert_forward a.ia_fn a.ia_state /\ rfp_cut_safe_at a.ia_fn a.ia_state
Proof
  strip_tac >>
  `?bb i j. lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i j /\
    (f.if_state.vs_inst_idx = i \/ f.if_state.vs_inst_idx = j)` by
    (qpat_assum `in_revert_forward _ _` (mp_tac o PURE_REWRITE_RULE
       [in_revert_forward_def, revert_forward_at_def]) >> metis_tac[]) >>

  `i < j` by (qpat_assum `revert_forward_pair bb i j`
    (mp_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >> simp[]) >>
  `i <= f.if_state.vs_inst_idx /\ f.if_state.vs_inst_idx <= j` by decide_tac >>
  `revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i)` by
    metis_tac[rfp_cut_safe_at_def] >>
  drule_all inl_reach_forward_map_pair >> strip_tac >>
  `a.ia_state.vs_inst_idx = ti \/ a.ia_state.vs_inst_idx = ti + (j-i)` by decide_tac >>
  (conj_tac >- (PURE_REWRITE_TAC[in_revert_forward_def, revert_forward_at_def] >>
    metis_tac[])) >>
  PURE_REWRITE_TAC[rfp_cut_safe_at_def] >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `bb' = tb` by metis_tac[optionTheory.SOME_11] >>
  `ti = i' /\ ti + (j-i) = j'` by
    (qpat_x_assum `bb' = tb` SUBST_ALL_TAC >>
     irule inl_reach_pair_endpoint_unique >>
     conj_tac >- (qexists_tac `a.ia_state.vs_inst_idx` >> metis_tac[]) >>
     qexists_tac `tb` >> simp[]) >>
  `j'-i' = j-i` by decide_tac >>
  metis_tac[]
QED

(* The head is aligned but is not itself inside the window. Only a
   successful advance into its suffix changes the phase. *)
Theorem inl_reach_forward_enter_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb f.if_state.vs_inst_idx j /\
  rfp_cut_safe_at f.if_fn f.if_state /\
  t.rc_fn = a.ia_fn /\ t.rc_state = a.ia_state /\ inl_reach_active t /\
  step_inst fuel C' t.rc_inst t.rc_state = OK post /\
  u.rc_fn = t.rc_fn /\ u.rc_state = post with vs_inst_idx := SUC t.rc_state.vs_inst_idx ==>
  inliner_cut_safe_window u.rc_fn u.rc_state
Proof
  strip_tac >>
  qabbrev_tac `i = f.if_state.vs_inst_idx` >>
  `i < j` by (qpat_assum `revert_forward_pair bb _ j`
    (mp_tac o PURE_REWRITE_RULE [revert_forward_pair_def]) >> simp[Abbr`i`]) >>
  `revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j-i)` by
    (fs[Abbr`i`, rfp_cut_safe_at_def] >> metis_tac[]) >>
  `?tb. lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME tb /\
    revert_forward_pair tb t.rc_state.vs_inst_idx (t.rc_state.vs_inst_idx + (j-i)) /\
    revert_forward_pair (tb with bb_instructions := DROP t.rc_state.vs_inst_idx
      tb.bb_instructions) 0 (j-i)` by
    (qsuff_tac `?tb ti. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
       a.ia_state.vs_inst_idx = ti + (f.if_state.vs_inst_idx - i) /\
       revert_forward_pair tb ti (ti + (j-i)) /\
       revert_forward_pair (tb with bb_instructions := DROP ti tb.bb_instructions) 0 (j-i)`
     >- simp[Abbr`i`] >>
     mp_tac (SPEC_ALL inl_reach_forward_map_pair_at) >> simp[Abbr`i`] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `ALL_DISTINCT (fn_labels t.rc_fn)` by
    (drule_all inl_site_position_wf >> fs[wf_function_def]) >>
  `get_instruction tb t.rc_state.vs_inst_idx = SOME t.rc_inst` by
    (qpat_assum `inl_reach_active t` (assume_tac o REWRITE_RULE [inl_reach_active_def]) >>
     drule_all forwarding_active_lookup >> disch_then ACCEPT_TAC) >>
  `t.rc_inst.inst_opcode = RETURNDATACOPY` by
    (qpat_assum `revert_forward_pair tb _ _` mp_tac >>
     PURE_REWRITE_TAC [revert_forward_pair_def] >> strip_tac >> gvs[]) >>
  `~is_terminator t.rc_inst.inst_opcode /\ t.rc_state.vs_inst_idx <= t.rc_state.vs_inst_idx` by
    simp[is_terminator_def] >>
  `t.rc_state.vs_inst_idx < t.rc_state.vs_inst_idx + (j-i) /\
   t.rc_state.vs_inst_idx + (j-i) - t.rc_state.vs_inst_idx = j-i` by decide_tac >>
  `revert_forward_pair (tb with bb_instructions := DROP t.rc_state.vs_inst_idx
    tb.bb_instructions) 0 (t.rc_state.vs_inst_idx + (j-i) - t.rc_state.vs_inst_idx)` by
    metis_tac[] >>
  drule_all inl_reach_forward_next >> simp[]
QED

Theorem inl_reach_forward_enter:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb f.if_state.vs_inst_idx j /\
  rfp_cut_safe_at f.if_fn f.if_state /\
  t.rc_fn = a.ia_fn /\ t.rc_state = a.ia_state /\ inl_reach_active t /\
  step_inst fuel C' t.rc_inst t.rc_state = OK post /\
  u.rc_fn = t.rc_fn /\ u.rc_state = post with vs_inst_idx := SUC t.rc_state.vs_inst_idx ==>
  inliner_cut_safe_window u.rc_fn u.rc_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_forward_enter_at))
QED
