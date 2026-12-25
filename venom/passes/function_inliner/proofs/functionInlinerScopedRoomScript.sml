Theory functionInlinerScopedRoom
Ancestors
  o2FunctionInlinerContract
  functionInlinerSiteFitHistory functionInlinerSiteFitStatic
  functionInlinerSiteReachSync functionInlinerSiteRun functionInlinerSiteRel
  functionInlinerSiteInv functionInlinerRestoreDiscipline functionInlinerSiteShape
  functionInlinerSiteLayout functionInlinerDefs
  functionInlinerDecodeHeadroom functionInlinerContract functionInlinerSiteGuard
  loweringCallBudgetHistory loweringBudgetDallocaWindows loweringBudgetRecorderOutcomes
  o1LowerDloadShared o1LowerDloadOccurrence decodeAbortDefs decodeStopReach ptrDiscipline
  unitMemInv unitTransformDefs contextRawReachable frameRawProjection
  frameJointTransition frameFiniteJointDecoration
  venomInst venomState venomWf list arithmetic words

Definition inl_room_decoder_position_def:
  inl_room_decoder_position fn s <=>
    ?bb m.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      s.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = ASSERT /\
      !k. s.vs_inst_idx <= k /\ k < m ==>
        pure_decode_opcode (EL k bb.bb_instructions).inst_opcode \/
        (EL k bb.bb_instructions).inst_opcode = ASSERT \/
        (k = s.vs_inst_idx /\
         MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]) \/
        ((EL k bb.bb_instructions).inst_opcode = NOP /\
         (EL k bb.bb_instructions).inst_operands = [] /\
         (EL k bb.bb_instructions).inst_outputs = [])
End

Definition inl_room_history_restore_def:
  inl_room_history_restore h pair q n opening a mids closing r <=>
    lower_history_restore_pending h q n /\ pair n = LENGTH h /\
    extend_restore_ok q.bp_fn.fn_blocks opening a mids closing r /\
    ?p i fuel t next bb.
      EL n h = BudgetStep n p i fuel (OK t) next /\
      p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
      p.bp_state.vs_inst_idx = a /\
      lookup_block p.bp_state.vs_current_bb p.bp_fn.fn_blocks = SOME opening /\
      get_instruction opening a = SOME i /\
      lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
      q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
      inl_restore_inside opening a mids closing r bb q.bp_state.vs_inst_idx
End

Theorem inl_room_history_restore_ordinal_unique:
  lower_history_pairs h pair /\
  inl_room_history_restore h pair q n opening a mids closing r /\
  inl_room_history_restore h pair q n' opening' a' mids' closing' r' ==>
  n = n'
Proof
  strip_tac >>
  qpat_x_assum `lower_history_pairs h pair`
    (assume_tac o (fn th => List.nth (CONJUNCTS th,2)) o
     PURE_REWRITE_RULE [lower_history_pairs_def]) >>
  fs[inl_room_history_restore_def, lower_history_restore_pending_def] >>
  qpat_assum `!x y. _ ==> x = y` (qspecl_then [`n`,`n'`] mp_tac) >> simp[]
QED

Theorem inl_room_history_restore_walk:
  inl_room_history_restore h pair q n opening a mids closing r /\
  extend_decode_window_ok q.bp_fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  discarded SUBSET pointer_derived_vars q.bp_fn {v} ==>
  ?bb. lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
       inl_decode_no_stale_reads discarded
         (DROP q.bp_state.vs_inst_idx bb.bb_instructions)
Proof
  simp[inl_room_history_restore_def] >> metis_tac[inl_extend_window_decode_walk]
QED

Theorem inl_room_history_restore_advance:
  inl_room_history_restore h pair p n opening a mids closing r /\
  q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
  (!j. active_inst q.bp_fn j q.bp_state ==> j.inst_opcode <> DALLOCA) /\
  lookup_block q.bp_state.vs_current_bb q.bp_fn.fn_blocks = SOME bb /\
  q.bp_state.vs_inst_idx < LENGTH bb.bb_instructions /\
  inl_restore_inside opening a mids closing r bb q.bp_state.vs_inst_idx /\
  ~MEM i.inst_opcode [DALLOCA; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2; SETFMP] ==>
  inl_room_history_restore (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q])
    (\k. if k = n then SUC (LENGTH h) else pair k) q n opening a mids closing r
Proof
  simp[inl_room_history_restore_def, lower_history_restore_pending_def, EL_APPEND_EQN] >>
  disch_then (MAP_EVERY strip_assume_tac o CONJUNCTS) >> simp[] >>
  qx_gen_tac `j` >> strip_tac >> Cases_on `j < LENGTH h`
  >- (simp[] >> metis_tac[]) >>
  `j = LENGTH h` by decide_tac >>
  fs[lower_event_allocates_def, lower_event_consumes_def, lower_event_sets_fmp_def]
QED

Theorem inl_room_history_restore_close:
  inl_room_history_restore h pair p n opening a mids closing r /\
  EL n h = BudgetStep n alloc ai alloc_fuel (OK after_alloc) enter /\
  i.inst_opcode = SETFMP /\
  eval_operands i.inst_operands p.bp_state = SOME [alloc.bp_state.vs_fmp] /\
  post.vs_fmp = alloc.bp_state.vs_fmp /\ q.bp_state.vs_fmp = alloc.bp_state.vs_fmp ==>
  lower_history_restored (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) n (LENGTH h)
Proof
  simp[inl_room_history_restore_def, lower_history_restore_pending_def] >>
  disch_then (MAP_EVERY strip_assume_tac o CONJUNCTS) >>
  fs[lower_event_allocates_def] >>
  simp[lower_history_restored_def, EL_APPEND_EQN] >>
  qexistsl_tac [`alloc`, `ai`, `alloc_fuel`, `after_alloc`, `enter`,
                `p`, `i`, `fuel`, `post`, `q`] >>
  asm_rewrite_tac[] >> fs[] >> metis_tac[]
QED

Theorem inl_room_history_restore_splice_window:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ inl_site_frame_position site f fs act /\
  f.if_fn = q.bp_fn /\ inl_room_history_restore h pair q n opening a mids closing r ==>
  ?topening ta tmids tclosing tr.
    extend_restore_ok act.ia_fn.fn_blocks topening ta tmids tclosing tr /\
    (EL ta topening.bb_instructions).inst_outputs =
      MAP f.if_var (EL a opening.bb_instructions).inst_outputs /\
    (EL tr tclosing.bb_instructions).inst_operands =
      MAP (inl_map_operand f.if_var) (EL r closing.bb_instructions).inst_operands
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `extend_restore_ok q.bp_fn.fn_blocks opening a mids closing r` by
    fs[inl_room_history_restore_def] >>
  `?v. (EL r closing.bb_instructions).inst_operands = [Var v]` by
    fs[extend_restore_ok_def, LET_THM] >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def] >> Cases_on `q.bp_fn = site.site_caller`
      >- (fs[] >> drule_all inl_restore_splice_caller_window >> strip_tac >>
          qexistsl_tac [`topening`,`ta`,`tmids`,`tclosing`,`tr`] >>
          simp[inl_map_operand_id]) >>
      fs[] >> qexistsl_tac [`opening`,`a`,`mids`,`closing`,`r`] >>
      simp[inl_map_operand_id]) >>
  fs[inl_site_frame_position_def] >>
  `extend_restore_ok site.site_callee.fn_blocks opening a mids closing r` by
    metis_tac[] >>
  drule_all inl_restore_splice_callee_window >> strip_tac >>
  qexistsl_tac [`topening`,`ta`,`tmids`,`tclosing`,`tr`] >>
  fs[inline_inst_fields_def, clone_instruction_def, clone_operand_def,
     inl_map_operand_def] >>
  CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV ETA_CONV))) >> REFL_TAC
QED

Theorem inl_room_aligned_history_counts:
  lower_budget_path F (D,lo,explicit,C) root h marks q /\
  lower_budget_path F (D,lo,explicit,C') root' h' marks' q' /\
  root.bp_state.vs_outcomes = root'.bp_state.vs_outcomes /\
  f.if_state = q.bp_state /\
  inl_R lo D tn sites dyn clone_ids (f::fs) q'.bp_state ==>
  lower_history_count h = lower_history_count h'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `q.bp_state.vs_outcomes = q'.bp_state.vs_outcomes` by
    (qpat_assum `f.if_state = q.bp_state` (SUBST1_TAC o SYM) >>
     fs[inl_R_def, LET_THM, ld_shared_agree_def]) >>
  imp_res_tac lower_budget_path_outcomes >>
  imp_res_tac lower_budget_path_count_le_outcomes >>
  `LENGTH (DROP (lower_history_count h) root.bp_state.vs_outcomes) =
   LENGTH (DROP (lower_history_count h') root'.bp_state.vs_outcomes)` by
    metis_tac[] >>
  `LENGTH root.bp_state.vs_outcomes = LENGTH root'.bp_state.vs_outcomes` by
    simp[] >>
  fs[LENGTH_DROP] >> decide_tac
QED

Theorem inl_room_record_value_step:
  lower_budget_path F (D,lo,explicit,C) root h marks p /\
  active_inst p.bp_fn i p.bp_state /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i p.bp_state = OK post /\
  active_inst p.bp_fn next (post with vs_inst_idx := SUC p.bp_state.vs_inst_idx) ==>
  ?marks' q.
    lower_budget_path F (D,lo,explicit,C) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks' q /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
    q.bp_state = post with vs_inst_idx := SUC p.bp_state.vs_inst_idx
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `q = p with <|
    bp_state := post with vs_inst_idx := SUC p.bp_state.vs_inst_idx;
    bp_prov := step_prov p.bp_params p.bp_prov i post;
    bp_taint := step_taint i p.bp_state post p.bp_taint |>` >>
  `q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\
   q.bp_state = post with vs_inst_idx := SUC p.bp_state.vs_inst_idx` by
    simp[Abbr `q`] >>
  mp_tac (Q.INST [`j` |-> `next`, `t` |-> `post`, `ctx` |-> `C`,
                  `checked` |-> `F`] (SPEC_ALL lower_budget_path_next)) >>
  impl_tac >- simp[Abbr `q`] >>
  disch_tac >> goal_assum drule >> simp[]
QED

Theorem inl_room_aligned_record_value_step:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs hist)
    n owner U B HP H f fs a suspended sites dyn /\
  p.bp_fn = fn /\ p.bp_state = s /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  lower_budget_path F (D,lo,explicit,C) root h marks p /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  ~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\
  ~is_param_opcode i.inst_opcode /\ ~is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK post /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tpost /\
  active_inst fn next (post with vs_inst_idx := SUC s.vs_inst_idx) /\
  active_inst a.ia_fn tnext (tpost with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  ?marks' tmarks' q tq.
    lower_budget_path F (D,lo,explicit,C) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks' q /\
    lower_budget_path F (D,lo,explicit,C') troot
      (th ++ [BudgetStep (LENGTH th) tp a.ia_inst tfuel (OK tpost) tq]) tmarks' tq /\
    q.bp_fn = fn /\ q.bp_stack = p.bp_stack /\
    q.bp_state = post with vs_inst_idx := SUC s.vs_inst_idx /\
    tq.bp_fn = a.ia_fn /\ tq.bp_stack = tp.bp_stack /\
    tq.bp_state = tpost with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    (lower_event_allocates (BudgetStep (LENGTH h) p i fuel (OK post) q) <=>
     lower_event_allocates (BudgetStep (LENGTH th) tp a.ia_inst tfuel (OK tpost) tq)) /\
    (lower_event_consumes (BudgetStep (LENGTH h) p i fuel (OK post) q) <=>
     lower_event_consumes (BudgetStep (LENGTH th) tp a.ia_inst tfuel (OK tpost) tq)) /\
    (lower_event_sets_fmp (BudgetStep (LENGTH h) p i fuel (OK post) q) <=>
     lower_event_sets_fmp (BudgetStep (LENGTH th) tp a.ia_inst tfuel (OK tpost) tq))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  `active_inst fn i s` by
    (`EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions] >>
     fs[inl_site_boundary_def] >>
     metis_tac[occ_frame_reachable_projection, frame_reachable_raw, raw_reachable_active]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by metis_tac[raw_reachable_active] >>
  mp_tac (Q.INST [`C` |-> `C`, `p` |-> `p`, `h` |-> `h`, `root` |-> `root`,
                  `marks` |-> `marks`, `next` |-> `next`]
    (SPEC_ALL inl_room_record_value_step)) >>
  impl_tac >- fs[] >>
  disch_then (qx_choosel_then [`marks'`,`q`] strip_assume_tac) >>
  mp_tac (Q.INST [`C` |-> `C'`, `p` |-> `tp`, `h` |-> `th`, `root` |-> `troot`,
                  `marks` |-> `tmarks`, `i` |-> `a.ia_inst`, `fuel` |-> `tfuel`,
                  `post` |-> `tpost`, `next` |-> `tnext`]
    (SPEC_ALL inl_room_record_value_step)) >>
  impl_tac >- fs[] >>
  disch_then (qx_choosel_then [`tmarks'`,`tq`] strip_assume_tac) >>
  qexistsl_tac [`marks'`,`tmarks'`,`q`,`tq`] >>
  simp[lower_event_allocates_def, lower_event_consumes_def, lower_event_sets_fmp_def]
QED

Definition inl_room_fmp_position_def:
  inl_room_fmp_position pending_extend fn inst s <=>
    inst.inst_opcode = DALLOCA \/
    (inl_room_decoder_position fn s /\ ~pending_extend)
End

Definition inl_scoped_headroom_at_def:
  inl_scoped_headroom_at pending_extend C fn inst s <=>
    s.vs_alloca_next < 2 ** 254 /\
    (ctx_has_dalloca C /\ inl_room_fmp_position pending_extend fn inst s ==>
     w2n s.vs_fmp < 2 ** 254)
End

Theorem inl_cut_safe_decode_stop_position:
  cut_safe_decode_stop G tn fn s ==> inl_room_decoder_position fn s
Proof
  simp_tac (srw_ss()) [cut_safe_decode_stop_def, decode_stop_def,
                       in_decode_abort_prefix_def, inl_room_decoder_position_def] >>
  strip_tac >> qexists_tac `bb` >> simp[] >>
  qpat_x_assum `decode_abort_prefix_at bb s` mp_tac >>
  simp_tac bool_ss [decode_abort_prefix_at_def] >>
  IF_CASES_TAC >> strip_tac
  >- (qexists_tac `m` >> fs[read_window_anchored_def] >>
      rpt strip_tac >> Cases_on `k = s.vs_inst_idx` >> simp[] >>
      `s.vs_inst_idx < k /\ k <= m` by decide_tac >> metis_tac[]) >>
  drule pure_decode_run_first_fault_prefix >> strip_tac >>
  rename1 `j < LENGTH (DROP s.vs_inst_idx bb.bb_instructions)` >>
  `j + s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[LENGTH_DROP] >>
  qexists_tac `j + s.vs_inst_idx` >> simp[] >>
  conj_tac >- fs[decode_fault_at_def, EL_DROP] >>
  rpt strip_tac >>
  `k - s.vs_inst_idx < j /\ k - s.vs_inst_idx + s.vs_inst_idx = k` by decide_tac >>
  qpat_assum `!d. d < j ==> _` (qspec_then `k - s.vs_inst_idx` mp_tac) >>
  `EL (k - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions) = EL k bb.bb_instructions` by
    (simp[EL_DROP] >> decide_tac) >>
  simp[] >> metis_tac[]
QED

Theorem inl_room_decoder_position_splice_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  inl_room_decoder_position f.if_fn f.if_state ==>
  inl_room_decoder_position a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_room_decoder_position_def] >>
  `!k. f.if_state.vs_inst_idx <= k /\ k <= m ==>
      (pure_decode_opcode (EL k bb.bb_instructions).inst_opcode \/
       MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) \/
      ((EL k bb.bb_instructions).inst_opcode = NOP /\
       (EL k bb.bb_instructions).inst_operands = [] /\
       (EL k bb.bb_instructions).inst_outputs = [])` by
    (rpt strip_tac >> Cases_on `k = m` >> simp[] >>
     `k < m` by decide_tac >>
     qpat_x_assum `!k. _ ==> _` (qspec_then `k` mp_tac) >>
     simp[] >> metis_tac[]) >>
  drule_all inl_site_decode_window_layout_at >> strip_tac >>
  qexistsl_tac [`tb`, `m - cut`] >>
  `m - cut < LENGTH tb.bb_instructions /\
    (EL (m - cut) tb.bb_instructions).inst_opcode = ASSERT` by
    (qpat_assum `!k. cut <= k /\ k <= m ==> _` (qspec_then `m` mp_tac) >>
     simp[] >> `cut <= m` by decide_tac >> simp[]) >>
  `a.ia_state.vs_inst_idx <= m - cut` by decide_tac >>
  simp[] >>
  rpt strip_tac >>
  qabbrev_tac `j = k + cut` >>
  `f.if_state.vs_inst_idx <= j /\ j < m /\ j - cut = k` by
    (fs[Abbr `j`] >> decide_tac) >>
  `pure_decode_opcode (EL j bb.bb_instructions).inst_opcode \/
    (EL j bb.bb_instructions).inst_opcode = ASSERT \/
    (j = f.if_state.vs_inst_idx /\
     MEM (EL j bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]) \/
    ((EL j bb.bb_instructions).inst_opcode = NOP /\
     (EL j bb.bb_instructions).inst_operands = [] /\
     (EL j bb.bb_instructions).inst_outputs = [])` by
    (qpat_assum `!k. f.if_state.vs_inst_idx <= k /\ k < m ==> _`
       (qspec_then `j` mp_tac) >> simp[]) >>
  qpat_assum `!k. cut <= k /\ k <= m ==> _` (qspec_then `j` mp_tac) >>
  `cut <= j /\ j <= m` by decide_tac >>
  simp[] >> fs[] >>
  rpt strip_tac >> gvs[inl_operands_mapped_def] >> metis_tac[]
QED

Theorem inl_room_decoder_position_splice:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  inl_room_decoder_position f.if_fn f.if_state ==>
  inl_room_decoder_position a.ia_fn a.ia_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_room_decoder_position_splice_at))
QED

Triviality inl_scoped_headroom_monotone:
  s.vs_alloca_next <= t.vs_alloca_next /\ w2n s.vs_fmp <= w2n t.vs_fmp /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  (inl_room_fmp_position pending fn inst s ==> inl_room_fmp_position pending tfn ti t) /\
  inl_scoped_headroom_at pending C' tfn ti t ==>
  inl_scoped_headroom_at pending C fn inst s
Proof
  simp[inl_scoped_headroom_at_def] >> metis_tac[LESS_EQ_LESS_TRANS]
QED

Theorem inl_scoped_headroom_boundary:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ wf_function fn /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_scoped_headroom_at pending C' a.ia_fn a.ia_inst a.ia_state ==>
  inl_scoped_headroom_at pending C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inl_site_boundary_frontier >> strip_tac >>
  `f.if_fn = fn /\ f.if_state = s /\ inl_site_frame_position site f fs a /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    fs[inl_site_boundary_def] >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
    (qpat_assum `f.if_state = s` (SUBST1_TAC o SYM) >>
     fs[inl_R_def, LET_THM]) >>
  `i.inst_opcode = DALLOCA ==> a.ia_inst.inst_opcode = DALLOCA` by
    (strip_tac >>
     `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\
       ~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
     drule_all inl_fit_boundary_value_inst >> simp[]) >>
  `inl_room_decoder_position fn s ==>
    inl_room_decoder_position a.ia_fn a.ia_state` by
    (strip_tac >>
     mp_tac (Q.INST [`f` |-> `f`, `a` |-> `a`, `fs` |-> `fs`]
       (SPEC_ALL inl_room_decoder_position_splice)) >> simp[]) >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    metis_tac[inl_site_layout_has_dalloca] >>
  irule inl_scoped_headroom_monotone >>
  qexistsl_tac [`C'`, `a.ia_state`, `a.ia_fn`, `a.ia_inst`] >>
  fs[inl_room_fmp_position_def] >> metis_tac[]
QED

Theorem inl_fit_scoped_headroom:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ wf_function fn /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_scoped_headroom_at pending C' a.ia_fn a.ia_inst a.ia_state ==>
  inl_scoped_headroom_at pending C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[inl_fit_at_def] >>
  drule_all inl_scoped_headroom_boundary >> simp[]
QED

Theorem inl_fit_history_close_restore:
  inl_fit_history vs C C' lo D site opening fs suspended stk U sites saved /\
  a.ia_fn = opening.ia_fn /\ a.ia_entry = opening.ia_entry /\
  a.ia_state.vs_params = opening.ia_state.vs_params /\
  a.ia_state.vs_fmp = opening.ia_state.vs_fmp /\
  DRESTRICT sites' {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} ==>
  inl_fit_history vs C C' lo D site a fs suspended stk U sites' saved
Proof
  strip_tac >> irule inl_fit_history_advance >>
  qexistsl_tac [`opening`, `saved`, `sites`] >> simp[finite_mapTheory.SUBMAP_REFL]
QED

Theorem inl_reach_aligned_scoped_headroom:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ wf_function s.rc_fn /\
  inl_site_boundary vs C C' lo D site
    (JointConfig s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn
      s.rc_inst s.rc_state [] FEMPTY [] [])
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params w.rw_occ
    w.rw_frame w.rw_coframes w.rw_activation w.rw_suspended w.rw_sites w.rw_dyn /\
  w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_inst = t.rc_inst /\
  w.rw_activation.ia_state = t.rc_state /\
  inl_scoped_headroom_at pending C' t.rc_fn t.rc_inst t.rc_state ==>
  inl_scoped_headroom_at pending C s.rc_fn s.rc_inst s.rc_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_scoped_headroom_at pending C' w.rw_activation.ia_fn w.rw_activation.ia_inst
     w.rw_activation.ia_state` by simp[] >>
  drule_all inl_scoped_headroom_boundary >> simp[]
QED

Definition inl_scoped_checked_reachable_def:
  inl_scoped_checked_reachable pending vs C stk PG G tn fn i s <=>
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    frame_reachable_while F
      (\G tn fn inst s. inliner_allocation_fits vs C inst s /\
        inl_scoped_headroom_at (pending fn s) C fn inst s /\ ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s
End

Theorem inl_scoped_checked_ordinary_access:
  (!stk PG G tn fn i s.
     frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
       vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s ==>
     ptr_state_ok lo G tn fn i s) /\
  inliner_uncut_rfp_checked lo C vs /\
  inl_scoped_checked_reachable pending vs C stk PG G tn fn i s /\
  ~cut_safe_decode_stop G tn fn s /\ ~rfp_cut_safe_at fn s ==>
  access_ok lo G (fn with fn_blocks := []) i s /\ taint_ok fn tn i s
Proof
  simp[inl_scoped_checked_reachable_def, inliner_uncut_rfp_checked_def, ptr_state_ok_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
     vs C stk PG G tn fn i s` by
    (drule inl_reach_strengthen >> disch_then irule >> simp[]) >>
  metis_tac[]
QED

Theorem inl_scoped_checked_prefix:
  !path q qc.
    joint_segment C q path qc /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       inl_scoped_checked_reachable pending vs C stk PG G tn fn i s) /\
    (!k. k < LENGTH path ==>
      case EL k (q::MAP SND path) of JointConfig stk PG G tn fn i s oms om hs h =>
        inliner_allocation_fits vs C i s /\
        inl_scoped_headroom_at (pending fn s) C fn i s /\
        ~cut_safe_decode_stop G tn fn s) ==>
    case qc of JointConfig stk PG G tn fn i s oms om hs h =>
      inl_scoped_checked_reachable pending vs C stk PG G tn fn i s
Proof
  Induct >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[joint_segment_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> qexists_tac `edge1` >> simp[] >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `SUC k` mp_tac) >> simp[EL]) >>
  qpat_x_assum `!k. k < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[EL] >>
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`q` |-> `q`, `q'` |-> `edge1`, `ev` |-> `edge0`,
    `Q` |-> `\G tn fn i s.
    inliner_allocation_fits vs C i s /\
    inl_scoped_headroom_at (pending fn s) C fn i s /\ ~cut_safe_decode_stop G tn fn s`]
    joint_transition_frame_reachable_while)) >>
  Cases_on `q` >> Cases_on `edge1` >> fs[inl_scoped_checked_reachable_def]
QED

Theorem inl_scoped_checked_reachable_from_fits:
  EVERY wf_function C.ctx_functions /\ inlined_frames_fit vs C /\
  inlined_dallocas_fit vs C /\ mem_inv (\C f i s. inl_scoped_headroom_at (pending f s) C f i s) C vs /\
  frame_reachable_while F (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s ==>
  inl_scoped_checked_reachable pending vs C stk PG G tn fn i s /\
  inl_scoped_headroom_at (pending fn s) C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!a b c d f j t. frame_reachable F vs C a b c d f j t ==>
      raw_reachable vs C f j t` by metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  `raw_reachable vs C fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `!f j t. raw_reachable vs C f j t ==>
      inliner_allocation_fits vs C j t /\ inl_scoped_headroom_at (pending f t) C f j t` by
    (fs[inlined_frames_fit_def, inlined_dallocas_fit_def, inliner_allocation_fits_def,
        mem_inv_raw_reachable] >> metis_tac[]) >>
  `vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (fs[inlined_frames_fit_def] >> metis_tac[]) >>
  simp[inl_scoped_checked_reachable_def] >>
  drule inl_reach_strengthen >> disch_then irule >> metis_tac[]
QED
