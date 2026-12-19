Theory loadElimFrozenStep
Ancestors
  loadElimFrozenLattice loadElimLatestJoin loadElimCaptureInvariant
  loadElimOriginHelpers loadElimPhiCapture loadElimPaddedCalls
  loadElimPaddedNoncall loadElimMemoryRel loadElimRoundNames
  loadElimLastWriter loadElimOccurrence loadElimKeyRead loadElimDefs
  passSharedProps venomExecSemantics venomExecProps venomState venomWf venomWfProps stateFrame
  stateEquiv finite_map list pred_set arithmetic

Theorem le_frozen_phi_load_read:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
  fn_entry_label fn = fn_entry_label original /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions es t /\
  FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME vs /\
  1 < LENGTH vs /\ phi_action_lookup selected i.inst_id = SOME out /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\
      eval_operand (Var out) t = SOME w
Proof
  strip_tac >> drule phi_action_lookup_member >> strip_tac >>
  `MEM pa actions` by fs[SUBSET_DEF] >>
  `?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  drule compute_phi_action_origin >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  `MEM pa (FST (collect_phi_actions su m visit (cfg_analyze original)
     (load_analyze ctx original) original fn))` by metis_tac[] >>
  drule_all le_reached_collected_action_latest_join >> strip_tac >>
  qpat_assum `es = _`
    (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `es = before ++ PhiOcc join u p :: after` >>
  `?w. le_key_read ctx.lctx_addr_space key u = SOME w /\
      lookup_var pa.pa_phi_out t = SOME w` by
    (qpat_x_assum `le_latest_captures _ _ _ _ _ _ _`
       (mp_tac o PURE_REWRITE_RULE [le_latest_captures_def]) >>
     disch_then (qspecl_then [`pa`, `key`, `s.vs_current_bb`, `i`, `recv`, `recv'`,
       `before`, `join`, `u`, `p`, `after`] mp_tac) >>
     disch_then match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o PURE_REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`es`, `i`, `s`, `bb`, `orig`, `n`, `key`, `vs`,
    `before`, `join`, `u`, `p`, `after`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp[SF ETA_ss, eval_operand_def] >> metis_tac[]
QED

Theorem le_frozen_singleton_load_read:
  wf_function original /\ n <= LENGTH orig.bb_instructions /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx original) s.vs_current_bb n)) key = SOME [op] /\
  padded_exec_equiv G s t /\ DISJOINT G (set (fn_all_vars original)) ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w
Proof
  strip_tac >>
  `eval_operand op s = eval_operand op t` by
    (irule le_padded_operand_agreement >> reverse conj_tac
     >- (qexists `G` >> first_assum ACCEPT_TAC) >> rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_analyze_point_var_source >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl [`orig`, `ctx`, `key`, `s.vs_current_bb`, `n`, `[op]`] >>
        fs[]) >>
     fs[DISJOINT_DEF, EXTENSION, padded_exec_equiv_def] >> metis_tac[]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`es`, `i`, `s`, `bb`, `orig`, `n`, `key`, `op`] mp_tac) >>
  simp[SF ETA_ss] >> metis_tac[]
QED

Theorem le_frozen_load_assign:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  n < LENGTH orig.bb_instructions /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions es t /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  DISJOINT G (set (fn_all_vars original)) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  (FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME [op] \/
   (?vs phi_out. FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n))
        key = SOME vs /\ 1 < LENGTH vs /\
      phi_action_lookup selected i.inst_id = SOME phi_out /\ op = Var phi_out)) /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) ==>
  ?u v. step_inst fuel C i s = OK u /\
        step_inst fuel C (mk_assign_inst i op) t = OK v /\
        le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
        u.vs_inst_idx = s.vs_inst_idx /\ v.vs_inst_idx = t.vs_inst_idx
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `padded_exec_equiv G s t` by
    metis_tac[le_padded_control_normalized] >>
  `?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w` by
    (qpat_x_assum `_ \/ (?vs phi_out. _)` strip_assume_tac
     >- (qpat_assum `result = load_analyze ctx original`
           (fn th => rule_assum_tac (PURE_REWRITE_RULE [th])) >>
         `n <= LENGTH orig.bb_instructions` by decide_tac >>
         drule_all le_frozen_singleton_load_read >> simp[]) >>
     qpat_x_assum `op = Var phi_out` SUBST_ALL_TAC >>
     drule_all le_frozen_phi_load_read >> simp[]) >>
  pop_assum strip_assume_tac >>
  `!v. addr = Var v ==> v IN names` by
    (rpt strip_tac >>
     `MEM i bb.bb_instructions /\ MEM bb fn.fn_blocks` by
       metis_tac[EL_MEM, lookup_block_MEM] >>
     fs[SUBSET_DEF] >> metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars, MEM]) >>
  `!v. key = LK_Op (Var v) ==> v IN names` by
    (rpt strip_tac >>
     `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
     `MEM orig original.fn_blocks /\ orig.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     `fn_reachable original orig.bb_label` by
       (`bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
        fs[fn_reachable_def] >> metis_tac[]) >>
     `?values. FLOOKUP (unwrap_load_lattice
         (df_at NONE (load_analyze ctx original) orig.bb_label n))
         (LK_Op (Var v)) = SOME values` by metis_tac[] >>
     `n <= LENGTH orig.bb_instructions` by decide_tac >>
     drule_all le_frozen_point_key_var_source >> fs[SUBSET_DEF]) >>
  drule_all le_frozen_visit_source_load >>
  disch_then (qspec_then `fuel` assume_tac) >>
  `step_inst fuel C (mk_assign_inst i op) t = OK (update_var out w t)` by
    (irule mk_assign_inst_correct >> simp[]) >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  `le_padded_control G (update_var out w (s with vs_inst_idx := 0))
      (update_var out w (t with vs_inst_idx := 0))` by
    metis_tac[le_padded_control_update_var] >>
  fs[update_var_def]
QED

Triviality le_visited_inst_changed:
  load_elim_inst (ctx with lctx_dfg := live) selected ll i = j /\ j <> i /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i ==>
  (?addr out op. i.inst_opcode = ctx.lctx_config.lc_load /\
    i.inst_operands = [addr] /\ i.inst_outputs = [out] /\ j = mk_assign_inst i op /\
    (FLOOKUP (unwrap_load_lattice ll) key = SOME [op] \/
     (?vs phi_out. FLOOKUP (unwrap_load_lattice ll) key = SOME vs /\ 1 < LENGTH vs /\
        phi_action_lookup selected i.inst_id = SOME phi_out /\ op = Var phi_out))) \/
  (ctx.lctx_config.lc_store = SOME i.inst_opcode /\ j = mk_nop_inst i)
Proof
  strip_tac >> drule_all load_elim_inst_changed >>
  simp[] >> disch_then strip_assume_tac
  >- (DISJ1_TAC >> qexistsl [`addr`, `out`, `v`] >> simp[])
  >- (DISJ1_TAC >> qexistsl [`addr`, `out`, `Var phi_out`] >> simp[] >>
      DISJ2_TAC >> qexistsl [`vs`, `phi_out`] >> simp[]) >>
  DISJ2_TAC >> simp[]
QED

Theorem le_frozen_visited_step:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv H (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  os.vs_current_bb = s.vs_current_bb /\ os.vs_inst_idx = n /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  n < LENGTH orig.bb_instructions /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions es t /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  DISJOINT G names /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  ~s.vs_call_ctx.cc_static /\ i.inst_opcode <> MEMTOP /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  j = load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE result s.vs_current_bb n) i /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result
      (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand live []) i) s.vs_current_bb i = SOME (pa,recv')) ==>
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst fuel C i s) (step_inst fuel C j t)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[lookup_block_MEM, EL_MEM] >>
  `DISJOINT G (set (fn_all_vars original))` by metis_tac[DISJOINT_SUBSET] >>
  Cases_on `j = i`
  >- (qpat_x_assum `j = i` SUBST_ALL_TAC >>
      irule le_padded_same_step_normalized >> simp[] >> rpt strip_tac >>
      `MEM v (fn_all_vars fn)` by
        metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars] >>
      `v NOTIN G` by (fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF] >> metis_tac[]) >>
      fs[le_padded_control_def, padded_exec_equiv_def, lookup_var_def]) >>
  qabbrev_tac `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` >>
  `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i` by simp[Abbr `key`] >>
  qpat_assum `j = load_elim_inst _ _ _ _` (assume_tac o SYM) >>
  drule_all le_visited_inst_changed >>
  disch_then (DISJ_CASES_THEN2
    (REPEAT_TCL CHOOSE_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS))
    (CONJUNCTS_THEN ASSUME_TAC))
  >- suspend "load" >> suspend "store"
QED

Resume le_frozen_visited_step[load]:
  qpat_x_assum `j = mk_assign_inst _ _` SUBST_ALL_TAC >>
  `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i` by simp[Abbr `key`] >>
  drule_all le_frozen_load_assign >>
  disch_then (qspec_then `fuel` strip_assume_tac) >> simp[lift_result_def]
QED

Resume le_frozen_visited_step[store]:
  qpat_x_assum `j = mk_nop_inst _` SUBST_ALL_TAC >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `load_elim_inst (ctx with lctx_dfg := live) selected
      (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
      mk_nop_inst i` by metis_tac[] >>
  `fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
    fn_labels original = fn_labels fn` by metis_tac[] >>
  drule_all le_frozen_aligned_source_store >>
  disch_then (qspecl_then [`fuel`, `G`] strip_assume_tac) >>
  qpat_x_assum `le_padded_control G (s with vs_inst_idx := 0) _`
    (strip_assume_tac o REWRITE_RULE [le_padded_control_normalized]) >>
  `padded_exec_equiv G s' t` by metis_tac[padded_exec_equiv_trans] >>
  simp[mk_nop_inst_correct, lift_result_def, le_padded_control_normalized]
QED
Finalise le_frozen_visited_step
