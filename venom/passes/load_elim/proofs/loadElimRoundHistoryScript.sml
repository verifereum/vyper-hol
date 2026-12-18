Theory loadElimRoundHistory
Ancestors
  loadElimFrozenStep loadElimFrozenLattice loadElimStaticPointClosure
  loadElimRoundStructure loadElimOccurrenceInvariants loadElimOccurrence
  loadElimCaptureEntry loadElimCaptureSteps loadElimCaptureInvariant
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel
  loadElimHomogeneousCurrentness loadElimLastWriter
  contextCodegenRel venomExecSemantics venomExecProofs venomExecProps
  loadElimRoundNames loadElimKeyShapeInvariant loadElimDefs
  venomState stateEquiv stateFrame venomWf venomFnInstsProofs
  finite_map pred_set arithmetic list

Triviality le_round_source_slot:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_current_bb = t.vs_current_bb /\
  s.vs_inst_idx + LENGTH tb.bb_instructions =
    t.vs_inst_idx + LENGTH bb.bb_instructions /\
  t.vs_inst_idx < LENGTH tb.bb_instructions ==>
  active_inst fn (EL s.vs_inst_idx bb.bb_instructions) s
Proof
  rw[active_inst_def] >> qexists `bb` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem le_round_source_entry:
  le_configured_context ctx /\
  out = FST (load_elim_one su ctx g result original fn) /\
  wf_function fn /\ wf_function out /\
  lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
  le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\
  DISJOINT G (set (fn_all_vars fn)) /\
  eval_phis r tb.bb_instructions = OK q /\
  active_inst out j (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) ==>
  ?bb p i. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    eval_phis u bb.bb_instructions = OK p /\
    active_inst fn i (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
    phi_prefix_length bb.bb_instructions + LENGTH tb.bb_instructions =
      phi_prefix_length tb.bb_instructions + LENGTH bb.bb_instructions
Proof
  strip_tac >>
  qpat_x_assum `le_padded_control _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_padded_control_normalized]) >>
  `u.vs_labels = r.vs_labels` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `fn_labels out = fn_labels fn` by metis_tac[le_round_labels] >>
  `MEM tb out.fn_blocks /\ tb.bb_label = r.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?bb. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  `lookup_block u.vs_current_bb
      (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb` by metis_tac[] >>
  drule_all le_frozen_round_source_phis >> strip_tac >>
  drule_all le_round_phi_offset >> strip_tac >>
  `p.vs_current_bb = u.vs_current_bb /\ q.vs_current_bb = r.vs_current_bb` by
    (conj_tac
     >- (qpat_assum `eval_phis u _ = OK p` (mp_tac o AP_TERM ``\s:venom_state. s.vs_current_bb`` o MATCH_MP eval_phis_only_updates_vs_vars) >> simp[]) >>
     qpat_assum `eval_phis r _ = OK q` (mp_tac o AP_TERM ``\s:venom_state. s.vs_current_bb`` o MATCH_MP eval_phis_only_updates_vs_vars) >> simp[]) >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `bb' = tb` by
    (qpat_x_assum `lookup_block (_ with vs_inst_idx := _).vs_current_bb _ = _` mp_tac >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  qexistsl [`bb`, `p`, `EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions`] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- (simp[active_inst_def] >> qexists `bb` >>
      `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
        metis_tac[lookup_block_MEM, lookup_block_label] >>
      fs[] >> decide_tac) >>
  decide_tac
QED

Theorem le_frozen_round_active_step:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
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
  os.vs_current_bb = s.vs_current_bb /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  lookup_block s.vs_current_bb out.fn_blocks = SOME tb /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions /\
  active_inst out j t /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions es t /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  ~s0.vs_call_ctx.cc_static /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j = i \/ ?visit_ctx selected ll. j = load_elim_inst visit_ctx selected ll i) /\
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst fuel C i s) (step_inst fuel C j t)
Proof
  strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `MEM bb fn.fn_blocks /\ MEM orig original.fn_blocks /\
    bb.bb_label = orig.bb_label` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by metis_tac[le_round_block_length] >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  qpat_assum `wf_function fn` (fn wf => qpat_assum `active_inst fn i s`
    (strip_assume_tac o MATCH_MP le_active_inst_lookup o CONJ wf)) >>
  qpat_assum `wf_function out` (fn wf => qpat_assum `active_inst out j t`
    (strip_assume_tac o MATCH_MP le_active_inst_lookup o CONJ wf)) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
    t.vs_inst_idx < LENGTH tb.bb_instructions /\ EL t.vs_inst_idx tb.bb_instructions = j` by
    metis_tac[optionTheory.SOME_11] >>
  `os.vs_inst_idx < LENGTH orig.bb_instructions /\
    t.vs_inst_idx = LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx` by
    decide_tac >>
  `~s.vs_call_ctx.cc_static` by metis_tac[le_occ_prefix_call_ctx] >>
  `i.inst_opcode <> MEMTOP` by metis_tac[MEM_fn_insts, EL_MEM] >>
  qabbrev_tac `names = set (fn_all_vars original) UNION set (fn_all_vars fn)` >>
  suspend "graph"
QED

Resume le_frozen_round_active_step[graph]:
  `!b ob. MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME ob ==>
    LENGTH ob.bb_instructions <= LENGTH b.bb_instructions /\
    !n v. n < LENGTH ob.bb_instructions /\
      def_available_at original ob (SOME (EL n ob.bb_instructions)) v ==>
      def_available_at fn b (SOME (EL (LENGTH b.bb_instructions -
        LENGTH ob.bb_instructions + n) b.bb_instructions)) v` by
    (rpt gen_tac >> strip_tac >>
     `MEM ob original.fn_blocks /\ ob.bb_label = b.bb_label` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     qpat_assum `!ob bb. MEM ob original.fn_blocks /\ _ ==> _`
       (qspecl_then [`ob`, `b`] mp_tac) >>
     simp[] >> strip_tac >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `original` |-> `original`,
    `ctx` |-> `ctx`, `visit` |-> `visit`, `m` |-> `m`, `names` |-> `names`,
    `su` |-> `su`, `es` |-> `es`, `i` |-> `i`, `s` |-> `s`, `s0` |-> `s0`,
    `actions` |-> `actions`, `su'` |-> `su'`, `blocks` |-> `blocks`]
    le_frozen_collected_graphs) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  strip_tac >>
  `j = EL (LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx)
       tb.bb_instructions` by metis_tac[] >>
  mp_tac (Q.INST [`ctx` |-> `ctx`, `visit` |-> `visit`, `original` |-> `original`,
    `fn` |-> `fn`, `out` |-> `out`, `su` |-> `su`, `su'` |-> `su'`, `blocks` |-> `blocks`,
    `actions` |-> `actions`, `bb` |-> `bb`, `orig` |-> `orig`, `tb` |-> `tb`,
    `names` |-> `names`, `es` |-> `es`, `lbl` |-> `s.vs_current_bb`, `n` |-> `os.vs_inst_idx`,
    `k` |-> `s.vs_inst_idx`, `j` |-> `j`, `result` |-> `load_analyze ctx original`]
    le_frozen_visit_at) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  suspend "step"
QED

Resume le_frozen_round_active_step[step]:
  `le_configured_context (ctx with lctx_dfg := live)` by
    fs[le_configured_context_def] >>
  conj_tac
  >- (eq_tac >> rpt strip_tac >> metis_tac[le_configured_terminator_unchanged, le_transformed_nonterm]) >>
  conj_tac >- metis_tac[] >>
  `set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names` by
    simp[Abbr `names`] >>
  `actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)` by simp[] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `H` |-> `H`, `original` |-> `original`,
    `fn` |-> `fn`, `ctx` |-> `ctx`, `result` |-> `result`, `visit` |-> `visit`,
    `names` |-> `names`, `live` |-> `live`, `rename` |-> `rename`, `graph` |-> `graph`,
    `selected` |-> `selected`, `su` |-> `su`, `m` |-> `m`, `actions` |-> `actions`,
    `bb` |-> `bb`, `orig` |-> `orig`, `n` |-> `os.vs_inst_idx`,
    `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`, `os0` |-> `os0`,
    `es` |-> `es`, `s0` |-> `s0`] le_frozen_visited_step) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]
QED
Finalise le_frozen_round_active_step
