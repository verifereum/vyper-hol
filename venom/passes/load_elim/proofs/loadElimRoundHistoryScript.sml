Theory loadElimRoundHistory
Ancestors
  loadElimFrozenStep loadElimFrozenLattice loadElimStaticPointClosure
  loadElimRoundStructure loadElimOccurrenceInvariants loadElimOccurrence
  loadElimCaptureEntry loadElimCaptureSteps loadElimCaptureInvariant
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel
  loadElimHomogeneousCurrentness loadElimLastWriter
  contextCodegenRel venomExecSemantics venomExecProofs venomExecProps venomInstProps
  loadElimRoundNames loadElimKeyShapeInvariant loadElimDefs loadElimResultComposition
  loadElimSites loadElimCopyGraph loadElimReachableSSA loadElimConfiguredGeneration loadElimOccurrenceCoverage
  loadElimSingletonAvailability loadElimOriginHelpers o2DynRootsDefs o2HistoryTraceBridge cfgTransformProofs
  venomState stateEquiv stateFrame venomInst venomWf venomFnInstsProofs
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
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t /\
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

Overload "le_round_history_pair" = ``
  \fn out G e d. le_frozen_occ_coordinates fn out e d /\
    le_padded_control G ((le_occ_pre e) with vs_inst_idx := 0)
      ((le_occ_pre d) with vs_inst_idx := 0) /\
    padded_exec_equiv G (le_occ_post e) (le_occ_post d)``

Overload "le_round_position" = ``
  \fn out G s t. le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
    ?bb tb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
      t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions``

Theorem le_round_history_step_cut:
  le_occ_prefix C original os0 (pre ++ StepOcc bb n fuel u v :: tail) oi os /\
  le_occ_prefix C fn s0 es i s /\
  LIST_REL (le_round_history_pair original fn G) (pre ++ StepOcc bb n fuel u v :: tail) es /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) ==>
  ?cut tb m k r t rest.
    es = cut ++ StepOcc tb m k r t :: rest /\
    le_occ_prefix C fn s0 cut (EL m tb.bb_instructions) r /\
    LIST_REL (le_round_history_pair original fn G) pre cut /\
    le_round_position original fn G u r
Proof
  strip_tac >>
  qpat_x_assum `LIST_REL _ (_ ++ _) es` mp_tac >>
  SIMP_TAC (srw_ss()) [LIST_REL_SPLIT1, LIST_REL_CONS1, PULL_EXISTS] >>
  qx_genl_tac [`pre'`, `e`, `rest`] >> strip_tac >>
  namedCases_on `e` ["tb m k r t", "tb r t"] >>
  fs[le_frozen_occ_coordinates_def, le_occ_pre_def] >>
  `le_occ_prefix C fn s0 (pre' ++ StepOcc tb m k r t :: rest) i s` by
    (qpat_assum `le_occ_prefix C fn s0 _ i s`
      (mp_tac o PURE_REWRITE_RULE[GSYM APPEND_ASSOC, APPEND]) >> simp[]) >>
  `le_occ_prefix C fn s0 pre' (EL m tb.bb_instructions) r` by
    metis_tac[le_occ_prefix_step_split] >>
  `le_occ_valid C original (StepOcc bb n fuel u v) /\
   le_occ_valid C fn (StepOcc tb m k r t)` by
    metis_tac[le_occ_prefix_member, MEM_APPEND, MEM] >>
  fs[le_occ_valid_def] >>
  qexistsl [`pre'`, `tb`, `r.vs_inst_idx`, `k`, `r`, `t`, `rest`] >>
  simp[] >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by metis_tac[] >>
  decide_tac
QED

Theorem le_round_history_first_exemption:
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (le_round_history_pair original fn G) oes es /\
  ~EVERY (le_occ_nonexempt original) oes /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) ==>
  ?opre pre rest oi' u j r.
    es = pre ++ rest /\ rest <> [] /\ EVERY (le_occ_nonexempt original) opre /\
    le_occ_prefix C original os0 opre oi' u /\ mem_check_exempt original oi' u /\
    le_occ_prefix C fn s0 pre j r /\
    LIST_REL (le_round_history_pair original fn G) opre pre /\
    le_round_position original fn G u r
Proof
  strip_tac >> drule_all le_occ_prefix_first_exemption >> strip_tac >>
  qpat_x_assum `oes = _` SUBST_ALL_TAC >>
  drule_all le_round_history_step_cut >> strip_tac >>
  qexistsl [`pre`, `cut`, `StepOcc tb m k r t :: rest`,
    `EL n bb.bb_instructions`, `u`, `EL m tb.bb_instructions`, `r`] >>
  simp[]
QED

Overload "le_round_preserves_allocations" = ``
  \fn out. !bb tb n.
    MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label /\
    n < LENGTH bb.bb_instructions ==>
    let i = EL n bb.bb_instructions;
        j = EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) tb.bb_instructions in
    (MEM i.inst_opcode [DALLOCA; BUMP] \/ MEM j.inst_opcode [DALLOCA; BUMP]) ==> i = j``

Theorem le_round_preserves_allocations_refl:
  wf_function fn ==> le_round_preserves_allocations fn fn
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `bb = tb` by metis_tac[same_label_same_block] >> simp[]
QED

Theorem le_round_preserves_allocations:
  wf_function fn /\ wf_function out /\ le_configured_context ctx /\
  out = FST (load_elim_one su ctx g result original fn) ==>
  le_round_preserves_allocations fn out
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
   lookup_block bb.bb_label (FST (load_elim_one su ctx g result original fn)).fn_blocks =
      SOME tb` by
    metis_tac[wf_lookup_block] >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  qabbrev_tac `j = EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n)
                       tb.bb_instructions` >>
  Cases_on `i = j` >- simp[] >>
  `(i.inst_opcode = ctx.lctx_config.lc_load \/
     ctx.lctx_config.lc_store = SOME i.inst_opcode) /\
   (j.inst_opcode = ASSIGN \/ j.inst_opcode = NOP)` by
    (match_mp_tac (Q.INST [`lbl` |-> `bb.bb_label`] le_round_point_replacement) >>
     simp[Abbr `i`, Abbr `j`]) >>
  fs[] >> imp_res_tac le_configured_load_opcode >>
  imp_res_tac loadElimConfiguredGenerationTheory.le_configured_store_opcode >> gvs[]
QED

Theorem le_round_preserves_allocations_trans:
  wf_function fn /\ fn_labels original = fn_labels fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_round_preserves_allocations original fn /\ le_round_preserves_allocations fn out ==>
  le_round_preserves_allocations original out
Proof
  strip_tac >> qx_genl_tac [`ob`, `tb`, `n`] >> strip_tac >>
  `?bb. lookup_block ob.bb_label fn.fn_blocks = SOME bb` by
    metis_tac[le_round_current_label_lookup] >>
  `MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label /\ bb.bb_label = tb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by metis_tac[] >>
  qabbrev_tac `k = LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n` >>
  `k < LENGTH bb.bb_instructions /\
    LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + k =
      LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + n` by
    (fs[Abbr `k`] >> decide_tac) >>
  qpat_x_assum `le_round_preserves_allocations original fn`
    (qspecl_then [`ob`, `bb`, `n`] mp_tac) >>
  qpat_x_assum `le_round_preserves_allocations fn out`
    (qspecl_then [`bb`, `tb`, `k`] mp_tac) >>
  simp[GSYM markerTheory.Abbrev_def] >> metis_tac[]
QED

Theorem le_round_body_rewrites_preserve_allocations:
  wf_function fn /\ wf_function out /\ le_round_body_rewrites fn out ==>
  le_round_preserves_allocations fn out
Proof
  strip_tac >> qx_genl_tac [`bb`, `tb`, `n`] >> strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
   lookup_block bb.bb_label out.fn_blocks = SOME tb` by metis_tac[wf_lookup_block] >>
  qpat_assum `le_round_body_rewrites fn out`
    (qspecl_then [`bb.bb_label`, `bb`, `tb`, `n`] mp_tac) >>
  simp[] >> strip_tac >> gvs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality le_padded_dyn_alloc_site:
  padded_exec_equiv G s t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN G) ==>
  dyn_alloc_site i s = dyn_alloc_site i t
Proof
  strip_tac >>
  `s.vs_fmp = t.vs_fmp` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> irule (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >>
     fs[padded_exec_equiv_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = BUMP`
  >- (simp[dyn_alloc_site_def] >> rpt CASE_TAC >> gvs[]) >>
  simp[dyn_alloc_site_def] >> rpt CASE_TAC >> gvs[]
QED

Theorem le_round_occ_site_agree:
  le_round_preserves_allocations fn out /\ DISJOINT G (set (fn_all_vars fn)) /\
  LIST_REL (le_round_history_pair fn out G) h hs /\ padded_exec_equiv G s t ==>
  le_occ_site dfg fn h s = le_occ_site dfg out hs t
Proof
  strip_tac >> irule (BETA_RULE le_occ_site_agree) >> conj_tac
  >- fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  namedCases_on `x` ["bb n f s1 u", "bb s1 u"] >>
  namedCases_on `y` ["tb m k t1 v", "tb t1 v"] >>
  simp[le_frozen_occ_coordinates_def, le_occ_pre_def, le_padded_control_normalized] >>
  strip_tac >>
  qabbrev_tac `i = EL n bb.bb_instructions` >>
  qabbrev_tac `j = EL m tb.bb_instructions` >>
  qpat_x_assum `le_round_preserves_allocations fn out`
    (qspecl_then [`bb`, `tb`, `n`] mp_tac) >>
  simp[GSYM markerTheory.Abbrev_def] >>
  strip_tac >>
  Cases_on `i = j`
  >- (gvs[] >> irule (Q.INST [`G` |-> `G`] le_padded_dyn_alloc_site) >> simp[] >>
      fs[IN_DISJOINT, Abbr `i`] >>
      metis_tac[inst_operand_var_in_fn_all_vars, EL_MEM]) >>
  gvs[dyn_alloc_site_def]
QED

Theorem le_round_occ_visits_length:
  !h hs. LIST_REL (le_round_history_pair fn out G) h hs ==>
    LENGTH (le_occ_visits h) = LENGTH (le_occ_visits hs)
Proof
  Induct >- (Cases >> simp[le_occ_visits_def]) >>
  qx_genl_tac [`e`, `hs`] >> namedCases_on `hs` ["", "d ds"] >> simp[] >>
  Cases_on `e` >> Cases_on `d` >>
  simp[le_frozen_occ_coordinates_def, le_occ_visits_def] >> metis_tac[]
QED

Theorem le_round_history_exempt_before_point:
  le_occ_prefix C original s0 oes oi os /\ wf_function original /\
  fn_entry_state original s0 /\ mem_check_exempt original oi os /\
  LIST_REL (le_round_history_pair original fn G) oes pre /\
  es = pre ++ StepOcc bb n k r u :: tail /\
  vs = frame_visits [] (trace_function fuel C original s0) /\
  LENGTH (le_occ_visits es) <= LENGTH vs ==>
  ?j e. j < LENGTH (le_occ_visits es) /\ EL j vs = (e,original,oi,os)
Proof
  strip_tac >>
  `LENGTH (le_occ_visits oes) = LENGTH (le_occ_visits pre)` by
    metis_tac[le_round_occ_visits_length] >>
  `LENGTH (le_occ_visits oes) < LENGTH (le_occ_visits es)` by
    simp[le_occ_visits_append, le_occ_visits_def] >>
  `LENGTH (le_occ_visits oes) < LENGTH vs` by decide_tac >>
  drule_all le_occ_prefix_trace_visit_at >> strip_tac >>
  qexistsl [`LENGTH (le_occ_visits oes)`, `e`] >> simp[]
QED

Theorem le_round_occ_site_demand_agree:
  le_round_preserves_allocations fn out /\ DISJOINT G (set (fn_all_vars fn)) /\
  LIST_REL (le_round_history_pair fn out G) h hs /\ padded_exec_equiv G s t ==>
  le_occ_site dfg fn h s = le_occ_site dfg out hs t /\
  !key. demand_at (LENGTH (le_occ_visits hs)) key <=> demand_at (LENGTH (le_occ_visits h)) key
Proof
  strip_tac >> conj_tac >- metis_tac[le_round_occ_site_agree] >>
  drule le_round_occ_visits_length >> simp[]
QED

Theorem le_round_occ_phi_site_agree:
  le_round_preserves_allocations fn out /\ DISJOINT G (set (fn_all_vars fn)) /\
  LIST_REL (le_round_history_pair fn out G) hs (pre ++ PhiOcc tb r q :: rest) ==>
  ?front bb s p tail.
    hs = front ++ PhiOcc bb s p :: tail /\
    LIST_REL (le_round_history_pair fn out G) front pre /\
    LIST_REL (le_round_history_pair fn out G) tail rest /\
    bb.bb_label = tb.bb_label /\ s.vs_prev_bb = r.vs_prev_bb /\
    padded_exec_equiv G s r /\ le_occ_site dfg fn front s = le_occ_site dfg out pre r
Proof
  simp[LIST_REL_SPLIT2, LIST_REL_CONS2, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rename1 `le_frozen_occ_coordinates fn out e (PhiOcc tb r q)` >>
  namedCases_on `e` ["bb n k s p", "bb s p"] >>
  fs[le_frozen_occ_coordinates_def, le_occ_pre_def, le_padded_control_normalized] >>
  qexistsl [`ys1`, `bb`, `s`, `p`, `t'`] >> simp[] >>
  match_mp_tac (Q.INST [`G` |-> `G`] le_round_occ_site_agree) >>
  simp[le_frozen_occ_coordinates_def, le_padded_control_normalized] >> first_assum ACCEPT_TAC
QED

Triviality le_round_step_occ_pair:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  s.vs_inst_idx < LENGTH bb.bb_instructions /\ LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) ==>
  le_round_history_pair fn out G
    (StepOcc bb s.vs_inst_idx fuel s u) (StepOcc tb t.vs_inst_idx fuel t v)
Proof
  simp[le_frozen_occ_coordinates_def, le_occ_pre_def, le_occ_post_def] >>
  strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
  `t.vs_inst_idx = LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + s.vs_inst_idx` by
    decide_tac >>
  metis_tac[lookup_block_MEM, lookup_block_label, le_padded_control_normalized]
QED

Triviality le_round_phi_occ_pair:
  fn_reachable fn bb.bb_label /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
  le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\
  padded_exec_equiv G p q ==>
  le_round_history_pair fn out G (PhiOcc bb u p) (PhiOcc tb r q)
Proof
  simp[le_frozen_occ_coordinates_def, le_occ_pre_def, le_occ_post_def] >>
  metis_tac[lookup_block_MEM, lookup_block_label, le_padded_control_normalized]
QED

Triviality le_round_padded_indices:
  padded_exec_equiv G (s with vs_inst_idx := n) (t with vs_inst_idx := k) <=>
  padded_exec_equiv G s t
Proof
  simp[padded_exec_equiv_def, lookup_var_def, read_memory_def, execution_frame_def]
QED

Theorem le_round_enter:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\ fn_entry_label fn = fn_entry_label original /\
  le_occ_prefix C fn s0 (h ++ [PhiOcc bb u p]) i
    (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
  le_configured_context visit /\ result = load_analyze ctx original /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    visit.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
  le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) h r /\
  eval_phis u bb.bb_instructions = OK p ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\
  le_round_history_pair fn out G (PhiOcc bb u p) (PhiOcc tb r q) /\
  le_round_position fn out G (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
  le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) (h ++ [PhiOcc bb u p])
    (q with vs_inst_idx := phi_prefix_length tb.bb_instructions)
Proof
  strip_tac >>
  `u.vs_current_bb = r.vs_current_bb /\ u.vs_prev_bb = r.vs_prev_bb /\
    padded_exec_equiv G u r` by metis_tac[le_padded_control_normalized] >>
  `u.vs_labels = r.vs_labels` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `bb.bb_label = u.vs_current_bb` by metis_tac[lookup_block_label] >>
  `lookup_block bb.bb_label
      (FST (load_elim_one su visit (cfg_analyze original) result original fn)).fn_blocks = SOME tb` by
    metis_tac[] >>
  drule_all le_occ_prefix_actual_phis_captures >> strip_tac >>
  qexists `q` >> conj_tac >- first_assum ACCEPT_TAC >>
  `p.vs_current_bb = u.vs_current_bb /\ p.vs_prev_bb = u.vs_prev_bb` by
    (qpat_assum `eval_phis u _ = OK p` (fn th =>
       mp_tac (MATCH_MP eval_phis_only_updates_vs_vars th)) >>
     disch_then (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])) >>
       CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
  `fn_reachable fn bb.bb_label` by
    (irule le_occ_prefix_reachable >> simp[] >>
     qexistsl [`C`, `h ++ [PhiOcc bb u p]`, `i`, `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`, `s0`] >>
     simp[] >> metis_tac[]) >>
  conj_tac >- metis_tac[le_round_phi_occ_pair] >>
  conj_tac
  >- (simp[le_padded_control_normalized, le_round_padded_indices] >>
      `lookup_block u.vs_current_bb
         (FST (load_elim_one su visit (cfg_analyze original) result original fn)).fn_blocks =
         SOME tb` by metis_tac[] >>
      drule_all le_round_phi_offset >> strip_tac >>
      qexistsl [`bb`, `tb`] >> simp[] >>
      rpt conj_tac
      >- metis_tac[] >- metis_tac[] >>
      decide_tac) >>
  irule le_latest_captures_lookup_transport >>
  qexists `q` >> simp[lookup_var_def]
QED

Triviality le_round_enter_match:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\ fn_entry_label fn = fn_entry_label original /\
  le_occ_prefix C fn s0 (h ++ [PhiOcc bb u p]) i
    (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
  le_configured_context visit /\ result = load_analyze ctx original /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    visit.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
  le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) h r /\
  eval_phis u bb.bb_instructions = OK p /\ eval_phis r tb.bb_instructions = OK q ==>
  le_round_history_pair fn out G (PhiOcc bb u p) (PhiOcc tb r q) /\
  le_round_position fn out G (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
  le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) (h ++ [PhiOcc bb u p])
    (q with vs_inst_idx := phi_prefix_length tb.bb_instructions)
Proof
  strip_tac >>
  drule_all le_round_enter >> strip_tac >>
  `q' = q` by metis_tac[exec_result_11] >>
  metis_tac[]
QED

Theorem le_frozen_round_position_step:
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
  le_occ_prefix C original os0 oes oi os /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_round_position original fn H os s /\
  DISJOINT H (set (fn_all_vars original)) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_round_name_bound original fn su /\
  ~s0.vs_call_ctx.cc_static /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_occ_prefix C fn s0 es i s /\
  le_round_position fn out G s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t /\
  active_inst out j t /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j = i \/ ?visit_ctx selected ll. j = load_elim_inst visit_ctx selected ll i) /\
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst k C i s) (step_inst k C j t)
Proof
  strip_tac >>
  `visit.lctx_addr_space = ctx.lctx_addr_space` by simp[] >>
  rename1 `lookup_block os.vs_current_bb original.fn_blocks = SOME orig` >>
  rename1 `s.vs_inst_idx + LENGTH orig.bb_instructions = os.vs_inst_idx + LENGTH src.bb_instructions` >>
  `padded_exec_equiv H os s /\ os.vs_current_bb = s.vs_current_bb /\
    s.vs_current_bb = t.vs_current_bb` by
    (rpt conj_tac >> metis_tac[le_padded_control_normalized, le_round_padded_indices]) >>
  `LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv H (le_occ_post oe) (le_occ_post e)) oes es` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  `lookup_block s.vs_current_bb original.fn_blocks = SOME orig` by
    metis_tac[] >>
  `LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions` by
    (qpat_assum `!ob bb. MEM ob original.fn_blocks /\ _ ==> _`
       (qspecl_then [`orig`, `bb`] mp_tac) >>
     `MEM orig original.fn_blocks /\ MEM bb fn.fn_blocks /\ orig.bb_label = bb.bb_label` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     SIMP_TAC bool_ss [] >> metis_tac[]) >>
  `s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx` by
    (`src = bb` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `src = bb` SUBST_ALL_TAC >> decide_tac) >>
  `t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  `le_latest_captures m ctx (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t` by
    (qpat_assum `le_latest_captures m visit _ _ _ _ _ es t` mp_tac >>
     PURE_REWRITE_TAC[le_latest_captures_def] >> SIMP_TAC bool_ss [GSYM (ASSUME
       ``visit.lctx_addr_space = ctx.lctx_addr_space``)]) >>
  match_mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`, `out` |-> `out`,
    `os0` |-> `os0`, `s0` |-> `s0`, `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`,
    `es` |-> `es`, `i` |-> `i`, `s` |-> `s`, `j` |-> `j`, `t` |-> `t`,
    `bb` |-> `bb`, `tb` |-> `tb`, `orig` |-> `orig`, `H` |-> `H`, `G` |-> `G`,
    `ctx` |-> `ctx`, `result` |-> `result`, `visit` |-> `visit`, `m` |-> `m`,
    `su` |-> `su`, `su'` |-> `su'`, `actions` |-> `actions`, `blocks` |-> `blocks`,
    `fuel` |-> `k`] le_frozen_round_active_step)  >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]
QED

Theorem le_frozen_round_history:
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
  (!es i s. le_occ_prefix C fn s0 es i s ==>
    ?oes oi os. le_occ_prefix C original os0 oes oi os /\
      LIST_REL (le_round_history_pair original fn H) oes es /\
      le_round_position original fn H os s) /\
  DISJOINT H (set (fn_all_vars original)) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_padded_control G (s0 with vs_inst_idx := 0) (t0 with vs_inst_idx := 0) /\
  ~s0.vs_call_ctx.cc_static /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  !tes j t. le_occ_prefix C out t0 tes j t ==>
  ?es i s. le_occ_prefix C fn s0 es i s /\
    LIST_REL (le_round_history_pair fn out G) es tes /\
    le_round_position fn out G s t /\
    le_latest_captures m visit (cfg_analyze original) result actions
      (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t
Proof
  strip_tac >>
  qabbrev_tac `aligned = \tes (j:instruction) t. ?es i s. le_occ_prefix C fn s0 es i s /\
    LIST_REL (le_round_history_pair fn out G) es tes /\ le_round_position fn out G s t /\
    le_latest_captures m visit (cfg_analyze original) result actions
      (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t` >>
  `!c pass begin tes j t. le_occ_prefix c pass begin tes j t ==>
      c = C /\ pass = out /\ begin = t0 ==> aligned tes j t` suffices_by (fs[Abbr `aligned`] >> metis_tac[]) >>
  `le_configured_context visit /\ visit.lctx_addr_space = ctx.lctx_addr_space` by
    fs[le_configured_context_def] >>
  `actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)` by simp[] >>
  `DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn))` by
    metis_tac[DISJOINT_SUBSET, SUBSET_UNION] >>
  `!es i s j t k bb tb v.
     le_occ_prefix C fn s0 es i s /\
     le_round_position fn out G s t /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
     le_latest_captures m visit (cfg_analyze original) result actions
       (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t /\
     active_inst out j t /\ step_inst k C j t = OK v ==>
     ?u. step_inst k C i s = OK u /\
       (is_terminator i.inst_opcode <=> is_terminator j.inst_opcode) /\
       le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
       le_round_history_pair fn out G
         (StepOcc bb s.vs_inst_idx k s u) (StepOcc tb t.vs_inst_idx k t v) /\
       le_latest_captures m visit (cfg_analyze original) result actions
         (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
         (es ++ [StepOcc bb s.vs_inst_idx k s u]) v` by suspend "matching_step" >>
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- suspend "start" >- suspend "next" >> suspend "block"
QED

Resume le_frozen_round_history[matching_step]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!es i s. le_occ_prefix C fn s0 es i s ==> _`
    (qspecl_then [`es`, `i`, `s`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`oes`, `oi`, `os`] strip_assume_tac) >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`, `out` |-> `out`,
    `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`,
    `os0` |-> `os0`, `s0` |-> `s0`,
    `es` |-> `es`, `i` |-> `i`, `s` |-> `s`, `j` |-> `j`, `t` |-> `t`,
    `bb` |-> `bb`, `tb` |-> `tb`, `orig` |-> `orig`, `H` |-> `H`, `G` |-> `G`,
    `ctx` |-> `ctx`, `result` |-> `result`, `visit` |-> `visit`, `m` |-> `m`,
    `su` |-> `su`, `su'` |-> `su'`, `actions` |-> `actions`, `blocks` |-> `blocks`,
    `k` |-> `k`] le_frozen_round_position_step) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (fn th =>
    assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT1 (CONJUNCT2 th)) >>
    assume_tac (CONJUNCT2 (CONJUNCT2 th))) >>
  `s.vs_current_bb = t.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  `?u. step_inst k C i s = OK u /\
      le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)` by
    (qpat_x_assum `lift_result _ _ _ _ _` mp_tac >>
     qpat_assum `step_inst k C j t = OK v` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst k C i s` >> SIMP_TAC bool_ss [lift_result_def] >> metis_tac[]) >>
  qpat_assum `wf_function fn` (fn wf => qpat_assum `le_occ_prefix C fn s0 es i s`
    (strip_assume_tac o MATCH_MP le_active_inst_lookup o CONJ wf o MATCH_MP le_occ_prefix_active)) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[lookup_block_MEM, EL_MEM, optionTheory.SOME_11] >>
  `le_round_history_pair fn out G
      (StepOcc bb s.vs_inst_idx k s u) (StepOcc tb t.vs_inst_idx k t v)` by
    (match_mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s0`, `es` |-> `es`, `i` |-> `i`]
       le_round_step_occ_pair) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[le_round_block_length]]) >>
  `le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
      (es ++ [StepOcc bb s.vs_inst_idx k s u]) v` suffices_by
    (strip_tac >> qexists `u` >> metis_tac[]) >>
  match_mp_tac (Q.INST [`G` |-> `G`, `fn` |-> `fn`, `run_ctx` |-> `C`, `fuel` |-> `k`,
    `t` |-> `t`, `target` |-> `j`, `inst` |-> `i`] le_latest_captures_transformed_step) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]
QED

Resume le_frozen_round_history[start]:
  qx_genl_tac [`c`, `pass`, `begin`, `tb`, `q`, `j`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `c = C` SUBST_ALL_TAC >>
  qpat_x_assum `pass = out` SUBST_ALL_TAC >>
  qpat_x_assum `begin = t0` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`,
    `r` |-> `t0`, `u` |-> `s0`, `tb` |-> `tb`, `q` |-> `q`, `j` |-> `j`]
    le_round_source_entry) >>
  impl_tac >- simp[] >> strip_tac >>
  `le_occ_prefix C fn s0 [PhiOcc bb s0 p] i
     (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule (cj 1 le_occ_prefix_rules) >> simp[]) >>
  `fn_entry_label original = SOME s0.vs_current_bb` by metis_tac[] >>
  mp_tac (Q.INST [`h` |-> `[]`, `u` |-> `s0`, `r` |-> `t0`, `bb` |-> `bb`,
    `tb` |-> `tb`, `p` |-> `p`, `q` |-> `q`, `i` |-> `i`] le_round_enter_match) >>
  impl_tac
  >- (SIMP_TAC bool_ss [APPEND, le_latest_captures_empty] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  PURE_REWRITE_TAC [APPEND] >> disch_tac >>
  qunabbrev_tac `aligned` >> BETA_TAC >>
  qexistsl [`[PhiOcc bb s0 p]`, `i`, `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  SIMP_TAC bool_ss [LIST_REL_def] >> metis_tac[]
QED

Resume le_frozen_round_history[next]:
  qx_genl_tac [`c`, `pass`, `begin`, `tes`, `j`, `t`, `tb`, `k`, `v`, `jt`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `c = C` SUBST_ALL_TAC >>
  qpat_x_assum `pass = out` SUBST_ALL_TAC >>
  qpat_x_assum `begin = t0` SUBST_ALL_TAC >>
  `aligned tes j t` by metis_tac[] >>
  qunabbrev_tac `aligned` >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
  qpat_x_assum `?es i s. le_occ_prefix C fn s0 es i s /\ _` strip_assume_tac >>
  `active_inst out j t` by metis_tac[le_occ_prefix_active] >>
  rename1 `lookup_block t.vs_current_bb out.fn_blocks = SOME prev_tb` >>
  `prev_tb = tb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `prev_tb = tb` SUBST_ALL_TAC >>
  `le_round_position fn out G s t` by metis_tac[] >>
  qpat_assum `!es i s j t k bb tb v. le_occ_prefix C fn s0 es i s /\ _ ==> _`
    (qspecl_then [`es`, `i`, `s`, `j`, `t`, `k`, `bb`, `tb`, `v`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  `~is_terminator i.inst_opcode` by metis_tac[] >>
  `u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  `SUC t.vs_inst_idx < LENGTH tb.bb_instructions` by
    (qpat_assum `wf_function out` (fn wf => qpat_assum
       `active_inst out jt (v with vs_inst_idx := _)`
       (strip_assume_tac o MATCH_MP le_active_inst_lookup o CONJ wf)) >>
     RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
     metis_tac[optionTheory.SOME_11]) >>
  `SUC t.vs_inst_idx + LENGTH bb.bb_instructions =
    SUC s.vs_inst_idx + LENGTH tb.bb_instructions` by
    decide_tac >>
  qabbrev_tac `sn = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `le_round_position fn out G sn tn` by
    (SIMP_TAC (srw_ss()) [Abbr `sn`, Abbr `tn`, le_padded_control_normalized,
       le_round_padded_indices] >>
     rpt strip_tac >> rpt conj_tac >> FIRST [metis_tac[le_padded_control_normalized,
       le_round_padded_indices], qexistsl [`bb`, `tb`] >> metis_tac[]]) >>
  `?inext. active_inst fn inext sn` by
    (qexists `EL sn.vs_inst_idx bb.bb_instructions` >>
     match_mp_tac (Q.INST [`t` |-> `tn`, `tb` |-> `tb`] le_round_source_slot) >>
     SIMP_TAC (srw_ss()) [Abbr `sn`, Abbr `tn`] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[le_padded_control_normalized]]) >>
  qabbrev_tac `stepped = es ++ [StepOcc bb s.vs_inst_idx k s u]` >>
  `le_occ_prefix C fn s0 stepped inext sn` by
    (SIMP_TAC (srw_ss()) [Abbr `stepped`, Abbr `sn`] >>
     match_mp_tac (Q.INST [`i` |-> `i`] (cj 2 le_occ_prefix_rules)) >>
     `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
       metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  qexistsl [`stepped`, `inext`, `sn`] >>
  `le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) stepped tn` by
    (match_mp_tac (Q.INST [`t` |-> `v`] le_latest_captures_lookup_transport) >>
     conj_tac >- metis_tac[markerTheory.Abbrev_def] >>
     SIMP_TAC (srw_ss()) [Abbr `tn`, lookup_var_def]) >>
  `LIST_REL (le_round_history_pair fn out G) stepped
    (tes ++ [StepOcc tb t.vs_inst_idx k t v])` by
    (SIMP_TAC bool_ss [Abbr `stepped`] >>
     irule LIST_REL_APPEND_suff >> SIMP_TAC bool_ss [LIST_REL_def] >> metis_tac[]) >>
  metis_tac[markerTheory.Abbrev_def]
QED

Resume le_frozen_round_history[block]:
  qx_genl_tac [`c`, `pass`, `begin`, `tes`, `j`, `t`, `tb`, `k`, `v`, `next_t`, `q`, `jt`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `c = C` SUBST_ALL_TAC >>
  qpat_x_assum `pass = out` SUBST_ALL_TAC >>
  qpat_x_assum `begin = t0` SUBST_ALL_TAC >>
  `aligned tes j t` by metis_tac[] >>
  qunabbrev_tac `aligned` >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
  qpat_x_assum `?es i s. le_occ_prefix C fn s0 es i s /\ _` strip_assume_tac >>
  `active_inst out j t` by metis_tac[le_occ_prefix_active] >>
  `le_round_position fn out G s t` by metis_tac[] >>
  qpat_assum `!es i s j t k bb tb v. le_occ_prefix C fn s0 es i s /\ _ ==> _`
    (qspecl_then [`es`, `i`, `s`, `j`, `t`, `k`, `bb`, `tb`, `v`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  `is_terminator i.inst_opcode` by metis_tac[] >>
  `~u.vs_halted` by
    (`padded_exec_equiv G u v` by metis_tac[le_padded_control_normalized, le_round_padded_indices] >>
     qpat_x_assum `padded_exec_equiv G u v` mp_tac >>
     SIMP_TAC (srw_ss()) [padded_exec_equiv_def, execution_frame_def,
       venom_state_component_equality] >> metis_tac[]) >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`,
    `r` |-> `v`, `u` |-> `u`, `tb` |-> `next_t`, `q` |-> `q`, `j` |-> `jt`]
    le_round_source_entry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME next_s` >>
  rename1 `eval_phis u next_s.bb_instructions = OK p` >>
  rename1 `active_inst fn inext (p with vs_inst_idx := _)` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  qabbrev_tac `stepped = es ++ [StepOcc bb s.vs_inst_idx k s u]` >>
  qabbrev_tac `joined = stepped ++ [PhiOcc next_s u p]` >>
  `le_occ_prefix C fn s0 joined inext
    (p with vs_inst_idx := phi_prefix_length next_s.bb_instructions)` by
    (SIMP_TAC bool_ss [Abbr `joined`, Abbr `stepped`, GSYM APPEND_ASSOC, APPEND] >>
     match_mp_tac (cj 3 le_occ_prefix_rules) >> qexists `i` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `fn_entry_label original = SOME s0.vs_current_bb` by metis_tac[] >>
  mp_tac (Q.INST [`h` |-> `stepped`, `u` |-> `u`, `r` |-> `v`, `bb` |-> `next_s`,
    `tb` |-> `next_t`, `p` |-> `p`, `q` |-> `q`, `i` |-> `inext`] le_round_enter_match) >>
  impl_tac
  >- (SIMP_TAC bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
          (ASSUME ``Abbrev (joined = stepped ++ [PhiOcc next_s u p])``))] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  SIMP_TAC bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
          (ASSUME ``Abbrev (joined = stepped ++ [PhiOcc next_s u p])``))] >>
  disch_tac >>
  `LIST_REL (le_round_history_pair fn out G) joined
    (tes ++ [StepOcc tb t.vs_inst_idx k t v; PhiOcc next_t v q])` by
    (SIMP_TAC bool_ss [Abbr `joined`, Abbr `stepped`, GSYM APPEND_ASSOC, APPEND] >>
     irule LIST_REL_APPEND_suff >> SIMP_TAC bool_ss [LIST_REL_def] >> metis_tac[]) >>
  qexistsl [`joined`, `inext`, `p with vs_inst_idx := phi_prefix_length next_s.bb_instructions`] >>
  metis_tac[]
QED
Finalise le_frozen_round_history

Triviality le_round_active_fetch:
  wf_function fn /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  (get_instruction bb s.vs_inst_idx = SOME i <=> active_inst fn i s)
Proof
  strip_tac >> eq_tac
  >- (simp[active_inst_def, get_instruction_def, AllCaseEqs()] >>
      metis_tac[lookup_block_MEM, lookup_block_label]) >>
  simp[get_instruction_def, AllCaseEqs()] >>
  metis_tac[le_active_inst_lookup, optionTheory.SOME_11]
QED

Triviality le_round_nonterm_position:
  le_round_position fn out G s t /\
  ~is_terminator i.inst_opcode /\ ~is_terminator j.inst_opcode /\
  step_inst k C i s = OK u /\ step_inst k C j t = OK v /\
  le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) ==>
  le_round_position fn out G (u with vs_inst_idx := SUC s.vs_inst_idx)
    (v with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  conj_tac >- fs[] >>
  qexistsl [`bb`, `tb`] >> simp[]
QED

Overload "le_round_exit"[local] = ``
  \C fn s0 G captures u v.
    le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
    ?es. captures es v /\
      !bb p i. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
        eval_phis u bb.bb_instructions = OK p /\
        active_inst fn i (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ==>
        le_occ_prefix C fn s0 (es ++ [PhiOcc bb u p]) i
          (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)``

Overload "le_round_step_relation"[local] = ``
  \C fn out s0 G abort_rel captures.
    !es i s j t k bb tb.
      le_occ_prefix C fn s0 es i s /\ le_round_position fn out G s t /\
      captures es t /\ active_inst out j t /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb out.fn_blocks = SOME tb ==>
      (?e. exec_block k C bb s = Error e) \/
      (?reason u v. exec_block k C bb s = Abort reason u /\
                    exec_block k C tb t = Abort reason v /\ abort_rel u v) \/
      ((is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
       lift_result
         (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
         (padded_exec_equiv G) abort_rel
         (step_inst k C i s) (step_inst k C j t) /\
       !u v. step_inst k C i s = OK u /\ step_inst k C j t = OK v ==>
         captures (es ++ [StepOcc bb s.vs_inst_idx k s u]) v)``

Triviality le_round_block_run:
  wf_function fn /\ wf_function out /\
  (!h t v. captures h t /\ (!x. lookup_var x v = lookup_var x t) ==> captures h v) /\
  le_round_step_relation C fn out s0 G abort_rel captures ==>
  !n es i s j t.
    LENGTH bb.bb_instructions - s.vs_inst_idx = n /\
    le_occ_prefix C fn s0 es i s /\ le_round_position fn out G s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
    captures es t /\ active_inst out j t ==>
    (?e. exec_block k C bb s = Error e) \/
    lift_result (le_round_exit C fn s0 G captures)
      (padded_exec_equiv G) abort_rel
      (exec_block k C bb s) (exec_block k C tb t)
Proof
  strip_tac >> completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
    get_instruction tb t.vs_inst_idx = SOME j` by
    metis_tac[le_round_active_fetch] >>
  qpat_assum `le_round_step_relation C fn out s0 G abort_rel captures`
    (qspecl_then [`es`, `i`, `s`, `j`, `t`, `k`, `bb`, `tb`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >- simp[lift_result_def] >- simp[lift_result_def] >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn src =>
    qpat_assum `get_instruction tb t.vs_inst_idx = SOME j` (fn dst =>
      CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
      CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
      PURE_REWRITE_TAC [src,dst])) >>
  Cases_on `step_inst k C i s` >> Cases_on `step_inst k C j t` >>
  FULL_SIMP_TAC (srw_ss()) [lift_result_def] >>
  suspend "ok"
QED

Resume le_round_block_run[ok]:
  gvs[] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  rename1 `lookup_block t.vs_current_bb out.fn_blocks = SOME tb` >>
  rename1 `step_inst k C i s = OK u` >>
  rename1 `step_inst k C j t = OK v` >>
  `captures (es ++ [StepOcc bb s.vs_inst_idx k s u]) v` by metis_tac[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i` by
    fs[get_instruction_def, AllCaseEqs()] >>
  Cases_on `is_terminator i.inst_opcode`
  >- suspend "terminator" >> suspend "ordinary"
QED

Resume le_round_block_run[terminator]:
  `padded_exec_equiv G u v` by metis_tac[le_padded_control_normalized, le_round_padded_indices] >>
  `u.vs_halted = v.vs_halted` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  Cases_on `v.vs_halted` >> simp[lift_result_def] >>
  qexists `es ++ [StepOcc bb s.vs_inst_idx k s u]` >> simp[] >>
  rpt strip_tac >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  match_mp_tac (cj 3 le_occ_prefix_rules) >>
  qexists `i` >> simp[]
QED

Resume le_round_block_run[ordinary]:
  `~is_terminator j.inst_opcode` by metis_tac[] >>
  `le_round_position fn out G s t` by (conj_tac >- first_assum ACCEPT_TAC >> qexistsl [`bb`, `tb`] >> simp[]) >>
  qabbrev_tac `sn = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `lookup_block sn.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block tn.vs_current_bb out.fn_blocks = SOME tb` by
    (simp[Abbr `sn`, Abbr `tn`] >> metis_tac[step_preserves_control_flow]) >>
  `le_round_position fn out G sn tn` by
    (SIMP_TAC bool_ss [Abbr `sn`, Abbr `tn`] >> irule le_round_nonterm_position >>
     metis_tac[]) >>
  `sn.vs_inst_idx = SUC s.vs_inst_idx /\ tn.vs_inst_idx = SUC t.vs_inst_idx` by
    simp[Abbr `sn`, Abbr `tn`] >>
  simp[] >>
  Cases_on `get_instruction bb sn.vs_inst_idx`
  >- (disj1_tac >> ONCE_REWRITE_TAC [exec_block_def] >> simp[]) >>
  rename1 `get_instruction bb sn.vs_inst_idx = SOME inext` >>
  `active_inst fn inext sn` by metis_tac[le_round_active_fetch] >>
  `sn.vs_inst_idx < LENGTH bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `tn.vs_inst_idx < LENGTH tb.bb_instructions` by decide_tac >>
  `active_inst out (EL tn.vs_inst_idx tb.bb_instructions) tn` by
    metis_tac[le_round_active_fetch, get_instruction_def] >>
  `le_occ_prefix C fn s0 (es ++ [StepOcc bb s.vs_inst_idx k s u]) inext sn` by
    (SIMP_TAC bool_ss [Abbr `sn`] >> match_mp_tac (cj 2 le_occ_prefix_rules) >>
     qexists `i` >> metis_tac[markerTheory.Abbrev_def]) >>
  `captures (es ++ [StepOcc bb s.vs_inst_idx k s u]) tn` by
    (first_x_assum irule >> qexists `v` >> simp[Abbr `tn`, lookup_var_def]) >>
  first_x_assum
    (qspec_then `LENGTH bb.bb_instructions - sn.vs_inst_idx` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspecl_then [`es ++ [StepOcc bb s.vs_inst_idx k s u]`, `inext`, `sn`,
    `EL tn.vs_inst_idx tb.bb_instructions`, `tn`] mp_tac) >>
  simp[] >> metis_tac[optionTheory.SOME_11]
QED
Finalise le_round_block_run[local]

Overload "le_round_entry_relation"[local] = ``
  \C fn out s0 G captures.
    !es u v bb p i.
      le_occ_prefix C fn s0 (es ++ [PhiOcc bb u p]) i
        (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
      lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
      eval_phis u bb.bb_instructions = OK p /\
      le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
      captures es v ==>
      ?tb q j. lookup_block v.vs_current_bb out.fn_blocks = SOME tb /\
        eval_phis v tb.bb_instructions = OK q /\
        active_inst out j (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
        le_round_position fn out G
          (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
          (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
        captures (es ++ [PhiOcc bb u p])
          (q with vs_inst_idx := phi_prefix_length tb.bb_instructions)``

Triviality le_round_run:
  wf_function fn /\ wf_function out /\
  (!h t v. captures h t /\ (!x. lookup_var x v = lookup_var x t) ==> captures h v) /\
  le_round_step_relation C fn out s0 G abort_rel captures /\
  le_round_entry_relation C fn out s0 G captures ==>
  !fuel u v.
    le_round_exit C fn s0 G captures u v ==>
    (?e. run_blocks fuel C fn u = Error e) \/
    lift_result (le_padded_control G) (padded_exec_equiv G) abort_rel
      (run_blocks fuel C fn u) (run_blocks fuel C out v)
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac >>
  ONCE_REWRITE_TAC [run_blocks_def] >> simp[] >>
  Cases_on `lookup_block u.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` >>
  reverse (qspecl_then [`u`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- simp[] >>
  rename1 `eval_phis u bb.bb_instructions = OK p` >>
  simp[] >>
  qabbrev_tac `s = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (disj1_tac >> ONCE_REWRITE_TAC [exec_block_def] >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (SIMP_TAC (srw_ss()) [Abbr `s`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `active_inst fn i s` by metis_tac[le_round_active_fetch] >>
  `le_occ_prefix C fn s0 (es ++ [PhiOcc bb u p]) i s` by
    metis_tac[markerTheory.Abbrev_def] >>
  qpat_assum `le_round_entry_relation C fn out s0 G captures`
    (qspecl_then [`es`, `u`, `v`, `bb`, `p`, `i`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  strip_tac >>
  qabbrev_tac `t = q with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  `lookup_block t.vs_current_bb out.fn_blocks = SOME tb` by
    (SIMP_TAC (srw_ss()) [Abbr `t`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `out` |-> `out`, `G` |-> `G`, `s0` |-> `s0`,
    `captures` |-> `captures`, `bb` |-> `bb`, `tb` |-> `tb`, `k` |-> `fuel`,
    `abort_rel` |-> `abort_rel`]
    le_round_block_run) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (qspecl_then [`LENGTH bb.bb_instructions - s.vs_inst_idx`,
    `es ++ [PhiOcc bb u p]`, `i`, `s`, `j`, `t`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC, metis_tac[]]) >>
  Cases_on `exec_block fuel C bb s` >> Cases_on `exec_block fuel C tb t` >>
  gvs[lift_result_def, Abbr `s`, Abbr `t`] >>
  suspend "exit"
QED

Resume le_round_run[exit]:
  strip_tac >>
  rename1 `le_padded_control G (u1 with vs_inst_idx := 0) (v1 with vs_inst_idx := 0)` >>
  `padded_exec_equiv G u1 v1` by
    metis_tac[le_padded_control_normalized, le_round_padded_indices] >>
  `u1.vs_halted = v1.vs_halted` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  Cases_on `v1.vs_halted` >> simp[lift_result_def] >>
  qpat_assum `!u v. le_round_exit C fn s0 G captures u v ==> _`
    (qspecl_then [`u1`, `v1`] mp_tac) >>
  impl_tac >- (simp[] >> goal_assum (drule_at Any) >> metis_tac[]) >>
  simp[]
QED
Finalise le_round_run[local]

Theorem le_frozen_round_run:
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
  (!es i s. le_occ_prefix C fn s0 es i s ==>
    ?oes oi os. le_occ_prefix C original os0 oes oi os /\
      LIST_REL (le_round_history_pair original fn H) oes es /\
      le_round_position original fn H os s) /\
  DISJOINT H (set (fn_all_vars original)) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_padded_control G (s0 with vs_inst_idx := 0) (t0 with vs_inst_idx := 0) /\
  ~s0.vs_call_ctx.cc_static /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (?e. run_blocks fuel C fn s0 = Error e) \/
  lift_result (le_padded_control G) (padded_exec_equiv G) (padded_exec_equiv G)
    (run_blocks fuel C fn s0) (run_blocks fuel C out t0)
Proof
  strip_tac >>
  `le_configured_context visit /\ visit.lctx_addr_space = ctx.lctx_addr_space` by
    fs[le_configured_context_def] >>
  `actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)` by simp[] >>
  `DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn))` by
    metis_tac[DISJOINT_SUBSET, SUBSET_UNION] >>
  qabbrev_tac `captures = le_latest_captures m visit (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)` >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `out` |-> `out`, `s0` |-> `s0`, `G` |-> `G`,
    `captures` |-> `captures`, `abort_rel` |-> `padded_exec_equiv G`] le_round_run) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac
      >- (SIMP_TAC bool_ss [Abbr `captures`] >>
          metis_tac[le_latest_captures_lookup_transport]) >>
      conj_tac >- suspend "step" >> suspend "entry") >>
  disch_then (qspecl_then [`fuel`, `s0`, `t0`] mp_tac) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    qexists `[]` >> SIMP_TAC bool_ss [Abbr `captures`, le_latest_captures_empty, APPEND] >>
    rpt strip_tac >> match_mp_tac (cj 1 le_occ_prefix_rules) >> metis_tac[]) >>
  DISCH_THEN ACCEPT_TAC
QED

Resume le_frozen_round_run[step]:
  rpt gen_tac >> strip_tac >> disj2_tac >> disj2_tac >>
  `le_round_position fn out G s t` by metis_tac[] >>
  qpat_assum `!es i s. le_occ_prefix C fn s0 es i s ==> _`
    (qspecl_then [`es`, `i`, `s`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`oes`, `oi`, `os`] strip_assume_tac) >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`, `out` |-> `out`,
    `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`,
    `os0` |-> `os0`, `s0` |-> `s0`, `es` |-> `es`, `i` |-> `i`, `s` |-> `s`,
    `j` |-> `j`, `t` |-> `t`, `bb` |-> `bb`, `tb` |-> `tb`, `H` |-> `H`, `G` |-> `G`,
    `ctx` |-> `ctx`, `result` |-> `result`, `visit` |-> `visit`, `m` |-> `m`,
    `su` |-> `su`, `su'` |-> `su'`, `actions` |-> `actions`, `blocks` |-> `blocks`,
    `k` |-> `k`] le_frozen_round_position_step) >>
  impl_tac
  >- (SIMP_TAC bool_ss [Abbr `captures`] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  disch_then (fn th =>
    assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT1 (CONJUNCT2 th)) >>
    assume_tac (CONJUNCT2 (CONJUNCT2 th))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`u`, `v`] >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, lookup_block_MEM,
      EL_MEM, optionTheory.SOME_11] >>
  SIMP_TAC bool_ss [Abbr `captures`] >>
  match_mp_tac (Q.INST [`G` |-> `G`, `fn` |-> `fn`, `run_ctx` |-> `C`, `fuel` |-> `k`,
    `t` |-> `t`, `target` |-> `j`, `inst` |-> `i`] le_latest_captures_transformed_step) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]
QED

Resume le_frozen_round_run[entry]:
  rpt gen_tac >> strip_tac >>
  `u.vs_current_bb = v.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `fn_labels out = fn_labels fn` by metis_tac[le_round_labels] >>
  `?tb. lookup_block v.vs_current_bb out.fn_blocks = SOME tb` by
    metis_tac[le_round_current_label_lookup, lookup_block_MEM, lookup_block_label] >>
  `fn_entry_label original = SOME s0.vs_current_bb` by metis_tac[] >>
  mp_tac (Q.INST [`h` |-> `es`, `u` |-> `u`, `r` |-> `v`, `bb` |-> `bb`,
    `tb` |-> `tb`, `p` |-> `p`, `i` |-> `i`] le_round_enter) >>
  impl_tac
  >- (SIMP_TAC bool_ss [Abbr `captures`] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  strip_tac >>
  qabbrev_tac `s = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `t = q with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  `s.vs_current_bb = u.vs_current_bb /\ t.vs_current_bb = v.vs_current_bb` by
    (SIMP_TAC (srw_ss()) [Abbr `s`, Abbr `t`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `s.vs_inst_idx + LENGTH tb.bb_instructions = t.vs_inst_idx + LENGTH bb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  `t.vs_inst_idx < LENGTH tb.bb_instructions` by decide_tac >>
  `active_inst out (EL t.vs_inst_idx tb.bb_instructions) t` by
    metis_tac[le_round_active_fetch, get_instruction_def] >>
  qexistsl [`tb`, `q`, `EL t.vs_inst_idx tb.bb_instructions`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]
QED
Finalise le_frozen_round_run

Overload "le_round_full_alignment" = ``
  \C original fn s0 G.
    !es i s. le_occ_prefix C fn s0 es i s ==>
      ?oes oi os. le_occ_prefix C original s0 oes oi os /\
        LIST_REL (le_round_history_pair original fn G) oes es /\
        le_round_position original fn G os s``

Overload "le_round_alignment" = ``
  \C original fn s0 G.
    !es i s. le_occ_prefix C fn s0 es i s ==>
      ?oes oi os pre j r.
        le_occ_prefix C original s0 oes oi os /\
        EVERY (le_occ_nonexempt original) oes /\
        le_occ_prefix C fn s0 pre j r /\
        LIST_REL (le_round_history_pair original fn G) oes pre /\
        le_round_position original fn G os r /\
        (pre = es /\ j = i /\ r = s \/
         mem_check_exempt original oi os /\
         ?bb n k t tail. es = pre ++ StepOcc bb n k r t :: tail)``

Overload "le_original_visits_nonexempt"[local] = ``
  \C original s0 n. ?fuel vs.
    vs = frame_visits [] (trace_function fuel C original s0) /\ n <= LENGTH vs /\
    !k e i u. k < n /\ EL k vs = (e,original,i,u) ==> ~mem_check_exempt original i u``

Triviality le_original_trace_nonexempt:
  le_occ_prefix C original s0 h i s /\ wf_function original /\ fn_entry_state original s0 /\
  n <= SUC (LENGTH (le_occ_visits h)) /\
  (!k. k < n ==> (\(inst,u). ~mem_check_exempt original inst u)
    (EL k (le_occ_visits h ++ [(i,s)]))) ==>
  le_original_visits_nonexempt C original s0 n
Proof
  strip_tac >> drule_all le_occ_prefix_trace_visits >>
  disch_then (qx_choosel_then [`fuel`, `pre`, `suffix`] strip_assume_tac) >>
  `LENGTH pre = SUC (LENGTH (le_occ_visits h))` by
    (drule LIST_REL_LENGTH >> simp[]) >>
  qexistsl [`fuel`, `pre ++ suffix`] >> simp[] >>
  rpt strip_tac >>
  `k < LENGTH (le_occ_visits h ++ [(i,s)])` by simp[] >>
  drule_all frame_history_trace_prefix_index >>
  disch_then (qspec_then `suffix` strip_assume_tac) >>
  rename1 `mem_check_exempt original target_inst target_state` >>
  `EL k (le_occ_visits h ++ [(i,s)]) = (target_inst,target_state)` by metis_tac[pairTheory.PAIR, pairTheory.PAIR_EQ] >>
  qpat_x_assum `!k. k < n ==> _` (qspec_then `k` mp_tac) >> fs[]
QED

Theorem le_original_prefix_visits_nonexempt:
  le_occ_prefix C original s0 h i s /\ wf_function original /\ fn_entry_state original s0 /\
  EVERY (le_occ_nonexempt original) h ==>
  le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits h))
Proof
  strip_tac >> match_mp_tac le_original_trace_nonexempt >>
  simp[EL_APPEND_EQN] >>
  fs[le_occ_nonexempt_visits, EVERY_EL]
QED

Theorem le_original_prefix_next_visit_nonexempt:
  le_occ_prefix C original s0 h i s /\ wf_function original /\ fn_entry_state original s0 /\
  EVERY (le_occ_nonexempt original) h /\ ~mem_check_exempt original i s ==>
  le_original_visits_nonexempt C original s0 (SUC (LENGTH (le_occ_visits h)))
Proof
  strip_tac >> match_mp_tac le_original_trace_nonexempt >>
  simp[] >> rpt strip_tac >>
  Cases_on `k < LENGTH (le_occ_visits h)`
  >- fs[le_occ_nonexempt_visits, EVERY_EL, EL_APPEND_EQN] >>
  `k = LENGTH (le_occ_visits h)` by decide_tac >>
  simp[rich_listTheory.EL_LENGTH_APPEND_0]
QED

Theorem le_original_visits_nonexempt_at:
  le_original_visits_nonexempt C original s0 n /\
  vs = frame_visits [] (trace_function fuel C original s0) /\
  k < n /\ k < LENGTH vs /\ EL k vs = (e,original,i,u) ==>
  ~mem_check_exempt original i u
Proof
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`other`, `vs'`] (map_every assume_tac o CONJUNCTS))
    (map_every assume_tac o CONJUNCTS)) >>
  `k < LENGTH vs'` by decide_tac >>
  `EL k vs = EL k vs'` by metis_tac[le_frame_visits_index_agree] >>
  metis_tac[]
QED

Theorem le_round_alignment_at_count:
  wf_function original /\ fn_entry_state original s0 /\
  le_round_alignment C original fn s0 G /\ le_occ_prefix C fn s0 es i s /\
  le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits es)) ==>
  ?oes oi os. le_occ_prefix C original s0 oes oi os /\
    EVERY (le_occ_nonexempt original) oes /\
    LIST_REL (le_round_history_pair original fn G) oes es /\
    le_round_position original fn G os s
Proof
  strip_tac >>
  qpat_assum `le_round_alignment C original fn s0 G`
    (qspecl_then [`es`, `i`, `s`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac
  >- (gvs[] >> qexistsl [`oes`, `oi`, `os`] >> simp[] >> qexists `tb` >> simp[]) >>
  drule_all le_round_history_exempt_before_point >> metis_tac[]
QED

Theorem le_round_prior_step_original:
  wf_function original /\ fn_entry_state original s0 /\
  le_round_alignment C original fn s0 G /\ le_occ_prefix C fn s0 es i s /\
  le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits es)) /\
  es = pre ++ StepOcc bb n fuel u t :: suffix ==>
  ?oes oi os. le_occ_prefix C original s0 oes oi os /\
    EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
    LIST_REL (le_round_history_pair original fn G) oes pre /\
    le_round_position original fn G os u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH (le_occ_visits pre) < LENGTH (le_occ_visits es)` by
    (qpat_assum `es = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[le_occ_visits_append, le_occ_visits_def]) >>
  qpat_assum `le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits es))`
    strip_assume_tac >>
  `le_occ_prefix C fn s0 pre (EL n bb.bb_instructions) u` by
    metis_tac[le_occ_prefix_step_split] >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
    `s0` |-> `s0`, `G` |-> `G`, `es` |-> `pre`,
    `i` |-> `EL n bb.bb_instructions`, `s` |-> `u`] le_round_alignment_at_count) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qexistsl [`fuel'`, `vs`] >> conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- decide_tac >>
      qx_genl_tac [`k`, `e`, `j`, `r`] >>
      disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
      qpat_assum `!k e j r. _ ==> ~mem_check_exempt original j r`
        (qspecl_then [`k`, `e`, `j`, `r`] match_mp_tac) >>
      conj_tac >- decide_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `LENGTH (le_occ_visits oes) = LENGTH (le_occ_visits pre)` by
    metis_tac[le_round_occ_visits_length] >>
  `LENGTH (le_occ_visits oes) < LENGTH vs` by decide_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `original`, `s0` |-> `s0`,
    `es` |-> `oes`, `i` |-> `oi`, `s` |-> `os`, `vs` |-> `vs`, `fuel` |-> `fuel'`]
    le_occ_prefix_trace_visit_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> qexistsl [`oes`, `oi`, `os`] >> simp[] >>
  rpt conj_tac >- (`LENGTH (le_occ_visits oes) < LENGTH (le_occ_visits es)` by decide_tac >>
    metis_tac[]) >>
  metis_tac[]
QED

Theorem le_round_unchanged_access_at_position:
  wf_function original /\ wf_function fn /\ le_round_body_rewrites original fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  le_round_position original fn G os s /\ active_inst original oi os /\ active_inst fn i s /\
  ~MEM i.inst_opcode [PHI; ASSIGN; NOP] ==>
  oi = i
Proof
  strip_tac >>
  `os.vs_current_bb = s.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `get_instruction bb os.vs_inst_idx = SOME oi /\ get_instruction tb s.vs_inst_idx = SOME i` by
    (simp[get_instruction_def] >>
     metis_tac[le_active_inst_lookup, optionTheory.SOME_11]) >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `lookup_block os.vs_current_bb fn.fn_blocks = SOME tb` by metis_tac[] >>
  drule_all le_round_body_rewrite_at >> strip_tac >>
  `j = i` by metis_tac[optionTheory.SOME_11] >>
  gvs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality le_round_load_access:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  le_round_position original fn H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\ i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME ops /\ ops <> [] ==>
  le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits es)) key /\
  (!ml a. key = LK_Loc ml /\ eval_operand addr s = SOME a ==>
    le_location_range (le_occ_site ctx.lctx_dfg fn es s)
      ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule_all le_configured_load_opcode >> strip_tac >>
  `~MEM i.inst_opcode [PHI; ASSIGN; NOP]` by gvs[] >>
  `active_inst original oi os /\ active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  drule_all le_round_unchanged_access_at_position >> disch_then SUBST_ALL_TAC >>
  `padded_exec_equiv H os s` by metis_tac[le_padded_control_normalized] >>
  `le_occ_site ctx.lctx_dfg fn es s = le_occ_site ctx.lctx_dfg original oes os` by
    metis_tac[le_round_occ_site_agree] >>
  `LENGTH (le_occ_visits es) = LENGTH (le_occ_visits oes)` by metis_tac[le_round_occ_visits_length] >>
  drule_all (Q.INST [`R` |-> `R`] le_frozen_aligned_load_access) >> simp[]
QED

Triviality le_round_join_key_demand:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  le_occ_prefix C original s0 oes oi os /\ EVERY (le_occ_nonexempt original) oes /\
  le_round_position original fn H os s /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME ops /\ 1 < LENGTH ops /\
  le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits es)) key /\
  es = pre ++ PhiOcc join u p :: suffix /\
  join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
  (!b x y. MEM (PhiOcc b x y) suffix ==> b.bb_label <> join.bb_label) ==>
  le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits pre)) key
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_current_bb = os.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `LENGTH (le_occ_visits es) = LENGTH (le_occ_visits oes)` by metis_tac[le_round_occ_visits_length] >>
  `LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
      padded_exec_equiv H (le_occ_pre oe) (le_occ_pre e) /\
      (le_occ_pre oe).vs_prev_bb = (le_occ_pre e).vs_prev_bb)
    oes (pre ++ PhiOcc join u p :: suffix)` by
    (qpat_assum `es = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[le_padded_control_normalized]) >>
  drule_all le_frozen_aligned_phi_occurrence >> strip_tac >>
  `LIST_REL (le_round_history_pair original fn H) opre pre` by
    (qpat_assum `LIST_REL (le_round_history_pair original fn H) oes es` mp_tac >>
     qpat_assum `oes = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `es = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[LIST_REL_APPEND_EQ]) >>
  `LENGTH (le_occ_visits pre) = LENGTH (le_occ_visits opre)` by metis_tac[le_round_occ_visits_length] >>
  mp_tac (Q.INST [`C` |-> `C`, `R` |-> `R`, `ctx` |-> `ctx`, `original` |-> `original`,
    `s0` |-> `s0`, `h` |-> `oes`, `i` |-> `oi`, `s` |-> `os`,
    `ops` |-> `ops`, `key` |-> `key`, `pre` |-> `opre`, `join` |-> `ob`,
    `u` |-> `ou`, `p` |-> `oq`, `suffix` |-> `osuffix`] le_occ_join_key_demand) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  metis_tac[]
QED

Triviality le_round_singleton_copy_sound:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ fn_entry_state fn s0 /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  le_round_alignment C original fn s0 H /\
  le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits es)) /\
  DISJOINT H (set (fn_all_vars original)) /\
  le_occ_prefix C fn s0 es j s /\
  fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  MEM bb fn.fn_blocks /\ lookup_block bb.bb_label original.fn_blocks = SOME orig /\
  n < LENGTH orig.bb_instructions /\ k < LENGTH bb.bb_instructions /\
  k = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  i = EL k bb.bb_instructions /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  (ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\ i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original) bb.bb_label n)) key =
    SOME [op] ==>
  le_copy_graph_sound (dfg_add_defs graph [out] (mk_assign_inst i op)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
    `ctx` |-> `ctx`, `sites` |-> `le_occ_site ctx.lctx_dfg fn`, `demanded` |->
      `\h _ key. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)) key`,
    `s0` |-> `s0`, `es` |-> `es`, `s` |-> `s`, `j` |-> `j`,
    `bb` |-> `bb`, `orig` |-> `orig`, `n` |-> `n`, `k` |-> `k`, `i` |-> `i`,
    `addr` |-> `addr`, `out` |-> `out`, `key` |-> `key`, `op` |-> `op`,
    `graph` |-> `graph`, `live` |-> `live`, `names` |-> `names`, `rename` |-> `rename`]
    le_frozen_singleton_visit_sound_at)) >>
  disch_then match_mp_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_genl_tac [`pre`, `fuel`, `u`, `t`, `suffix`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_round_prior_step_original >>
  disch_then (qx_choosel_then [`oes`, `oi`, `os`] (map_every assume_tac o CONJUNCTS)) >>
  `le_occ_valid C fn (StepOcc bb k fuel u t)` by
    metis_tac[le_occ_prefix_member, MEM_APPEND, MEM] >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\ u.vs_inst_idx = k` by
    (fs[le_occ_valid_def] >> metis_tac[wf_lookup_block]) >>
  `os.vs_current_bb = bb.bb_label` by metis_tac[le_padded_control_normalized, lookup_block_label] >>
  `LENGTH orig.bb_instructions <= LENGTH bb.bb_instructions` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `os.vs_inst_idx = n` by
    (qpat_assum `?b1 b2. lookup_block os.vs_current_bb original.fn_blocks = SOME b1 /\ _`
       (qx_choosel_then [`b1`, `b2`] (map_every assume_tac o CONJUNCTS)) >>
     `b1 = orig /\ b2 = bb` by metis_tac[optionTheory.SOME_11] >>
     gvs[] >> decide_tac) >>
  `le_copy_graph_sound graph pre` by
    metis_tac[le_copy_graph_sound_subset, MEM_APPEND] >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
    os.vs_current_bb os.vs_inst_idx)) key = SOME [op]` by metis_tac[] >>
  mp_tac (Q.INST [`R` |-> `R`, `H` |-> `H`, `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`,
    `es` |-> `pre`, `s` |-> `u`, `ops` |-> `[op]`, `C` |-> `C`, `original` |-> `original`,
    `fn` |-> `fn`, `ctx` |-> `ctx`, `s0` |-> `s0`, `i` |-> `i`, `key` |-> `key`,
    `graph` |-> `graph`, `live` |-> `live`, `names` |-> `names`, `rename` |-> `rename`,
    `out` |-> `out`, `addr` |-> `addr`] le_round_load_access) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[] >> NO_TAC, metis_tac[]]) >>
  simp[]
QED

Theorem le_frozen_round_active_step_at:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_round_position original fn H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  lookup_block s.vs_current_bb out.fn_blocks = SOME tb /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions /\
  active_inst out j t /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))) es t /\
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `os.vs_current_bb = s.vs_current_bb /\ padded_exec_equiv H os s` by
    metis_tac[le_padded_control_normalized] >>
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

Resume le_frozen_round_active_step_at[graph]:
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
  `!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `ssa_form original /\ ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
  `!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> v IN names` by
    (rpt strip_tac >> simp[Abbr `names`] >>
     metis_tac[le_analyzed_tracked_var_source]) >>
  `!v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
    dfg_get_def (dfg_build_function fn) v = dfg_get_def (dfg_build_function original) v` by
    (rpt strip_tac >>
     `bp_get_ptrs (bp_analyze (cfg_analyze original) original) v <> []` by metis_tac[] >>
     drule_all le_round_body_rewrites_tracked_defs >> simp[]) >>
  `!i v. MEM i (fn_insts fn) /\ i.inst_opcode = ctx.lctx_config.lc_load /\
    i.inst_outputs = [v] ==> bp_get_ptrs ctx.lctx_bp v = []` by suspend "load_untracked" >>
  `LENGTH (le_occ_visits oes) = LENGTH (le_occ_visits es)` by metis_tac[le_round_occ_visits_length] >>
  `le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits es))` by
    metis_tac[le_original_prefix_visits_nonexempt] >>
  `set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names` by simp[Abbr `names`] >>
  qabbrev_tac `graph_ok = \graph. le_copy_graph_sound graph es /\
    (ctx.lctx_addr_space = AddrSp_Memory ==> le_memory_copy_sources original ctx.lctx_bp graph)` >>
  `le_copy_graph_sound (dfg_build_function fn) es` by metis_tac[le_copy_graph_sound_build] >>
  `graph_ok (dfg_build_function fn)` by
    (qpat_assum `Abbrev (graph_ok = _)`
        (fn th => SUBST1_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
     BETA_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     disch_tac >> `fn = original` by metis_tac[] >> simp[dfgDefsTheory.dfg_get_def_def] >> metis_tac[]) >>
  `fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn` by
    metis_tac[] >>
  `names = set (fn_all_vars original) UNION set (fn_all_vars fn)` by simp[Abbr `names`] >>
  qpat_x_assum `Abbrev (names = _)` (K ALL_TAC) >>
  `collect_phi_actions su m visit (cfg_analyze original) (load_analyze ctx original)
    original fn = (actions,su',blocks)` by metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `graph_ok`, `fn` |-> `fn`, `original` |-> `original`,
    `ctx` |-> `ctx`, `visit` |-> `visit`, `m` |-> `m`, `names` |-> `names`,
    `su` |-> `su`, `s0` |-> `s0`, `actions` |-> `actions`, `su'` |-> `su'`,
    `blocks` |-> `blocks`] le_frozen_collected_graphs_with)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> suspend "extend_graph") >>
  strip_tac >>
  `j = EL (LENGTH tb.bb_instructions - LENGTH orig.bb_instructions + os.vs_inst_idx)
    tb.bb_instructions` by metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\live graph.
    graph_ok graph /\ (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==>
      dfg_get_def live v = dfg_get_def (dfg_build_function fn) v)`,
    `ctx` |-> `ctx`, `visit` |-> `visit`, `original` |-> `original`,
    `fn` |-> `fn`, `out` |-> `out`, `su` |-> `su`, `su'` |-> `su'`, `blocks` |-> `blocks`,
    `actions` |-> `actions`, `bb` |-> `bb`, `orig` |-> `orig`, `tb` |-> `tb`,
    `names` |-> `names`, `es` |-> `es`, `lbl` |-> `s.vs_current_bb`, `n` |-> `os.vs_inst_idx`,
    `k` |-> `s.vs_inst_idx`, `j` |-> `j`, `result` |-> `result`] le_frozen_visit_at_with)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[] >>
    irule LIST_REL_mono >> goal_assum (drule_at Any) >>
    qx_genl_tac [`src_bb`, `dst_bb`] >> BETA_TAC >>
    disch_then (qx_choosel_then [`ob`, `tail`] (map_every assume_tac o CONJUNCTS)) >>
    qexistsl [`ob`, `tail`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    irule LIST_REL_mono >> goal_assum (drule_at Any) >>
    qx_genl_tac [`item`, `inst_out`] >> PairCases_on `item` >>
    PURE_REWRITE_TAC [pairTheory.UNCURRY] >> BETA_TAC >>
    disch_then (qx_choosel_then [`live`, `selected`, `graph`, `rename`]
      (map_every assume_tac o CONJUNCTS)) >>
    qexistsl [`live`, `selected`, `graph`, `rename`] >>
    qpat_assum `Abbrev (graph_ok = _)`
      (fn th => assume_tac (BETA_RULE (AP_THM (REWRITE_RULE [markerTheory.Abbrev_def] th)
        (Term `graph:dfg_analysis`)))) >>
    rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (qx_choosel_then [`live`, `selected`, `graph`, `rename`]
    (map_every assume_tac o CONJUNCTS)) >>
  suspend "step"
QED

Resume le_frozen_round_active_step_at[load_untracked]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  CCONTR_TAC >>
  `dfg_get_def (dfg_build_function fn) v = SOME i'` by metis_tac[o2RootOccurrenceTheory.le_ssa_output_def, MEM] >>
  `dfg_get_def (dfg_build_function original) v = SOME i'` by metis_tac[] >>
  `MEM i' (fn_insts original)` by metis_tac[dfgCorrectnessProofTheory.dfg_build_function_correct_proof] >>
  drule_all le_analyzed_load_output_untracked >> simp[]
QED

Resume le_frozen_round_active_step_at[extend_graph]:
  qx_genl_tac [`b`, `ob`, `n`, `k`, `inst`, `v`, `addr`, `op`, `live`, `graph`, `rename`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) inst` >>
  `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) inst` by simp[Abbr `key`] >>
  qpat_assum `Abbrev (graph_ok = _)` (fn eq =>
    qpat_assum `graph_ok graph` (map_every assume_tac o CONJUNCTS o BETA_RULE o
      PURE_ONCE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] eq])) >>
  `ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!x. bp_get_ptrs ctx.lctx_bp x <> [] ==> dfg_get_def live x = dfg_get_def ctx.lctx_dfg x)` by
    metis_tac[] >>
  qpat_assum `Abbrev (graph_ok = _)`
    (fn th => SUBST1_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
  BETA_TAC >> conj_tac
  >- (mp_tac (Q.INST [`C` |-> `C`, `R` |-> `R`, `H` |-> `H`, `ctx` |-> `ctx`,
        `fn` |-> `fn`, `original` |-> `original`, `s0` |-> `s0`, `es` |-> `es`, `j` |-> `i`,
        `s` |-> `s`, `bb` |-> `b`, `orig` |-> `ob`, `n` |-> `n`, `k` |-> `k`,
        `i` |-> `inst`, `addr` |-> `addr`, `out` |-> `v`, `op` |-> `op`, `key` |-> `key`,
        `graph` |-> `graph`, `live` |-> `live`, `names` |-> `names`, `rename` |-> `rename`]
        le_round_singleton_copy_sound) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
      disch_then ACCEPT_TAC) >>
  strip_tac >>
  `fn = original` by metis_tac[] >>
  `b = ob` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
  `ctx.lctx_config = memory_config /\ inst.inst_opcode = MLOAD` by
    (qpat_assum `le_configured_context ctx` mp_tac >>
     qpat_assum `ctx.lctx_addr_space = AddrSp_Memory` mp_tac >>
     qpat_assum `inst.inst_opcode = ctx.lctx_config.lc_load` mp_tac >>
     PURE_REWRITE_TAC [le_configured_context_def] >>
     SIMP_TAC (srw_ss()) [memory_config_def]) >>
  `k = n` by
    (qpat_assum `k = _` mp_tac >>
     qpat_assum `b = ob` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
  qpat_assum `non_ptr_store_ok original R`
    (assume_tac o REWRITE_RULE [non_ptr_store_ok_def]) >>
  qpat_assum `ctx.lctx_addr_space = AddrSp_Memory` (fn a =>
    qpat_assum `ctx.lctx_addr_space = AddrSp_Memory ==> le_memory_copy_sources _ _ graph`
      (map_every assume_tac o CONJUNCTS o C MATCH_MP a)) >>
  mp_tac (Q.INST [`R` |-> `R`, `fn` |-> `original`, `ctx` |-> `ctx`, `i` |-> `inst`,
    `bb` |-> `b`, `n` |-> `n`, `v` |-> `v`, `key` |-> `key`, `op` |-> `op`, `graph` |-> `graph`]
    le_memory_copy_sources_add) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then ACCEPT_TAC
QED

Resume le_frozen_round_active_step_at[step]:
  `le_configured_context (ctx with lctx_dfg := live)` by fs[le_configured_context_def] >>
  qpat_assum `Abbrev (graph_ok = _)` (fn eq =>
    qpat_assum `graph_ok graph` (map_every assume_tac o CONJUNCTS o BETA_RULE o
      PURE_ONCE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] eq])) >>
  `ctx.lctx_addr_space = AddrSp_Memory ==>
    fn = original /\ le_memory_copy_sources original ctx.lctx_bp graph /\
    (!v. bp_get_ptrs ctx.lctx_bp v <> [] ==> dfg_get_def live v = dfg_get_def ctx.lctx_dfg v)` by
    metis_tac[] >>
  `le_round_position original fn H os s` by metis_tac[] >>
  `j = load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE result s.vs_current_bb os.vs_inst_idx) i` by metis_tac[] >>
  conj_tac
  >- (eq_tac >> rpt strip_tac >> metis_tac[le_configured_terminator_unchanged, le_transformed_nonterm]) >>
  conj_tac >- metis_tac[] >>
  Cases_on `j = i`
  >- (qpat_x_assum `j = load_elim_inst _ _ _ _` (K ALL_TAC) >>
      qpat_x_assum `j = i` SUBST_ALL_TAC >>
      irule le_padded_same_step_normalized >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
      `MEM v (fn_all_vars fn)` by metis_tac[inst_operand_var_in_fn_all_vars, EL_MEM] >>
      `v NOTIN G` by (fs[IN_DISJOINT, SUBSET_DEF] >> metis_tac[]) >>
      fs[le_padded_control_normalized, padded_exec_equiv_def, lookup_var_def]) >>
  qabbrev_tac `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` >>
  `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` by simp[Abbr `key`] >>
  qpat_assum `j = load_elim_inst _ _ _ _` (assume_tac o SYM) >>
  drule_all le_visited_inst_changed >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`addr`, `dst`, `op`] (map_every assume_tac o CONJUNCTS))
    (CONJUNCTS_THEN ASSUME_TAC))
  >- suspend "load" >> suspend "store"
QED

Resume le_frozen_round_active_step_at[load]:
  `?ops. FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx original)
      os.vs_current_bb os.vs_inst_idx)) key = SOME ops /\ ops <> []` by
    (qpat_assum `_ \/ (?vs phi_out. _)`
       (DISJ_CASES_THEN2 assume_tac
         (qx_choosel_then [`values`, `phi_out`] (map_every assume_tac o CONJUNCTS)))
     >- (qexists `[op]` >> conj_tac >- metis_tac[] >> REWRITE_TAC [NOT_CONS_NIL]) >>
     qexists `values` >> conj_tac >- metis_tac[] >>
     CCONTR_TAC >>
     qpat_assum `~~(values = [])` (fn th =>
       let val eq = SIMP_RULE bool_ss [] th in
       qpat_assum `1 < LENGTH values` (mp_tac o PURE_ONCE_REWRITE_RULE [eq]) end) >>
     EVAL_TAC) >>
  Q.SUBGOAL_THEN `le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits es)) key /\
    (!ml a. key = LK_Loc ml /\ eval_operand addr s = SOME a ==>
      le_location_range (le_occ_site ctx.lctx_dfg fn es s)
        ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space))`
    (CONJUNCTS_THEN ASSUME_TAC)
  >- (mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
       `oi` |-> `oi`, `i` |-> `i`, `oes` |-> `oes`, `es` |-> `es`,
       `os` |-> `os`, `s` |-> `s`, `s0` |-> `s0`, `R` |-> `R`, `H` |-> `H`,
       `ctx` |-> `ctx`, `graph` |-> `graph`, `live` |-> `live`, `names` |-> `names`,
       `rename` |-> `rename`, `out` |-> `dst`, `addr` |-> `addr`, `key` |-> `key`,
       `ops` |-> `ops`] le_round_load_access) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
     disch_then ACCEPT_TAC) >>
  `!vs before join u p after.
    FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb os.vs_inst_idx)) key = SOME vs /\
    1 < LENGTH vs /\ es = before ++ PhiOcc join u p :: after /\
    join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
    (!b x y. MEM (PhiOcc b x y) after ==> b.bb_label <> join.bb_label) ==>
    le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits before)) key` by
    suspend "join" >>
  `actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)` by simp[] >>
  `DISJOINT G (set (fn_all_vars original))` by metis_tac[DISJOINT_SUBSET] >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
    `s0` |-> `s0`, `es` |-> `es`, `s` |-> `s`, `t` |-> `t`, `G` |-> `G`,
    `i` |-> `i`, `addr` |-> `addr`, `out` |-> `dst`, `op` |-> `op`, `key` |-> `key`,
    `ctx` |-> `ctx`, `graph` |-> `graph`, `live` |-> `live`, `names` |-> `names`,
    `rename` |-> `rename`, `bb` |-> `bb`, `orig` |-> `orig`, `n` |-> `os.vs_inst_idx`,
    `su` |-> `su`, `m` |-> `m`, `visit` |-> `visit`, `result` |-> `result`, `actions` |-> `actions`,
    `selected` |-> `selected`, `fuel` |-> `fuel`, `sites` |-> `le_occ_site ctx.lctx_dfg fn`,
    `demanded` |-> `\h _ key. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)) key`]
    le_frozen_load_assign_at)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (qx_choosel_then [`u`, `v`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `j = mk_assign_inst i op` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  qpat_assum `step_inst fuel C i s = OK u` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  qpat_assum `step_inst fuel C (mk_assign_inst i op) t = OK v`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [lift_result_def] >> BETA_TAC >> first_assum ACCEPT_TAC
QED

Resume le_frozen_round_active_step_at[join]:
  qx_genl_tac [`join_ops`, `pre`, `join`, `u`, `p`, `suffix`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`, `s0` |-> `s0`,
    `ctx` |-> `ctx`, `R` |-> `R`, `H` |-> `H`, `oes` |-> `oes`, `oi` |-> `oi`,
    `os` |-> `os`, `es` |-> `es`, `s` |-> `s`, `ops` |-> `join_ops`, `key` |-> `key`,
    `pre` |-> `pre`, `join` |-> `join`, `u` |-> `u`, `p` |-> `p`, `suffix` |-> `suffix`]
    le_round_join_key_demand) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then ACCEPT_TAC
QED

Resume le_frozen_round_active_step_at[store]:
  `~MEM i.inst_opcode [PHI; ASSIGN; NOP]` by
    (drule_all le_configured_store_opcode >> SIMP_TAC (srw_ss()) [] >> strip_tac >>
     qpat_assum `i.inst_opcode = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     EVAL_TAC) >>
  `active_inst original oi os /\ active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  `!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  drule_all le_round_unchanged_access_at_position >> strip_tac >>
  `inst_wf i` by
    (qpat_assum `fn_inst_wf fn` (match_mp_tac o REWRITE_RULE [fn_inst_wf_def]) >>
     qexists_tac `bb` >> conj_tac >- first_assum ACCEPT_TAC >>
     metis_tac[EL_MEM]) >>
  `LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv H (le_occ_post oe) (le_occ_post e)) oes es` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  mp_tac (Q.INST [`G` |-> `H`, `H` |-> `G`, `k` |-> `fuel`, `R` |-> `R`,
    `os0` |-> `s0`, `C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
    `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`, `es` |-> `es`, `i` |-> `i`,
    `s` |-> `s`, `s0` |-> `s0`, `ctx` |-> `ctx`, `graph` |-> `graph`,
    `live` |-> `live`, `names` |-> `names`, `rename` |-> `rename`, `selected` |-> `selected`]
    le_frozen_aligned_source_store_at) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  `padded_exec_equiv G s' t` by
    metis_tac[padded_exec_equiv_trans, le_padded_control_normalized] >>
  qpat_assum `j = mk_nop_inst i` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  qpat_assum `step_inst fuel C i s = OK s'` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  SIMP_TAC (srw_ss())
    [passSharedPropsTheory.mk_nop_inst_correct, lift_result_def, le_padded_control_normalized] >>
  metis_tac[le_padded_control_normalized]
QED

Finalise le_frozen_round_active_step_at

Theorem le_round_alignment_demanded:
  wf_function original /\ fn_entry_state original s0 /\
  le_round_alignment C original fn s0 G /\
  (!h r key. demanded h r key ==>
    le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits h))) /\
  le_occ_prefix C fn s0 es i s /\
  ((?key. demanded es s key) \/
   ?pre bb u p key. es = pre ++ [PhiOcc bb u p] /\ pre <> [] /\ demanded pre u key) ==>
  ?oes oi os. le_occ_prefix C original s0 oes oi os /\
    EVERY (le_occ_nonexempt original) oes /\
    LIST_REL (le_round_history_pair original fn G) oes es /\
    le_round_position original fn G os s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits es))` by
    (pop_assum strip_assume_tac >> fs[le_occ_visits_append, le_occ_visits_def] >> metis_tac[]) >>
  match_mp_tac (Q.INST [`i` |-> `i`] le_round_alignment_at_count) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexistsl [`fuel`, `vs`] >>
  gvs[le_occ_visits_append, le_occ_visits_def] >> first_assum ACCEPT_TAC
QED

Triviality le_round_occ_self:
  le_occ_valid C fn e /\
  (case e of StepOcc bb n k s t => fn_reachable fn bb.bb_label
           | PhiOcc bb s t => fn_reachable fn bb.bb_label) ==>
  le_round_history_pair fn fn G e e
Proof
  Cases_on `e` >>
  simp[le_frozen_occ_coordinates_def, le_occ_pre_def, le_occ_post_def,
    le_padded_control_def, padded_exec_equiv_refl, le_occ_valid_def] >>
  metis_tac[lookup_block_MEM]
QED

Triviality le_round_history_self:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb ==>
    LIST_REL (le_round_history_pair fn fn G) es es
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- (rpt gen_tac >> rpt strip_tac >>
      SIMP_TAC bool_ss [LIST_REL_def] >>
      match_mp_tac (Q.INST [`C` |-> `C`] le_round_occ_self) >>
      simp[le_occ_valid_def] >>
      `le_occ_prefix C fn s0 [PhiOcc bb s0 p] i
         (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
        metis_tac[cj 1 le_occ_prefix_rules] >>
      `lookup_block (p with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_current_bb
        fn.fn_blocks = SOME bb` by (simp[] >> metis_tac[eval_phis_preserves_current_bb]) >>
      metis_tac[le_occ_prefix_reachable]) >>
  rpt gen_tac >> rpt strip_tac >>
  irule LIST_REL_APPEND_suff >> conj_tac >- metis_tac[] >>
  SIMP_TAC bool_ss [LIST_REL_def] >>
  `le_round_history_pair fn fn G (StepOcc bb s.vs_inst_idx k s u)
      (StepOcc bb s.vs_inst_idx k s u)` by
    (match_mp_tac (Q.INST [`C` |-> `C`] le_round_occ_self) >> simp[le_occ_valid_def] >>
     metis_tac[le_occ_prefix_reachable]) >>
  simp[] >>
  match_mp_tac (Q.INST [`C` |-> `C`] le_round_occ_self) >>
  simp[le_occ_valid_def] >>
  rename1 `active_inst fn j (p with vs_inst_idx := phi_prefix_length next.bb_instructions)` >>
  `le_occ_prefix C fn s0 (es ++ [StepOcc bb s.vs_inst_idx k s u; PhiOcc next u p]) j
     (p with vs_inst_idx := phi_prefix_length next.bb_instructions)` by
    metis_tac[cj 3 le_occ_prefix_rules] >>
  `lookup_block (p with vs_inst_idx := phi_prefix_length next.bb_instructions).vs_current_bb
     fn.fn_blocks = SOME next` by (simp[] >> metis_tac[eval_phis_preserves_current_bb]) >>
  metis_tac[le_occ_prefix_reachable]
QED

Theorem le_round_alignment_initial:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_round_full_alignment C fn fn s0 {}
Proof
  rpt strip_tac >>
  qexistsl [`es`, `i`, `s`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[le_round_history_self] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  simp[le_padded_control_def, padded_exec_equiv_refl] >> metis_tac[]
QED

Theorem le_round_alignment_self:
  wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_round_alignment C fn fn s0 {}
Proof
  strip_tac >>
  `!es i s. le_occ_prefix C fn s0 es i s ==>
     LIST_REL (le_round_history_pair fn fn {}) es es /\
     le_round_position fn fn {} s s` by
    (rpt strip_tac >- metis_tac[le_round_history_self] >>
     `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
       metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
     simp[le_padded_control_def, padded_exec_equiv_refl] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `EVERY (le_occ_nonexempt fn) es`
  >- (qpat_assum `!es i s. le_occ_prefix C fn s0 es i s ==> _`
        (qspecl_then [`es`, `i`, `s`] mp_tac) >> simp[] >> strip_tac >>
      qexistsl [`es`, `i`, `s`, `es`, `i`, `s`] >> simp[] >>
      qexistsl [`bb`, `tb`] >> simp[]) >>
  drule_all le_occ_prefix_first_exemption >> strip_tac >>
  qpat_assum `!es i s. le_occ_prefix C fn s0 es i s ==> _`
    (qspecl_then [`pre`, `EL n bb.bb_instructions`, `u`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl [`pre`, `EL n bb.bb_instructions`, `u`, `pre`, `EL n bb.bb_instructions`, `u`] >>
  simp[] >> metis_tac[]
QED

Triviality le_round_history_trans:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  LIST_REL (le_round_history_pair fn out G) es tes ==>
  LIST_REL (le_round_history_pair original out (H UNION G)) oes tes
Proof
  strip_tac >>
  `LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv H (le_occ_post oe) (le_occ_post e)) oes es` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  `LIST_REL (\e te. le_frozen_occ_coordinates fn out e te /\
    padded_exec_equiv G (le_occ_post e) (le_occ_post te)) es tes` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  drule_all le_frozen_aligned_history_trans >> strip_tac >>
  fs[LIST_REL_EL_EQN] >> simp[] >> qx_gen_tac `n` >> strip_tac >>
  irule le_padded_control_trans >>
  qexists `le_occ_pre (EL n es) with vs_inst_idx := 0` >>
  conj_tac >> irule le_padded_control_widen >> metis_tac[SUBSET_UNION]
QED

Triviality le_round_position_trans:
  le_round_position original fn H os s /\ le_round_position fn out G s t ==>
  le_round_position original out (H UNION G) os t
Proof
  strip_tac >> conj_tac
  >- (irule le_padded_control_trans >> qexists `s with vs_inst_idx := 0` >>
      conj_tac >> irule le_padded_control_widen >> metis_tac[SUBSET_UNION]) >>
  qexistsl [`bb`, `tb'`] >>
  `tb = bb'` by metis_tac[optionTheory.SOME_11] >>
  gvs[] >> decide_tac
QED

Theorem le_round_history_cut_trans:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_occ_prefix C fn s0 (pre ++ StepOcc bb n k r u :: tail) i s /\
  le_occ_prefix C out t0 tes j t /\
  LIST_REL (le_round_history_pair fn out G) (pre ++ StepOcc bb n k r u :: tail) tes /\
  LIST_REL (le_round_history_pair original fn H) oes pre /\
  le_round_position original fn H os r ==>
  ?cut tb m fuel rt ut rest.
    tes = cut ++ StepOcc tb m fuel rt ut :: rest /\
    le_occ_prefix C out t0 cut (EL m tb.bb_instructions) rt /\
    LIST_REL (le_round_history_pair original out (H UNION G)) oes cut /\
    le_round_position original out (H UNION G) os rt
Proof
  strip_tac >> drule_all le_round_history_step_cut >>
  disch_then (qx_choosel_then [`cut`, `target`, `m`, `fuel`, `rt`, `ut`, `rest`]
    strip_assume_tac) >>
  `le_round_position original out (H UNION G) os rt` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `r`]
      le_round_position_trans) >> metis_tac[]) >>
  qexistsl [`cut`, `target`, `m`, `fuel`, `rt`, `ut`, `rest`] >> simp[] >>
  metis_tac[le_round_history_trans]
QED

Theorem le_round_exempt_position_abort:
  le_round_body_rewrites original fn /\ le_round_body_rewrites original out /\
  le_round_position original fn H os s /\ le_round_position original out target_fresh os t /\
  lookup_block os.vs_current_bb original.fn_blocks = SOME ob /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
  LENGTH ob.bb_instructions <= LENGTH tb.bb_instructions /\
  mem_check_exempt original oi os /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  DISJOINT (H UNION target_fresh) (set (fn_all_vars original)) /\
  (!op. get_instruction bb s.vs_inst_idx = SOME (mk_assign_inst oi op) ==>
    ?w. eval_operand op s = SOME w) /\
  (!op. get_instruction tb t.vs_inst_idx = SOME (mk_assign_inst oi op) ==>
    ?w. eval_operand op t = SOME w) ==>
  (?e. exec_block fuel C bb s = Error e) \/
  ?reason u v. exec_block fuel C bb s = Abort reason u /\
    exec_block fuel C tb t = Abort reason v /\ padded_exec_equiv UNIV u v
Proof
  strip_tac >>
  `os.vs_current_bb = s.vs_current_bb /\ os.vs_current_bb = t.vs_current_bb` by
    metis_tac[le_padded_control_normalized] >>
  `!j v. MEM j ob.bb_instructions /\ MEM (Var v) j.inst_operands ==>
    v NOTIN H /\ v NOTIN target_fresh` by
    (rpt strip_tac >>
     `MEM ob original.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `MEM v (fn_all_vars original)` by metis_tac[inst_operand_var_in_fn_all_vars] >>
     fs[IN_DISJOINT] >> metis_tac[]) >>
  irule le_padded_abort_replay_agree >> qexists `exec_block fuel C ob os` >>
  conj_tac
  >- (match_mp_tac (Q.INST [`fn` |-> `original`, `out` |-> `fn`, `G` |-> `H`, `i` |-> `oi`]
        le_round_body_rewrites_exempt_abort) >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[optionTheory.SOME_11]]) >>
  match_mp_tac (Q.INST [`fn` |-> `original`, `out` |-> `out`, `G` |-> `target_fresh`, `i` |-> `oi`]
    le_round_body_rewrites_exempt_abort) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[optionTheory.SOME_11]]
QED

Theorem le_round_alignment_at_pair:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_round_alignment C original fn s0 H /\
  le_occ_prefix C fn s0 es i s /\ le_occ_prefix C out t0 tes j t /\
  LIST_REL (le_round_history_pair fn out G) es tes /\ le_round_position fn out G s t ==>
  ?oes oi os cut jr rt.
    le_occ_prefix C original s0 oes oi os /\ EVERY (le_occ_nonexempt original) oes /\
    le_occ_prefix C out t0 cut jr rt /\
    LIST_REL (le_round_history_pair original out (H UNION G)) oes cut /\
    le_round_position original out (H UNION G) os rt /\
    (cut = tes /\ jr = j /\ rt = t \/ mem_check_exempt original oi os /\
      ?bb n k u tail. tes = cut ++ StepOcc bb n k rt u :: tail)
Proof
  strip_tac >>
  qpat_assum `le_round_alignment C original fn s0 H`
    (qspecl_then [`es`, `i`, `s`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`oes`, `oi`, `os`, `pre`, `ir`, `r`] strip_assume_tac)
  >- (qpat_x_assum `pre = es` SUBST_ALL_TAC >>
      qpat_x_assum `ir = i` SUBST_ALL_TAC >>
      qpat_x_assum `r = s` SUBST_ALL_TAC >>
      `le_round_position original out (H UNION G) os t` by
        (match_mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s`] le_round_position_trans) >>
         metis_tac[]) >>
      `LIST_REL (le_round_history_pair original out (H UNION G)) oes tes` by
        metis_tac[le_round_history_trans] >>
      qexistsl [`oes`, `oi`, `os`, `tes`, `j`, `t`] >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, simp[] >> metis_tac[]]) >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  rename1 `lookup_block os.vs_current_bb original.fn_blocks = SOME source` >>
  rename1 `lookup_block r.vs_current_bb fn.fn_blocks = SOME middle` >>
  rename1 `le_occ_prefix C fn s0 (pre ++ StepOcc passed n k r mid :: tail) i s` >>
  mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `fn`, `out` |-> `out`,
    `H` |-> `H`, `G` |-> `G`, `C` |-> `C`, `s0` |-> `s0`, `t0` |-> `t0`,
    `pre` |-> `pre`, `bb` |-> `passed`, `n` |-> `n`, `k` |-> `k`, `r` |-> `r`,
    `u` |-> `mid`, `tail` |-> `tail`, `i` |-> `i`, `s` |-> `s`, `j` |-> `j`,
    `t` |-> `t`, `tes` |-> `tes`, `oes` |-> `oes`, `os` |-> `os`]
    le_round_history_cut_trans) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexistsl [`source`, `middle`] >> simp[]) >>
  disch_then (qx_choosel_then [`cut`, `target`, `m`, `fuel`, `rt`, `ut`, `rest`]
    strip_assume_tac) >>
  qexistsl [`oes`, `oi`, `os`, `cut`, `EL m target.bb_instructions`, `rt`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[] >> metis_tac[]]
QED

Overload "le_round_executed_cut"[local] = ``
  \C original out s0 t0 G tes.
    ?oes oi os cut j r bb n k u tail.
      le_occ_prefix C original s0 oes oi os /\ EVERY (le_occ_nonexempt original) oes /\
      le_occ_prefix C out t0 cut j r /\
      LIST_REL (le_round_history_pair original out G) oes cut /\
      le_round_position original out G os r /\ mem_check_exempt original oi os /\
      tes = cut ++ StepOcc bb n k r u :: tail``

Triviality le_round_executed_cut_append:
  le_round_executed_cut C original out s0 t0 G tes ==>
  le_round_executed_cut C original out s0 t0 G (tes ++ more)
Proof
  strip_tac >>
  qexistsl [`oes`, `oi`, `os`, `cut`, `j`, `r`, `bb`, `n`, `k`, `u`, `tail ++ more`] >>
  simp[] >> metis_tac[]
QED

Theorem le_round_alignment_before_step:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_round_alignment C original fn s0 H /\
  le_occ_prefix C fn s0 es i s /\ le_occ_prefix C out t0 tes j t /\
  LIST_REL (le_round_history_pair fn out G) es tes /\ le_round_position fn out G s t ==>
  (?oes oi os. le_occ_prefix C original s0 oes oi os /\
     EVERY (le_occ_nonexempt original) oes /\
     LIST_REL (le_round_history_pair original fn H) oes es /\
     le_round_position original fn H os s /\ ~mem_check_exempt original oi os) \/
  le_round_executed_cut C original out s0 t0 (H UNION G)
    (tes ++ StepOcc tb n k t v :: tail)
Proof
  strip_tac >>
  qpat_assum `le_round_alignment C original fn s0 H`
    (qspecl_then [`es`, `i`, `s`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`oes`, `oi`, `os`, `pre`, `ir`, `r`] strip_assume_tac)
  >- (qpat_x_assum `pre = es` SUBST_ALL_TAC >>
      qpat_x_assum `ir = i` SUBST_ALL_TAC >>
      qpat_x_assum `r = s` SUBST_ALL_TAC >>
      Cases_on `mem_check_exempt original oi os`
      >- (disj2_tac >>
          `le_round_position original out (H UNION G) os t` by
            (match_mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s`] le_round_position_trans) >>
             metis_tac[]) >>
          `LIST_REL (le_round_history_pair original out (H UNION G)) oes tes` by
            metis_tac[le_round_history_trans] >>
          qexistsl [`oes`, `oi`, `os`, `tes`, `j`, `t`, `tb`, `n`, `k`, `v`, `tail`] >>
          rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[] >> metis_tac[]]) >>
      disj1_tac >> qexistsl [`oes`, `oi`, `os`] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[] >> metis_tac[]]) >>
  disj2_tac >>
  `le_round_executed_cut C original out s0 t0 (H UNION G) tes` suffices_by
    (disch_tac >> match_mp_tac le_round_executed_cut_append >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `es = _` SUBST_ALL_TAC >>
  rename1 `lookup_block os.vs_current_bb original.fn_blocks = SOME source` >>
  rename1 `lookup_block r.vs_current_bb fn.fn_blocks = SOME middle` >>
  rename1 `le_occ_prefix C fn s0 (pre ++ StepOcc passed n0 k0 r mid :: remaining) i s` >>
  mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `fn`, `out` |-> `out`,
    `H` |-> `H`, `G` |-> `G`, `C` |-> `C`, `s0` |-> `s0`, `t0` |-> `t0`,
    `pre` |-> `pre`, `bb` |-> `passed`, `n` |-> `n0`, `k` |-> `k0`, `r` |-> `r`,
    `u` |-> `mid`, `tail` |-> `remaining`, `i` |-> `i`, `s` |-> `s`, `j` |-> `j`,
    `t` |-> `t`, `tes` |-> `tes`, `oes` |-> `oes`, `os` |-> `os`]
    le_round_history_cut_trans) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexistsl [`source`, `middle`] >> simp[]) >>
  disch_then (qx_choosel_then [`cut`, `target`, `m`, `fuel`, `rt`, `ut`, `rest`]
    strip_assume_tac) >>
  qexistsl [`oes`, `oi`, `os`, `cut`, `EL m target.bb_instructions`, `rt`,
    `target`, `m`, `fuel`, `ut`, `rest`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[] >> metis_tac[]]
QED

Theorem le_round_history_on_original_prefix:
  wf_function fn /\ fn_inst_wf fn /\ wf_function out /\ le_configured_context visit /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  DISJOINT G (set (fn_all_vars fn)) /\
  le_padded_control G (s0 with vs_inst_idx := 0) (t0 with vs_inst_idx := 0) /\
  captures [] t0 /\
  (!h t v. captures h t /\ (!x. lookup_var x v = lookup_var x t) ==> captures h v) /\
  le_round_entry_relation C fn out s0 G captures /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  (!oes oi os es i s j t k bb tb v.
    le_occ_prefix C original s0 oes oi os /\
    EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
    LIST_REL (le_round_history_pair original fn H) oes es /\
    le_round_position original fn H os s /\ le_occ_prefix C fn s0 es i s /\
    le_round_position fn out G s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\ captures es t /\
    active_inst out j t /\ step_inst k C j t = OK v ==>
    ?u. step_inst k C i s = OK u /\
      (is_terminator i.inst_opcode <=> is_terminator j.inst_opcode) /\
      le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
      captures (es ++ [StepOcc bb s.vs_inst_idx k s u]) v) ==>
  !tes j t. le_occ_prefix C out t0 tes j t ==>
    (?es i s. le_occ_prefix C fn s0 es i s /\
      LIST_REL (le_round_history_pair fn out G) es tes /\
      le_round_position fn out G s t /\ captures es t) \/
    le_round_executed_cut C original out s0 t0 (H UNION G) tes
Proof
  strip_tac >>
  qabbrev_tac `aligned = \tes (t : venom_state).
    (?es i s. le_occ_prefix C fn s0 es i s /\
      LIST_REL (le_round_history_pair fn out G) es tes /\
      le_round_position fn out G s t /\ captures es t) \/
    le_round_executed_cut C original out s0 t0 (H UNION G) tes` >>
  `!c pass begin tes j t. le_occ_prefix c pass begin tes j t ==>
      c = C /\ pass = out /\ begin = t0 ==> aligned tes t` suffices_by
    (fs[Abbr `aligned`] >> metis_tac[]) >>
  `!h u r bb tb p q i.
    le_occ_prefix C fn s0 (h ++ [PhiOcc bb u p]) i
      (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
    eval_phis u bb.bb_instructions = OK p /\ eval_phis r tb.bb_instructions = OK q /\
    le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\ captures h r ==>
    le_round_history_pair fn out G (PhiOcc bb u p) (PhiOcc tb r q) /\
    le_round_position fn out G (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
      (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
    captures (h ++ [PhiOcc bb u p]) (q with vs_inst_idx := phi_prefix_length tb.bb_instructions)` by
    suspend "entered" >>
  `!es i s tes j t k bb tb v tail.
    le_occ_prefix C fn s0 es i s /\ le_occ_prefix C out t0 tes j t /\
    LIST_REL (le_round_history_pair fn out G) es tes /\
    le_round_position fn out G s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\ captures es t /\
    active_inst out j t /\ step_inst k C j t = OK v ==>
    (?u. step_inst k C i s = OK u /\
      (is_terminator i.inst_opcode <=> is_terminator j.inst_opcode) /\
      le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
      le_round_history_pair fn out G
        (StepOcc bb s.vs_inst_idx k s u) (StepOcc tb t.vs_inst_idx k t v) /\
      captures (es ++ [StepOcc bb s.vs_inst_idx k s u]) v) \/
    le_round_executed_cut C original out s0 t0 (H UNION G)
      (tes ++ StepOcc tb t.vs_inst_idx k t v :: tail)` by suspend "matching_step" >>
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac
  >- suspend "start" >- suspend "next" >> suspend "block"
QED

Resume le_round_history_on_original_prefix[entered]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `le_round_entry_relation C fn out s0 G captures`
    (qspecl_then [`h`, `u`, `r`, `bb`, `p`, `i`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `tb' = tb` by metis_tac[optionTheory.SOME_11] >>
  `q' = q` by metis_tac[exec_result_11] >>
  `p.vs_current_bb = u.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  `lookup_block p.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `p.vs_current_bb = u.vs_current_bb` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  `fn_reachable fn bb.bb_label` by
    (match_mp_tac (Q.INST [`C` |-> `C`, `es` |-> `h ++ [PhiOcc bb u p]`,
       `i` |-> `i`, `s` |-> `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`,
       `s0` |-> `s0`] le_occ_prefix_reachable) >>
     ASM_REWRITE_TAC [] >> fs[]) >>
  `padded_exec_equiv G p q` by
    metis_tac[le_padded_control_normalized, le_round_padded_indices] >>
  rfs[] >> metis_tac[le_round_phi_occ_pair]
QED

Resume le_round_history_on_original_prefix[matching_step]:
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
    `out` |-> `out`, `s0` |-> `s0`, `t0` |-> `t0`, `H` |-> `H`, `G` |-> `G`,
    `es` |-> `es`, `i` |-> `i`, `s` |-> `s`, `tes` |-> `tes`, `j` |-> `j`, `t` |-> `t`,
    `tb` |-> `tb`, `n` |-> `t.vs_inst_idx`, `k` |-> `k`, `v` |-> `v`, `tail` |-> `tail`]
    le_round_alignment_before_step) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac (fn th => disj2_tac >> ACCEPT_TAC th)) >>
  disj1_tac >>
  qpat_assum `!oes oi os es i s j t k bb tb v. _ ==> _`
    (qspecl_then [`oes`, `oi`, `os`, `es`, `i`, `s`, `j`, `t`, `k`, `bb`, `tb`, `v`]
      mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[le_active_inst_lookup, le_occ_prefix_active, optionTheory.SOME_11] >>
  `s.vs_current_bb = t.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by metis_tac[] >>
  `t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  qexists `u` >> simp[] >>
  match_mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s0`, `es` |-> `es`, `i` |-> `i`]
    le_round_step_occ_pair) >>
  ASM_REWRITE_TAC [] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[optionTheory.SOME_11]]
QED

Resume le_round_history_on_original_prefix[start]:
  qx_genl_tac [`c`, `pass`, `begin`, `tb`, `q`, `j`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `c = C` SUBST_ALL_TAC >>
  qpat_x_assum `pass = out` SUBST_ALL_TAC >>
  qpat_x_assum `begin = t0` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`,
    `r` |-> `t0`, `u` |-> `s0`, `tb` |-> `tb`, `q` |-> `q`, `j` |-> `j`]
    le_round_source_entry) >>
  impl_tac >- simp[] >> strip_tac >>
  `le_occ_prefix C fn s0 [PhiOcc bb s0 p] i
     (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)` by
    (irule (cj 1 le_occ_prefix_rules) >> simp[]) >>
  qpat_assum `!h u r bb tb p q i. _ ==> _`
    (qspecl_then [`[]`, `s0`, `t0`, `bb`, `tb`, `p`, `q`, `i`] mp_tac) >>
  impl_tac >- (SIMP_TAC bool_ss [APPEND] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [APPEND] >> disch_tac >>
  qunabbrev_tac `aligned` >> BETA_TAC >> disj1_tac >>
  qexistsl [`[PhiOcc bb s0 p]`, `i`, `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  SIMP_TAC bool_ss [LIST_REL_def] >> metis_tac[]
QED

Resume le_round_history_on_original_prefix[next]:
  qx_genl_tac [`c`, `pass`, `begin`, `tes`, `j`, `t`, `tb`, `k`, `v`, `jt`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `c = C` SUBST_ALL_TAC >>
  qpat_x_assum `pass = out` SUBST_ALL_TAC >>
  qpat_x_assum `begin = t0` SUBST_ALL_TAC >>
  `aligned tes t` by metis_tac[] >>
  qpat_x_assum `aligned tes t` mp_tac >>
  qunabbrev_tac `aligned` >> BETA_TAC >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >| [ALL_TAC, suspend "cut_next"] >>
  `active_inst out j t` by metis_tac[le_occ_prefix_active] >>
  rename1 `lookup_block t.vs_current_bb out.fn_blocks = SOME prev_tb` >>
  `prev_tb = tb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `prev_tb = tb` SUBST_ALL_TAC >>
  `le_round_position fn out G s t` by metis_tac[] >>
  qpat_assum `!es i s tes j t k bb tb v tail. _ ==> _`
    (qspecl_then [`es`, `i`, `s`, `tes`, `j`, `t`, `k`, `bb`, `tb`, `v`, `[]`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[optionTheory.SOME_11]]) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >| [ALL_TAC, suspend "step_cut_next"] >>
  disj1_tac >>
  `~is_terminator i.inst_opcode` by metis_tac[] >>
  `u.vs_current_bb = s.vs_current_bb /\ v.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  `SUC t.vs_inst_idx < LENGTH tb.bb_instructions` by
    (qpat_assum `wf_function out` (fn wf => qpat_assum
       `active_inst out jt (v with vs_inst_idx := _)`
       (strip_assume_tac o MATCH_MP le_active_inst_lookup o CONJ wf)) >>
     RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
     metis_tac[optionTheory.SOME_11]) >>
  `SUC t.vs_inst_idx + LENGTH bb.bb_instructions =
    SUC s.vs_inst_idx + LENGTH tb.bb_instructions` by
    decide_tac >>
  qabbrev_tac `sn = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn = v with vs_inst_idx := SUC t.vs_inst_idx` >>
  `le_round_position fn out G sn tn` by
    (SIMP_TAC (srw_ss()) [Abbr `sn`, Abbr `tn`, le_padded_control_normalized,
       le_round_padded_indices] >>
     rpt strip_tac >> rpt conj_tac >> FIRST [metis_tac[le_padded_control_normalized,
       le_round_padded_indices], qexistsl [`bb`, `tb`] >> metis_tac[]]) >>
  `?inext. active_inst fn inext sn` by
    (qexists `EL sn.vs_inst_idx bb.bb_instructions` >>
     match_mp_tac (Q.INST [`t` |-> `tn`, `tb` |-> `tb`] le_round_source_slot) >>
     SIMP_TAC (srw_ss()) [Abbr `sn`, Abbr `tn`] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[le_padded_control_normalized]]) >>
  qabbrev_tac `stepped = es ++ [StepOcc bb s.vs_inst_idx k s u]` >>
  `le_occ_prefix C fn s0 stepped inext sn` by
    (SIMP_TAC (srw_ss()) [Abbr `stepped`, Abbr `sn`] >>
     match_mp_tac (Q.INST [`i` |-> `i`] (cj 2 le_occ_prefix_rules)) >>
     `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
       metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  qexistsl [`stepped`, `inext`, `sn`] >>
  `captures stepped tn` by
    (qpat_assum `!h t v. captures h t /\ _ ==> _`
       (qspecl_then [`stepped`, `v`, `tn`] mp_tac) >>
     SIMP_TAC (srw_ss()) [Abbr `stepped`, Abbr `tn`, lookup_var_def] >>
     metis_tac[]) >>
  `LIST_REL (le_round_history_pair fn out G) stepped
    (tes ++ [StepOcc tb t.vs_inst_idx k t v])` by
    (SIMP_TAC bool_ss [Abbr `stepped`] >>
     irule LIST_REL_APPEND_suff >> SIMP_TAC bool_ss [LIST_REL_def] >> metis_tac[]) >>
  metis_tac[markerTheory.Abbrev_def]
QED

Resume le_round_history_on_original_prefix[block]:
  qx_genl_tac [`c`, `pass`, `begin`, `tes`, `j`, `t`, `tb`, `k`, `v`, `next_t`, `q`, `jt`] >>
  strip_tac >> strip_tac >>
  qpat_x_assum `c = C` SUBST_ALL_TAC >>
  qpat_x_assum `pass = out` SUBST_ALL_TAC >>
  qpat_x_assum `begin = t0` SUBST_ALL_TAC >>
  `aligned tes t` by metis_tac[] >>
  qpat_x_assum `aligned tes t` mp_tac >>
  qunabbrev_tac `aligned` >> BETA_TAC >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >| [ALL_TAC, suspend "cut_block"] >>
  `active_inst out j t` by metis_tac[le_occ_prefix_active] >>
  `le_round_position fn out G s t` by metis_tac[] >>
  qpat_assum `!es i s tes j t k bb tb v tail. _ ==> _`
    (qspecl_then [`es`, `i`, `s`, `tes`, `j`, `t`, `k`, `bb`, `tb`, `v`, `[PhiOcc next_t v q]`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[optionTheory.SOME_11]]) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac) >| [ALL_TAC, suspend "step_cut_block"] >>
  disj1_tac >>
  `is_terminator i.inst_opcode` by metis_tac[] >>
  `~u.vs_halted` by
    (`padded_exec_equiv G u v` by metis_tac[le_padded_control_normalized, le_round_padded_indices] >>
     qpat_x_assum `padded_exec_equiv G u v` mp_tac >>
     SIMP_TAC (srw_ss()) [padded_exec_equiv_def, execution_frame_def,
       venom_state_component_equality] >> metis_tac[]) >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`,
    `r` |-> `v`, `u` |-> `u`, `tb` |-> `next_t`, `q` |-> `q`, `j` |-> `jt`]
    le_round_source_entry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME next_s` >>
  rename1 `eval_phis u next_s.bb_instructions = OK p` >>
  rename1 `active_inst fn inext (p with vs_inst_idx := _)` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  qabbrev_tac `stepped = es ++ [StepOcc bb s.vs_inst_idx k s u]` >>
  qabbrev_tac `joined = stepped ++ [PhiOcc next_s u p]` >>
  `le_occ_prefix C fn s0 joined inext
    (p with vs_inst_idx := phi_prefix_length next_s.bb_instructions)` by
    (SIMP_TAC bool_ss [Abbr `joined`, Abbr `stepped`, GSYM APPEND_ASSOC, APPEND] >>
     match_mp_tac (cj 3 le_occ_prefix_rules) >> qexists `i` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!h u r bb tb p q i. _ ==> _`
    (qspecl_then [`stepped`, `u`, `v`, `next_s`, `next_t`, `p`, `q`, `inext`] mp_tac) >>
  impl_tac
  >- (SIMP_TAC bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
          (ASSUME ``Abbrev (joined = stepped ++ [PhiOcc next_s u p])``))] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  SIMP_TAC bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
          (ASSUME ``Abbrev (joined = stepped ++ [PhiOcc next_s u p])``))] >>
  disch_tac >>
  `LIST_REL (le_round_history_pair fn out G) joined
    (tes ++ [StepOcc tb t.vs_inst_idx k t v; PhiOcc next_t v q])` by
    (SIMP_TAC bool_ss [Abbr `joined`, Abbr `stepped`, GSYM APPEND_ASSOC, APPEND] >>
     irule LIST_REL_APPEND_suff >> SIMP_TAC bool_ss [LIST_REL_def] >> metis_tac[]) >>
  qexistsl [`joined`, `inext`, `p with vs_inst_idx := phi_prefix_length next_s.bb_instructions`] >>
  metis_tac[]
QED
Resume le_round_history_on_original_prefix[cut_next]:
  disj2_tac >> match_mp_tac le_round_executed_cut_append >> first_assum ACCEPT_TAC
QED

Resume le_round_history_on_original_prefix[cut_block]:
  disj2_tac >> match_mp_tac le_round_executed_cut_append >> first_assum ACCEPT_TAC
QED

Resume le_round_history_on_original_prefix[step_cut_next]:
  disj2_tac >> first_assum ACCEPT_TAC
QED

Resume le_round_history_on_original_prefix[step_cut_block]:
  disj2_tac >> first_assum ACCEPT_TAC
QED
Finalise le_round_history_on_original_prefix

Theorem le_round_alignment_from_history:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_round_alignment C original fn s0 H /\
  (!tes j t. le_occ_prefix C out s0 tes j t ==>
    (?es i s. le_occ_prefix C fn s0 es i s /\
      LIST_REL (le_round_history_pair fn out G) es tes /\
      le_round_position fn out G s t) \/
    le_round_executed_cut C original out s0 s0 (H UNION G) tes) ==>
  le_round_alignment C original out s0 (H UNION G)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!tes j t. le_occ_prefix C out s0 tes j t ==> _` drule >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac strip_assume_tac)
  >- (rename1 `le_occ_prefix C fn s0 middle mi ms` >>
      match_mp_tac (Q.INST [`fn` |-> `fn`, `es` |-> `middle`,
        `i` |-> `mi`, `s` |-> `ms`] le_round_alignment_at_pair) >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  qexistsl [`oes`, `oi`, `os`, `cut`, `j`, `r`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]
QED

Theorem le_round_alignment_trans:
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions) /\
  le_round_full_alignment C original fn s0 H /\
  le_round_full_alignment C fn out s0 G ==>
  le_round_full_alignment C original out s0 (H UNION G)
Proof
  rpt strip_tac >>
  qpat_assum `le_round_full_alignment C fn out s0 G` drule >> strip_tac >>
  qpat_assum `le_round_full_alignment C original fn s0 H` drule >> strip_tac >>
  qexistsl [`oes'`, `oi'`, `os'`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- metis_tac[le_round_history_trans] >>
  match_mp_tac (Q.INST [`fn` |-> `fn`, `os` |-> `os'`, `s` |-> `os`, `t` |-> `s`,
    `H` |-> `H`, `G` |-> `G`] le_round_position_trans) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]
QED

Theorem le_frozen_lattice_from_alignment:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  le_round_full_alignment C original fn s0 H /\
  DISJOINT H (set (fn_all_vars original)) /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) ==>
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space (load_analyze ctx original) s0
Proof
  strip_tac >>
  `le_frozen_lattice_sound C original original (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
     ctx.lctx_addr_space (load_analyze ctx original) s0` by
    metis_tac[le_frozen_unrooted_lattice_sound_initial] >>
  match_mp_tac (BETA_RULE (Q.INST [`G` |-> `H`, `os0` |-> `s0`,
    `paired` |-> `le_round_history_pair original fn H`,
    `osites` |-> `\_ s aid. FLOOKUP s.vs_allocas aid`,
    `odemanded` |-> `\_ _ _. T`]
    (INST_TYPE [``:'a`` |-> ``:num``] le_frozen_lattice_sound_aligned))) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[le_padded_control_normalized]
  >- simp[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  qpat_assum `le_round_full_alignment C original fn s0 H` drule >> strip_tac >>
  `os.vs_current_bb = s.vs_current_bb /\ padded_exec_equiv H os s` by
    metis_tac[le_padded_control_normalized] >>
  `os.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  qexistsl [`oes`, `oi`, `os`, `tb`, `bb`] >> simp[] >> decide_tac
QED

Theorem le_frozen_rooted_lattice_from_alignment:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  fn_entry_state original s0 /\
  le_round_alignment C original fn s0 H /\ le_round_preserves_allocations original fn /\
  DISJOINT H (set (fn_all_vars original)) /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  (!k key. demand_at k key ==> le_original_visits_nonexempt C original s0 k) /\
  le_frozen_lattice_sound C original original (le_occ_site ctx.lctx_dfg original)
    (\h _. demand_at (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space (load_analyze ctx original) s0 ==>
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. demand_at (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space (load_analyze ctx original) s0
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE (Q.INST [`G` |-> `H`, `os0` |-> `s0`,
    `paired` |-> `le_round_history_pair original fn H`,
    `osites` |-> `le_occ_site ctx.lctx_dfg original`,
    `odemanded` |-> `\h _. demand_at (LENGTH (le_occ_visits h))`]
    (INST_TYPE [``:'a`` |-> ``:num``] le_frozen_lattice_sound_aligned))) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- fs[o1PassLiftTheory.fn_entry_state_def]
  >- simp[le_padded_control_normalized]
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- metis_tac[le_round_occ_site_agree] >>
      drule le_round_occ_visits_length >> simp[]) >>
  rpt gen_tac >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `original` |-> `original`,
    `fn` |-> `fn`, `s0` |-> `s0`, `G` |-> `H`, `es` |-> `es`, `i` |-> `i`, `s` |-> `s`,
    `demanded` |-> `\h _ key. demand_at (LENGTH (le_occ_visits h)) key`]
    (INST_TYPE [``:'a`` |-> ``:load_key``] le_round_alignment_demanded))) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  strip_tac >>
  `os.vs_current_bb = s.vs_current_bb /\ padded_exec_equiv H os s` by
    metis_tac[le_padded_control_normalized] >>
  `os.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  qexistsl [`oes`, `oi`, `os`, `tb`, `bb`] >> simp[] >> decide_tac
QED

Theorem le_round_run_on_original_prefix:
  wf_function original /\ wf_function fn /\ wf_function out /\ fn_entry_state original s0 /\
  le_round_alignment C original fn s0 H /\
  (!h t v. captures h t /\ (!x. lookup_var x v = lookup_var x t) ==> captures h v) /\
  le_round_entry_relation C fn out s0 G captures /\ captures [] t0 /\
  le_padded_control G (s0 with vs_inst_idx := 0) (t0 with vs_inst_idx := 0) /\
  (!es i s j t k bb tb oes oi os.
    le_occ_prefix C fn s0 es i s /\ le_round_position fn out G s t /\
    captures es t /\ active_inst out j t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
    le_occ_prefix C original s0 oes oi os /\ EVERY (le_occ_nonexempt original) oes /\
    LIST_REL (le_round_history_pair original fn H) oes es /\
    le_round_position original fn H os s ==>
    if mem_check_exempt original oi os then
      (?e. exec_block k C bb s = Error e) \/
      (?reason u v. exec_block k C bb s = Abort reason u /\
        exec_block k C tb t = Abort reason v /\ padded_exec_equiv UNIV u v)
    else
      (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
      lift_result
        (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
        (padded_exec_equiv G) (padded_exec_equiv UNIV)
        (step_inst k C i s) (step_inst k C j t) /\
      !u v. step_inst k C i s = OK u /\ step_inst k C j t = OK v ==>
        captures (es ++ [StepOcc bb s.vs_inst_idx k s u]) v) ==>
  (?e. run_blocks fuel C fn s0 = Error e) \/
  lift_result (le_padded_control G) (padded_exec_equiv G) (padded_exec_equiv UNIV)
    (run_blocks fuel C fn s0) (run_blocks fuel C out t0)
Proof
  strip_tac >>
  qabbrev_tac `kept = \h t. captures h t /\
    le_original_visits_nonexempt C original s0 (LENGTH (le_occ_visits h))` >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `out` |-> `out`, `s0` |-> `s0`,
    `G` |-> `G`, `abort_rel` |-> `padded_exec_equiv UNIV`, `captures` |-> `kept`] le_round_run) >>
  impl_tac >- suspend "driver" >>
  disch_then (qspecl_then [`fuel`, `s0`, `t0`] mp_tac) >>
  impl_tac >- suspend "initial" >>
  simp[]
QED

Resume le_round_run_on_original_prefix[driver]:
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (simp[Abbr `kept`] >> metis_tac[]) >>
  conj_tac >- suspend "step" >>
  SIMP_TAC bool_ss [Abbr `kept`] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `le_round_entry_relation C fn out s0 G captures`
    (qspecl_then [`es`, `u`, `v`, `bb`, `p`, `i`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`tb`, `q`, `j`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl [`tb`, `q`, `j`] >>
  ASM_SIMP_TAC bool_ss [le_occ_visits_append, le_occ_visits_def, APPEND_NIL]
QED

Resume le_round_run_on_original_prefix[step]:
  SIMP_TAC bool_ss [Abbr `kept`] >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`C` |-> `C`, `original` |-> `original`, `fn` |-> `fn`,
    `s0` |-> `s0`, `G` |-> `H`, `es` |-> `es`, `i` |-> `i`, `s` |-> `s`]
    le_round_alignment_at_count) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[] >> first_assum ACCEPT_TAC]) >>
  disch_then (qx_choosel_then [`oes`, `oi`, `os`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `!es i s j t k bb tb oes oi os. _`
    (qspecl_then [`es`, `i`, `s`, `j`, `t`, `k`, `bb`, `tb`, `oes`, `oi`, `os`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  Cases_on `mem_check_exempt original oi os`
  >- (simp[] >> disch_then (DISJ_CASES_THEN assume_tac)
      >- (disj1_tac >> first_assum ACCEPT_TAC) >>
      disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  disj2_tac >> disj2_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `LENGTH (le_occ_visits es) = LENGTH (le_occ_visits oes)` by
    metis_tac[le_round_occ_visits_length] >>
  simp[le_occ_visits_append, le_occ_visits_def] >>
  match_mp_tac (SIMP_RULE (srw_ss()) [ADD1] (Q.INST [`h` |-> `oes`, `i` |-> `oi`, `s` |-> `os`]
    le_original_prefix_next_visit_nonexempt)) >> simp[]
QED

Resume le_round_run_on_original_prefix[initial]:
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists `[]` >> SIMP_TAC bool_ss [Abbr `kept`, APPEND, le_occ_visits_def, LENGTH] >>
  conj_tac >- (simp[] >> qexistsl [`0`, `frame_visits [] (trace_function 0 C original s0)`] >> simp[]) >>
  rpt strip_tac >> match_mp_tac (cj 1 le_occ_prefix_rules) >> metis_tac[]
QED
Finalise le_round_run_on_original_prefix

Triviality le_round_enter_guarded:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\
  cfg_analyze fn = cfg_analyze original /\ fn_labels fn = fn_labels original /\
  fn_entry_label original = SOME s0.vs_current_bb /\ fn_entry_label fn = fn_entry_label original /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v) /\
  le_occ_prefix C fn s0 (h ++ [PhiOcc bb u p]) i
    (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
  le_configured_context visit /\ le_configured_context ctx /\ result = load_analyze ctx original /\
  le_frozen_lattice_sound C original fn sites demanded
    visit.lctx_addr_space result s0 /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
  le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\
  DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  le_latest_captures m visit (cfg_analyze original) result actions
    sites demanded h r /\
  eval_phis u bb.bb_instructions = OK p ==>
  ?q. eval_phis r tb.bb_instructions = OK q /\
  le_round_history_pair fn out G (PhiOcc bb u p) (PhiOcc tb r q) /\
  le_round_position fn out G (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
    (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) /\
  le_latest_captures m visit (cfg_analyze original) result actions
    sites demanded (h ++ [PhiOcc bb u p])
    (q with vs_inst_idx := phi_prefix_length tb.bb_instructions)
Proof
  strip_tac >>
  `u.vs_current_bb = r.vs_current_bb /\ u.vs_prev_bb = r.vs_prev_bb /\
    padded_exec_equiv G u r` by metis_tac[le_padded_control_normalized] >>
  `u.vs_labels = r.vs_labels` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `bb.bb_label = u.vs_current_bb` by metis_tac[lookup_block_label] >>
  `lookup_block bb.bb_label
      (FST (load_elim_one su visit (cfg_analyze original) result original fn)).fn_blocks = SOME tb` by
    metis_tac[] >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by metis_tac[] >>
  drule_all le_occ_prefix_actual_phis_captures_guarded >> strip_tac >>
  qexists `q` >> conj_tac >- first_assum ACCEPT_TAC >>
  `p.vs_current_bb = u.vs_current_bb /\ p.vs_prev_bb = u.vs_prev_bb` by
    (qpat_assum `eval_phis u _ = OK p` (fn th =>
       mp_tac (MATCH_MP eval_phis_only_updates_vs_vars th)) >>
     disch_then (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])) >>
       CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
  `fn_reachable fn bb.bb_label` by
    (irule le_occ_prefix_reachable >> simp[] >>
     qexistsl [`C`, `h ++ [PhiOcc bb u p]`, `i`, `p with vs_inst_idx := phi_prefix_length bb.bb_instructions`, `s0`] >>
     simp[] >> metis_tac[]) >>
  conj_tac >- metis_tac[le_round_phi_occ_pair] >>
  conj_tac
  >- (simp[le_padded_control_normalized, le_round_padded_indices] >>
      `lookup_block u.vs_current_bb
         (FST (load_elim_one su visit (cfg_analyze original) result original fn)).fn_blocks =
         SOME tb` by metis_tac[] >>
      drule_all le_round_phi_offset >> strip_tac >>
      qexistsl [`bb`, `tb`] >> simp[] >>
      rpt conj_tac
      >- metis_tac[] >- metis_tac[] >>
      decide_tac) >>
  irule le_latest_captures_lookup_transport >>
  qexists `q` >> simp[lookup_var_def]
QED

Triviality le_round_replacement_origin:
  collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su ctx g result original fn) /\
  lookup_block lbl original.fn_blocks = SOME ob /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl out.fn_blocks = SOME tb /\
  LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\ n < LENGTH ob.bb_instructions /\
  i = EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n) bb.bb_instructions /\
  j = EL (LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + n) tb.bb_instructions ==>
  ?live selected.
    set selected SUBSET set actions /\
    (!pa. MEM pa selected ==>
      ?v v'. compute_phi_action v (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) g result
        (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) i)
        lbl i = SOME (pa,v')) /\
    j = load_elim_inst (ctx with lctx_dfg := live) selected (df_at NONE result lbl n) i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\_ _ _. T`, `Q` |-> `\_ _ _. T`,
    `su` |-> `su`, `m` |-> `MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)`,
    `ctx` |-> `ctx`, `cfg` |-> `g`, `result` |-> `result`, `original` |-> `original`,
    `fn` |-> `fn`, `actions` |-> `actions`, `su'` |-> `su'`, `blocks` |-> `blocks`]
    le_collected_block_bodies_invariant)) >>
  impl_tac >- simp[] >>
  SIMP_TAC bool_ss [] >> strip_tac >>
  qabbrev_tac `origin_at = \b (k,inst) target. ?live selected.
    set selected SUBSET set actions /\
    (!pa. MEM pa selected ==>
      ?v v'. compute_phi_action v (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) g result
        (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space (normalize_operand live []) inst)
        b.bb_label inst = SOME (pa,v')) /\
    target = load_elim_inst (ctx with lctx_dfg := live) selected (df_at NONE result b.bb_label k) inst` >>
  mp_tac (Q.INST [`R` |-> `origin_at`, `ctx` |-> `ctx`, `g` |-> `g`, `result` |-> `result`,
    `su` |-> `su`, `original` |-> `original`, `fn` |-> `fn`, `actions` |-> `actions`,
    `su'` |-> `su'`, `blocks` |-> `blocks`, `lbl` |-> `lbl`, `bb` |-> `bb`, `orig` |-> `ob`,
    `cut` |-> `LENGTH bb.bb_instructions - LENGTH ob.bb_instructions`]
    le_round_visited_block_relation) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
     qpat_assum `Abbrev (origin_at = _)`
       (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     BETA_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `tb' = tb` by metis_tac[optionTheory.SOME_11] >>
  `origin_at bb (n,i) j` by
    (mp_tac (Q.INST [`R` |-> `origin_at (bb:basic_block)`, `source` |-> `bb.bb_instructions`,
      `original` |-> `ob.bb_instructions`, `target` |-> `tb.bb_instructions`,
      `prefix` |-> `phis_for_block actions lbl`, `tail` |-> `tail`, `n` |-> `n`,
      `cut` |-> `LENGTH bb.bb_instructions - LENGTH ob.bb_instructions`]
      (INST_TYPE [``:'a`` |-> ``:instruction``, ``:'b`` |-> ``:instruction``] le_visited_suffix_index)) >>
     impl_tac >- metis_tac[] >> strip_tac >>
     qpat_assum `i = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     qpat_assum `j = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     ASM_REWRITE_TAC [arithmeticTheory.ADD_COMM]) >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  qpat_assum `Abbrev (origin_at = _)` (fn def =>
    qpat_assum `origin_at bb (n,i) j` (mp_tac o BETA_RULE o REWRITE_RULE
      [REWRITE_RULE [markerTheory.Abbrev_def] def, pairTheory.UNCURRY])) >>
  qpat_assum `bb.bb_label = lbl` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  SIMP_TAC bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND]
QED

Triviality le_round_replacement_operand_available:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\
  fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
  fn_entry_label fn = fn_entry_label original /\ fn_entry_label original = SOME s0.vs_current_bb /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\ result = load_analyze ctx original /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  os.vs_current_bb = s.vs_current_bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME ob /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb out.fn_blocks = SOME tb /\
  LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
  os.vs_inst_idx < LENGTH ob.bb_instructions /\
  i = EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + os.vs_inst_idx) bb.bb_instructions /\
  j = EL (LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + os.vs_inst_idx) tb.bb_instructions /\
  le_latest_captures m ctx (cfg_analyze original) result actions sites demanded es t /\
  padded_exec_equiv H os s /\ padded_exec_equiv G s t /\
  DISJOINT (H UNION G) (set (fn_all_vars original)) /\
  j <> i /\ j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
  ?w. eval_operand op t = SOME w
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`,
    `lbl` |-> `s.vs_current_bb`, `n` |-> `os.vs_inst_idx`] le_round_replacement_origin) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (qx_choosel_then [`live`, `selected`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `visit = _` (fn th =>
    qpat_assum `j = load_elim_inst _ _ _ _`
      (assume_tac o SIMP_RULE (srw_ss()) [th])) >>
  qabbrev_tac `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` >>
  mp_tac (Q.INST [`ll` |-> `df_at NONE result s.vs_current_bb os.vs_inst_idx`]
    le_visited_inst_changed) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `key`], metis_tac[]]) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`addr`, `v`, `src`] (map_every assume_tac o CONJUNCTS))
    strip_assume_tac) >|
    [ALL_TAC, qpat_assum `j = mk_nop_inst i` (fn th =>
      qpat_assum `j.inst_opcode = ASSIGN` (mp_tac o REWRITE_RULE [th])) >>
      simp[passSharedDefsTheory.mk_nop_inst_def]] >>
  `op = src` by
    (qpat_assum `j = mk_assign_inst i _` (fn th =>
       qpat_assum `j.inst_operands = [op]` (mp_tac o REWRITE_RULE [th])) >>
     simp[passSharedDefsTheory.mk_assign_inst_def]) >>
  qpat_x_assum `op = src` SUBST_ALL_TAC >>
  qpat_assum `visit = _` (fn th =>
    qpat_assum `!pa. MEM pa selected ==> _` (assume_tac o SIMP_RULE (srw_ss()) [th])) >>
  qpat_x_assum `FLOOKUP _ key = SOME [src] \/ _` (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (match_mp_tac (Q.INST [`G` |-> `H UNION G`, `h` |-> `oes`,
        `i` |-> `oi`, `s` |-> `os`, `op` |-> `src`, `fn` |-> `original`,
        `ctx` |-> `ctx`, `key` |-> `key`] le_frozen_singleton_operand_available) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      metis_tac[padded_exec_equiv_trans, le_padded_exec_widen, SUBSET_UNION]) >>
  `fn_entry_label fn = SOME s0.vs_current_bb /\
    actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)` by
    simp[] >>
  qpat_assum `Abbrev (key = _)` (fn key_eq =>
    qpat_assum `m = MAX _ _` (fn m_eq =>
      qpat_assum `!pa. MEM pa selected ==> ?v v'. compute_phi_action v (MAX _ _) _ _
          (load_get_read_key live ctx.lctx_bp _ _ _) _ _ = _`
        (assume_tac o PURE_ONCE_REWRITE_RULE
          [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] key_eq), GSYM m_eq]))) >>
  mp_tac (Q.INST [`out` |-> `phi_out`, `key` |-> `key`] le_frozen_selected_capture) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  metis_tac[]
QED

Triviality le_round_position_indices:
  le_round_position original fn H os s /\ le_round_position fn out G s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  (!ob b. MEM ob original.fn_blocks /\ MEM b fn.fn_blocks /\ ob.bb_label = b.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH b.bb_instructions) ==>
  ?ob. lookup_block s.vs_current_bb original.fn_blocks = SOME ob /\
    os.vs_current_bb = s.vs_current_bb /\ s.vs_current_bb = t.vs_current_bb /\
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + os.vs_inst_idx /\
    t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions
Proof
  strip_tac >>
  `os.vs_current_bb = s.vs_current_bb /\ s.vs_current_bb = t.vs_current_bb` by
    metis_tac[le_padded_control_normalized] >>
  rename1 `lookup_block os.vs_current_bb original.fn_blocks = SOME ob` >>
  qexists `ob` >>
  `MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  simp[] >>
  `s.vs_inst_idx + LENGTH ob.bb_instructions = os.vs_inst_idx + LENGTH bb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  `t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  conj_tac >- metis_tac[] >> decide_tac
QED

Triviality le_frozen_round_position_step_at:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  EVERY (le_occ_nonexempt original) oes /\ ~mem_check_exempt original oi os /\
  LIST_REL (le_round_history_pair original fn H) oes es /\
  le_round_position original fn H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  le_round_position fn out G s t /\
  active_inst out j t /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))) es t /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!ob b. MEM ob original.fn_blocks /\ MEM b fn.fn_blocks /\ ob.bb_label = b.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH b.bb_instructions` by metis_tac[] >>
  drule_all le_round_position_indices >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`orig` |-> `ob`] le_frozen_round_active_step_at)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then ACCEPT_TAC
QED

Triviality le_round_exempt_step_at:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ wf_function out /\
  fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
  fn_entry_label fn = fn_entry_label original /\ fn_entry_label original = SOME s0.vs_current_bb /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\ result = load_analyze ctx original /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_occ_prefix C original s0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  le_round_position original fn H os s /\ le_round_position fn out G s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
  active_inst out j t /\
  (!ob b. MEM ob original.fn_blocks /\ MEM b fn.fn_blocks /\ ob.bb_label = b.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH b.bb_instructions) /\
  le_latest_captures m ctx (cfg_analyze original) result actions sites demanded es t /\
  DISJOINT H (set (fn_all_vars original)) /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  le_round_body_rewrites original fn /\ le_round_body_rewrites original out /\
  mem_check_exempt original oi os /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  (?e. exec_block fuel C bb s = Error e) \/
  ?reason u v. exec_block fuel C bb s = Abort reason u /\
    exec_block fuel C tb t = Abort reason v /\ padded_exec_equiv UNIV u v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_round_position_indices >>
  disch_then (qx_choose_then `ob` (map_every assume_tac o CONJUNCTS)) >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[le_round_block_length] >>
  `active_inst original oi os /\ active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
    get_instruction tb t.vs_inst_idx = SOME j /\
    get_instruction ob os.vs_inst_idx = SOME oi` by metis_tac[le_round_active_fetch] >>
  Cases_on `?op. i = mk_assign_inst oi op /\ eval_operand op s = NONE`
  >- suspend "error" >>
  `!op. get_instruction bb s.vs_inst_idx = SOME (mk_assign_inst oi op) ==>
    ?w. eval_operand op s = SOME w` by metis_tac[optionTheory.option_nchotomy, optionTheory.SOME_11] >>
  `!op. get_instruction tb t.vs_inst_idx = SOME (mk_assign_inst oi op) ==>
    ?w. eval_operand op t = SOME w` by suspend "operand" >>
  `le_round_position original out (H UNION G) os t` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`, `s` |-> `s`] le_round_position_trans) >>
     (conj_tac >> conj_tac) >> TRY (first_assum ACCEPT_TAC) >>
     FIRST [qexistsl [`ob`, `bb`] >> rpt conj_tac >> metis_tac[],
            qexistsl [`bb`, `tb`] >> rpt conj_tac >> first_assum ACCEPT_TAC]) >>
  mp_tac (Q.INST [`target_fresh` |-> `H UNION G`, `bb` |-> `bb`,
    `tb` |-> `tb`, `ob` |-> `ob`, `os` |-> `os`, `oi` |-> `oi`,
    `H` |-> `H`, `original` |-> `original`, `fn` |-> `fn`, `out` |-> `out`,
    `s` |-> `s`, `t` |-> `t`, `fuel` |-> `fuel`, `C` |-> `C`]
    le_round_exempt_position_abort) >>
  impl_tac >-
    (`LENGTH ob.bb_instructions <= LENGTH tb.bb_instructions` by decide_tac >>
     `DISJOINT (H UNION (H UNION G)) (set (fn_all_vars original))` by
       (fs[DISJOINT_UNION] >> metis_tac[DISJOINT_SYM]) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then ACCEPT_TAC
QED

Resume le_round_exempt_step_at[error]:
  pop_assum strip_assume_tac >>
  disj1_tac >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` (fn fetch =>
    PURE_ONCE_REWRITE_TAC [exec_block_def] >> PURE_ONCE_REWRITE_TAC [fetch]) >>
  qpat_assum `i = mk_assign_inst oi op` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  SIMP_TAC (srw_ss()) [Once step_inst_def, step_inst_base_opcode_eqs,
    passSharedDefsTheory.mk_assign_inst_def] >>
  Cases_on `oi.inst_outputs` >> simp[] >>
  rename1 `oi.inst_outputs = v::rest` >> Cases_on `rest` >> simp[]
QED

Resume le_round_exempt_step_at[operand]:
  gen_tac >> strip_tac >>
  `j = mk_assign_inst oi op` by metis_tac[optionTheory.SOME_11] >>
  `padded_exec_equiv H os s /\ padded_exec_equiv G s t` by
    metis_tac[le_padded_control_normalized] >>
  Cases_on `j = i`
  >- (`?w. eval_operand op s = SOME w` by metis_tac[] >>
      `eval_operand op s = eval_operand op t` by suspend "same_operand" >>
      metis_tac[]) >>
  `j.inst_opcode = ASSIGN /\ j.inst_operands = [op]` by
    (qpat_assum `j = mk_assign_inst oi op` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[passSharedDefsTheory.mk_assign_inst_def]) >>
  `DISJOINT (H UNION G) (set (fn_all_vars original))` by
    (fs[DISJOINT_UNION] >> metis_tac[DISJOINT_SYM]) >>
  `os.vs_inst_idx < LENGTH ob.bb_instructions /\
    i = EL s.vs_inst_idx bb.bb_instructions /\ j = EL t.vs_inst_idx tb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `t.vs_inst_idx = LENGTH tb.bb_instructions - LENGTH ob.bb_instructions + os.vs_inst_idx` by
    decide_tac >>
  mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s0`, `oes` |-> `oes`, `oi` |-> `oi`,
    `os` |-> `os`, `es` |-> `es`, `i` |-> `i`, `j` |-> `j`, `s` |-> `s`, `t` |-> `t`,
    `ctx` |-> `ctx`, `visit` |-> `visit`, `ob` |-> `ob`, `bb` |-> `bb`, `tb` |-> `tb`,
    `op` |-> `op`] le_round_replacement_operand_available) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then ACCEPT_TAC
QED

Resume le_round_exempt_step_at[same_operand]:
  match_mp_tac (Q.INST [`V` |-> `G`] le_padded_operand_agreement) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  `i = mk_assign_inst oi (Var v)` by metis_tac[] >>
  `MEM (Var v) i.inst_operands` by
    (qpat_assum `i = mk_assign_inst oi (Var v)` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[passSharedDefsTheory.mk_assign_inst_def]) >>
  `MEM i bb.bb_instructions` by
    (qpat_assum `get_instruction bb s.vs_inst_idx = SOME i` mp_tac >>
     SIMP_TAC (srw_ss()) [get_instruction_def, AllCaseEqs()] >>
     metis_tac[EL_MEM]) >>
  `MEM v (fn_all_vars fn)` by metis_tac[lookup_block_MEM, inst_operand_var_in_fn_all_vars] >>
  `v IN set (fn_all_vars fn)` by simp[] >>
  `v NOTIN G` by metis_tac[IN_DISJOINT, IN_UNION] >>
  metis_tac[padded_exec_equiv_def]
QED
Finalise le_round_exempt_step_at[local]

Triviality le_round_step_abort_widen:
  lift_result R (padded_exec_equiv G) (padded_exec_equiv G) r t ==>
  lift_result R (padded_exec_equiv G) (padded_exec_equiv UNIV) r t
Proof
  Cases_on `r` >> Cases_on `t` >> simp[lift_result_def] >>
  metis_tac[le_padded_exec_widen, SUBSET_UNIV]
QED

Theorem le_frozen_rooted_round:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\ wf_function out /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_round_body_rewrites original fn /\ le_round_preserves_allocations original fn /\
  le_round_alignment C original fn s0 H /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  DISJOINT H (set (fn_all_vars original)) /\
  le_round_body_rewrites original out /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v) /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  result = load_analyze ctx original /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst) /\
  collect_phi_actions su m visit (cfg_analyze original) result original fn = (actions,su',blocks) /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space result s0 /\
  le_round_name_bound original fn su /\
  DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn)) /\
  (!pa. MEM pa actions ==> pa.pa_phi_out IN G) /\
  ~s0.vs_call_ctx.cc_static /\
  (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> MEMTOP) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  le_round_alignment C original out s0 (H UNION G) /\
  ((?e. run_blocks fuel C fn s0 = Error e) \/
    lift_result (le_padded_control G) (padded_exec_equiv G) (padded_exec_equiv UNIV)
      (run_blocks fuel C fn s0) (run_blocks fuel C out s0))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_entry_label original = SOME s0.vs_current_bb /\ fn_entry_label fn = SOME s0.vs_current_bb` by
    fs[o1PassLiftTheory.fn_entry_state_def] >>
  `le_configured_context visit /\ visit.lctx_addr_space = ctx.lctx_addr_space` by
    fs[le_configured_context_def] >>
  `actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)` by simp[] >>
  `DISJOINT G (set (fn_all_vars original)) /\ DISJOINT G (set (fn_all_vars fn))` by
    metis_tac[DISJOINT_SUBSET, SUBSET_UNION] >>
  `!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `!bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[wf_lookup_block, le_round_block_length] >>
  qabbrev_tac `captures = le_latest_captures m ctx (cfg_analyze original) result actions
    (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))` >>
  `captures [] s0` by simp[Abbr `captures`, le_latest_captures_empty] >>
  `!h t v. captures h t /\ (!x. lookup_var x v = lookup_var x t) ==> captures h v` by
    (SIMP_TAC bool_ss [Abbr `captures`] >> metis_tac[le_latest_captures_lookup_transport]) >>
  `le_padded_control G (s0 with vs_inst_idx := 0) (s0 with vs_inst_idx := 0)` by
    simp[le_padded_control_def, padded_exec_equiv_refl] >>
  `le_round_entry_relation C fn out s0 G captures` by suspend "entry" >>
  `!es i s j t fuel bb tb oes oi os.
    le_occ_prefix C fn s0 es i s /\ le_round_position fn out G s t /\
    captures es t /\ active_inst out j t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb out.fn_blocks = SOME tb /\
    le_occ_prefix C original s0 oes oi os /\ EVERY (le_occ_nonexempt original) oes /\
    LIST_REL (le_round_history_pair original fn H) oes es /\
    le_round_position original fn H os s ==>
    if mem_check_exempt original oi os then
      (?e. exec_block fuel C bb s = Error e) \/
      (?reason u v. exec_block fuel C bb s = Abort reason u /\
        exec_block fuel C tb t = Abort reason v /\ padded_exec_equiv UNIV u v)
    else
      (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
      lift_result
        (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
        (padded_exec_equiv G) (padded_exec_equiv UNIV)
        (step_inst fuel C i s) (step_inst fuel C j t) /\
      !u v. step_inst fuel C i s = OK u /\ step_inst fuel C j t = OK v ==>
        captures (es ++ [StepOcc bb s.vs_inst_idx fuel s u]) v` by suspend "step" >>
  conj_tac >- suspend "history" >>
  mp_tac (Q.INST [`t0` |-> `s0`] le_round_run_on_original_prefix) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Resume le_frozen_rooted_round[entry]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `u.vs_current_bb = v.vs_current_bb` by metis_tac[le_padded_control_normalized] >>
  `fn_labels out = fn_labels fn` by metis_tac[le_round_labels] >>
  `?tb. lookup_block v.vs_current_bb out.fn_blocks = SOME tb` by
    metis_tac[le_round_current_label_lookup, lookup_block_MEM, lookup_block_label] >>
  mp_tac (Q.INST [`h` |-> `es`, `r` |-> `v`, `u` |-> `u`, `p` |-> `p`,
    `bb` |-> `bb`, `tb` |-> `tb`, `ctx` |-> `ctx`, `visit` |-> `visit`, `i` |-> `i`,
    `sites` |-> `le_occ_site ctx.lctx_dfg fn`,
    `demanded` |-> `\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))`]
    (INST_TYPE [``:'a`` |-> ``:num``] le_round_enter_guarded)) >>
  impl_tac >- suspend "entry_premises" >>
  disch_then (qx_choose_then `q` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `s = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `t = q with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  `s.vs_current_bb = u.vs_current_bb /\ t.vs_current_bb = v.vs_current_bb` by
    (SIMP_TAC (srw_ss()) [Abbr `s`, Abbr `t`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, optionTheory.SOME_11] >>
  `s.vs_inst_idx + LENGTH tb.bb_instructions = t.vs_inst_idx + LENGTH bb.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  `t.vs_inst_idx < LENGTH tb.bb_instructions` by decide_tac >>
  `active_inst out (EL t.vs_inst_idx tb.bb_instructions) t` by
    metis_tac[le_round_active_fetch, get_instruction_def] >>
  qexistsl [`tb`, `q`, `EL t.vs_inst_idx tb.bb_instructions`] >>
  qpat_assum `Abbrev (s = _)` (fn s_eq =>
    qpat_assum `Abbrev (t = _)` (fn t_eq =>
      PURE_ONCE_REWRITE_TAC (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) [s_eq,t_eq]))) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (captures = _)`
    (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  qpat_assum `le_latest_captures m visit _ _ _ _ _ (es ++ [PhiOcc bb u p]) t` mp_tac >>
  qpat_assum `visit.lctx_addr_space = ctx.lctx_addr_space` (fn th =>
    SIMP_TAC bool_ss [le_latest_captures_def, th])
QED

Resume le_frozen_rooted_round[entry_premises]:
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `visit.lctx_addr_space = ctx.lctx_addr_space` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (captures = _)` (fn def =>
    qpat_assum `captures es v` (mp_tac o PURE_ONCE_REWRITE_RULE
      [REWRITE_RULE [markerTheory.Abbrev_def] def])) >>
  qpat_assum `visit.lctx_addr_space = ctx.lctx_addr_space` (fn th =>
    SIMP_TAC bool_ss [le_latest_captures_def, th])
QED

Resume le_frozen_rooted_round[step]:
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `mem_check_exempt original oi os` >>
  ASM_REWRITE_TAC []
  >- suspend "exempt" >>
  mp_tac (Q.INST [`C` |-> `C`, `fn` |-> `fn`, `original` |-> `original`, `out` |-> `out`,
    `s0` |-> `s0`, `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`, `es` |-> `es`,
    `i` |-> `i`, `s` |-> `s`, `j` |-> `j`, `t` |-> `t`, `bb` |-> `bb`, `tb` |-> `tb`,
    `H` |-> `H`, `G` |-> `G`, `fuel` |-> `fuel`]
    le_frozen_round_position_step_at) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (match_mp_tac le_round_step_abort_widen >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup, lookup_block_MEM,
      EL_MEM, optionTheory.SOME_11] >>
  SIMP_TAC bool_ss [Abbr `captures`] >>
  mp_tac (Q.INST [`G` |-> `G`, `fn` |-> `fn`, `run_ctx` |-> `C`, `fuel` |-> `fuel`,
    `t` |-> `t`, `target` |-> `j`, `inst` |-> `i`, `bb` |-> `bb`,
    `n` |-> `s.vs_inst_idx`, `source_fuel` |-> `fuel`, `u` |-> `s`, `h` |-> `es`,
    `p` |-> `u`, `t'` |-> `v`, `cfg` |-> `cfg_analyze original`,
    `sites` |-> `le_occ_site ctx.lctx_dfg fn`,
    `demanded` |-> `\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))`]
    (INST_TYPE [``:'a`` |-> ``:num``] le_latest_captures_transformed_step)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  SIMP_TAC bool_ss []
QED

Resume le_frozen_rooted_round[exempt]:
  mp_tac (Q.INST [`sites` |-> `le_occ_site ctx.lctx_dfg fn`,
    `demanded` |-> `\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))`,
    `C` |-> `C`, `fn` |-> `fn`, `original` |-> `original`, `out` |-> `out`,
    `s0` |-> `s0`, `oes` |-> `oes`, `oi` |-> `oi`, `os` |-> `os`, `es` |-> `es`,
    `i` |-> `i`, `s` |-> `s`, `j` |-> `j`, `t` |-> `t`, `bb` |-> `bb`, `tb` |-> `tb`,
    `H` |-> `H`, `G` |-> `G`, `fuel` |-> `fuel`]
    (INST_TYPE [``:'a`` |-> ``:num``] le_round_exempt_step_at)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[markerTheory.Abbrev_def]]) >>
  disch_then ACCEPT_TAC
QED

Resume le_frozen_rooted_round[history]:
  match_mp_tac (Q.INST [`fn` |-> `fn`, `G` |-> `G`] le_round_alignment_from_history) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`t0` |-> `s0`] le_round_history_on_original_prefix) >>
  impl_tac >- suspend "history_step" >>
  disch_then (fn th => rpt gen_tac >> disch_then
    (DISJ_CASES_THEN2 (qx_choosel_then [`es`, `i`, `s`] (map_every assume_tac o CONJUNCTS))
      (fn cut => disj2_tac >> ACCEPT_TAC cut) o MATCH_MP th)) >>
  disj1_tac >> qexistsl [`es`, `i`, `s`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume le_frozen_rooted_round[history_step]:
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  first_x_assum (qspecl_then [`es`, `i`, `s`, `j`, `t`, `k`, `bb`, `tb`, `oes`, `oi`, `os`]
    mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC [] >>
  Cases_on `step_inst k C i s` >> fs[lift_result_def] >> metis_tac[]
QED
Finalise le_frozen_rooted_round

Theorem le_frozen_trace_lattice:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s0 /\ le_sites_ok C original s0 /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  le_round_alignment C original fn s0 H /\ le_round_preserves_allocations original fn /\
  DISJOINT H (set (fn_all_vars original)) /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) ==>
  le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
    (\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h)))
    ctx.lctx_addr_space (load_analyze ctx original) s0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`demand_at` |-> `le_trace_key_demand C original s0 ctx`]
    le_frozen_rooted_lattice_from_alignment)) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (rpt gen_tac >> strip_tac >>
         qexistsl [`fuel`, `vs`] >>
         conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- decide_tac >>
         rpt strip_tac >>
         rename1 `j < k` >>
         qpat_assum `!j. j < k ==> ~visit_exempt (EL j vs)` (qspec_then `j` mp_tac) >>
         qpat_assum `EL j vs = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
         PURE_REWRITE_TAC [o2FmpLoweringHandoffDefsTheory.visit_exempt_def] >>
         metis_tac[]) >>
     mp_tac (BETA_RULE (Q.INST [`demand_at` |-> `le_trace_key_demand C original s0 ctx`,
       `demanded` |->
         `\h _. le_trace_key_demand C original s0 ctx (LENGTH (le_occ_visits h))`,
       `sites` |-> `le_occ_site ctx.lctx_dfg original`] le_frozen_lattice_sound_initial)) >>
     impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC, simp[]]) >>
     disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
