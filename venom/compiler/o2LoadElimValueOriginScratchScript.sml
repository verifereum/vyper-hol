Theory o2LoadElimValueOriginScratch
Ancestors
  ptrStaticDiscipline
  o2PositionAlignmentScratch
  loadElimDefs loadElimTransferProvenance loadElimRoundNames
  loadElimConvergence loadElimLatticeSoundHelpers
  loadElimKeyShapeInvariant o2PtrRow o1ContractMakeSsaPtrOk
  lowerDloadPtrClosure o1LowerDloadClosure[qualified]
  ptrDiscipline memLocDefs pointerConfinedDefs pointerConfinedProps
  allocaRemapSSA cfgTransform venomFnInstsProofs pred_set
  loadElimRoundComposition loadElimActionFreshness loadElimOriginHelpers
  loadElimPhiCapture loadElimStaticPointClosure loadElimStaticPhiClosure
  loadElimRoundStructure loadElimRoundUniqueness loadElimRoundWf
  passSharedDefs venomExecProofs rich_list indexedLists
  dfgDefs cfgDefs basePtrDefs
  dfAnalyzeDefs venomInst venomWf finite_map list

Overload "le_origin_supported"[local] = ``
  \ctx fn ll. !k ops v.
    FLOOKUP (unwrap_load_lattice ll) k = SOME ops /\ MEM v ops ==>
    ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k v``

Theorem le_origin_supported_transfer[local]:
  MEM i (fn_insts fn) /\ le_origin_supported ctx fn ll ==>
  le_origin_supported ctx fn (load_transfer ctx i ll)
Proof
  simp[] >> rpt strip_tac >> drule le_transfer_lookup_origin >>
  strip_tac >> gvs[] >> metis_tac[MEM]
QED

Theorem le_origin_supported_join[local]:
  le_origin_supported ctx fn a /\ le_origin_supported ctx fn b ==>
  le_origin_supported ctx fn (load_join a b)
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[load_join_def, unwrap_load_lattice_def] >>
  rpt strip_tac >> drule load_join_raw_lookup >> strip_tac >>
  gvs[] >> metis_tac[mem_operand_list_union]
QED

Theorem le_origin_invariant_premises[local]:
  le_origin_supported ctx fn NONE /\ le_origin_supported ctx fn (SOME FEMPTY) /\
  (!a b. le_origin_supported ctx fn a /\ le_origin_supported ctx fn b ==>
    le_origin_supported ctx fn (load_join a b)) /\
  (!i ll. MEM i (fn_insts fn) /\ le_origin_supported ctx fn ll ==>
    le_origin_supported ctx fn (load_transfer ctx i ll))
Proof
  conj_tac >- simp[unwrap_load_lattice_def] >>
  conj_tac >- simp[unwrap_load_lattice_def] >>
  conj_tac
  >- (rpt gen_tac >> MATCH_ACCEPT_TAC le_origin_supported_join) >>
  rpt gen_tac >> MATCH_ACCEPT_TAC le_origin_supported_transfer
QED

Theorem le_analysis_value_origin:
  wf_function fn ==>
  (!lbl bb n k ops v. lookup_block lbl fn.fn_blocks = SOME bb /\
     n <= LENGTH bb.bb_instructions /\
     FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME ops /\
     MEM (Var v) ops ==> ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k (Var v)) /\
  (!lbl k ops v.
     FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) lbl)) k = SOME ops /\
     MEM (Var v) ops ==> ?i. MEM i (fn_insts fn) /\ le_transfer_generates ctx i k (Var v))
Proof
  strip_tac >> conj_tac
  >- (qx_genl_tac [`lbl`, `bb`, `n`, `k`, `ops`, `v`] >> strip_tac >>
      mp_tac (Q.INST [`P` |-> `le_origin_supported ctx fn`, `fn` |-> `fn`,
        `ctx` |-> `ctx`, `lbl` |-> `lbl`, `bb` |-> `bb`, `n` |-> `n`]
        le_analyze_all_point_invariant) >>
      impl_tac >- (simp[] >> ACCEPT_TAC le_origin_invariant_premises) >>
      BETA_TAC >> disch_then (qspecl_then [`k`, `ops`, `Var v`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`accepts` |-> `le_origin_supported ctx fn`, `fn` |-> `fn`,
    `ctx` |-> `ctx`] le_analyze_invariant) >>
  impl_tac >- (simp[] >> ACCEPT_TAC le_origin_invariant_premises) >>
  BETA_TAC >> disch_then (assume_tac o CONJUNCT1) >> metis_tac[]
QED

Triviality le_configured_generation:
  le_configured_context ctx /\ le_transfer_generates ctx i k (Var x) ==>
  (MEM i.inst_opcode [MLOAD; SLOAD; TLOAD; CALLDATALOAD; DLOAD] /\
   i.inst_outputs = [x]) \/
  (MEM i.inst_opcode [MSTORE; SSTORE; TSTORE] /\
   ?a. i.inst_operands = [a; Var x])
Proof
  simp[le_configured_context_def, le_transfer_generates_def, MEM] >>
  strip_tac >>
  gvs[memory_config_def, storage_config_def, transient_config_def,
      calldataload_config_def, dload_config_def] >> metis_tac[]
QED

Triviality le_store_value_outside_pointer_row:
  o2_ptr_ok P fn /\ MEM i (fn_insts fn) /\
  MEM i.inst_opcode [MSTORE; SSTORE; TSTORE] /\
  i.inst_operands = [a; Var x] ==> x NOTIN fn_pv P fn
Proof
  strip_tac >> strip_tac >>
  `ptr_use_o2_ok P (fn_pv P fn) i` by
    (fs[o2_ptr_ok_def] >> res_tac >> gvs[]) >>
  `ptr_addr_only x i` by
    (fs[ptr_use_o2_ok_def, is_pointer_preserving_op_def] >> metis_tac[MEM]) >>
  Cases_on `a = Var x` >>
  gvs[ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def]
QED

Theorem le_generation_outside_window_pointers:
  o2_ptr_ok P fn /\ ssa_form fn /\
  MEM opening (fn_insts fn) /\ opening.inst_opcode = DALLOCA /\
  opening.inst_outputs = [v] /\
  MEM i (fn_insts fn) /\ le_configured_context ctx /\
  le_transfer_generates ctx i k (Var x) ==>
  x NOTIN pointer_derived_vars fn {v}
Proof
  strip_tac >>
  drule_all le_configured_generation >> strip_tac
  >- (strip_tac >>
      `~is_pointer_preserving_op i.inst_opcode` by
        gvs[is_pointer_preserving_op_def] >>
      `x = v` by
        (mp_tac (Q.INST [`roots` |-> `{v}`, `inst` |-> `i`, `v` |-> `x`]
          mssa_derived_definition) >> simp[]) >>
      `i = opening` by (irule ssa_unique_output >> metis_tac[MEM]) >>
      gvs[]) >>
  `inst_output opening = SOME v` by simp[inst_output_def] >>
  `v IN ptr_roots P fn` by (simp[ptr_roots_def] >> metis_tac[]) >>
  `pointer_derived_vars fn {v} SUBSET fn_pv P fn` by
    (simp[fn_pv_def] >> irule pointer_derived_vars_mono >>
     simp[mssa_ptr_roots_finite]) >>
  metis_tac[le_store_value_outside_pointer_row, SUBSET_DEF]
QED

Theorem le_window_pointers_in_source_names:
  MEM opening (fn_insts fn) /\ opening.inst_outputs = [v] ==>
  pointer_derived_vars fn {v} SUBSET set (cfgTransform$fn_all_vars fn)
Proof
  strip_tac >> simp[SUBSET_DEF] >> rpt strip_tac >>
  `?i. MEM i (fn_insts fn) /\ MEM x i.inst_outputs` by
    metis_tac[mssa_derived_producer, FINITE_SING, IN_SING, MEM] >>
  simp[cfgTransformTheory.fn_all_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block, MEM]
QED

Overload "le_no_window_read"[local] = ``
  \D i. !v. v IN D ==> ~MEM (Var v) i.inst_operands``

Overload "le_window_rewrite"[local] = ``
  \D i j. j.inst_outputs = i.inst_outputs /\
    (i = j \/
     MEM i.inst_opcode [MLOAD; SLOAD; TLOAD; CALLDATALOAD; DLOAD; MSTORE; SSTORE; TSTORE] /\
     MEM j.inst_opcode [ASSIGN; NOP] /\ le_no_window_read D j)``

Overload "le_clean_phi"[local] = ``
  \D i. i.inst_opcode = PHI /\ le_no_window_read D i /\
        !v. v IN D ==> ~MEM v i.inst_outputs``

(* Each round prepends PHIs and pairs the remaining instructions by index. *)
Overload "le_window_alignment" = ``
  \D fn out. !lbl bb tb.
    lookup_block lbl fn.fn_blocks = SOME bb /\ lookup_block lbl out.fn_blocks = SOME tb ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions /\
    (!n. n < LENGTH tb.bb_instructions - LENGTH bb.bb_instructions ==>
         le_clean_phi D (EL n tb.bb_instructions)) /\
    (!n. n < LENGTH bb.bb_instructions ==>
         le_window_rewrite D (EL n bb.bb_instructions)
           (EL (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) tb.bb_instructions))``

Triviality le_window_action:
  wf_function original /\ le_round_name_bound original fn su /\
  D SUBSET set (cfgTransform$fn_all_vars original) /\
  (!lbl k ops x. FLOOKUP (unwrap_load_lattice
     (df_boundary NONE (load_analyze snapshot original) lbl)) k = SOME ops /\
     MEM (Var x) ops ==> x NOTIN D) /\
  MEM pa (FST (collect_phi_actions su m ctx g (load_analyze snapshot original) original fn)) ==>
  pa.pa_phi_out NOTIN D /\ !v. v IN D ==> ~MEM (Var v) pa.pa_phi_ops
Proof
  strip_tac >> conj_tac
  >- (Cases_on `collect_phi_actions su m ctx g (load_analyze snapshot original)
       original fn` >> PairCases_on `r` >> drule le_collected_action_freshness >>
      gvs[le_round_name_bound_def, SUBSET_DEF, IN_DISJOINT, MEM_MAP] >> metis_tac[]) >>
  drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  fs[le_phi_pairs_var_member, EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!pv. MEM pv pairs ==> _` (qspec_then `(lbl,v)` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!l k ops x. _ ==> x NOTIN D` drule >>
  disch_then (qspec_then `v` mp_tac) >> simp[]
QED

Triviality le_window_rewrite_at:
  le_configured_context ctx /\ inst_wf i /\
  (!k ops x. FLOOKUP (unwrap_load_lattice ll) k = SOME ops /\ MEM (Var x) ops ==>
    x NOTIN D) /\
  (!pa. MEM pa selected ==> pa.pa_phi_out NOTIN D) /\
  j = load_elim_inst ctx selected ll i ==>
  le_window_rewrite D i j
Proof
  strip_tac >>
  `j.inst_outputs = i.inst_outputs` by metis_tac[le_configured_outputs_retained] >>
  Cases_on `j = i` >- simp[] >>
  mp_tac (Q.INST [`transformed` |-> `j`, `actions` |-> `selected`,
    `inst` |-> `i`] load_elim_inst_changed) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `j = load_elim_inst _ _ _ _` kall_tac >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def,
      mk_assign_inst_def, mk_nop_inst_def] >>
  metis_tac[phi_action_lookup_member, MEM]
QED

Triviality le_window_alignment_step:
  wf_function original /\ fn_labels fn = fn_labels original /\ fn_inst_wf fn /\
  le_round_name_bound original fn su /\ le_configured_context visit /\
  D SUBSET set (cfgTransform$fn_all_vars original) /\
  (!lbl b n k ops x. lookup_block lbl original.fn_blocks = SOME b /\
     n <= LENGTH b.bb_instructions /\
     FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze snapshot original) lbl n)) k =
       SOME ops /\ MEM (Var x) ops ==> x NOTIN D) /\
  (!lbl k ops x.
     FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze snapshot original) lbl)) k =
       SOME ops /\ MEM (Var x) ops ==> x NOTIN D) /\
  out = FST (load_elim_one su visit g (load_analyze snapshot original) original fn) ==>
  le_window_alignment D fn out
Proof
  strip_tac >> qx_genl_tac [`lbl`, `bb`, `tb`] >> strip_tac >>
  `?orig. lookup_block lbl original.fn_blocks = SOME orig` by
    metis_tac[le_round_current_label_lookup, lookup_block_label, lookup_block_MEM] >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `actions = FST (collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) visit g result original fn)` >>
  `!pa. MEM pa actions ==> pa.pa_phi_out NOTIN D /\
        !v. v IN D ==> ~MEM (Var v) pa.pa_phi_ops` by
    (rpt strip_tac >> fs[Abbr `actions`, Abbr `result`] >> metis_tac[le_window_action]) >>
  mp_tac (Q.INST [`su` |-> `su`, `ctx` |-> `visit`, `g` |-> `g`,
    `result` |-> `result`, `original` |-> `original`, `fn` |-> `fn`,
    `lbl` |-> `lbl`, `bb` |-> `bb`, `orig` |-> `orig`,
    `omitted` |-> `LENGTH bb.bb_instructions - LENGTH orig.bb_instructions`]
    le_round_visited_block_coordinates) >>
  simp[] >> strip_tac >>
  `tb' = tb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `tb' = tb` SUBST_ALL_TAC >>
  qpat_assum `Abbrev (actions = _)` (fn th =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  qabbrev_tac `cut = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions` >>
  qabbrev_tac `prefix = phis_for_block actions lbl` >>
  `LENGTH (TAKE cut bb.bb_instructions) = cut` by simp[Abbr `cut`, LENGTH_TAKE] >>
  `cut + LENGTH tail = LENGTH bb.bb_instructions` by
    (fs[LIST_REL_EL_EQN, Abbr `cut`] >> decide_tac) >>
  `LENGTH tb.bb_instructions = LENGTH prefix + LENGTH bb.bb_instructions` by
    (fs[LIST_REL_EL_EQN, LENGTH_TAKE, Abbr `cut`] >> decide_tac) >>
  `LENGTH tb.bb_instructions - LENGTH bb.bb_instructions = LENGTH prefix` by decide_tac >>
  conj_tac >- decide_tac >>
  qpat_assum `LENGTH tb.bb_instructions - LENGTH bb.bb_instructions = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  conj_tac
  >- (simp[EL_APPEND_EQN] >> rpt strip_tac >>
      `MEM (EL n prefix) (phis_for_block actions lbl)` by simp[Abbr `prefix`, EL_MEM] >>
      drule phis_for_block_member >> strip_tac >> gvs[] >> metis_tac[]) >>
  qx_gen_tac `n` >> strip_tac >>
  Cases_on `n < cut` >> simp[EL_APPEND_EQN, EL_TAKE] >>
  qpat_x_assum `LIST_REL _ _ tail` mp_tac >>
  simp[LIST_REL_EL_EQN, EL_MAPi, EL_DROP] >>
  disch_then (qspec_then `n - cut` mp_tac) >>
  impl_tac >- decide_tac >>
  `cut + (n - cut) = n` by decide_tac >> simp[] >> strip_tac >>
  irule (REWRITE_RULE [MEM] le_window_rewrite_at) >>
  conj_tac >- (fs[fn_inst_wf_def] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  qexistsl_tac [`visit with lctx_dfg := graph`, `df_at NONE result lbl (n - cut)`, `selected`] >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!l b t k ops x. _ ==> x NOTIN D`
        (qspecl_then [`lbl`, `orig`, `n - cut`, `k`, `ops`, `x`] mp_tac) >>
      simp[Abbr `cut`] >> decide_tac)
  >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  gvs[le_configured_context_def]
QED

Triviality le_window_rewrite_trans:
  le_window_rewrite D i j /\ le_window_rewrite D j k ==> le_window_rewrite D i k
Proof
  Cases_on `i = j` >- simp[] >>
  Cases_on `j = k` >- simp[] >>
  simp[] >> metis_tac[]
QED

Triviality le_window_alignment_trans:
  wf_function mid /\ fn_labels out = fn_labels mid /\
  le_window_alignment D fn mid /\ le_window_alignment D mid out ==>
  le_window_alignment D fn out
Proof
  strip_tac >> qx_genl_tac [`lbl`, `bb`, `tb`] >> strip_tac >>
  `?mb. lookup_block lbl mid.fn_blocks = SOME mb` by
    metis_tac[le_round_current_label_lookup, lookup_block_label, lookup_block_MEM] >>
  qpat_assum `le_window_alignment D fn mid` (qspecl_then [`lbl`, `bb`, `mb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `le_window_alignment D mid out` (qspecl_then [`lbl`, `mb`, `tb`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> conj_tac >- decide_tac >>
  qabbrev_tac `off = LENGTH tb.bb_instructions - LENGTH mb.bb_instructions` >>
  qabbrev_tac `prior = LENGTH mb.bb_instructions - LENGTH bb.bb_instructions` >>
  `LENGTH tb.bb_instructions - LENGTH bb.bb_instructions = off + prior` by
    (simp[Abbr `off`, Abbr `prior`] >> decide_tac) >>
  ASM_REWRITE_TAC[] >> conj_tac
  >- (qx_gen_tac `n` >> disch_tac >> Cases_on `n < off` >- metis_tac[] >>
      `n - off < prior /\ n - off < LENGTH mb.bb_instructions /\
       off + (n - off) = n` by (fs[Abbr `prior`] >> decide_tac) >>
      qpat_x_assum `!k. k < prior ==> _` (qspec_then `n - off` mp_tac) >>
      qpat_x_assum `!k. k < LENGTH mb.bb_instructions ==> _`
        (qspec_then `n - off` mp_tac) >>
      ASM_REWRITE_TAC[] >> strip_tac >> strip_tac >> gvs[]) >>
  qx_gen_tac `n` >> disch_tac >>
  `prior + n < LENGTH mb.bb_instructions /\ off + (prior + n) = off + prior + n` by
    (fs[Abbr `prior`] >> decide_tac) >>
  qpat_x_assum `!k. k < LENGTH bb.bb_instructions ==> _` (qspec_then `n` mp_tac) >>
  qpat_x_assum `!k. k < LENGTH mb.bb_instructions ==> _`
    (qspec_then `prior + n` mp_tac) >>
  ASM_REWRITE_TAC[] >> disch_tac >> disch_tac >>
  irule le_window_rewrite_trans >> qexists_tac `EL (prior + n) mb.bb_instructions` >>
  ASM_REWRITE_TAC[]
QED

Triviality le_window_alignment_fold:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  le_round_name_bound original fn su /\ fn_labels fn = fn_labels original /\
  le_window_alignment D original fn /\ D SUBSET set (cfgTransform$fn_all_vars original) /\
  (!ctx i k x. le_configured_context ctx /\ MEM i (fn_insts original) /\
    le_transfer_generates ctx i k (Var x) ==> x NOTIN D) /\
  EVERY le_configured_context contexts ==>
  wf_function (FST (FOLDL (le_frozen_visit original) (fn,su) contexts)) /\
  fn_labels (FST (FOLDL (le_frozen_visit original) (fn,su) contexts)) = fn_labels original /\
  le_window_alignment D original (FST (FOLDL (le_frozen_visit original) (fn,su) contexts))
Proof
  qid_spec_tac `su` >> qid_spec_tac `fn` >>
  Induct_on `contexts` >> PURE_REWRITE_TAC [FOLDL, EVERY_DEF, pairTheory.UNCURRY] >>
  BETA_TAC >> PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >> rpt gen_tac >> strip_tac
  >- ASM_REWRITE_TAC [pairTheory.FST] >>
  qabbrev_tac `visit = h with lctx_dfg := dfg_build_function fn` >>
  qabbrev_tac `result = load_analyze h original` >>
  `le_configured_context visit` by fs[Abbr `visit`, le_configured_context_def] >>
  `!b. MEM b fn.fn_blocks ==> ?ob. lookup_block b.bb_label original.fn_blocks = SOME ob` by
    metis_tac[le_round_current_label_lookup] >>
  mp_tac (Q.INST [`fn` |-> `original`, `ctx` |-> `h`] le_analysis_value_origin) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  Cases_on `load_elim_one su visit (cfg_analyze original) result original fn` >>
  qpat_x_assum `!fn su. _ ==> _` match_mp_tac >>
  ASM_REWRITE_TAC[] >> rpt conj_tac
  >- metis_tac[le_round_preserves_wf_function, pairTheory.FST]
  >- metis_tac[le_round_preserves_fn_inst_wf, pairTheory.FST]
  >- (fs[Abbr `result`] >> metis_tac[le_round_name_bound_step, pairTheory.FST, pairTheory.SND])
  >- metis_tac[le_round_labels, pairTheory.FST] >>
  mp_tac (Q.INST [`fn` |-> `original`, `mid` |-> `fn`, `out` |-> `q`]
    le_window_alignment_trans) >>
  impl_tac >- (ASM_REWRITE_TAC[] >> conj_tac >- metis_tac[le_round_labels, pairTheory.FST] >>
    mp_tac (Q.INST [`D` |-> `D`, `original` |-> `original`, `fn` |-> `fn`,
      `su` |-> `su`, `visit` |-> `visit`, `snapshot` |-> `h`, `out` |-> `q`,
      `g` |-> `cfg_analyze original`] le_window_alignment_step) >>
    impl_tac >-
      (fs[Abbr `result`, pairTheory.FST] >> conj_tac >> rpt strip_tac >>
       metis_tac[]) >>
    BETA_TAC >> disch_then ACCEPT_TAC) >>
  BETA_TAC >> disch_then ACCEPT_TAC
QED

Theorem le_window_alignment_supplied:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_covers_fn su fn /\
  D SUBSET set (cfgTransform$fn_all_vars fn) /\
  (!ctx i k x. le_configured_context ctx /\ MEM i (fn_insts fn) /\
    le_transfer_generates ctx i k (Var x) ==> x NOTIN D) /\
  out = FST (load_elim_function_supplied su fn) ==>
  wf_function out /\ fn_labels out = fn_labels fn /\
  le_window_alignment D fn out
Proof
  strip_tac >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  `load_elim_function_supplied su fn =
    FOLDL (le_frozen_visit fn) (fn,su) (le_function_contexts fn bp)` by
    (PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, FOLDL, pairTheory.UNCURRY] >>
     BETA_TAC >> simp[Abbr `bp`, mk_load_context_def]) >>
  asm_rewrite_tac[] >> match_mp_tac le_window_alignment_fold >>
  simp[le_mk_load_context_configured, le_round_name_bound_covers_fn] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem le_window_position_source:
  le_window_alignment D fn g /\
  lookup_block l fn.fn_blocks = SOME b /\ lookup_block l g.fn_blocks = SOME t /\
  k < LENGTH t.bb_instructions ==>
  le_clean_phi D (EL k t.bb_instructions) \/
  ?i. i < LENGTH b.bb_instructions /\
      k = LENGTH t.bb_instructions - LENGTH b.bb_instructions + i /\
      le_window_rewrite D (EL i b.bb_instructions) (EL k t.bb_instructions)
Proof
  strip_tac >>
  qpat_assum `le_window_alignment D fn g` (qspecl_then [`l`, `b`, `t`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  Cases_on `k < LENGTH t.bb_instructions - LENGTH b.bb_instructions`
  >- metis_tac[] >>
  disj2_tac >> qexists_tac `k - (LENGTH t.bb_instructions - LENGTH b.bb_instructions)` >>
  `k - (LENGTH t.bb_instructions - LENGTH b.bb_instructions) < LENGTH b.bb_instructions /\
   LENGTH t.bb_instructions - LENGTH b.bb_instructions +
   (k - (LENGTH t.bb_instructions - LENGTH b.bb_instructions)) = k` by decide_tac >>
  metis_tac[]
QED

Theorem le_aligned_readers:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  le_window_alignment D fn g /\
  MEM i (fn_insts g) /\ w IN D /\ MEM (Var w) i.inst_operands ==>
  ?b k t. MEM b fn.fn_blocks /\ k < LENGTH b.bb_instructions /\
    lookup_block b.bb_label g.fn_blocks = SOME t /\
    i = EL k b.bb_instructions /\
    LENGTH t.bb_instructions - LENGTH b.bb_instructions + k < LENGTH t.bb_instructions /\
    i = EL (LENGTH t.bb_instructions - LENGTH b.bb_instructions + k) t.bb_instructions
Proof
  strip_tac >>
  `?t j. MEM t g.fn_blocks /\ j < LENGTH t.bb_instructions /\ i = EL j t.bb_instructions`
    by metis_tac[fn_insts_mem_block, MEM_EL] >> pop_assum strip_assume_tac >>
  `lookup_block t.bb_label g.fn_blocks = SOME t /\
   ?b. lookup_block t.bb_label fn.fn_blocks = SOME b` by
    metis_tac[wf_lookup_block, le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`D` |-> `D`, `l` |-> `t.bb_label`, `t` |-> `t`,
    `b` |-> `b`, `k` |-> `j`] (BETA_RULE le_window_position_source)) >>
  impl_tac >- ASM_REWRITE_TAC[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (fs[] >> metis_tac[]) >>
  rename1 `k < LENGTH b.bb_instructions` >>
  qexistsl_tac [`b`, `k`, `t`] >>
  `b.bb_label = t.bb_label` by metis_tac[lookup_block_label] >>
  ASM_REWRITE_TAC[] >> metis_tac[lookup_block_MEM]
QED

Theorem le_aligned_pointer_subset:
  wf_function fn /\ wf_function g /\ fn_labels g = fn_labels fn /\
  le_window_alignment (pointer_derived_vars fn {v}) fn g ==>
  pointer_derived_vars g {v} SUBSET pointer_derived_vars fn {v}
Proof
  strip_tac >> irule o1LowerDloadClosureTheory.pointer_derived_vars_least >>
  simp[roots_in_pointer_derived_vars] >> rpt strip_tac >>
  drule_all (Q.INST [`D` |-> `pointer_derived_vars fn {v}`, `i` |-> `inst`, `w` |-> `u`]
    (BETA_RULE le_aligned_readers)) >> strip_tac >>
  metis_tac[o1LowerDloadClosureTheory.pointer_derived_vars_forward, FINITE_SING,
    mem_fn_insts_intro, EL_MEM]
QED

(* This pass's alignment is the general one: its insertions stand before the
   block's source instructions, so a pair is a shift by their number. *)
Theorem le_window_alignment_positions:
  le_window_alignment D fn g ==>
  position_alignment le_window_rewrite le_clean_phi
    (\l n. LENGTH (THE (lookup_block l g.fn_blocks)).bb_instructions -
           LENGTH (THE (lookup_block l fn.fn_blocks)).bb_instructions + n)
    D fn g
Proof
  strip_tac >> PURE_REWRITE_TAC[position_alignment_def] >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`l`,`b`,`t`] mp_tac) >> ASM_REWRITE_TAC[optionTheory.THE_DEF] >>
  strip_tac >> conj_tac >- simp[] >> conj_tac >-
    (gen_tac >> disch_tac >> conj_tac >-
      (qpat_assum `LENGTH b.bb_instructions <= _` mp_tac >> qpat_assum `i < _` mp_tac >> decide_tac) >>
     first_x_assum (qspec_then `i` mp_tac) >> ASM_REWRITE_TAC[]) >>
  rpt strip_tac >> `k < LENGTH t.bb_instructions - LENGTH b.bb_instructions` by
    (CCONTR_TAC >> qpat_assum `!i. i < LENGTH b.bb_instructions ==> _ <> k`
      (qspec_then `k - (LENGTH t.bb_instructions - LENGTH b.bb_instructions)` mp_tac) >> decide_tac) >> res_tac
QED
