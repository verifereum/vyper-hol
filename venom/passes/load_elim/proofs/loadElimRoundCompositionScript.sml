Theory loadElimRoundComposition
Ancestors
  loadElimRoundHistory loadElimRoundReachableSSA loadElimStaticPhiClosure
  loadElimStaticPointClosure loadElimRoundWf loadElimRoundUniqueness
  loadElimRoundNames loadElimActionFreshness loadElimRoundStructure
  loadElimOriginHelpers loadElimDefs loadElimKeyShapeInvariant loadElimPhiCapture
  loadElimMemoryRel loadElimPaddedNoncall loadElimResultComposition
  loadElimOccurrence loadElimFrozenLattice dfAnalyzeProofs memAliasProofs
  venomExecSemantics venomExecProofs venomFnInstsProofs venomWf venomInst cfgTransform stateEquiv finite_map pred_set list

Triviality le_round_output_member:
  v IN set (fn_all_assignments fn) <=>
  ?bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v i.inst_outputs
Proof
  simp[fn_all_assignments_def, MEM_nub, MEM_FLAT, MEM_MAP, inst_defs_def, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality le_round_outputs_in_vars:
  set (fn_all_assignments fn) SUBSET set (fn_all_vars fn)
Proof
  simp[SUBSET_DEF, le_round_output_member, fn_all_vars_def,
    MEM_FLAT, MEM_MAP, MEM_APPEND, PULL_EXISTS] >> metis_tac[]
QED

Triviality le_find_join_label:
  !cfg seen lbl. (!b x. MEM b (cfg_preds_of cfg x) ==> allowed b) /\ allowed lbl ==>
    allowed (find_join_block cfg seen lbl)
Proof
  ho_match_mp_tac find_join_block_ind >> rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC [find_join_block_def] >>
  Cases_on `lbl IN seen` >> simp[] >>
  Cases_on `cfg_preds_of cfg lbl` >> simp[] >>
  Cases_on `t` >> fs[] >> metis_tac[MEM]
QED

Triviality le_round_action_label:
  fn_labels fn = fn_labels original /\
  MEM pa (FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)) ==>
  MEM pa.pa_join_lbl (fn_labels fn)
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  `MEM bb.bb_label (fn_labels original)` by metis_tac[fn_labels_def, MEM_MAP] >>
  qpat_x_assum `pa.pa_join_lbl = _` SUBST1_TAC >>
  qpat_x_assum `fn_labels fn = fn_labels original` SUBST1_TAC >>
  irule (BETA_RULE (Q.INST [`allowed` |-> `\lbl. MEM lbl (fn_labels original)`] le_find_join_label)) >>
  conj_tac >- (rpt gen_tac >>
    mp_tac (Q.SPECL [`original`, `x`] preds_subset_fn_labels) >>
    SIMP_TAC bool_ss [EVERY_MEM] >> disch_then (qspec_then `b` ACCEPT_TAC)) >>
  first_assum ACCEPT_TAC
QED

Triviality le_round_fresh_is_output:
  wf_function fn /\ fn_labels fn = fn_labels original /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) ==>
  load_elim_one_fresh su visit (cfg_analyze original) result original fn SUBSET
    set (fn_all_assignments out)
Proof
  strip_tac >>
  simp[load_elim_one_fresh_def, load_elim_fresh_vars_def, SUBSET_DEF,
    pairTheory.UNCURRY, MEM_MAP, PULL_EXISTS, le_round_output_member] >>
  rpt strip_tac >>
  rename1 `MEM pa (FST (collect_phi_actions _ _ _ _ _ _ _))` >>
  `?bb. lookup_block pa.pa_join_lbl fn.fn_blocks = SOME bb` by
    (`MEM pa.pa_join_lbl (fn_labels fn)` by metis_tac[le_round_action_label] >>
     qpat_x_assum `fn_labels fn = fn_labels original` kall_tac >>
     fs[fn_labels_def, MEM_MAP, wf_function_def] >> metis_tac[MEM_lookup_block]) >>
  qpat_x_assum `lookup_block pa.pa_join_lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `visit`,
      `g` |-> `cfg_analyze original`, `result` |-> `result`, `original` |-> `original`]
      le_round_block_coordinates)) >>
  qexistsl [`tb`, `<|inst_id := pa.pa_phi_id; inst_opcode := PHI;
    inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out]|>`] >>
  simp[MEM_APPEND, phis_for_block_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[lookup_block_MEM]
QED

Triviality le_round_assignments_mono:
  fn_inst_wf fn /\ le_configured_context visit /\
  out = FST (load_elim_one su visit g result original fn) ==>
  set (fn_all_assignments fn) SUBSET set (fn_all_assignments out)
Proof
  simp[SUBSET_DEF, le_round_output_member, PULL_EXISTS] >>
  rpt strip_tac >>
  drule_all le_round_retains_outputs >> strip_tac >>
  metis_tac[]
QED

Overload "le_round_points"[local] = “\original fn.
  !ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !n. n < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n)
        bb.bb_instructions).inst_outputs = (EL n ob.bb_instructions).inst_outputs /\
      !v. def_available_at original ob (SOME (EL n ob.bb_instructions)) v ==>
        def_available_at fn bb
          (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n)
            bb.bb_instructions)) v”

Overload "le_round_closure"[local] = “\original fn su.
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  le_round_name_bound original fn su /\ le_round_points original fn /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v)”

Triviality le_round_closure_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  le_round_name_bound fn fn su ==>
  le_round_closure fn fn su
Proof
  simp[] >> strip_tac >> reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `ob = bb` by metis_tac[same_label_same_block] >> gvs[]
QED

Triviality le_round_disjoint:
  le_round_name_bound original fn su ==>
  DISJOINT (load_elim_one_fresh su visit g result original fn)
    (set (fn_all_vars original) UNION set (fn_all_vars fn))
Proof
  strip_tac >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    visit g result original fn` >>
  PairCases_on `r` >> drule le_collected_action_freshness >> strip_tac >>
  fs[le_round_name_bound_def, load_elim_one_fresh_def, load_elim_fresh_vars_def,
    SUBSET_DEF, IN_DISJOINT] >> metis_tac[]
QED

Triviality le_round_closure_step:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_round_closure original fn su /\
  le_configured_context snapshot /\ le_configured_context visit /\
  result = load_analyze snapshot original /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) /\
  next = SND (load_elim_one su visit (cfg_analyze original) result original fn) ==>
  le_round_closure original out next
Proof
  strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> ?ob. lookup_block bb.bb_label original.fn_blocks = SOME ob` by
    metis_tac[le_round_current_label_lookup] >>
  `!b ob. MEM b fn.fn_blocks /\ lookup_block b.bb_label original.fn_blocks = SOME ob ==>
     LENGTH ob.bb_instructions <= LENGTH b.bb_instructions` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `!lbl ob bb n v.
     lookup_block lbl original.fn_blocks = SOME ob /\
     lookup_block lbl fn.fn_blocks = SOME bb /\ n < LENGTH ob.bb_instructions /\
     def_available_at original ob (SOME (EL n ob.bb_instructions)) v ==>
     def_available_at fn bb
       (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + n)
         bb.bb_instructions)) v` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `!pa i. MEM pa (FST (collect_phi_actions su
       (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) visit
       (cfg_analyze original) result original fn)) /\ MEM i (fn_insts fn) ==>
     ~MEM pa.pa_phi_out i.inst_outputs` by
    (rpt strip_tac >>
     `MEM pa.pa_phi_out (fn_all_vars fn)` by
       (irule (REWRITE_RULE [SUBSET_DEF] le_round_outputs_in_vars) >>
        simp[le_round_output_member] >>
        metis_tac[fn_insts_mem_block]) >>
     fs[le_round_name_bound_def] >> metis_tac[le_collected_action_source_disjoint]) >>
  `le_reachable_ssa out` by
    (qpat_x_assum `out = _` SUBST1_TAC >>
     qpat_x_assum `result = _` SUBST_ALL_TAC >>
     match_mp_tac (Q.INST [`snapshot` |-> `snapshot`] le_round_preserves_reachable_ssa) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `le_round_points original out` by
    (match_mp_tac (Q.INST [`ctx` |-> `visit`, `g` |-> `cfg_analyze original`,
      `fn` |-> `fn`, `su` |-> `su`, `result` |-> `result`]
      le_round_preserves_original_points) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  `!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
     ?pb'. MEM pb' out.fn_blocks /\ pb'.bb_label = pb.bb_label /\
       def_available_at out pb' NONE v` by
    (rpt strip_tac >>
     qpat_assum `!pb v. MEM pb original.fn_blocks /\ _ ==> _`
       (qspecl_then [`pb`, `v`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then (qx_choose_then `qb` strip_assume_tac) >>
     qpat_x_assum `out = _` SUBST1_TAC >>
     mp_tac (Q.INST [`pb` |-> `qb`, `ctx` |-> `visit`, `g` |-> `cfg_analyze original`]
       le_round_endpoint_available) >>
     simp[] >> metis_tac[]) >>
  `le_round_name_bound original out next` by
    (qpat_x_assum `out = _` SUBST1_TAC >>
     qpat_x_assum `next = _` SUBST1_TAC >>
     qpat_x_assum `result = _` SUBST1_TAC >>
     match_mp_tac (Q.INST [`snapshot` |-> `snapshot`] le_round_name_bound_step) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `fn_cfg_edge out = fn_cfg_edge fn` by
    (qpat_x_assum `out = _` SUBST1_TAC >> simp[FUN_EQ_THM, le_round_cfg_edge]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >~ [`wf_function out`] >- metis_tac[le_round_preserves_wf_function]
  >~ [`fn_inst_wf out`] >- metis_tac[le_round_preserves_fn_inst_wf]
  >~ [`fn_cfg_edge out = _`] >- metis_tac[]
  >~ [`fn_labels out = _`] >- metis_tac[le_round_labels]
  >~ [`cfg_analyze out = _`] >- metis_tac[le_round_cfg]
  >~ [`fn_entry_label out = _`] >- metis_tac[le_round_entry] >>
  metis_tac[le_round_no_memtop]
QED

Overload "le_round_result"[local] = “\C fuel original fn s H.
  (?e. run_blocks fuel C original s = Error e) \/
  lift_result (le_padded_control H) (padded_exec_equiv H) (padded_exec_equiv H)
    (run_blocks fuel C original s) (run_blocks fuel C fn s)”

Overload "le_round_stage"[local] = “\C fuel original fn su s.
  le_round_closure original fn su /\
  ?H. DISJOINT H (set (fn_all_vars original)) /\
    H SUBSET set (fn_all_assignments fn) /\
    le_round_alignment C original fn s H /\
    le_round_result C fuel original fn s H”

Triviality le_round_stage_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  fn_entry_label fn = SOME s.vs_current_bb /\
  le_round_name_bound fn fn su ==>
  le_round_stage C fuel fn fn su s
Proof
  strip_tac >> conj_tac >- metis_tac[le_round_closure_initial] >>
  qexists `{}` >> simp[] >>
  conj_tac >- (mp_tac (Q.INST [`s0` |-> `s`] le_round_alignment_initial) >> simp[]) >>
  Cases_on `run_blocks fuel C fn s` >>
  simp[lift_result_def, le_padded_control_def, padded_exec_equiv_refl]
QED

Triviality le_round_stage_step:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  fn_entry_label original = SOME s.vs_current_bb /\ ~s.vs_call_ctx.cc_static /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  out = FST (load_elim_one su visit (cfg_analyze original) (load_analyze ctx original) original fn) /\
  next = SND (load_elim_one su visit (cfg_analyze original) (load_analyze ctx original) original fn) ==>
  le_round_stage C fuel original fn su s ==>
  le_round_stage C fuel original out next s
Proof
  strip_tac >>
  disch_then (CONJUNCTS_THEN2 ((fn th => MAP_EVERY ASSUME_TAC (CONJUNCTS th)))
    (qx_choose_then `H` (fn th => MAP_EVERY ASSUME_TAC (CONJUNCTS th)))) >>
  qabbrev_tac `result = load_analyze ctx original` >>
  `le_configured_context visit` by fs[le_configured_context_def] >>
  `le_round_closure original out next` by
    (match_mp_tac (Q.INST [`fn` |-> `fn`, `su` |-> `su`, `snapshot` |-> `ctx`,
       `visit` |-> `visit`, `result` |-> `result`] le_round_closure_step) >>
     SIMP_TAC bool_ss [Abbr `result`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `G = load_elim_one_fresh su visit (cfg_analyze original) result original fn` >>
  `DISJOINT G (set (fn_all_vars original) UNION set (fn_all_vars fn))` by
    simp[Abbr `G`, le_round_disjoint] >>
  `G SUBSET set (fn_all_assignments out)` by
    (SIMP_TAC bool_ss [Abbr `G`] >> irule le_round_fresh_is_output >> simp[]) >>
  `set (fn_all_assignments fn) SUBSET set (fn_all_assignments out)` by
    metis_tac[le_round_assignments_mono] >>
  qexists `H UNION G` >>
  conj_tac >- (simp[DISJOINT_UNION] >> metis_tac[DISJOINT_UNION, DISJOINT_SYM]) >>
  conj_tac >- metis_tac[UNION_SUBSET, SUBSET_TRANS] >>
  `fn_entry_label fn = SOME s.vs_current_bb` by metis_tac[] >>
  `!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid)
     ctx.lctx_addr_space result s` by
    (SIMP_TAC bool_ss [Abbr `result`] >>
     match_mp_tac (Q.INST [`H` |-> `H`] le_frozen_lattice_from_alignment) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `m = MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)` >>
  Cases_on `collect_phi_actions su m visit (cfg_analyze original) result original fn` >>
  PairCases_on `r` >>
  rename1 `collect_phi_actions su m visit (cfg_analyze original) result original fn =
    (actions,supply,blocks)` >>
  `!pa. MEM pa actions ==> pa.pa_phi_out IN G` by
    (qpat_assum `Abbrev (m = _)` (fn th =>
       simp[Abbr `G`, load_elim_one_fresh_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th),
         load_elim_fresh_vars_def, MEM_MAP, PULL_EXISTS]) >> metis_tac[]) >>
  `le_padded_control G (s with vs_inst_idx := 0) (s with vs_inst_idx := 0)` by
    simp[le_padded_control_def, padded_exec_equiv_refl] >>
  mp_tac (Q.INST [`s0` |-> `s`, `t0` |-> `s`, `os0` |-> `s`, `su'` |-> `supply`]
    (DISCH_ALL (CONJ (UNDISCH le_frozen_round_history) (UNDISCH le_frozen_round_run)))) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     SIMP_TAC bool_ss [Abbr `result`, Abbr `m`] >>
     TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `EVERY _ (fn_insts fn)` (ACCEPT_TAC o SIMP_RULE bool_ss [EVERY_MEM])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  conj_tac
  >- (`le_round_alignment C fn out s G` by metis_tac[] >>
      match_mp_tac (Q.INST [`fn` |-> `fn`, `H` |-> `H`, `G` |-> `G`] le_round_alignment_trans) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt strip_tac >>
      `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
        metis_tac[wf_lookup_block] >>
      `lookup_block bb.bb_label out.fn_blocks = SOME tb` by
        metis_tac[wf_lookup_block] >>
      metis_tac[le_round_block_length]) >>
  irule le_padded_result_or_error_trans >> qexists `run_blocks fuel C fn s` >>
  conj_tac >> metis_tac[le_padded_result_widen, SUBSET_UNION]
QED
