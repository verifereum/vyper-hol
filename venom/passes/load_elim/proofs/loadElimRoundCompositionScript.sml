Theory loadElimRoundComposition
Ancestors
  loadElimRoundHistory loadElimRoundReachableSSA loadElimStaticPhiClosure
  loadElimStaticPointClosure loadElimRoundWf loadElimRoundUniqueness
  loadElimRoundNames loadElimActionFreshness loadElimRoundStructure
  loadElimOriginHelpers loadElimDefs loadElimKeyShapeInvariant loadElimPhiCapture
  loadElimMemoryRel loadElimPaddedNoncall loadElimResultComposition
  loadElimOccurrence loadElimFrozenLattice loadElimSites loadElimReachableSSA o1PassLift o2DynRootsDefs
  dfAnalyzeProofs memAliasDefs memAliasProofs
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

Overload "le_round_closure" = “\original fn su.
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  le_round_name_bound original fn su /\ le_round_points original fn /\
  le_round_body_rewrites original fn /\
  (!pb v. MEM pb original.fn_blocks /\ def_available_at original pb NONE v ==>
    ?pb'. MEM pb' fn.fn_blocks /\ pb'.bb_label = pb.bb_label /\
      def_available_at fn pb' NONE v)”

Triviality le_round_closure_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  le_round_name_bound fn fn su ==>
  le_round_closure fn fn su
Proof
  strip_tac >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> `ob = bb` by metis_tac[same_label_same_block] >> gvs[])
  >- ACCEPT_TAC (SIMP_RULE (srw_ss()) [] le_round_body_rewrites_refl) >>
  metis_tac[]
QED

Theorem le_round_disjoint:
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

Triviality le_round_body_lengths:
  wf_function fn /\ wf_function out /\
  out = FST (load_elim_one su visit g result original fn) ==>
  !bb tb. MEM bb fn.fn_blocks /\ MEM tb out.fn_blocks /\ bb.bb_label = tb.bb_label ==>
    LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions
Proof
  rpt strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
   lookup_block bb.bb_label out.fn_blocks = SOME tb` by metis_tac[wf_lookup_block] >>
  metis_tac[le_round_block_length]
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
  `wf_function out` by metis_tac[le_round_preserves_wf_function] >>
  `le_round_body_rewrites fn out` by
    (qpat_assum `out = _` SUBST1_TAC >>
     qpat_assum `le_configured_context visit`
       (ACCEPT_TAC o MATCH_MP (Q.INST [`fn` |-> `fn`, `su` |-> `su`,
         `g` |-> `cfg_analyze original`, `result` |-> `result`, `original` |-> `original`]
         le_round_body_rewrites_step))) >>
  `le_round_body_rewrites original out` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `original` |-> `original`, `out` |-> `out`]
       le_round_body_rewrites_trans) >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
     rpt strip_tac >>
     `?bb. lookup_block lbl fn.fn_blocks = SOME bb` by
       metis_tac[le_round_current_label_lookup, lookup_block_MEM, lookup_block_label] >>
     qexists `bb` >> simp[] >>
     `MEM bb fn.fn_blocks /\ MEM ob original.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `ob.bb_label = bb.bb_label` by metis_tac[lookup_block_label] >>
     conj_tac >- metis_tac[] >>
     qpat_assum `out = _` SUBST1_TAC >> irule le_round_block_length >> metis_tac[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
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

Overload "le_round_stage" = “\C fuel original fn su s.
  le_round_closure original fn su /\
  ?H. DISJOINT H (set (fn_all_vars original)) /\
    H SUBSET set (fn_all_assignments fn) /\
    le_round_full_alignment C original fn s H /\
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
  `le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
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
  >- (`le_round_full_alignment C fn out s G` by metis_tac[] >>
      match_mp_tac (Q.INST [`fn` |-> `fn`, `H` |-> `H`, `G` |-> `G`] le_round_alignment_trans) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      metis_tac[le_round_body_lengths]) >>
  irule le_padded_result_or_error_trans >> qexists `run_blocks fuel C fn s` >>
  conj_tac >> metis_tac[le_padded_result_widen, SUBSET_UNION]
QED

Overload "le_frozen_visit" = “\original (fn,su) ctx.
  load_elim_one su (ctx with lctx_dfg := dfg_build_function fn)
    (cfg_analyze original) (load_analyze ctx original) original fn”

Overload "le_snapshot_context"[local] = “\original ctx.
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases”

Triviality le_round_stage_fold:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  fn_entry_label original = SOME s.vs_current_bb /\ ~s.vs_call_ctx.cc_static /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  !contexts acc. EVERY (le_snapshot_context original) contexts /\
    le_round_stage C fuel original (FST acc) (SND acc) s ==>
    le_round_stage C fuel original
      (FST (FOLDL (le_frozen_visit original) acc contexts))
      (SND (FOLDL (le_frozen_visit original) acc contexts)) s
Proof
  strip_tac >> Induct >> SIMP_TAC bool_ss [FOLDL, EVERY_DEF]
  >- (rpt strip_tac >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac
    (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qpat_x_assum `!acc. _`
    (qspec_then `le_frozen_visit original acc h` match_mp_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  PairCases_on `acc` >>
  SIMP_TAC bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  mp_tac (Q.INST [`fn` |-> `acc0`, `su` |-> `acc1`, `ctx` |-> `h`,
    `visit` |-> `h with lctx_dfg := dfg_build_function acc0`,
    `out` |-> `FST (le_frozen_visit original (acc0,acc1) h)`,
    `next` |-> `SND (le_frozen_visit original (acc0,acc1) h)`] le_round_stage_step) >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
  disch_then match_mp_tac >>
  conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [pairTheory.FST,pairTheory.SND])
QED

Triviality le_round_stage_new_vars:
  le_round_stage C fuel original out next s ==>
  le_round_result C fuel original out s
    (set (fn_ir_vars out) DIFF set (fn_ir_vars original))
Proof
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC)
    (qx_choose_then `H` (fn th => MAP_EVERY ASSUME_TAC (CONJUNCTS th)))) >>
  `H SUBSET set (fn_ir_vars out) DIFF set (fn_ir_vars original)` by
    (qpat_x_assum `H SUBSET _` mp_tac >>
     qpat_x_assum `DISJOINT H _` mp_tac >>
     mp_tac (Q.INST [`fn` |-> `out`] le_round_outputs_in_vars) >>
     simp[SUBSET_DEF, IN_DISJOINT, le_fn_ir_vars_eq] >> metis_tac[]) >>
  metis_tac[le_padded_result_widen]
QED

Triviality le_context_same_dfg:
  (mk_load_context bp a dfg cfg with lctx_dfg := dfg) =
  mk_load_context bp a dfg cfg
Proof
  simp[mk_load_context_def]
QED

Overload "le_function_contexts" = “\fn bp.
  [mk_load_context bp (memory_alias_analyze bp fn) (dfg_build_function fn) memory_config;
   mk_load_context bp (transient_alias_analyze bp fn) (dfg_build_function fn) transient_config;
   mk_load_context bp (storage_alias_analyze bp fn) (dfg_build_function fn) storage_config;
   mk_load_context bp (memory_alias_analyze bp fn) (dfg_build_function fn) dload_config;
   mk_load_context bp (memory_alias_analyze bp fn) (dfg_build_function fn) calldataload_config]”

Triviality le_function_supplied_fold:
  bp = bp_analyze (cfg_analyze fn) fn ==>
  load_elim_function_supplied su fn =
    FOLDL (le_frozen_visit fn) (fn,su) (le_function_contexts fn bp)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, FOLDL, pairTheory.UNCURRY] >>
  BETA_TAC >> simp[le_context_same_dfg]
QED

Theorem le_function_alias_maps_wf:
  wf_alias_sets (memory_alias_analyze bp fn) /\
  wf_alias_sets (storage_alias_analyze bp fn) /\
  wf_alias_sets (transient_alias_analyze bp fn)
Proof
  simp[memory_alias_analyze_def, storage_alias_analyze_def,
       transient_alias_analyze_def, memAliasProofsTheory.ma_analyze_wf]
QED

Theorem le_load_elim_supplied_run:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  fn_entry_label fn = SOME s.vs_current_bb /\ ~s.vs_call_ctx.cc_static /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_round_name_bound fn fn su /\
  (!v. bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v = []) ==>
  le_round_result C fuel fn (FST (load_elim_function_supplied su fn)) s
    (set (fn_ir_vars (FST (load_elim_function_supplied su fn))) DIFF set (fn_ir_vars fn))
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`next` |-> `SND (load_elim_function_supplied su fn)`]
    le_round_stage_new_vars) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qpat_assum `Abbrev (bp = _)`
    (SUBST1_TAC o MATCH_MP le_function_supplied_fold o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (Q.INST [`original` |-> `fn`] le_round_stage_fold) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`le_function_contexts fn bp`, `(fn,su)`] match_mp_tac) >>
  conj_tac
  >- (SIMP_TAC bool_ss [EVERY_DEF, le_mk_load_context_projections] >>
      `!a cfg. MEM cfg [memory_config; transient_config; storage_config;
         dload_config; calldataload_config] ==>
         le_configured_context (mk_load_context bp a (dfg_build_function fn) cfg)` by
        simp[le_mk_load_context_configured] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[le_function_alias_maps_wf]) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  match_mp_tac le_round_stage_initial >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Overload "le_rooted_round_result"[local] = “\C fuel original fn s H.
  (?e. run_blocks fuel C original s = Error e) \/
  lift_result (le_padded_control H) (padded_exec_equiv H) (padded_exec_equiv UNIV)
    (run_blocks fuel C original s) (run_blocks fuel C fn s)”

Overload "le_rooted_round_stage"[local] = “\C fuel original fn su s.
  le_round_closure original fn su /\
  ?H. DISJOINT H (set (fn_all_vars original)) /\
    H SUBSET set (fn_all_assignments fn) /\
    le_round_alignment C original fn s H /\
    le_rooted_round_result C fuel original fn s H”

Triviality le_rooted_round_stage_initial:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  fn_entry_label fn = SOME s.vs_current_bb /\
  le_round_name_bound fn fn su ==>
  le_rooted_round_stage C fuel fn fn su s
Proof
  strip_tac >> conj_tac >- metis_tac[le_round_closure_initial] >>
  qexists `{}` >> simp[] >>
  conj_tac >- (mp_tac (Q.INST [`s0` |-> `s`] le_round_alignment_self) >> simp[]) >>
  Cases_on `run_blocks fuel C fn s` >>
  simp[lift_result_def, le_padded_control_def, padded_exec_equiv_refl]
QED

Triviality le_rooted_round_stage_step:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s /\ le_sites_ok C original s /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  ~s.vs_call_ctx.cc_static /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases /\
  (ctx.lctx_addr_space = AddrSp_Memory ==> fn = original) /\
  visit = (ctx with lctx_dfg := dfg_build_function fn) /\
  out = FST (load_elim_one su visit (cfg_analyze original) (load_analyze ctx original) original fn) /\
  next = SND (load_elim_one su visit (cfg_analyze original) (load_analyze ctx original) original fn) ==>
  le_rooted_round_stage C fuel original fn su s ==>
  le_rooted_round_stage C fuel original out next s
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
  `fn_entry_label fn = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  `!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions` by metis_tac[] >>
  `fn_entry_state fn s` by fs[fn_entry_state_def] >>
  `le_round_preserves_allocations original fn` by
    (match_mp_tac (Q.INST [`fn` |-> `original`, `out` |-> `fn`] le_round_body_rewrites_preserve_allocations) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `le_frozen_lattice_sound C original fn (le_occ_site ctx.lctx_dfg fn)
     (\h _. le_trace_key_demand C original s ctx (LENGTH (le_occ_visits h))) ctx.lctx_addr_space result s` by
    (qpat_assum `Abbrev (result = _)` (fn th =>
       PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s`, `R` |-> `R`, `H` |-> `H`]
       le_frozen_trace_lattice) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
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
  mp_tac (Q.INST [`s0` |-> `s`, `R` |-> `R`, `su'` |-> `supply`, `blocks` |-> `blocks`]
    le_frozen_rooted_round) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     SIMP_TAC bool_ss [Abbr `result`, Abbr `m`] >>
     TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `EVERY _ (fn_insts fn)` (ACCEPT_TAC o SIMP_RULE bool_ss [EVERY_MEM])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule le_padded_result_abort_or_error_trans >> qexists `run_blocks fuel C fn s` >>
  conj_tac >> metis_tac[le_padded_result_abort_widen, SUBSET_UNION]
QED

Overload "le_rooted_snapshot_context"[local] = “\original ctx.
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  ctx.lctx_bp = bp_analyze (cfg_analyze original) original /\ wf_alias_sets ctx.lctx_aliases”

Triviality le_rooted_round_stage_fold:
  wf_function original /\ fn_inst_wf original /\ wf_ssa original /\ first_block_no_phi original /\
  le_reachable_ssa original /\ fn_entry_state original s /\ le_sites_ok C original s /\
  FINITE R /\ affine_pointer_ops original R /\
  (!inst out rest.
    MEM inst (fn_insts original) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok original R /\ non_ptr_store_ok original R /\
  ~s.vs_call_ctx.cc_static /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
  !contexts acc. EVERY (\ctx. le_rooted_snapshot_context original ctx /\
    ctx.lctx_addr_space <> AddrSp_Memory) contexts /\
    le_rooted_round_stage C fuel original (FST acc) (SND acc) s ==>
    le_rooted_round_stage C fuel original
      (FST (FOLDL (le_frozen_visit original) acc contexts))
      (SND (FOLDL (le_frozen_visit original) acc contexts)) s
Proof
  strip_tac >> Induct >> SIMP_TAC bool_ss [FOLDL, EVERY_DEF]
  >- (rpt strip_tac >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (map_every assume_tac o CONJUNCTS) assume_tac) >>
  qpat_x_assum `!acc. _`
    (qspec_then `le_frozen_visit original acc h` match_mp_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  PairCases_on `acc` >>
  SIMP_TAC bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  mp_tac (Q.INST [`fn` |-> `acc0`, `su` |-> `acc1`, `ctx` |-> `h`,
    `visit` |-> `h with lctx_dfg := dfg_build_function acc0`,
    `out` |-> `FST (le_frozen_visit original (acc0,acc1) h)`,
    `next` |-> `SND (le_frozen_visit original (acc0,acc1) h)`, `R` |-> `R`]
    le_rooted_round_stage_step) >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then match_mp_tac >>
  first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [pairTheory.FST,pairTheory.SND])
QED

Triviality le_rooted_round_stage_new_vars:
  le_rooted_round_stage C fuel original out next s ==>
  le_rooted_round_result C fuel original out s
    (set (fn_ir_vars out) DIFF set (fn_ir_vars original))
Proof
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC)
    (qx_choose_then `H` (fn th => MAP_EVERY ASSUME_TAC (CONJUNCTS th)))) >>
  `H SUBSET set (fn_ir_vars out) DIFF set (fn_ir_vars original)` by
    (qpat_x_assum `H SUBSET _` mp_tac >>
     qpat_x_assum `DISJOINT H _` mp_tac >>
     mp_tac (Q.INST [`fn` |-> `out`] le_round_outputs_in_vars) >>
     simp[SUBSET_DEF, IN_DISJOINT, le_fn_ir_vars_eq] >> metis_tac[]) >>
  metis_tac[le_padded_result_abort_widen]
QED

Theorem le_load_elim_rooted_supplied_run:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_round_name_bound fn fn su /\ FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R /\ non_ptr_store_ok fn R /\
  fn_entry_state fn s /\ ~s.vs_call_ctx.cc_static /\ le_sites_ok C fn s ==>
  le_rooted_round_result C fuel fn (FST (load_elim_function_supplied su fn)) s
    (set (fn_ir_vars (FST (load_elim_function_supplied su fn))) DIFF set (fn_ir_vars fn))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `le_reachable_ssa fn` by metis_tac[le_wf_ssa_reachable] >>
  `fn_entry_label fn = SOME s.vs_current_bb` by fs[fn_entry_state_def] >>
  Q.SUBGOAL_THEN `le_rooted_round_stage C fuel fn fn su s` ASSUME_TAC >-
    (match_mp_tac le_rooted_round_stage_initial >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  match_mp_tac (Q.INST [`next` |-> `SND (load_elim_function_supplied su fn)`]
    le_rooted_round_stage_new_vars) >>
  qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  qabbrev_tac `mem_ctx = HD (le_function_contexts fn bp)` >>
  qabbrev_tac `other_ctxs = TL (le_function_contexts fn bp)` >>
  `le_function_contexts fn bp = mem_ctx::other_ctxs` by simp[Abbr `mem_ctx`, Abbr `other_ctxs`] >>
  `le_rooted_snapshot_context fn mem_ctx /\ EVERY
    (\ctx. le_rooted_snapshot_context fn ctx /\ ctx.lctx_addr_space <> AddrSp_Memory) other_ctxs` by
    (`!a cfg. MEM cfg [memory_config; transient_config; storage_config; dload_config;
       calldataload_config] ==> le_configured_context (mk_load_context bp a (dfg_build_function fn) cfg)` by
       simp[le_mk_load_context_configured] >>
     simp[Abbr `mem_ctx`, Abbr `other_ctxs`, EVERY_DEF, le_mk_load_context_projections,
       le_function_alias_maps_wf] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     simp[config_addr_space_def, transient_config_def, storage_config_def,
       dload_config_def, calldataload_config_def, Abbr `bp`]) >>
  qpat_assum `Abbrev (bp = _)`
    (SUBST1_TAC o MATCH_MP le_function_supplied_fold o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `le_function_contexts fn bp = mem_ctx::other_ctxs`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [FOLDL] >>
  mp_tac (Q.INST [`original` |-> `fn`, `R` |-> `R`] le_rooted_round_stage_fold) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`other_ctxs`, `le_frozen_visit fn (fn,su) mem_ctx`] mp_tac) >>
  PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     mp_tac (Q.INST [`original` |-> `fn`, `ctx` |-> `mem_ctx`, `R` |-> `R`,
       `visit` |-> `mem_ctx with lctx_dfg := dfg_build_function fn`,
       `out` |-> `FST (le_frozen_visit fn (fn,su) mem_ctx)`,
       `next` |-> `SND (le_frozen_visit fn (fn,su) mem_ctx)`] le_rooted_round_stage_step) >>
     PURE_REWRITE_TAC [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> BETA_TAC >>
     impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC, metis_tac[]]) >>
     disch_then (fn th => first_assum (ACCEPT_TAC o MATCH_MP th))) >>
  disch_then ACCEPT_TAC
QED
