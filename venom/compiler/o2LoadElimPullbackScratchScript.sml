Theory o2LoadElimPullbackScratch
Ancestors
  o2LoadElimGraphGhostsScratch o2PtrRunDriver o2WalkLoadElimInstructions
  loadElimRoundComposition o2DseKeyRound o2Mem2VarPtrKeepScratch dftGasInvOracleFrame
  functionInlinerSiteFitVarSupport
Libs o2RunStageTermsLib

val _ = Parse.hide "target_post";

(* Statement-only checkpoint for the whole-stage pull-back. *)

Definition le_round_at_def:
  le_round_at su fn k =
    FOLDL (le_frozen_visit fn) (fn, su)
      (TAKE k (le_function_contexts fn (bp_analyze (cfg_analyze fn) fn)))
End

Overload "le_stage_fn" = “\su fn k. FST (le_round_at su fn k)”
Overload "le_stage_supply" = “\su fn k. SND (le_round_at su fn k)”
Overload "le_stage_snapshot" = “\fn k.
  EL k (le_function_contexts fn (bp_analyze (cfg_analyze fn) fn))”
Overload "le_stage_visit" = “\su fn k.
  le_stage_snapshot fn k with lctx_dfg := dfg_build_function (le_stage_fn su fn k)”
Overload "le_stage_result" = “\fn k. load_analyze (le_stage_snapshot fn k) fn”
Overload "le_stage_max_id" = “\su fn k.
  MAX (fn_max_inst_id (le_stage_fn su fn k)) (PRE (le_stage_supply su fn k).irs_next_inst)”
Overload "le_stage_collected" = “\su fn k.
  collect_phi_actions (le_stage_supply su fn k) (le_stage_max_id su fn k)
    (le_stage_visit su fn k) (cfg_analyze fn) (le_stage_result fn k)
    fn (le_stage_fn su fn k)”
Overload "le_stage_actions" = “\su fn k. FST (le_stage_collected su fn k)”
Overload "le_stage_G" = “\su fn k.
  load_elim_one_fresh (le_stage_supply su fn k) (le_stage_visit su fn k)
    (cfg_analyze fn) (le_stage_result fn k) fn (le_stage_fn su fn k)”
Overload "le_stage_H" = “\su fn k. BIGUNION {le_stage_G su fn r | r < k}”

Triviality le_configured_context_dfg:
  le_configured_context (ctx with lctx_dfg := g) <=> le_configured_context ctx
Proof
  simp[loadElimKeyShapeInvariantTheory.le_configured_context_def]
QED

Triviality le_round_at_suc:
  k < 5 ==>
  le_round_at su fn (SUC k) =
    load_elim_one (le_stage_supply su fn k) (le_stage_visit su fn k)
      (cfg_analyze fn) (le_stage_result fn k) fn (le_stage_fn su fn k)
Proof
  strip_tac >>
  qabbrev_tac `contexts = le_function_contexts fn (bp_analyze (cfg_analyze fn) fn)` >>
  `TAKE (SUC k) contexts = SNOC (EL k contexts) (TAKE k contexts)` by
    (irule rich_listTheory.TAKE_SUC_BY_TAKE >> simp[Abbr `contexts`]) >>
  PURE_REWRITE_TAC[le_round_at_def] >>
  qpat_x_assum `Abbrev (contexts = _)`
    (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  asm_simp_tac bool_ss [listTheory.FOLDL_SNOC, pairTheory.UNCURRY_VAR]
QED

Triviality le_stage_H_suc:
  le_stage_H su fn (SUC k) =
    le_stage_H su fn k UNION le_stage_G su fn k
Proof
  simp[pred_setTheory.EXTENSION, pred_setTheory.IN_BIGUNION, PULL_EXISTS] >>
  metis_tac[prim_recTheory.LESS_THM]
QED

Triviality le_stage_snapshot_ok:
  k < 5 ==>
  le_configured_context (le_stage_snapshot fn k) /\
  le_configured_context (le_stage_visit su fn k) /\
  (le_stage_snapshot fn k).lctx_dfg = dfg_build_function fn /\
  (le_stage_snapshot fn k).lctx_bp = bp_analyze (cfg_analyze fn) fn /\
  wf_alias_sets (le_stage_snapshot fn k).lctx_aliases /\
  ((le_stage_snapshot fn k).lctx_addr_space = AddrSp_Memory <=> k = 0)
Proof
  strip_tac >> `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4` by decide_tac >>
  pop_assum strip_assume_tac >>
  simp[le_configured_context_dfg, loadElimKeyShapeInvariantTheory.le_mk_load_context_configured,
       loadElimRoundCompositionTheory.le_function_alias_maps_wf] >>
  simp[loadElimDefsTheory.config_addr_space_def, loadElimDefsTheory.memory_config_def,
       loadElimDefsTheory.transient_config_def, loadElimDefsTheory.storage_config_def,
       loadElimDefsTheory.dload_config_def, loadElimDefsTheory.calldataload_config_def]
QED

val le_shape = “\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  first_block_no_phi fn /\ le_reachable_ssa fn”;

val le_roots = “\fn R. FINITE R /\ affine_pointer_ops fn R /\
  (!inst out rest.
    MEM inst (fn_insts fn) /\
    (inst.inst_opcode = ALLOCA \/ inst.inst_opcode = DALLOCA \/ inst.inst_opcode = BUMP) /\
    inst.inst_outputs = out::rest ==> out IN R) /\
  non_mem_addr_ok fn R”;

val le_static_in = “\C original s0 su R.
  (^le_shape original) /\ (^le_roots original R) /\
  fn_entry_state original s0 /\ le_sites_at mem_check_exempt C original s0 /\
  non_ptr_store_ok original R /\ le_round_name_bound original original su /\
  EVERY (\f. EVERY (\inst. inst.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  EVERY (\inst. inst.inst_opcode <> MEMTOP) (fn_insts original) /\
  (s0.vs_call_ctx.cc_static ==>
     !fuel u. run_blocks fuel C original s0 <> Abort ExHalt_abort u)”;

val le_stage_demand = “\C original s0 k h (u:venom_state).
  le_trace_key_demand mem_check_exempt C original s0 (le_stage_snapshot original k)
    (LENGTH (le_occ_visits h))”;

val le_stage_lattice = “\C original s0 su k.
  le_frozen_lattice_sound C original (le_stage_fn su original k)
    (le_occ_site (le_stage_snapshot original k).lctx_dfg (le_stage_fn su original k))
    (^le_stage_demand C original s0 k)
    (le_stage_snapshot original k).lctx_addr_space (le_stage_result original k) s0”;

val le_round_static = “\C original s0 su k.
  le_round_closure original (le_stage_fn su original k) (le_stage_supply su original k) /\
  DISJOINT (le_stage_H su original k) (set (fn_all_vars original)) /\
  (!r1 r2. r1 < r2 /\ r2 < k ==>
    DISJOINT (le_stage_G su original r1) (le_stage_G su original r2)) /\
  le_round_alignment mem_check_exempt C original (le_stage_fn su original k) s0
    (le_stage_H su original k) /\
  le_round_preserves_allocations original (le_stage_fn su original k) /\
  (!fuel. lift_result (le_padded_control (le_stage_H su original k))
    (padded_exec_equiv (le_stage_H su original k)) (padded_exec_equiv UNIV)
    (run_blocks fuel C original s0) (run_blocks fuel C (le_stage_fn su original k) s0)) /\
  (k < 5 ==> ^le_stage_lattice C original s0 su k)”;

Triviality le_stage_action_in_fresh:
  MEM pa (le_stage_actions su fn k) ==> pa.pa_phi_out IN le_stage_G su fn k
Proof
  simp[loadElimDefsTheory.load_elim_one_fresh_def, loadElimDefsTheory.load_elim_fresh_vars_def,
       pairTheory.UNCURRY, listTheory.MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality le_round_step_run:
  ^le_static_in C original s0 su R /\ k < 5 /\
  ^le_round_static C original s0 su k /\
  le_round_closure original (le_stage_fn su original (SUC k))
    (le_stage_supply su original (SUC k)) ==>
  le_round_alignment mem_check_exempt C original (le_stage_fn su original (SUC k))
    s0 (le_stage_H su original (SUC k)) /\
  (!fuel. lift_result (le_padded_control (le_stage_H su original (SUC k)))
    (padded_exec_equiv (le_stage_H su original (SUC k))) (padded_exec_equiv UNIV)
    (run_blocks fuel C original s0) (run_blocks fuel C (le_stage_fn su original (SUC k)) s0))
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `k < 5 ==> le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (assume_tac o C MATCH_MP (ASSUME “k < 5”)) >>
  drule le_round_at_suc >> disch_then (qspecl_then [`su`, `original`] assume_tac) >>
  strip_assume_tac (MATCH_MP
    (Q.INST [`su` |-> `su`, `fn` |-> `original`] le_stage_snapshot_ok) (ASSUME “k < 5”)) >>
  qabbrev_tac `current_fn = le_stage_fn su original k` >>
  qabbrev_tac `current_supply = le_stage_supply su original k` >>
  qabbrev_tac `next_fn = le_stage_fn su original (SUC k)` >>
  qabbrev_tac `snapshot = le_stage_snapshot original k` >>
  qabbrev_tac `visit = le_stage_visit su original k` >>
  qabbrev_tac `result = le_stage_result original k` >>
  qabbrev_tac `old_names = le_stage_H su original k` >>
  qabbrev_tac `new_names = le_stage_G su original k` >>
  qabbrev_tac `max_id = le_stage_max_id su original k` >>
  `next_fn = FST (load_elim_one current_supply visit (cfg_analyze original) result original current_fn)` by
    metis_tac[] >>
  Cases_on `collect_phi_actions current_supply max_id visit (cfg_analyze original) result original current_fn` >>
  PairCases_on `r` >>
  rename1 `collect_phi_actions current_supply max_id visit (cfg_analyze original) result original current_fn =
    (actions,out_supply,blocks)` >>
  `!pa. MEM pa actions ==> pa.pa_phi_out IN new_names` by
    (rpt strip_tac >>
     qpat_assum `collect_phi_actions current_supply max_id visit _ result original current_fn = _`
       (fn th => mp_tac (Q.INST [`su` |-> `su`, `fn` |-> `original`] le_stage_action_in_fresh) >>
         simp[Abbr `new_names`,
           SIMP_RULE bool_ss [Abbr `current_supply`, Abbr `max_id`, Abbr `visit`,
             Abbr `result`, Abbr `current_fn`] th])) >>
  `fn_entry_state current_fn s0` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `snapshot.lctx_addr_space = AddrSp_Memory ==> current_fn = original` by
    (strip_tac >> `k = 0` by metis_tac[] >> gvs[Abbr `current_fn`, le_round_at_def]) >>
  `s0.vs_call_ctx.cc_static ==> !fuel u. run_blocks fuel C current_fn s0 <> Abort ExHalt_abort u` by
    (rpt strip_tac >>
     qpat_assum `!fuel. lift_result _ _ _ _ _` (qspec_then `fuel` mp_tac) >>
     Cases_on `run_blocks fuel C original s0` >>
     simp[stateEquivTheory.lift_result_def] >> metis_tac[]) >>
  `DISJOINT new_names (set (fn_all_vars original) UNION set (fn_all_vars current_fn))` by
    (mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `current_fn`, `su` |-> `current_supply`,
       `visit` |-> `visit`, `g` |-> `cfg_analyze original`, `result` |-> `result`]
       loadElimRoundCompositionTheory.le_round_disjoint) >>
     simp[Abbr `new_names`, Abbr `visit`, Abbr `result`, Abbr `current_fn`, Abbr `current_supply`] >>
     metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `R` |-> `R`, `s0` |-> `s0`, `original` |-> `original`,
    `fn` |-> `current_fn`, `out` |-> `next_fn`, `ctx` |-> `snapshot`, `visit` |-> `visit`,
    `su` |-> `current_supply`, `su'` |-> `out_supply`, `m` |-> `max_id`, `H` |-> `old_names`,
    `G` |-> `new_names`, `result` |-> `result`, `blocks` |-> `blocks`,
    `actions` |-> `actions`, `ex` |-> `mem_check_exempt`]
    loadElimRoundHistoryTheory.le_frozen_rooted_round)) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
     let val expand = [Abbr `result`, Abbr `visit`, Abbr `max_id`,
       Abbr `snapshot`, Abbr `current_fn`, Abbr `current_supply`]
     in rule_assum_tac (SIMP_RULE bool_ss expand) >> SIMP_TAC bool_ss expand end >>
     FIRST [first_assum ACCEPT_TAC,
       qpat_assum `EVERY _ (fn_insts current_fn)` (ACCEPT_TAC o SIMP_RULE bool_ss [listTheory.EVERY_MEM])]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `le_stage_H su original (SUC k) = old_names UNION new_names` by
    simp[Abbr `old_names`, Abbr `new_names`, le_stage_H_suc] >>
  PURE_REWRITE_TAC[ASSUME “le_stage_H su original (SUC k) = old_names UNION new_names”] >>
  conj_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
  gen_tac >>
  qpat_assum `!fuel. lift_result (le_padded_control old_names) _ _ _ _` (qspec_then `fuel` mp_tac) >>
  qpat_assum `!fuel. lift_result (le_padded_control new_names) _ _ _ _` (qspec_then `fuel` mp_tac) >>
  rpt (pop_assum kall_tac) >> rpt strip_tac >>
  irule passSimulationProofsTheory.lift_result_trans_proof >>
  metis_tac[loadElimResultCompositionTheory.le_padded_result_abort_widen, pred_setTheory.SUBSET_UNION,
    loadElimResultCompositionTheory.le_padded_control_trans, loadElimMemoryRelTheory.padded_exec_equiv_trans]
QED

Theorem le_whole_stage_round_static:
  ^le_static_in C original s0 su R /\ k <= 5 ==>
  ^le_round_static C original s0 su k
Proof
  BETA_TAC >> strip_tac >>
  `!n. n <= 5 ==> le_stage_H su original n SUBSET set (fn_all_assignments (le_stage_fn su original n)) /\
    (^le_round_static C original s0 su n)` suffices_by
    (disch_then (qspec_then `k` (ACCEPT_TAC o CONJUNCT2 o
      C MATCH_MP (ASSUME “k <= 5”) o BETA_RULE))) >>
  BETA_TAC >> Induct
  >- (`le_stage_H su original 0 = {}` by simp[pred_setTheory.EXTENSION] >>
      `le_round_at su original 0 = (original,su)` by simp[le_round_at_def] >>
      `le_round_closure original original su` by
        (match_mp_tac loadElimRoundCompositionTheory.le_round_closure_initial >> asm_rewrite_tac[]) >>
      `le_round_alignment mem_check_exempt C original original s0 {}` by
        (mp_tac (Q.INST [`fn` |-> `original`, `s0` |-> `s0`, `C` |-> `C`,
           `ex` |-> `mem_check_exempt`] loadElimRoundHistoryTheory.le_round_alignment_self) >>
         fs[o1PassLiftTheory.fn_entry_state_def]) >>
      `!fuel. lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv UNIV)
          (run_blocks fuel C original s0) (run_blocks fuel C original s0)` by
        (match_mp_tac passSimulationProofsTheory.lift_result_refl_proof >>
         simp[loadElimPaddedNoncallTheory.le_padded_control_def, loadElimMemoryRelTheory.padded_exec_equiv_refl]) >>
      `le_round_preserves_allocations original original` by
        metis_tac[loadElimRoundHistoryTheory.le_round_preserves_allocations_refl] >>
      mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `original`, `C` |-> `C`,
        `s0` |-> `s0`, `R` |-> `R`, `ex` |-> `mem_check_exempt`, `H` |-> `{}`,
        `ctx` |-> `le_stage_snapshot original 0`] loadElimRoundHistoryTheory.le_frozen_trace_lattice) >>
      impl_tac >-
        (rpt conj_tac >>
         FIRST [first_assum ACCEPT_TAC, simp[loadElimRoundCompositionTheory.le_function_alias_maps_wf,
                  loadElimKeyShapeInvariantTheory.le_mk_load_context_configured],
                metis_tac[]]) >>
      strip_tac >>
      PURE_REWRITE_TAC[ASSUME “le_stage_H su original 0 = {}”,
        ASSUME “le_round_at su original 0 = (original,su)”, pairTheory.FST, pairTheory.SND] >>
      rpt conj_tac >> FIRST [first_assum (ACCEPT_TAC o BETA_RULE), simp[]] >>
      TRY (qpat_assum `le_round_body_rewrites original original` mp_tac >> simp[]) >>
      TRY (qpat_assum `le_round_alignment mem_check_exempt C original original s0 {}` mp_tac >> simp[])) >>
  strip_tac >> `n < 5 /\ n <= 5` by decide_tac >>
  qpat_x_assum `n <= 5 ==> _` (strip_assume_tac o C MATCH_MP (ASSUME “n <= 5”)) >>
  drule le_round_at_suc >> disch_then (qspecl_then [`su`, `original`] assume_tac) >>
  qabbrev_tac `current_fn = le_stage_fn su original n` >>
  qabbrev_tac `current_supply = le_stage_supply su original n` >>
  qabbrev_tac `next_fn = le_stage_fn su original (SUC n)` >>
  qabbrev_tac `next_supply = le_stage_supply su original (SUC n)` >>
  qabbrev_tac `snapshot = le_stage_snapshot original n` >>
  qabbrev_tac `visit = le_stage_visit su original n` >>
  qabbrev_tac `result = le_stage_result original n` >>
  qabbrev_tac `old_names = le_stage_H su original n` >>
  qabbrev_tac `new_names = le_stage_G su original n` >>
  `next_fn = FST (load_elim_one current_supply visit (cfg_analyze original) result original current_fn) /\
   next_supply = SND (load_elim_one current_supply visit (cfg_analyze original) result original current_fn)` by
    metis_tac[] >>
  `DISJOINT new_names (set (fn_all_vars original) UNION set (fn_all_vars current_fn))` by
    (mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `current_fn`, `su` |-> `current_supply`,
       `visit` |-> `visit`, `g` |-> `cfg_analyze original`, `result` |-> `result`]
       loadElimRoundCompositionTheory.le_round_disjoint) >>
     simp[Abbr `new_names`, Abbr `visit`, Abbr `result`, Abbr `current_fn`, Abbr `current_supply`] >>
     metis_tac[]) >>
  `le_configured_context snapshot /\ le_configured_context visit` by
    (simp[Abbr `snapshot`, Abbr `visit`, le_stage_snapshot_ok]) >>
  `le_round_closure original next_fn next_supply` by
    (match_mp_tac (Q.INST [`fn` |-> `current_fn`, `su` |-> `current_supply`,
       `snapshot` |-> `snapshot`, `visit` |-> `visit`, `result` |-> `result`]
       loadElimRoundCompositionTheory.le_round_closure_step) >>
     SIMP_TAC bool_ss [Abbr `result`, Abbr `snapshot`] >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  `new_names SUBSET set (fn_all_assignments next_fn)` by
    (mp_tac (Q.INST [`fn` |-> `current_fn`, `su` |-> `current_supply`, `result` |-> `result`,
       `visit` |-> `visit`, `out` |-> `next_fn`, `original` |-> `original`]
       loadElimRoundCompositionTheory.le_round_fresh_is_output) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[Abbr `new_names`, Abbr `visit`, Abbr `result`, Abbr `current_fn`, Abbr `current_supply`]) >>
  `set (fn_all_assignments current_fn) SUBSET set (fn_all_assignments next_fn)` by
    metis_tac[loadElimRoundCompositionTheory.le_round_assignments_mono] >>
  `le_round_preserves_allocations original next_fn` by
    (match_mp_tac (Q.INST [`fn` |-> `original`, `out` |-> `next_fn`]
       loadElimRoundHistoryTheory.le_round_body_rewrites_preserve_allocations) >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  `old_names SUBSET set (fn_all_vars current_fn)` by
    metis_tac[pred_setTheory.SUBSET_TRANS, loadElimRoundCompositionTheory.le_round_outputs_in_vars] >>
  `DISJOINT old_names new_names` by
    metis_tac[pred_setTheory.DISJOINT_SUBSET, pred_setTheory.DISJOINT_SYM, pred_setTheory.SUBSET_UNION] >>
  `le_stage_H su original (SUC n) = old_names UNION new_names` by
    (SIMP_TAC bool_ss [Abbr `old_names`, Abbr `new_names`] >>
     (ACCEPT_TAC o BETA_RULE)
       (Q.INST [`su` |-> `su`, `fn` |-> `original`, `k` |-> `n`] le_stage_H_suc)) >>
  `DISJOINT (le_stage_H su original (SUC n)) (set (fn_all_vars original))` by
    (qpat_assum `DISJOINT new_names (_ UNION _)` (strip_assume_tac o REWRITE_RULE [pred_setTheory.DISJOINT_UNION']) >>
     asm_simp_tac bool_ss [pred_setTheory.DISJOINT_UNION]) >>
  mp_tac (BETA_RULE (Q.INST [`k` |-> `n`, `su` |-> `su`, `original` |-> `original`,
    `C` |-> `C`, `s0` |-> `s0`, `R` |-> `R`] le_round_step_run)) >>
  impl_tac >-
    (full_simp_tac bool_ss [Abbr `current_fn`, Abbr `current_supply`, Abbr `next_fn`,
       Abbr `next_supply`, Abbr `old_names`, Abbr `snapshot`] >>
     rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
     qpat_assum `le_round_body_rewrites original (le_stage_fn su original (SUC n))` mp_tac >>
     asm_simp_tac bool_ss []) >>
  strip_tac >>
  conj_tac >-
    (asm_simp_tac bool_ss [pred_setTheory.UNION_SUBSET] >>
     metis_tac[pred_setTheory.SUBSET_TRANS]) >>
  rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE))
  >~ [`!r1 r2. r1 < r2 /\ r2 < SUC n ==> DISJOINT (le_stage_G su original r1) (le_stage_G su original r2)`]
  >- (rpt strip_tac >> Cases_on `r2 < n` >- metis_tac[] >>
      `r2 = n /\ r1 < n` by decide_tac >>
      `le_stage_G su original r1 SUBSET old_names` by
        (simp[Abbr `old_names`, pred_setTheory.SUBSET_DEF, pred_setTheory.IN_BIGUNION, PULL_EXISTS] >>
         rpt strip_tac >> qexists_tac `r1` >> simp[]) >>
      metis_tac[pred_setTheory.DISJOINT_SUBSET, pred_setTheory.DISJOINT_SYM]) >>
  TRY (SIMP_TAC bool_ss [Abbr `next_fn`, Abbr `next_supply`] >>
       first_assum (ACCEPT_TAC o BETA_RULE)) >>
  strip_tac >>
  strip_assume_tac (MATCH_MP
    (Q.INST [`su` |-> `su`, `fn` |-> `original`, `k` |-> `SUC n`] le_stage_snapshot_ok)
    (ASSUME “SUC n < 5”)) >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `s0` |-> `s0`, `R` |-> `R`, `original` |-> `original`,
    `fn` |-> `next_fn`, `H` |-> `le_stage_H su original (SUC n)`, `ex` |-> `mem_check_exempt`,
    `ctx` |-> `le_stage_snapshot original (SUC n)`] loadElimRoundHistoryTheory.le_frozen_trace_lattice)) >>
  impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum (ACCEPT_TAC o BETA_RULE), metis_tac[]]) >>
  SIMP_TAC bool_ss [Abbr `next_fn`]
QED

Definition le_stage_link_def:
  le_stage_link C original s0 su oes os k es i s t <=>
    le_occ_prefix C (le_stage_fn su original k) s0 es i s /\
    LIST_REL (le_round_history_pair original (le_stage_fn su original k)
      (le_stage_H su original k)) oes es /\
    le_round_position original (le_stage_fn su original k) (le_stage_H su original k) os s /\
    le_round_position (le_stage_fn su original k) (le_stage_fn su original (SUC k))
      (le_stage_G su original k) s t /\
    le_latest_captures (le_stage_max_id su original k) (le_stage_snapshot original k)
      (cfg_analyze original) (le_stage_result original k) (le_stage_actions su original k)
      (le_occ_site (le_stage_snapshot original k).lctx_dfg (le_stage_fn su original k))
      (^le_stage_demand C original s0 k) es t
End

Definition le_frame_ghosts_def:
  le_frame_ghosts fresh G tn G' tn' <=>
    (!v. v NOTIN fresh ==>
      FLOOKUP G v = FLOOKUP G' v /\
      FLOOKUP tn.t_var v = FLOOKUP tn'.t_var v) /\
    tn.t_mem = tn'.t_mem /\ tn.t_stor = tn'.t_stor /\
    tn.t_trans = tn'.t_trans /\ tn.t_imm = tn'.t_imm
End

Definition le_ghost_captures_def:
  le_ghost_captures actions es gs G' tv' <=>
    !pa pre bb u p suffix y.
      MEM pa actions /\ es = pre ++ PhiOcc bb u p :: suffix /\ pre <> [] /\
      bb.bb_label = pa.pa_join_lbl /\
      (!b x z. MEM (PhiOcc b x z) suffix ==> b.bb_label <> pa.pa_join_lbl) /\
      OPTION_BIND u.vs_prev_bb (\l. resolve_phi l pa.pa_phi_ops) = SOME y ==>
      FLOOKUP G' pa.pa_phi_out = op_prov (FST (EL (PRE (LENGTH pre)) gs)) y /\
      (case FLOOKUP tv' pa.pa_phi_out of SOME m => m | NONE => {}) =
        op_taint (SND (EL (PRE (LENGTH pre)) gs)) y
End

Definition le_stage_frame_core_def:
  le_stage_frame_core C' su fn i s target j t <=>
    target = le_stage_fn su fn 5 /\
    lookup_function fn.fn_name C'.ctx_functions = SOME target /\
    active_inst fn i s /\ active_inst target j t
End

Definition le_stage_frame_def:
  le_stage_frame vs C stk hs h su PG G tn fn i s t G' tv' <=>
    ?s0 i0 G0 tn0 es gs histories insts states.
      fn_entry_state fn s0 /\ enters_block fn s0 s0 /\
      frame_reachable F vs C stk PG G0 tn0 fn i0 s0 /\
      le_occ_prefix C fn s0 es i s /\
      EVERY (le_occ_nonexempt mem_check_exempt fn) es /\
      le_ghost_history fn PG es gs /\ LAST gs = (G,tn) /\
      le_history_only_visits vs C stk fn PG es gs /\
      h = le_occ_visits es ++ [(i,s)] /\
      frame_history vs C stk PG G tn fn i s hs h /\
      histories 0 = es /\ insts 0 = i /\ states 0 = s /\ states 5 = t /\
      (!k. k < 5 ==>
        le_stage_link C fn s0 su es s k (histories k) (insts k)
          (states k) (states (SUC k)) /\
        le_ghost_captures (le_stage_actions su fn k) es gs G' tv')
End

Definition le_saved_pair_def:
  le_saved_pair vs C C' supplies stk hs h f f' <=>
    f'.cf_inst = f.cf_inst /\ f'.cf_params = f.cf_params /\
    ~mem_check_exempt f.cf_fn f.cf_inst f.cf_state /\
    ?su tn.
      MEM (su,f.cf_fn) (ZIP (supplies,C.ctx_functions)) /\
      le_stage_frame_core C' su f.cf_fn f.cf_inst f.cf_state
        f'.cf_fn f'.cf_inst f'.cf_state /\
      tn.t_var = f.cf_tvar /\
      le_stage_frame vs C stk hs h su f.cf_params f.cf_prov tn
        f.cf_fn f.cf_inst f.cf_state f'.cf_state f'.cf_prov f'.cf_tvar /\
      !v. v NOTIN le_stage_H su f.cf_fn 5 ==>
        FLOOKUP f.cf_prov v = FLOOKUP f'.cf_prov v /\
        FLOOKUP f.cf_tvar v = FLOOKUP f'.cf_tvar v
End

Definition le_run_pair_def:
  le_run_pair vs C C' supplies stk PG G tn fn i s stk' PG' G' tn' target j t <=>
    PG' = PG /\
    ?su hs h.
      MEM (su,fn) (ZIP (supplies,C.ctx_functions)) /\
      le_stage_frame_core C' su fn i s target j t /\
      le_frame_ghosts (le_stage_H su fn 5) G tn G' tn' /\
      le_stage_frame vs C stk hs h su PG G tn fn i s t G' tn'.t_var /\
      LENGTH stk' = LENGTH stk /\ LENGTH hs = LENGTH stk /\
      !k. k < LENGTH stk ==>
        le_saved_pair vs C C' supplies (DROP (SUC k) stk)
          (DROP (SUC k) hs) (EL k hs) (EL k stk) (EL k stk')
End

val le_link_back = “\C original s0 su k es i s fuel t_next.
  ?bb s_next.
    lookup_block s.vs_current_bb (le_stage_fn su original k).fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i /\
    ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    step_inst fuel C i s = OK s_next /\
    le_padded_control (le_stage_G su original k)
      (s_next with vs_inst_idx := 0) (t_next with vs_inst_idx := 0) /\
    le_latest_captures (le_stage_max_id su original k) (le_stage_snapshot original k)
      (cfg_analyze original) (le_stage_result original k) (le_stage_actions su original k)
      (le_occ_site (le_stage_snapshot original k).lctx_dfg (le_stage_fn su original k))
      (^le_stage_demand C original s0 k)
      (es ++ [StepOcc bb s.vs_inst_idx fuel s s_next]) t_next”;

val le_selected_at = “\original su k es i s os j graph_ok.
  ?live selected graph rename.
    le_load_copy_graph (le_stage_snapshot original k) (le_stage_fn su original k) graph /\
    le_copy_graph_sound graph es /\ graph_ok graph /\
    le_phi_sink_graph graph live
      (set (fn_all_vars original) UNION set (fn_all_vars (le_stage_fn su original k))) rename /\
    INJ rename (set (fn_all_vars original) UNION set (fn_all_vars (le_stage_fn su original k))) UNIV /\
    (!v. bp_get_ptrs (le_stage_snapshot original k).lctx_bp v <> [] ==>
      dfg_get_def live v = dfg_get_def (dfg_build_function (le_stage_fn su original k)) v) /\
    ((le_stage_snapshot original k).lctx_addr_space = AddrSp_Memory ==>
      le_memory_copy_sources original (le_stage_snapshot original k).lctx_bp graph) /\
    set selected SUBSET set (le_stage_actions su original k) /\
    (!pa. MEM pa selected ==>
      ?recv recv'. compute_phi_action recv (le_stage_max_id su original k)
        (cfg_analyze original) (le_stage_result original k)
        (load_get_read_key live (le_stage_snapshot original k).lctx_bp
          (le_stage_snapshot original k).lctx_addr_space
          (normalize_operand live []) i) s.vs_current_bb i = SOME (pa,recv')) /\
    j = load_elim_inst ((le_stage_snapshot original k) with lctx_dfg := live) selected
      (df_at NONE (le_stage_result original k) s.vs_current_bb os.vs_inst_idx) i”;

val le_tab = ``\ctx fn s key. FLOOKUP (unwrap_load_lattice
  (df_at NONE (load_analyze ctx fn) s.vs_current_bb s.vs_inst_idx)) key``;

val le_ghost_load_demand = ``
  \ex C original fn s0 ctx es gs h u key.
    le_trace_key_demand ex C original s0 ctx (LENGTH (le_occ_visits h)) key /\
    (ctx.lctx_addr_space = AddrSp_Memory ==>
      ?b k visit_fuel t' suffix inst addr v live graph rename ops.
        es = h ++ StepOcc b k visit_fuel u t' :: suffix /\
        inst = EL k b.bb_instructions /\ le_occ_prefix C fn s0 h inst u /\
        ~in_revert_forward fn u /\
        ~decode_read_at fn inst u /\
        inst.inst_opcode = ctx.lctx_config.lc_load /\ inst.inst_operands = [addr] /\
        inst.inst_outputs = [v] /\ step_inst visit_fuel C inst u = OK t' /\
        le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph h /\
        le_copy_graph_ghosts graph h (TAKE (LENGTH h) gs) /\
        le_phi_sink_graph graph live
          (set (fn_all_vars original) UNION set (fn_all_vars fn)) rename /\
        INJ rename (set (fn_all_vars original) UNION set (fn_all_vars fn)) UNIV /\
        (!x. bp_get_ptrs ctx.lctx_bp x <> [] ==>
          dfg_get_def live x = dfg_get_def (dfg_build_function fn) x) /\
        le_memory_copy_sources fn ctx.lctx_bp graph /\
        (^le_tab ctx fn u key) = SOME ops /\
        key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
          (normalize_operand live []) inst /\
        (!pre gb gn gk gu gv mid gen w.
          h = pre ++ StepOcc gb gn gk gu gv :: mid /\
          le_transfer_generates ctx (EL gn gb.bb_instructions) key gen /\
          EVERY (le_retained_key_occ ctx fn key (\_. T)) mid /\
          eval_operand (HD (EL gn gb.bb_instructions).inst_operands) gu = SOME w ==>
          eval_operand addr u = SOME w))``;

Theorem le_memory_link_next:
  ^le_static_in C original s0 su R /\
  ^le_round_static C original s0 su 0 /\ ^le_round_static C original s0 su 1 /\
  le_stage_link C original s0 su es s 0 es i s t /\
  EVERY (le_occ_nonexempt mem_check_exempt original) es /\
  ~mem_check_exempt original i s /\
  le_ghost_history original PG es gs /\
  le_frozen_lattice_ghost_sound C original original
    (le_occ_site (le_stage_snapshot original 0).lctx_dfg original)
    (^le_ghost_load_demand mem_check_exempt C original original s0
      (le_stage_snapshot original 0) es gs)
    AddrSp_Memory (le_stage_result original 0) s0 es gs /\
  active_inst (le_stage_fn su original 1) j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C j t = OK t_next ==>
  ^le_link_back C original s0 su 0 es i s fuel t_next /\
  ^le_selected_at original su 0 es i s s j (\graph. le_copy_graph_ghosts graph es gs)
Proof
  BETA_TAC >> strip_tac >>
  `le_round_at su original 0 = (original,su)` by simp[le_round_at_def] >>
  `le_round_at su original 1 =
    load_elim_one su (le_stage_visit su original 0) (cfg_analyze original)
      (le_stage_result original 0) original original` by
    (mp_tac (MATCH_MP (Q.INST [`su` |-> `su`, `fn` |-> `original`, `k` |-> `0`]
       le_round_at_suc) (DECIDE “0 < 5”)) >> simp[]) >>
  strip_assume_tac (MATCH_MP
    (Q.INST [`su` |-> `su`, `fn` |-> `original`, `k` |-> `0`] le_stage_snapshot_ok)
    (DECIDE “0 < 5”)) >>
  qpat_assum `le_stage_link _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [le_stage_link_def, GSYM arithmeticTheory.ONE]) >>
  rename1 `lookup_block s.vs_current_bb original.fn_blocks = SOME source_block` >>
  rename1 `lookup_block t.vs_current_bb (le_stage_fn su original 1).fn_blocks = SOME target_block` >>
  `s.vs_current_bb = t.vs_current_bb` by
    metis_tac[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
  `DISJOINT (le_stage_G su original 0) (set (fn_all_vars original) UNION set (fn_all_vars original))` by
    (mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `original`, `su` |-> `su`,
        `visit` |-> `le_stage_visit su original 0`, `g` |-> `cfg_analyze original`,
        `result` |-> `le_stage_result original 0`] loadElimRoundCompositionTheory.le_round_disjoint) >>
     simp[]) >>
  `!f i t. in_revert_forward f t ==> mem_check_exempt f i t` by
    simp[contextCodegenRelTheory.mem_check_exempt_def] >>
  `!f i t. decode_read_at f i t ==> mem_check_exempt f i t` by
    simp[contextCodegenRelTheory.mem_check_exempt_def] >>
  Cases_on `le_stage_collected su original 0` >> PairCases_on `r` >>
  rename1 `le_stage_collected su original 0 = (actions,out_supply,blocks)` >>
  `!pa. MEM pa actions ==> pa.pa_phi_out IN le_stage_G su original 0` by
    (ACCEPT_TAC (SIMP_RULE bool_ss [ASSUME “le_stage_collected su original 0 = (actions,out_supply,blocks)”, pairTheory.FST]
       (GEN “pa:phi_action” (BETA_RULE (Q.INST [`su` |-> `su`, `fn` |-> `original`, `k` |-> `0`] le_stage_action_in_fresh))))) >>
  mp_tac (BETA_RULE (Q.INST [`original` |-> `original`, `fn` |-> `original`,
    `out` |-> `le_stage_fn su original 1`, `oes` |-> `es`, `oi` |-> `i`, `os` |-> `s`,
    `ex` |-> `mem_check_exempt`, `PG` |-> `PG`, `gs` |-> `gs`,
    `orig` |-> `source_block`, `bb` |-> `source_block`, `tb` |-> `target_block`, `ctx` |-> `le_stage_snapshot original 0`,
    `visit` |-> `le_stage_visit su original 0`, `result` |-> `le_stage_result original 0`,
    `m` |-> `le_stage_max_id su original 0`, `H` |-> `le_stage_H su original 0`,
    `G` |-> `le_stage_G su original 0`, `actions` |-> `actions`, `su'` |-> `out_supply`,
    `blocks` |-> `blocks`] o2LoadElimGraphGhostsScratchTheory.le_frozen_round_active_step_ghosts_at)) >>
  impl_tac >-
    (let
       val zero = ASSUME “le_round_at su original 0 = (original,su)”
       val normalize = [zero, pairTheory.FST, pairTheory.SND, GSYM arithmeticTheory.ONE,
         DECIDE “0 < 5”, arithmeticTheory.SUB_EQUAL_0, arithmeticTheory.ADD_CLAUSES]
     in
       rule_assum_tac (SIMP_RULE bool_ss normalize) >> SIMP_TAC bool_ss normalize
     end >>
     rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE))
     >- (qexistsl [`source_block`, `source_block`] >>
         qpat_assum `lookup_block s.vs_current_bb original.fn_blocks = SOME source_block`
           (fn th => SIMP_TAC bool_ss [th]))
     >- metis_tac[]
     >- metis_tac[optionTheory.SOME_11]
     >- ASM_SIMP_TAC bool_ss[]
     >- (`(le_stage_snapshot original 0).lctx_addr_space = AddrSp_Memory` by metis_tac[] >>
         qpat_x_assum `le_frozen_lattice_ghost_sound _ _ _ _ _ _ _ _ _ _` mp_tac >>
         SIMP_TAC bool_ss [ASSUME “(le_stage_snapshot original 0).lctx_addr_space = AddrSp_Memory”])
     >> qpat_assum `EVERY _ (fn_insts original)`
          (ACCEPT_TAC o SIMP_RULE bool_ss [listTheory.EVERY_MEM])) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `lift_result _ _ _ (step_inst fuel C i s) _`
    (mp_tac o REWRITE_RULE [ASSUME “step_inst fuel C j t = OK t_next”]) >>
  Cases_on `step_inst fuel C i s` >>
  SIMP_TAC bool_ss [stateEquivTheory.lift_result_def] >> strip_tac >>
  rename1 `step_inst fuel C i s = OK source_post` >>
  `i.inst_opcode <> INVOKE` by metis_tac[loadElimOriginHelpersTheory.load_elim_inst_invoke] >>
  `active_inst original i s` by
    (qpat_assum `le_occ_prefix C (le_stage_fn su original 0) s0 es i s`
       (ACCEPT_TAC o MATCH_MP loadElimOccurrenceTheory.le_occ_prefix_active o
        SIMP_RULE bool_ss [ASSUME “le_round_at su original 0 = (original,su)”, pairTheory.FST])) >>
  `s.vs_inst_idx < LENGTH source_block.bb_instructions /\ EL s.vs_inst_idx source_block.bb_instructions = i` by
    (mp_tac (MATCH_MP loadElimOccurrenceTheory.le_active_inst_lookup
       (CONJ (ASSUME “wf_function original”) (ASSUME “active_inst original i s”))) >>
     simp[ASSUME “lookup_block s.vs_current_bb original.fn_blocks = SOME source_block”]) >>
  `~is_terminator i.inst_opcode` by metis_tac[] >>
  conj_tac >-
    (qexistsl [`source_block`,`source_post`] >>
     let
       val zero = ASSUME “le_round_at su original 0 = (original,su)”
       val collect = ASSUME “le_stage_collected su original 0 = (actions,out_supply,blocks)”
       val dfg = ASSUME “(le_stage_snapshot original 0).lctx_dfg = dfg_build_function original”
       val normalize = [collect, zero, dfg, pairTheory.FST, pairTheory.SND, UNWIND_THM2]
       val capture = INST_TYPE [alpha |-> numSyntax.num]
         loadElimCaptureStepsTheory.le_latest_captures_transformed_step
       val step = Q.INST [`t` |-> `t`, `inst` |-> `i`, `target` |-> `j`,
         `run_ctx` |-> `C`, `fuel` |-> `fuel`, `G` |-> `le_stage_G su original 0`,
         `fn` |-> `original`] capture
     in
       rule_assum_tac (SIMP_RULE bool_ss normalize) >> SIMP_TAC bool_ss normalize >>
       rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       match_mp_tac (SIMP_RULE bool_ss normalize (BETA_RULE step))
     end >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qpat_assum `DISJOINT _ (set (fn_all_vars original) UNION set (fn_all_vars original))`
           (ACCEPT_TAC o SIMP_RULE bool_ss [pred_setTheory.DISJOINT_UNION']))
     >- metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
     metis_tac[listTheory.EL_MEM]) >>
  qpat_x_assum `?live selected graph rename. le_load_copy_graph _ _ graph /\ _` strip_assume_tac >>
  qexistsl [`live`,`selected`,`graph`,`rename`] >>
  SIMP_TAC bool_ss [ASSUME “le_stage_collected su original 0 = (actions,out_supply,blocks)”,
    ASSUME “le_round_at su original 0 = (original,su)”, pairTheory.FST, pairTheory.SND] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `!pa. MEM pa selected ==> ?recv recv'. compute_phi_action _ _ _ _ _ _ _ = _`
    (ACCEPT_TAC o SIMP_RULE bool_ss [ASSUME “le_round_at su original 0 = (original,su)”,
      pairTheory.FST, pairTheory.SND])
QED

Theorem le_later_link_next:
  0 < k /\ k < 5 /\
  ^le_static_in C original s0 su R /\
  ^le_round_static C original s0 su k /\ ^le_round_static C original s0 su (SUC k) /\
  le_occ_prefix C original s0 oes oi os /\
  EVERY (le_occ_nonexempt mem_check_exempt original) oes /\
  ~mem_check_exempt original oi os /\
  le_stage_link C original s0 su oes os k es i s t /\
  active_inst (le_stage_fn su original (SUC k)) j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C j t = OK t_next ==>
  ^le_link_back C original s0 su k es i s fuel t_next /\
  ^le_selected_at original su k es i s os j (\_. T)
Proof
  BETA_TAC >> strip_tac >>
  strip_assume_tac (MATCH_MP
    (Q.INST [`su` |-> `su`, `fn` |-> `original`] le_stage_snapshot_ok) (ASSUME “k < 5”)) >>
  drule le_round_at_suc >> disch_then (qspecl_then [`su`,`original`] assume_tac) >>
  qpat_assum `le_stage_link _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [le_stage_link_def]) >>
  qabbrev_tac `current_fn = le_stage_fn su original k` >>
  qabbrev_tac `next_fn = le_stage_fn su original (SUC k)` >>
  qabbrev_tac `snapshot = le_stage_snapshot original k` >>
  qabbrev_tac `fresh = le_stage_G su original k` >>
  rename1 `lookup_block os.vs_current_bb original.fn_blocks = SOME orig_block` >>
  rename1 `lookup_block s.vs_current_bb current_fn.fn_blocks = SOME source_block` >>
  rename1 `lookup_block t.vs_current_bb next_fn.fn_blocks = SOME target_block` >>
  `os.vs_current_bb = s.vs_current_bb /\ s.vs_current_bb = t.vs_current_bb` by
    metis_tac[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
  `LENGTH orig_block.bb_instructions <= LENGTH source_block.bb_instructions` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  `s.vs_inst_idx + LENGTH orig_block.bb_instructions = os.vs_inst_idx + LENGTH source_block.bb_instructions` by
    metis_tac[optionTheory.SOME_11] >>
  `s.vs_inst_idx = LENGTH source_block.bb_instructions - LENGTH orig_block.bb_instructions + os.vs_inst_idx` by decide_tac >>
  `fn_entry_state current_fn s0` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `snapshot.lctx_addr_space <> AddrSp_Memory` by metis_tac[DECIDE “0 < k ==> k <> 0”] >>
  `s0.vs_call_ctx.cc_static ==> !fuel u. run_blocks fuel C current_fn s0 <> Abort ExHalt_abort u` by
    (strip_tac >> qx_genl_tac [`run_fuel`, `abort_state`] >> strip_tac >>
     qpat_assum `!fuel. lift_result _ _ _ (run_blocks fuel C original s0) (run_blocks fuel C current_fn s0)`
       (qspec_then `run_fuel` mp_tac) >>
     qpat_assum `s0.vs_call_ctx.cc_static ==> !fuel u. run_blocks fuel C original s0 <> Abort ExHalt_abort u`
       (mp_tac o SPEC “run_fuel:num” o C MATCH_MP (ASSUME “s0.vs_call_ctx.cc_static”)) >>
     Cases_on `run_blocks run_fuel C original s0` >>
     simp[stateEquivTheory.lift_result_def,
       ASSUME “run_blocks run_fuel C current_fn s0 = Abort ExHalt_abort abort_state”]) >>
  `DISJOINT fresh (set (fn_all_vars original) UNION set (fn_all_vars current_fn))` by
    (mp_tac (Q.INST [`original` |-> `original`, `fn` |-> `current_fn`,
       `su` |-> `le_stage_supply su original k`, `visit` |-> `le_stage_visit su original k`,
       `g` |-> `cfg_analyze original`, `result` |-> `le_stage_result original k`]
       loadElimRoundCompositionTheory.le_round_disjoint) >>
     simp[Abbr `fresh`, Abbr `current_fn`] >> metis_tac[]) >>
  Cases_on `le_stage_collected su original k` >> PairCases_on `r` >>
  rename1 `le_stage_collected su original k = (actions,out_supply,blocks)` >>
  `le_stage_actions su original k = actions` by
    simp[ASSUME “le_stage_collected su original k = (actions,out_supply,blocks)”] >>
  qpat_assum `le_latest_captures _ _ _ _ _ _ _ es t`
    (assume_tac o SUBS [ASSUME “le_stage_actions su original k = actions”]) >>
  mp_tac (BETA_RULE (Q.INST [`original` |-> `original`, `fn` |-> `current_fn`,
    `out` |-> `next_fn`, `ex` |-> `mem_check_exempt`, `Ginv` |-> `\_. T`,
    `orig` |-> `orig_block`, `bb` |-> `source_block`, `tb` |-> `target_block`,
    `su` |-> `le_stage_supply su original k`, `ctx` |-> `snapshot`,
    `visit` |-> `le_stage_visit su original k`, `result` |-> `le_stage_result original k`,
    `m` |-> `le_stage_max_id su original k`, `H` |-> `le_stage_H su original k`,
    `G` |-> `fresh`, `actions` |-> `actions`, `su'` |-> `out_supply`, `blocks` |-> `blocks`]
    loadElimRoundHistoryTheory.le_frozen_round_active_step_at)) >>
  impl_tac >-
    (SIMP_TAC bool_ss [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     let val normalize = [Abbr `snapshot`, Abbr `current_fn`, Abbr `next_fn`, Abbr `fresh`,
       ASSUME “k < 5”, pairTheory.FST, UNWIND_THM2]
     in rule_assum_tac (SIMP_RULE bool_ss normalize) >> SIMP_TAC bool_ss normalize end >>
     rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE o REWRITE_RULE [listTheory.EVERY_MEM]))
     >- (qexistsl [`orig_block`,`source_block`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
     >> metis_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `lift_result _ _ _ (step_inst fuel C i s) _`
    (mp_tac o REWRITE_RULE [ASSUME “step_inst fuel C j t = OK t_next”]) >>
  Cases_on `step_inst fuel C i s` >> SIMP_TAC bool_ss [stateEquivTheory.lift_result_def] >> strip_tac >>
  rename1 `step_inst fuel C i s = OK source_post` >>
  `i.inst_opcode <> INVOKE` by metis_tac[loadElimOriginHelpersTheory.load_elim_inst_invoke] >>
  `~is_terminator i.inst_opcode` by metis_tac[] >>
  `active_inst current_fn i s` by metis_tac[loadElimOccurrenceTheory.le_occ_prefix_active] >>
  `s.vs_inst_idx < LENGTH source_block.bb_instructions /\ EL s.vs_inst_idx source_block.bb_instructions = i` by
    (mp_tac (MATCH_MP loadElimOccurrenceTheory.le_active_inst_lookup
       (CONJ (ASSUME “wf_function current_fn”) (ASSUME “active_inst current_fn i s”))) >>
     simp[ASSUME “lookup_block s.vs_current_bb current_fn.fn_blocks = SOME source_block”]) >>
  conj_tac >-
    (qexistsl [`source_block`,`source_post`] >>
     let val normalize = [Abbr `snapshot`, Abbr `current_fn`, Abbr `fresh`, UNWIND_THM2]
     in rule_assum_tac (SIMP_RULE bool_ss normalize) >> SIMP_TAC bool_ss normalize end >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     match_mp_tac (BETA_RULE (Q.INST [`t` |-> `t`, `inst` |-> `i`, `target` |-> `j`,
       `run_ctx` |-> `C`, `fuel` |-> `fuel`, `G` |-> `le_stage_G su original k`,
       `fn` |-> `le_stage_fn su original k`] loadElimCaptureStepsTheory.le_latest_captures_transformed_step)) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qpat_assum `DISJOINT (le_stage_G su original k) (_ UNION _)`
           (mp_tac o REWRITE_RULE [pred_setTheory.DISJOINT_UNION']) >> disch_then (ACCEPT_TAC o CONJUNCT2))
     >- (ACCEPT_TAC (GEN “pa:phi_action” (BETA_RULE (Q.INST
           [`su` |-> `su`, `fn` |-> `original`] le_stage_action_in_fresh))))
     >- metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
     metis_tac[listTheory.EL_MEM]) >>
  qpat_x_assum `?live selected graph rename. le_load_copy_graph _ _ graph /\ _` strip_assume_tac >>
  qexistsl [`live`,`selected`,`graph`,`rename`] >>
  SIMP_TAC bool_ss [GSYM (Abbr `snapshot`), GSYM (Abbr `current_fn`),
    ASSUME “le_stage_collected su original k = (actions,out_supply,blocks)”, pairTheory.FST] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val le_in = subst [``j:num`` |-> ``pos:num``]
  (fst (dest_imp (o2RunStageTermsLib.stage ``CFP_Simple VP_LoadElimination``
       ``[16; 25]`` ``o2_stale_run_ok C vs``)));

val le_pullback_in = “
  ^le_in /\ o2_setfmp_run_ok C vs /\
  (!f cs. MEM f C.ctx_functions /\ fn_entry_state f cs /\
          fn_entry_inv (raw_reachable vs) C f cs ==>
     le_sites_ok C f cs)”;

val le_supply_match = “
  LENGTH supplies = LENGTH C.ctx_functions /\
  LIST_REL
    (\(su,fn) fn'.
      ?observed out.
        fn_pass_step rpolicy (CFP_Simple VP_LoadElimination) observed su fn out /\
        out.fpo_function = fn')
    (ZIP (supplies,C.ctx_functions)) C'.ctx_functions”;

val le_stage_in = “^le_pullback_in /\ ^le_supply_match”;
val le_q = “\G tn (fn:ir_function) (i:instruction) s. ~decode_stop G tn fn s”;
val le_back = “pullback_or_stopped F ^le_q vs C (le_run_pair vs C C' supplies)”;

Theorem le_whole_stage_entry_case:
  ^le_stage_in ==>
  (!name fn lbl inst s1.
     C'.ctx_entry = SOME name /\
     lookup_function name C'.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     enters_block fn
       (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s1 /\
     active_inst fn inst s1 ==>
     ^le_back [] [] FEMPTY entry_taint fn inst s1)
Proof
  cheat
QED

Theorem le_whole_stage_next_deleted_store:
  ^le_stage_in /\
  frame_reachable_while F ^le_q vs C osk PG G tn original i s /\
  ^le_q G tn original i s /\
  le_run_pair vs C C' supplies osk PG G tn original i s stk PG G' tn' target j t /\
  active_inst target j t /\ ^le_q G' tn' target j t /\
  MEM i.inst_opcode [MSTORE; SSTORE; TSTORE] /\ j = mk_nop_inst i /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t_next /\
  active_inst target j_next (t_next with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^le_back stk PG (step_prov PG G' j t_next)
    (mode_step_taint F j t t_next tn') target j_next
    (t_next with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  cheat
QED

Theorem le_tail_step:
  ^le_stage_in /\
  frame_reachable_while F ^le_q vs C osk PG G tn original i s /\
  ^le_q G tn original i s /\
  le_run_pair vs C C' supplies osk PG G tn original i s stk PG G' tn' target j t /\
  in_revert_forward original s /\
  active_inst target j t /\ ^le_q G' tn' target j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t_next /\
  active_inst target j_next (t_next with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ^le_back stk PG (step_prov PG G' j t_next)
    (mode_step_taint F j t t_next tn') target j_next
    (t_next with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  cheat
QED

Theorem le_whole_stage_next_case:
  ^le_stage_in ==>
  (!stk PG G tn fn inst inst' s s' fuel.
     ^le_back stk PG G tn fn inst s /\
     active_inst fn inst s /\ ^le_q G tn fn inst s /\
     ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
     step_inst fuel C' inst s = OK s' /\
     active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
     ^le_back stk PG (step_prov PG G inst s')
       (mode_step_taint F inst s s' tn) fn inst'
       (s' with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  cheat
QED

Theorem le_whole_stage_block_case:
  ^le_stage_in ==>
  (!stk PG G tn fn inst inst' s s' s1 fuel.
     ^le_back stk PG G tn fn inst s /\
     active_inst fn inst s /\ ^le_q G tn fn inst s /\
     is_terminator inst.inst_opcode /\ step_inst fuel C' inst s = OK s' /\
     ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
     ^le_back stk PG (entry_prov fn s' G)
       (entry_taint_vars fn s' tn) fn inst' s1)
Proof
  cheat
QED

Theorem le_whole_stage_call_case:
  ^le_stage_in ==>
  (!stk PG G tn caller inv s nm ops callee args cs s1 inst.
     ^le_back stk PG G tn caller inv s /\
     active_inst caller inv s /\ ^le_q G tn caller inv s /\
     inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm C'.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
     enters_block callee cs s1 /\ active_inst callee inst s1 ==>
     ^le_back
       (<| cf_fn := caller; cf_inst := inv; cf_state := s;
           cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
       (MAP (op_prov G) ops) FEMPTY
       (callee_entry_taint F G tn callee inv) callee inst s1)
Proof
  cheat
QED

Triviality le_stopped_body_coordinates:
  wf_function fn /\ wf_function target /\
  le_round_body_rewrites fn target /\ le_round_points fn target /\
  le_round_position fn target H s t ==>
  ?bb tb d.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb target.fn_blocks = SOME tb /\
    LENGTH tb.bb_instructions = d + LENGTH bb.bb_instructions /\
    t.vs_inst_idx = d + s.vs_inst_idx /\
    !n. n < LENGTH bb.bb_instructions ==>
      le_round_inst_rewrite (EL n bb.bb_instructions) (EL (d + n) tb.bb_instructions)
Proof
  BETA_TAC >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by
    fs[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  rename1 `lookup_block t.vs_current_bb target.fn_blocks = SOME tb` >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  qexistsl_tac [`bb`, `tb`, `LENGTH tb.bb_instructions - LENGTH bb.bb_instructions`] >>
  asm_rewrite_tac[] >>
  rpt conj_tac
  >- decide_tac
  >- decide_tac >>
  gen_tac >> strip_tac >>
  qpat_assum `!lbl bb tb n. _ ==> le_round_inst_rewrite _ _`
    (qspecl_then [`s.vs_current_bb`, `bb`, `tb`, `n`] match_mp_tac) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    ONCE_REWRITE_TAC [ASSUME “s.vs_current_bb = t.vs_current_bb”] >> first_assum ACCEPT_TAC]
QED

Triviality le_stopped_kept_read_window:
  LENGTH ys = d + LENGTH xs /\
  (!n. n < LENGTH xs ==> le_round_inst_rewrite (EL n xs) (EL (d + n) ys)) /\
  EL (d + k) ys = EL k xs /\ read_window_anchored xs k m ==>
  read_window_anchored ys (d + k) (d + m)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `read_window_anchored xs k m`
    (strip_assume_tac o PURE_REWRITE_RULE [decodeAbortDefsTheory.read_window_anchored_def]) >>
  `!i. i < LENGTH xs /\
       (pure_decode_opcode (EL i xs).inst_opcode \/ MEM (EL i xs).inst_opcode [ASSERT; NOP]) ==>
       EL (d + i) ys = EL i xs` by
    (rpt strip_tac >>
     qpat_assum `!n. n < LENGTH xs ==> le_round_inst_rewrite _ _` (qspec_then `i` mp_tac) >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `!i v. i < LENGTH xs /\ MEM v (EL (d+i) ys).inst_outputs ==>
       MEM v (EL i xs).inst_outputs` by
    (rpt strip_tac >>
     qpat_assum `!n. n < LENGTH xs ==> le_round_inst_rewrite _ _` (qspec_then `i` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >>
     fs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def]) >>
  `!v l h. ~writes_between xs v l h ==> ~writes_between ys v (d+l) (d+h)` by
    (PURE_REWRITE_TAC [decodeAbortDefsTheory.writes_between_def] >>
     rpt gen_tac >> disch_tac >> disch_then (qx_choose_then `i` strip_assume_tac) >>
     `l <= i-d /\ i-d < h /\ i-d < LENGTH xs /\ d + (i-d) = i` by decide_tac >>
     `MEM v (EL (i-d) xs).inst_outputs` by metis_tac[] >>
     qpat_assum `~(?i. l <= i /\ _)` (mp_tac o CONV_RULE NOT_EXISTS_CONV) >>
     disch_then (qspec_then `i-d` mp_tac) >> asm_rewrite_tac[]) >>
  `!j u. RTC (pure_dda_step xs) j u ==>
       j < LENGTH xs /\ EL (d+j) ys = EL j xs ==>
       u < LENGTH xs /\ EL (d+u) ys = EL u xs /\ RTC (pure_dda_step ys) (d+j) (d+u)` by
    (ho_match_mp_tac relationTheory.RTC_INDUCT >> simp[] >>
     qx_genl_tac [`j`,`p`,`u`] >> rpt strip_tac >>
     qpat_x_assum `pure_dda_step xs j p`
       (strip_assume_tac o PURE_REWRITE_RULE [decodeAbortDefsTheory.pure_dda_step_def]) >>
     `p < LENGTH xs /\ EL (d+p) ys = EL p xs` by metis_tac[arithmeticTheory.LESS_TRANS] >>
     `RTC (pure_dda_step ys) (d+p) (d+u)` by metis_tac[] >>
     `pure_dda_step ys (d+j) (d+p)` by
       (simp[decodeAbortDefsTheory.pure_dda_step_def] >>
        qexists_tac `v` >> simp[] >>
        `SUC (d+p) = d + SUC p` by decide_tac >> metis_tac[]) >>
     metis_tac[relationTheory.RTC_RULES]) >>
  `!a b. MIN (d+a) (d+b) = d + MIN a b /\ MAX (d+a) (d+b) = d + MAX a b` by
    (simp[arithmeticTheory.MIN_DEF, arithmeticTheory.MAX_DEF, arithmeticTheory.LT_ADD_LCANCEL] >> rw[]) >>
  `!zs at p v. anchored_before zs at p v ==> zs = xs /\ at = k ==>
       anchored_before ys (d+at) (d+p) v` by
    (ho_match_mp_tac decodeAbortDefsTheory.anchored_before_ind >> conj_tac
     >- (qx_genl_tac [`zs`,`at`,`p`,`v`,`u`,`j`] >>
         disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
         `j < LENGTH xs /\ EL (d+j) ys = EL j xs` by
           (conj_tac >- decide_tac >> fs[] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
         `EL (d+u) ys = EL u xs /\ RTC (pure_dda_step ys) (d+j) (d+u)` by metis_tac[] >>
         match_mp_tac (Q.SPECL [`ys`,`d+k`,`d+p`,`v`,`d+u`,`d+j`]
           (cj 1 decodeAbortDefsTheory.anchored_before_rules)) >>
         asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
     qx_genl_tac [`zs`,`at`,`p`,`v`,`i`] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
     FULL_SIMP_TAC bool_ss [arithmeticTheory.MIN_LT] >>
     `i < LENGTH xs` by decide_tac >>
     `EL (d+i) ys = EL i xs` by
       (qpat_assum `!i. i < LENGTH xs /\ _ ==> EL _ ys = _` match_mp_tac >> simp[]) >>
     match_mp_tac (Q.SPECL [`ys`,`d+k`,`d+p`,`v`,`d+i`]
       (cj 2 decodeAbortDefsTheory.anchored_before_rules)) >>
     `SUC (d+i) = d + SUC i` by decide_tac >>
     asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  PURE_REWRITE_TAC [decodeAbortDefsTheory.read_window_anchored_def] >>
  `EL (d+m) ys = EL m xs` by
    (qpat_assum `!i. i < LENGTH xs /\ _ ==> EL _ ys = _` match_mp_tac >> simp[]) >>
  asm_rewrite_tac[] >> rpt conj_tac >- decide_tac >- decide_tac >>
  qx_gen_tac `p'` >> strip_tac >>
  qabbrev_tac `p = p' - d` >>
  `p' = d+p /\ k < p /\ p <= m /\ p < LENGTH xs` by (qunabbrev_tac `p` >> decide_tac) >>
  qpat_x_assum `p' = d+p` SUBST_ALL_TAC >>
  qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `p` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EL (d+p) ys = EL p xs` by
    (qpat_assum `!i. i < LENGTH xs /\ _ ==> EL _ ys = _` match_mp_tac >> fs[]) >>
  asm_rewrite_tac[] >> gen_tac >> disch_tac >>
  qpat_assum `!v. MEM (Var v) (EL p xs).inst_operands ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac
  >- (rename1 `i < p` >> DISJ1_TAC >> qexists_tac `d+i` >>
      `EL (d+i) ys = EL i xs` by
        (Cases_on `i = k` >> simp[] >>
         qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `i` mp_tac) >>
         impl_tac >- decide_tac >> strip_tac >> metis_tac[listTheory.MEM, arithmeticTheory.LESS_TRANS]) >>
      simp[]) >>
  DISJ2_TAC >> metis_tac[]
QED

Triviality le_stopped_position_alloc_bound:
  le_round_position fn target H s t ==> alloc_bound_ok s t
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `le_padded_control H _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized]) >>
  qpat_assum `padded_exec_equiv H s t`
    (mp_tac o MATCH_MP o1FrameLockstepTheory.execution_frame_fields o cj 3 o
      PURE_REWRITE_RULE [loadElimMemoryRelTheory.padded_exec_equiv_def]) >>
  simp[o2PtrRunDriverTheory.alloc_bound_ok_def, ptrDisciplineTheory.allocas_from_def,
    ptrDisciplineTheory.allocas_below_fmp_def] >> metis_tac[]
QED

val le_return_inputs = “\C caller inv child ret child_end fuel post.
  inv.inst_opcode = INVOKE /\
  (?nm ops args entry.
    decode_invoke inv = SOME (nm,ops) /\
    lookup_function nm C.ctx_functions = SOME child /\
    eval_operands ops caller = SOME args /\
    setup_callee child args caller = SOME entry /\
    run_blocks fuel C child entry = IntRet ret child_end) /\
  bind_outputs inv.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller child_end)) = SOME post /\
  step_inst fuel C inv caller = OK post”;

Theorem le_whole_stage_return_source:
  EVERY wf_function C.ctx_functions /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  MEM child C.ctx_functions /\
  DISJOINT (le_stage_H su_child child 5) (set (fn_all_vars child)) /\
  frame_reachable F vs C (f::stk) PG G tn child ri s /\
  active_inst child ri s /\ active_inst (le_stage_fn su_child child 5) j t /\
  ri = j /\ le_round_position child (le_stage_fn su_child child 5)
    (le_stage_H su_child child 5) s t /\
  le_padded_control Hcaller (f.cf_state with vs_inst_idx := 0)
    (tcaller with vs_inst_idx := 0) /\
  step_inst return_fuel C' j t = IntRet ret target_end /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state tcaller target_end)) = SOME target_post ==>
  ?invoke_fuel child_end source_post.
    step_inst return_fuel C ri s = IntRet ret child_end /\
    padded_exec_equiv (le_stage_H su_child child 5) child_end target_end /\
    ^le_return_inputs C f.cf_state f.cf_inst child ret child_end invoke_fuel source_post
Proof
  strip_tac >> qpat_x_assum `ri = j` (SUBST_ALL_TAC o SYM) >>
  `ri.inst_opcode <> INVOKE` by metis_tac[ptrSafeRunTheory.step_inst_intret_not_invoke] >>
  `step_inst_base ri t = IntRet ret target_end` by fs[step_inst_non_invoke] >>
  `ri.inst_opcode <> MEMTOP` by
    (drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >> simp[]) >>
  `!v. MEM (Var v) ri.inst_operands ==> lookup_var v s = lookup_var v t` by
    (rpt strip_tac >>
     `?bb. MEM bb child.fn_blocks /\ MEM ri bb.bb_instructions` by
       metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts,
         venomFnInstsProofsTheory.fn_insts_mem_block] >>
     `MEM v (fn_all_vars child)` by metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars] >>
     fs[loadElimPaddedCallsTheory.le_padded_control_normalized,
        loadElimMemoryRelTheory.padded_exec_equiv_def, pred_setTheory.IN_DISJOINT] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`V` |-> `le_stage_H su_child child 5`, `s` |-> `s`,
    `t` |-> `t`, `i` |-> `ri`, `C` |-> `C`, `fuel` |-> `return_fuel`]
    loadElimPaddedCallsTheory.le_padded_same_step_normalized) >>
  impl_tac >- asm_rewrite_tac[] >>
  `step_inst return_fuel C ri t = IntRet ret target_end` by fs[step_inst_non_invoke] >>
  asm_rewrite_tac[] >>
  Cases_on `step_inst return_fuel C ri s` >>
  simp[stateEquivTheory.lift_result_def] >> strip_tac >>
  qpat_x_assum `_ = ret` SUBST_ALL_TAC >>
  rename1 `step_inst return_fuel C ri s = IntRet ret child_end` >>
  drule frameRawProjectionTheory.frame_reachable_prefix_stack >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `matched_prefix_stack _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [frameRawProjectionTheory.matched_prefix_stack_def]) >>
  drule_all frameExecutionPrefixTheory.execution_prefix_return >> strip_tac >>
  rename1 `run_blocks invoke_fuel C child entry = IntRet ret child_end` >>
  `?source_post. bind_outputs f.cf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state f.cf_state child_end)) = SOME source_post` by
    (qpat_x_assum `bind_outputs _ _ _ = SOME target_post` mp_tac >>
     simp[bind_outputs_def, AllCaseEqs()]) >>
  qexistsl_tac [`invoke_fuel`, `source_post`] >>
  asm_rewrite_tac[] >> conj_tac
  >- metis_tac[] >>
  metis_tac[frameInvokeReturnTheory.matched_run_invoke_return]
QED

Triviality le_return_link_instruction:
  wf_function original /\ wf_function fn /\ le_round_body_rewrites original fn /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\
     ob.bb_label = bb.bb_label ==> LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions) /\
  le_round_position original fn H os s /\
  active_inst original invoke_inst os /\ active_inst fn i s /\
  invoke_inst.inst_opcode = INVOKE ==>
  i = invoke_inst
Proof
  strip_tac >>
  `os.vs_current_bb = s.vs_current_bb` by
    metis_tac[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
  `get_instruction bb os.vs_inst_idx = SOME invoke_inst /\
    get_instruction tb s.vs_inst_idx = SOME i` by
    (simp[get_instruction_def] >>
     metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup, optionTheory.SOME_11]) >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  mp_tac (Q.INST [`fn` |-> `original`, `out` |-> `fn`, `n` |-> `os.vs_inst_idx`,
    `m` |-> `s.vs_inst_idx`, `bb` |-> `bb`, `tb` |-> `tb`, `lbl` |-> `s.vs_current_bb`,
    `i` |-> `invoke_inst`] loadElimStaticPointClosureTheory.le_round_body_rewrite_at) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (qx_choose_then `rewritten` strip_assume_tac) >>
  `rewritten = i` by metis_tac[optionTheory.SOME_11] >> gvs[]
QED

Triviality le_return_virtual_bind:
  ^le_return_inputs C os invoke_inst child ret child_end invoke_fuel source_post /\
  padded_exec_equiv H os t /\
  (!nm ops. decode_invoke invoke_inst = SOME (nm,ops) ==>
     eval_operands ops os = eval_operands ops t) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts child) /\
  padded_exec_equiv Hchild child_end target_end /\
  bind_outputs invoke_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t target_end)) = SOME target_post ==>
  ?post. step_inst invoke_fuel C invoke_inst t = OK post /\
    padded_exec_equiv {} post target_post
Proof
  BETA_TAC >> strip_tac >>
  `eval_operands ops t = SOME args` by metis_tac[] >>
  drule_all loadElimPaddedCallsTheory.le_padded_setup_total >>
  disch_then (qx_choose_then `virt_entry` strip_assume_tac) >>
  `?virt_end. run_blocks invoke_fuel C child virt_entry = IntRet ret virt_end /\
    padded_exec_equiv {} child_end virt_end` by
    (mp_tac (Q.INST [`s` |-> `entry`, `t` |-> `virt_entry`, `fn` |-> `child`,
       `fuel` |-> `invoke_fuel`, `C` |-> `C`] loadElimPaddedCallsTheory.le_padded_run_blocks) >>
     asm_rewrite_tac[] >> Cases_on `run_blocks invoke_fuel C child virt_entry` >>
     simp[stateEquivTheory.lift_result_def] >> metis_tac[]) >>
  `padded_exec_equiv Hchild target_end virt_end` by
    metis_tac[loadElimMemoryRelTheory.padded_exec_equiv_sym,
      loadElimMemoryRelTheory.padded_exec_equiv_trans,
      loadElimPaddedCallsTheory.le_padded_full_weaken] >>
  `le_padded_control {} t t` by
    simp[loadElimPaddedNoncallTheory.le_padded_control_def, loadElimMemoryRelTheory.padded_exec_equiv_refl] >>
  `le_padded_control {} (adopt_return_fmp ret (merge_callee_state t target_end))
    (adopt_return_fmp ret (merge_callee_state t virt_end))` by
    metis_tac[loadElimPaddedCallsTheory.le_padded_return_control] >>
  drule_all loadElimPaddedCallsTheory.le_padded_bind_total >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  qexists_tac `post` >> conj_tac
  >- metis_tac[frameInvokeReturnTheory.matched_run_invoke_return] >>
  fs[loadElimPaddedNoncallTheory.le_padded_control_def] >>
  metis_tac[loadElimMemoryRelTheory.padded_exec_equiv_sym]
QED

Triviality le_padded_lookup_agree:
  padded_exec_equiv A s t /\ v NOTIN A ==> lookup_var v s = lookup_var v t
Proof
  simp[loadElimMemoryRelTheory.padded_exec_equiv_def] >> metis_tac[]
QED

Triviality le_stopped_same_decode_step:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  le_padded_control H (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN H) /\
  step_inst_base inst s = OK u ==>
  ?v. step_inst_base inst t = OK v /\
      le_padded_control H (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> INVOKE` by
    fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
  `!v. MEM (Var v) inst.inst_operands ==> lookup_var v s = lookup_var v t` by
    (fs[loadElimPaddedCallsTheory.le_padded_control_normalized] >> metis_tac[le_padded_lookup_agree]) >>
  mp_tac (Q.INST [`V` |-> `H`, `i` |-> `inst`, `fuel` |-> `0`,
    `C` |-> `ARB with ctx_functions := []`] loadElimPaddedCallsTheory.le_padded_same_step_normalized) >>
  Cases_on `step_inst_base inst t` >>
  fs[step_inst_non_invoke, stateEquivTheory.lift_result_def]
QED

Triviality le_stopped_pure_slice:
  LENGTH ys = d + LENGTH xs /\
  (!i. i < LENGTH xs ==> le_round_inst_rewrite (EL i xs) (EL (d+i) ys)) /\
  (!inst v. MEM inst xs /\ MEM (Var v) inst.inst_operands ==> v NOTIN H) /\
  le_padded_control H (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  pure_decode_run (TAKE n (DROP k xs)) s ==>
  pure_decode_run (TAKE n (DROP (d+k) ys)) t
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!p. p < LENGTH xs /\
       (pure_decode_opcode (EL p xs).inst_opcode \/
         MEM (EL p xs).inst_opcode [ASSERT; NOP]) ==>
       EL (d+p) ys = EL p xs` by
    (rpt strip_tac >>
     qpat_assum `!i. i < LENGTH xs ==> le_round_inst_rewrite _ _` (qspec_then `p` mp_tac) >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\n k l u v. l = d+k /\
    le_padded_control H (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`]
    readWindowTransportTheory.pure_decode_slice_rel_transport)) >>
  impl_tac
  >- (conj_tac
      >- (qx_genl_tac [`r`,`p`,`q`,`u`,`v`] >> strip_tac >>
          `(EL p xs).inst_opcode = ASSERT` by fs[decodeAbortDefsTheory.decode_fault_at_def] >>
          `EL q ys = EL p xs` by metis_tac[listTheory.MEM] >>
          conj_tac >- decide_tac >>
          asm_rewrite_tac[] >>
          match_mp_tac (Q.INST [`inst` |-> `EL p xs`, `s` |-> `u`]
            readWindowTransportTheory.read_window_paired_fault) >>
          ASM_REWRITE_TAC[] >>
          simp[listTheory.LIST_REL_EL_EQN] >>
          rpt strip_tac >>
          irule loadElimPaddedNoncallTheory.le_padded_operand_agreement >>
          fs[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
          metis_tac[listTheory.EL_MEM, le_padded_lookup_agree]) >>
      qx_genl_tac [`r`,`p`,`q`,`u`,`v`,`post`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `EL q ys = EL p xs` by metis_tac[listTheory.MEM] >>
      asm_rewrite_tac[] >>
      conj_tac >- decide_tac >>
      `SUC q = d + SUC p` by decide_tac >>
      simp[] >>
      match_mp_tac (Q.INST [`s` |-> `u`, `u` |-> `post`] le_stopped_same_decode_step) >>
      asm_rewrite_tac[] >> conj_tac >- fs[] >>
      rpt strip_tac >> metis_tac[listTheory.EL_MEM]) >>
  disch_then (qspecl_then [`n`,`k`,`d+k`,`s`,`t`] mp_tac) >>
  asm_rewrite_tac[]
QED

Triviality le_stopped_relocation_source:
  le_frame_ghosts H G tn G' tn' /\
  (!v. v IN H ==> FLOOKUP G v = NONE /\ lookup_var v s = NONE) /\
  (!v. retpc_var target v ==> retpc_var fn v) /\
  le_padded_control H (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!v b sz. FLOOKUP G' v = SOME (b,sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!v w b sz. FLOOKUP G' v = SOME (b,sz) /\ FLOOKUP G' w = SOME (b,sz) /\ 0 < sz ==>
     reloc v = reloc w) /\
  (!v. ~retpc_var target v /\ op_taint tn' (Var v) = {} ==>
     lookup_var v rt = OPTION_MAP (reloc_var_val G' reloc v) (lookup_var v t)) /\
  (!v. ~retpc_var target v /\ IS_SOME (lookup_var v t) ==>
     IS_SOME (lookup_var v rt)) /\
  rt.vs_labels = t.vs_labels /\ rt.vs_call_ctx = t.vs_call_ctx /\
  rt.vs_returndata = t.vs_returndata /\ rt.vs_code = t.vs_code /\
  rt.vs_data_section = t.vs_data_section ==>
  ?rs.
    le_padded_control H (rs with vs_inst_idx := 0) (rt with vs_inst_idx := 0) /\
    (!v b sz. FLOOKUP G v = SOME (b,sz) ==>
       (reloc v = b \/ reloc v + sz < dimword (:256)) /\
       (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
    (!v w b sz. FLOOKUP G v = SOME (b,sz) /\ FLOOKUP G w = SOME (b,sz) /\ 0 < sz ==>
       reloc v = reloc w) /\
    (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v rs = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
    (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==>
       IS_SOME (lookup_var v rs)) /\
    rs.vs_labels = s.vs_labels /\ rs.vs_call_ctx = s.vs_call_ctx /\
    rs.vs_returndata = s.vs_returndata /\ rs.vs_code = s.vs_code /\
    rs.vs_data_section = s.vs_data_section
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[le_frame_ghosts_def, loadElimPaddedCallsTheory.le_padded_control_normalized] >>
  `!v. v NOTIN H ==> lookup_var v s = lookup_var v t` by metis_tac[le_padded_lookup_agree] >>
  qpat_assum `padded_exec_equiv H s t`
    (strip_assume_tac o REWRITE_RULE [loadElimMemoryRelTheory.padded_exec_equiv_def]) >>
  qpat_assum `execution_frame _ = execution_frame _`
    (strip_assume_tac o REWRITE_RULE [stateFrameTheory.execution_frame_eq_reconstruct,
      venom_state_component_equality]) >>
  qexists_tac `rt with vs_vars := DRESTRICT rt.vs_vars (COMPL H)` >>
  simp[loadElimPaddedCallsTheory.le_padded_control_normalized,
    loadElimMemoryRelTheory.padded_exec_equiv_def,
    stateFrameTheory.execution_frame_eq_reconstruct, venom_state_component_equality,
    venomStateTheory.lookup_var_def, finite_mapTheory.FLOOKUP_DRESTRICT,
    venomStateTheory.read_memory_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[optionTheory.NOT_SOME_NONE]
  >- metis_tac[optionTheory.NOT_SOME_NONE]
  >- (qx_gen_tac `v` >> Cases_on `v IN H`
      >- (simp[] >> strip_tac >>
          qpat_assum `!v. v IN H ==> FLOOKUP G v = NONE /\ lookup_var v s = NONE`
            (assume_tac o Q.SPEC `v`) >> fs[venomStateTheory.lookup_var_def] >> metis_tac[]) >>
      `FLOOKUP G v = FLOOKUP G' v` by metis_tac[] >>
      `reloc_var_val G reloc v = reloc_var_val G' reloc v` by
        simp[FUN_EQ_THM, ptrDisciplineTheory.reloc_var_val_def] >>
      simp[] >> strip_tac >>
      qpat_assum `!v. ~retpc_var target v /\ op_taint _ _ = {} ==> _`
        (qspec_then `v` mp_tac) >>
      fs[venomStateTheory.lookup_var_def, ptrDisciplineTheory.op_taint_def] >> metis_tac[])
  >- (qx_gen_tac `v` >> Cases_on `v IN H` >>
      fs[venomStateTheory.lookup_var_def] >> metis_tac[]) >>
  fs[]
QED

Triviality le_stopped_replay_window:
  LENGTH ys = d + LENGTH xs /\ k < LENGTH xs /\
  (!i. i < LENGTH xs ==> le_round_inst_rewrite (EL i xs) (EL (d+i) ys)) /\
  (!inst v. MEM inst xs /\ MEM (Var v) inst.inst_operands ==> v NOTIN H) /\
  le_padded_control H (rs with vs_inst_idx := 0) (rt with vs_inst_idx := 0) /\
  (EL (d+k) ys = EL k xs \/
   ((EL (d+k) ys).inst_opcode = ASSIGN /\
    MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] /\
    !out. (EL k xs).inst_outputs = [out] ==>
      ?w. step_inst_base (EL (d+k) ys) rt = OK (update_var out w rt))) /\
  (if MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] then
     ?m rs' out. read_window_anchored xs k m /\
       step_inst_base (EL k xs) rs = OK rs' /\ (EL k xs).inst_outputs = [out] /\
       !v. pure_decode_run (TAKE (m-k) (DROP (SUC k) xs))
         (update_var out v rs' with vs_inst_idx := SUC rs.vs_inst_idx)
   else pure_decode_run (DROP k xs) rs) ==>
  if MEM (EL (d+k) ys).inst_opcode [MLOAD; ILOAD; SHA3] then
    ?m rt' out. read_window_anchored ys (d+k) m /\
      step_inst_base (EL (d+k) ys) rt = OK rt' /\ (EL (d+k) ys).inst_outputs = [out] /\
      !v. pure_decode_run (TAKE (m-(d+k)) (DROP (SUC (d+k)) ys))
        (update_var out v rt' with vs_inst_idx := SUC rt.vs_inst_idx)
  else pure_decode_run (DROP (d+k) ys) rt
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!out w a b. le_padded_control H (a with vs_inst_idx := 0) (b with vs_inst_idx := 0) ==>
    le_padded_control H (update_var out w a with vs_inst_idx := 0)
      (update_var out w b with vs_inst_idx := 0)` by
    simp[GSYM instIdxIndepTheory.update_var_idx, loadElimPaddedNoncallTheory.le_padded_control_update_var] >>
  qpat_x_assum `if MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] then _ else _` mp_tac >>
  Cases_on `MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3]` >> asm_rewrite_tac[]
  >- (disch_then (qx_choosel_then [`m`,`after_read`,`out`] strip_assume_tac) >>
      Cases_on `EL (d+k) ys = EL k xs`
      >- (asm_rewrite_tac[] >>
          `!v. MEM (Var v) (EL k xs).inst_operands ==> v NOTIN H` by
            metis_tac[listTheory.EL_MEM] >>
          `?after_target. step_inst_base (EL k xs) rt = OK after_target /\
             le_padded_control H (after_read with vs_inst_idx := 0) (after_target with vs_inst_idx := 0)` by
            (match_mp_tac (Q.INST [`inst` |-> `EL k xs`, `s` |-> `rs`, `t` |-> `rt`,
               `u` |-> `after_read`] le_stopped_same_decode_step) >>
             asm_rewrite_tac[] >> metis_tac[listTheory.MEM]) >>
          qexistsl_tac [`d+m`,`after_target`,`out`] >>
          asm_rewrite_tac[] >>
          conj_tac >- metis_tac[le_stopped_kept_read_window] >>
          `(d+m)-(d+k) = m-k /\ SUC (d+k) = d + SUC k` by decide_tac >>
          asm_rewrite_tac[] >> qx_gen_tac `w` >>
          match_mp_tac (Q.INST [`s` |-> `update_var out w after_read with vs_inst_idx := SUC rs.vs_inst_idx`,
            `k` |-> `SUC k`] le_stopped_pure_slice) >>
          BETA_TAC >> simp[] >> metis_tac[]) >>
      qpat_x_assum `EL (d+k) ys = EL k xs \/ _`
        (strip_assume_tac o SIMP_RULE bool_ss [ASSUME “EL (d+k) ys <> EL k xs”]) >>
      qpat_assum `!out. (EL k xs).inst_outputs = [out] ==> _`
        (qx_choose_then `word` assume_tac o
         C MATCH_MP (ASSUME “(EL k xs).inst_outputs = [out]”) o Q.SPEC `out`) >>
      `?read_word. after_read = update_var out read_word rs` by
        metis_tac[decodeAbortDefsTheory.decode_read_step_result] >>
      pop_assum strip_assume_tac >>
      `update_var out word after_read = update_var out word rs` by simp[venomStateTheory.update_var_def] >>
      `pure_decode_run (TAKE (m-k) (DROP (SUC (d+k)) ys))
        (update_var out word rt with vs_inst_idx := SUC rt.vs_inst_idx)` by
        (`SUC (d+k) = d + SUC k` by decide_tac >>
         asm_rewrite_tac[] >>
         match_mp_tac (Q.INST [`s` |-> `update_var out word rs with vs_inst_idx := SUC rs.vs_inst_idx`,
           `k` |-> `SUC k`] le_stopped_pure_slice) >>
         BETA_TAC >> simp[] >> metis_tac[]) >>
      `d+k < LENGTH ys` by decide_tac >>
      `DROP (d+k) ys = EL (d+k) ys :: DROP (SUC (d+k)) ys` by
        simp[Once rich_listTheory.DROP_CONS_EL] >>
      asm_simp_tac (srw_ss()) [decodeAbortDefsTheory.pure_decode_run_def,
        decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
      metis_tac[decodeAbortDefsTheory.pure_decode_take_prefix]) >>
  disch_tac >> `EL (d+k) ys = EL k xs` by metis_tac[] >>
  asm_rewrite_tac[] >>
  `LENGTH (DROP k xs) <= LENGTH xs /\ LENGTH (DROP (d+k) ys) <= LENGTH xs` by
    (simp[listTheory.LENGTH_DROP] >> decide_tac) >>
  mp_tac (Q.INST [`n` |-> `LENGTH xs`, `s` |-> `rs`, `t` |-> `rt`] le_stopped_pure_slice) >>
  BETA_TAC >> simp[listTheory.TAKE_LENGTH_TOO_LONG] >>
  disch_then match_mp_tac >> first_assum ACCEPT_TAC
QED

Triviality le_stopped_stage_target:
  wf_function target /\
  le_round_position fn target H s t /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb target.fn_blocks = SOME tb /\
  LENGTH tb.bb_instructions = d + LENGTH bb.bb_instructions /\
  t.vs_inst_idx = d + s.vs_inst_idx /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx tb.bb_instructions = j /\
  (!n. n < LENGTH bb.bb_instructions ==>
    le_round_inst_rewrite (EL n bb.bb_instructions) (EL (d+n) tb.bb_instructions)) /\
  (!a v. MEM a bb.bb_instructions /\ MEM (Var v) a.inst_operands ==> v NOTIN H) /\
  le_frame_ghosts H G tn G' tn' /\
  (!v. v IN H ==> FLOOKUP G v = NONE /\ lookup_var v s = NONE) /\
  (!v. retpc_var target v ==> retpc_var fn v) /\
  (MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ i <> j ==>
    j.inst_opcode = ASSIGN /\
    !rt. (!v. ~retpc_var target v /\ IS_SOME (lookup_var v t) ==>
      IS_SOME (lookup_var v rt)) ==>
      !out. i.inst_outputs = [out] ==> ?w. step_inst_base j rt = OK (update_var out w rt)) /\
  frame_reachable_while F ^le_q vs C stk PG G tn fn i s /\
  decode_stop G tn fn s ==>
  decode_stop G' tn' target t /\
  (?s_stk s_PG s_G s_tn s_fn s_inst u.
    frame_reachable_while F ^le_q vs C s_stk s_PG s_G s_tn s_fn s_inst u /\
    alloc_bound_ok u t)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `get_instruction bb s.vs_inst_idx = SOME i` by simp[venomInstTheory.get_instruction_def] >>
  `j = i \/ (j.inst_opcode = ASSIGN /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3])` by
    (Cases_on `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` >- metis_tac[] >>
     drule_all_then strip_assume_tac decodeStopReachTheory.decode_stop_head_opcode >>
     qpat_assum `!n. n < LENGTH bb.bb_instructions ==> _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `decode_prefix_reloc_ok G' tn' target t` by
    (PURE_REWRITE_TAC [ptrDisciplineTheory.decode_prefix_reloc_ok_def] >>
     qexists_tac `tb` >> asm_rewrite_tac[] >>
     qx_genl_tac [`reloc`,`rt`] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`H` |-> `H`, `target` |-> `target`] le_stopped_relocation_source) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `rs` strip_assume_tac) >>
     drule_all_then (assume_tac o CONJUNCT2) decodeStopReachTheory.decode_stop_at_block >>
     qpat_assum `decode_prefix_reloc_ok G tn fn s`
       (qx_choose_then `sb` strip_assume_tac o PURE_REWRITE_RULE [ptrDisciplineTheory.decode_prefix_reloc_ok_def]) >>
     `sb = bb` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `sb = bb` SUBST_ALL_TAC >>
     qpat_assum `!r x. _ ==> _` (qspecl_then [`reloc`,`rs`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
     `EL (d + s.vs_inst_idx) tb.bb_instructions = j` by metis_tac[] >>
     mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `ys` |-> `tb.bb_instructions`,
       `k` |-> `s.vs_inst_idx`] le_stopped_replay_window) >>
     asm_rewrite_tac[arithmeticTheory.LT_ADD_LCANCEL] >> metis_tac[]) >>
  (conj_tac
   >- (PURE_REWRITE_TAC [ptrDisciplineTheory.decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
      asm_rewrite_tac[] >> conj_tac
      >- metis_tac[decodeStopReachTheory.decode_prefix_reloc_ok_abort_prefix] >>
      metis_tac[venomExecProofsTheory.same_label_same_block,
        venomExecPropsTheory.lookup_block_label, venomExecPropsTheory.lookup_block_MEM]) >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >>
   asm_rewrite_tac[] >> metis_tac[le_stopped_position_alloc_bound])
QED

Triviality le_stopped_replacement_operand_binding:
  ^le_stage_in /\ MEM (su,original) (ZIP (supplies,C.ctx_functions)) /\
  ^le_static_in C original s0 su R /\ k < 5 /\
  ^le_round_static C original s0 su k /\ ^le_round_static C original s0 su (SUC k) /\
  le_occ_prefix C original s0 oes oi os /\
  le_stage_link C original s0 su oes os k es i s t /\
  set selected SUBSET set (le_stage_actions su original k) /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv (le_stage_max_id su original k)
      (cfg_analyze original) (le_stage_result original k)
      (load_get_read_key live (le_stage_snapshot original k).lctx_bp
        (le_stage_snapshot original k).lctx_addr_space (normalize_operand live []) i)
      s.vs_current_bb i = SOME (pa,recv')) /\
  j = load_elim_inst ((le_stage_snapshot original k) with lctx_dfg := live) selected
    (df_at NONE (le_stage_result original k) s.vs_current_bb os.vs_inst_idx) i /\
  j <> i /\ j.inst_opcode = ASSIGN /\ j.inst_operands = [op] ==>
  (?n. op = Lit n) \/
  (?v w. op = Var v /\ lookup_var v s = SOME w /\ lookup_var v t = SOME w) \/
  (?pa bb u p. op = Var pa.pa_phi_out /\ MEM pa (le_stage_actions su original k) /\
    MEM (PhiOcc bb u p) es /\ bb.bb_label = pa.pa_join_lbl)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rename1 `r < 5` >>
  qpat_assum `le_stage_link _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [le_stage_link_def]) >>
  qpat_assum `r < 5` (strip_assume_tac o MATCH_MP
    (Q.INST [`fn` |-> `original`, `su` |-> `su`] le_stage_snapshot_ok)) >>
  qabbrev_tac `key = load_get_read_key live (le_stage_snapshot original r).lctx_bp
    (le_stage_snapshot original r).lctx_addr_space (normalize_operand live []) i` >>
  mp_tac (Q.INST [`ctx` |-> `le_stage_snapshot original r`,
    `ll` |-> `df_at NONE (le_stage_result original r) s.vs_current_bb os.vs_inst_idx`]
    loadElimFrozenStepTheory.le_visited_inst_changed) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    first_assum (ACCEPT_TAC o SYM), simp[Abbr `key`]]) >>
  disch_then strip_assume_tac
  >~ [`j = mk_nop_inst i`] >-
    (qpat_assum `j.inst_opcode = ASSIGN` mp_tac >>
     qpat_assum `j = mk_nop_inst i` (ONCE_REWRITE_TAC o single) >>
     simp[readonlyMemoryArgsPropsTheory.mk_nop_inst_opcode]) >>
  rename1 `j = mk_assign_inst i replacement` >>
  `replacement = op` by
    (qpat_assum `j.inst_operands = [op]` mp_tac >>
     qpat_assum `j = mk_assign_inst i replacement` (ONCE_REWRITE_TAC o single) >>
     simp[passSharedDefsTheory.mk_assign_inst_def]) >>
  qpat_x_assum `replacement = op` SUBST_ALL_TAC >>
  qpat_assum `le_padded_control (le_stage_H su original r) _ _`
    (strip_assume_tac o REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized]) >>
  `fn_entry_label original = SOME s0.vs_current_bb` by
    (qpat_assum `fn_entry_state original s0`
      (ACCEPT_TAC o cj 5 o REWRITE_RULE [o1PassLiftTheory.fn_entry_state_def])) >>
  rename1 `lookup_block os.vs_current_bb original.fn_blocks = SOME ob`
  >~ [`FLOOKUP (unwrap_load_lattice
    (df_at NONE (le_stage_result original r) s.vs_current_bb os.vs_inst_idx)) key = SOME [op]`]
  >- (`opaque_use_ok original /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts original)` by
        (qpat_assum `o1_ctx_shape_at ShapeO2 C`
          (mp_tac o cj 3 o REWRITE_RULE [fnScheduleContextShapeTheory.o1_ctx_shape_at_components]) >>
         simp[listTheory.EVERY_MEM, o2PassContractTheory.o1_fn_shape_at_components,
           o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
         `MEM original C.ctx_functions` by
           (`MAP SND (ZIP (supplies,C.ctx_functions)) = C.ctx_functions` by simp[listTheory.MAP_ZIP] >>
            pop_assum (ONCE_REWRITE_TAC o single o SYM) >> simp[listTheory.MEM_MAP] >>
            qexists_tac `(su,original)` >> simp[]) >>
         disch_then (drule_then strip_assume_tac) >> asm_rewrite_tac[]) >>
      `os.vs_inst_idx < LENGTH ob.bb_instructions /\ fn_reachable original os.vs_current_bb` by
        (imp_res_tac loadElimOccurrenceTheory.le_occ_prefix_active >>
         imp_res_tac loadElimOccurrenceTheory.le_active_inst_lookup >>
         metis_tac[optionTheory.SOME_11, loadElimLastWriterTheory.le_occ_prefix_reachable,
           venomExecPropsTheory.lookup_block_label]) >>
      `~is_label_operand op` by
        (mp_tac (Q.INST [`fn` |-> `original`, `ctx` |-> `le_stage_snapshot original r`,
           `lbl` |-> `os.vs_current_bb`, `bb` |-> `ob`, `n` |-> `os.vs_inst_idx`,
           `k` |-> `key`] o2WalkLoadElimOperandsTheory.le_walk_singleton_operand) >>
         impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
           qpat_assum `wf_ssa original` (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [venomWfTheory.wf_ssa_def]),
           qpat_assum `os.vs_current_bb = s.vs_current_bb` (ONCE_REWRITE_TAC o single) >>
             first_assum ACCEPT_TAC, decide_tac]) >> simp[]) >>
      Cases_on `op` >- simp[]
      >- (simp_tac (srw_ss()) [] >> rename1 `SOME [Var v]` >> DISJ1_TAC >>
      mp_tac (Q.INST [`h` |-> `oes`, `i` |-> `oi`, `s` |-> `os`, `t` |-> `s`,
        `G` |-> `le_stage_H su original r`, `op` |-> `Var v`,
        `ctx` |-> `le_stage_snapshot original r`] loadElimFrozenStepTheory.le_frozen_singleton_operand_available) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_rewrite_tac[]]) >>
      simp[cj 2 venomStateTheory.eval_operand_def] >> disch_then strip_assume_tac >>
      qexists_tac `w` >> asm_rewrite_tac[] >>
      `MEM v (fn_all_vars original)` by
        (match_mp_tac (Q.INST [`ctx` |-> `le_stage_snapshot original r`, `lbl` |-> `os.vs_current_bb`,
          `bb` |-> `ob`, `n` |-> `os.vs_inst_idx`, `k` |-> `key`, `vs` |-> `[Var v]`]
          loadElimRoundNamesTheory.le_analyze_point_var_source) >> simp[] >> decide_tac) >>
      `v NOTIN le_stage_G su original r` by
        (qpat_assum `DISJOINT (le_stage_H su original (SUC r)) _`
           (mp_tac o Q.SPEC `v` o CONV_RULE NOT_EXISTS_CONV o
             REWRITE_RULE [pred_setTheory.IN_DISJOINT] o CONJUNCT2 o
             REWRITE_RULE [le_stage_H_suc, pred_setTheory.DISJOINT_UNION]) >> simp[]) >>
      qpat_assum `le_padded_control (le_stage_G su original r) _ _`
        (strip_assume_tac o REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized]) >>
      drule_all_then (fn th => once_rewrite_tac [GSYM th]) le_padded_lookup_agree >>
      first_assum ACCEPT_TAC) >> fs[cj 1 stackPlanTypesTheory.is_label_operand_def]) >>
  DISJ2_TAC >> DISJ2_TAC >>
  drule_then (qx_choose_then `pa` strip_assume_tac) loadElimOriginHelpersTheory.phi_action_lookup_member >>
  `MEM pa (le_stage_actions su original r)` by fs[pred_setTheory.SUBSET_DEF] >>
  `pa.pa_load_lbl = s.vs_current_bb` by
    (qpat_assum `!pa. MEM pa selected ==> _` (drule_then strip_assume_tac) >>
     drule_then (ACCEPT_TAC o cj 2) loadElimOriginHelpersTheory.compute_phi_action_origin) >>
  mp_tac (Q.INST [`fn` |-> `le_stage_fn su original r`, `su` |-> `le_stage_supply su original r`,
    `m` |-> `le_stage_max_id su original r`, `ctx` |-> `le_stage_visit su original r`,
    `snapshot` |-> `le_stage_snapshot original r`] loadElimLatestJoinTheory.le_reached_collected_action_latest_join) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_rewrite_tac[]]) >>
  disch_then (qx_choosel_then [`pre`,`tail`,`bb`,`u`,`p`] strip_assume_tac) >>
  qexistsl_tac [`pa`,`bb`,`u`,`p`] >> simp[listTheory.MEM_APPEND]
QED

Triviality le_return_round_zero:
  le_round_at su caller 0 = (caller,su)
Proof
  simp[le_round_at_def]
QED

Triviality le_stopped_stage_relocation_support:
  ^le_stage_in /\ MEM (su,fn) (ZIP (supplies,C.ctx_functions)) /\
  ^le_static_in C fn s0 su R /\
  frame_reachable_while F ^le_q vs C stk PG G tn fn i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  (!v. v IN le_stage_H su fn 5 ==> FLOOKUP G v = NONE /\ lookup_var v s = NONE) /\
  (!a v. MEM a bb.bb_instructions /\ MEM (Var v) a.inst_operands ==>
    v NOTIN le_stage_H su fn 5) /\
  (!a. MEM a (fn_insts (le_stage_fn su fn 5)) ==>
    MEM a (fn_insts fn) \/
    (MEM a.inst_opcode [PHI; ASSIGN; NOP] /\
     !v. retpc_var fn v ==> ~MEM v a.inst_outputs /\ ~MEM (Var v) a.inst_operands)) /\
  (!v. retpc_var (le_stage_fn su fn 5) v ==> retpc_var fn v)
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `o1_ctx_shape_at ShapeO2 C`
    (assume_tac o cj 3 o REWRITE_RULE [fnScheduleContextShapeTheory.o1_ctx_shape_at_components]) >>
  `MEM fn C.ctx_functions` by
    metis_tac[listTheory.MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
  `EVERY wf_function C.ctx_functions /\
    first_block_no_preds fn /\ opaque_use_ok fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    (fs[listTheory.EVERY_MEM, o2PassContractTheory.o1_fn_shape_at_components,
        o2UnitShapePropsTheory.fn_shape_ok_at_components] >> metis_tac[]) >>
  `all_reachable fn` by
    (Cases_on `pos = 16` >> fs[] >>
     qpat_assum `EVERY (o2_fn_row_djmp_inv _) C.ctx_functions`
       (mp_tac o Q.SPEC `fn` o REWRITE_RULE [listTheory.EVERY_MEM]) >>
     simp[o2FnRowCheckTheory.o2_fn_row_djmp_inv_def, o2FnRowCheckTheory.o2_fn_row_def]) >>
  `ir_supply_covers_fn su fn` by
    (drule_all listTheory.LIST_REL_MEM_IMP >>
     simp[] >> metis_tac[lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn]) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  `vs.vs_vars = FEMPTY` by fs[o1PassContractTheory.o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `FDOM s.vs_vars SUBSET set (fn_all_vars fn)` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw, functionInlinerSiteFitVarSupportTheory.inl_fit_raw_var_support] >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o cj 4 o REWRITE_RULE [o2PtrRowTheory.src_inv_of_def]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok _ C vs`
    (strip_assume_tac o cj 2 o REWRITE_RULE [o2PtrRowTheory.ptr_discipline_of_run_ok]) >>
  `FDOM G SUBSET set (fn_all_vars fn)` by
    (qpat_assum `frame_reachable F vs C stk PG G tn fn i s`
       (mp_tac o MATCH_MP o2PtrProvenanceTheory.o2_frame_reachable_prov_support) >>
     fs[listTheory.EVERY_MEM, GSYM loadElimActionFreshnessTheory.le_fn_ir_vars_eq] >>
     metis_tac[lowerDloadPtrStaticTheory.fn_pv_ir_vars, pred_setTheory.SUBSET_TRANS]) >>
  `DISJOINT (le_stage_H su fn 5) (set (fn_all_vars fn))` by
    (mp_tac (Q.INST [`original` |-> `fn`, `k` |-> `5`] le_whole_stage_round_static) >>
     BETA_TAC >> impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, decide_tac]) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (fs[pred_setTheory.IN_DISJOINT, pred_setTheory.SUBSET_DEF, finite_mapTheory.TO_FLOOKUP,
                   venomStateTheory.lookup_var_def] >> metis_tac[]) >>
  conj_tac >- (fs[pred_setTheory.IN_DISJOINT] >>
    metis_tac[venomExecPropsTheory.lookup_block_MEM, cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars]) >>
  `le_round_at su fn 5 = load_elim_function_supplied su fn` by
    (strip_assume_tac (MATCH_MP (Q.INST [`k` |-> `0`] le_stage_snapshot_ok) (DECIDE “0 < 5:num”)) >>
     `(le_stage_snapshot fn 0 with lctx_dfg := dfg_build_function fn) = le_stage_snapshot fn 0` by
       (Cases_on `le_stage_snapshot fn 0` >> fs[loadElimDefsTheory.load_context_fn_updates]) >>
     pop_assum (fn update => simp[le_round_at_def, loadElimDefsTheory.load_elim_function_supplied_def,
          listTheory.FOLDL, pairTheory.UNCURRY, SIMP_RULE (srw_ss()) [] update])) >>
  mp_tac (Q.INST [`s` |-> `su`, `fn` |-> `fn`]
    o2WalkLoadElimInstructionsTheory.walk_load_elim_instructions) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[loadElimReachableSSATheory.le_reachable_ssa_unique]]) >>
  disch_then (qspec_then `le_stage_fn su fn 5` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `!a. MEM a (fn_insts (le_stage_fn su fn 5)) ==>
    MEM a (fn_insts fn) \/ (MEM a.inst_opcode [PHI; ASSIGN; NOP] /\
      !v. retpc_var fn v ==> ~MEM v a.inst_outputs /\ ~MEM (Var v) a.inst_operands)` by
    (rpt strip_tac >> drule venomFnInstsProofsTheory.fn_insts_mem_block >>
     strip_tac >> fs[] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!a. MEM a (fn_insts (le_stage_fn su fn 5)) ==> _`
    (ACCEPT_TAC o MATCH_MP o2WalkLoadElimInstructionsTheory.le_retpc_var_reflect)
QED

Triviality le_stopped_stage_position:
  (!k. k <= 5 ==> ^le_round_static C fn s0 su k) /\
  active_inst fn i s /\ active_inst (le_stage_fn su fn 5) j t /\
  histories 0 = es /\ insts 0 = i /\ states 0 = s /\ states 5 = t /\
  insts 5 = j /\
  (!k. k < 5 ==>
    le_stage_link C fn s0 su es s k (histories k) (insts k)
      (states k) (states (SUC k))) ==>
  le_round_position fn (le_stage_fn su fn 5) (le_stage_H su fn 5) s t /\
  (!k. k <= 5 ==> active_inst (le_stage_fn su fn k) (insts k) (states k)) /\
  ?bb tb d.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb (le_stage_fn su fn 5).fn_blocks = SOME tb /\
    LENGTH tb.bb_instructions = d + LENGTH bb.bb_instructions /\
    t.vs_inst_idx = d + s.vs_inst_idx /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx tb.bb_instructions = j /\
    (!n. n < LENGTH bb.bb_instructions ==>
      le_round_inst_rewrite (EL n bb.bb_instructions) (EL (d+n) tb.bb_instructions)) /\
    (MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ i <> j ==>
      ?k op live selected.
        k < 5 /\ insts k = i /\ (!r. SUC k <= r /\ r <= 5 ==> insts r = j) /\
        j = mk_assign_inst i op /\
        set selected SUBSET set (le_stage_actions su fn k) /\
        (!pa. MEM pa selected ==>
          ?recv recv'. compute_phi_action recv (le_stage_max_id su fn k)
            (cfg_analyze fn) (le_stage_result fn k)
            (load_get_read_key live (le_stage_snapshot fn k).lctx_bp
              (le_stage_snapshot fn k).lctx_addr_space (normalize_operand live []) i)
            (states k).vs_current_bb i = SOME (pa,recv')) /\
        j = load_elim_inst ((le_stage_snapshot fn k) with lctx_dfg := live) selected
          (df_at NONE (le_stage_result fn k) (states k).vs_current_bb s.vs_inst_idx) i)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Q_TAC (C SUBGOAL_THEN (assume_tac o BETA_RULE))
    `le_round_position fn (le_stage_fn su fn 5) (le_stage_H su fn 5) s t`
  >- (BETA_TAC >> qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o PURE_REWRITE_RULE [le_stage_link_def] o C MATCH_MP (DECIDE “4 < 5:num”) o SPEC “4:num”) >>
     disch_then (fn link => mp_tac (MATCH_MP loadElimRoundHistoryTheory.le_round_position_trans
       (CONJ (CONJ (cj 3 link) (cj 4 link)) (CONJ (cj 5 link) (cj 6 link))))) >>
     SIMP_TAC bool_ss [GSYM le_stage_H_suc, DECIDE “SUC 4 = 5:num”] >> asm_rewrite_tac[]) >>
  `!k. k <= 5 ==> active_inst (le_stage_fn su fn k) (insts k) (states k)` by
    (rpt strip_tac >> Cases_on `k < 5`
     >- (qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
          (ACCEPT_TAC o MATCH_MP loadElimOccurrenceTheory.le_occ_prefix_active o CONJUNCT1 o
           PURE_REWRITE_RULE [le_stage_link_def] o C MATCH_MP (ASSUME “k < 5:num”) o SPEC “k:num”)) >>
     `k = 5` by decide_tac >> fs[]) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure _ _ _ /\ _`
    (assume_tac o CONJUNCT1 o CONJUNCT1 o SIMP_RULE (srw_ss()) [le_return_round_zero] o SPEC “0:num”) >>
  mp_tac (Q.INST [`target` |-> `le_stage_fn su fn 5`, `H` |-> `le_stage_H su fn 5`] le_stopped_body_coordinates) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[DECIDE “5 <= 5:num”]]) >>
  disch_then (qx_choosel_then [`bb`,`tb`,`d`] strip_assume_tac) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
   EL t.vs_inst_idx tb.bb_instructions = j` by
    metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup, optionTheory.SOME_11, DECIDE “5 <= 5:num”] >>
  asm_rewrite_tac[] >>
  qexistsl_tac [`bb`,`tb`,`d`] >> asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!r. r < 5 ==> ?ob nb.
     lookup_block s.vs_current_bb (le_stage_fn su fn r).fn_blocks = SOME ob /\
     lookup_block s.vs_current_bb (le_stage_fn su fn (SUC r)).fn_blocks = SOME nb /\
     LENGTH bb.bb_instructions <= LENGTH ob.bb_instructions /\
     insts r = EL (LENGTH ob.bb_instructions - LENGTH bb.bb_instructions + s.vs_inst_idx) ob.bb_instructions /\
     insts (SUC r) = EL (LENGTH nb.bb_instructions - LENGTH bb.bb_instructions + s.vs_inst_idx) nb.bb_instructions /\
     (states r).vs_current_bb = s.vs_current_bb /\
     le_round_inst_rewrite (insts r) (insts (SUC r))` by
    (rpt strip_tac >> `r <= 5 /\ SUC r <= 5` by decide_tac >>
     qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [le_stage_link_def] o C MATCH_MP (ASSUME “r < 5:num”) o SPEC “r:num”) >>
     `(states r).vs_current_bb = s.vs_current_bb /\ (states (SUC r)).vs_current_bb = s.vs_current_bb` by
       fs[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
     rename1 `lookup_block (states r).vs_current_bb (le_stage_fn su fn r).fn_blocks = SOME ob` >>
     rename1 `lookup_block (states (SUC r)).vs_current_bb (le_stage_fn su fn (SUC r)).fn_blocks = SOME nb` >>
     `LENGTH bb.bb_instructions <= LENGTH ob.bb_instructions` by
       metis_tac[venomExecPropsTheory.lookup_block_label, venomExecPropsTheory.lookup_block_MEM] >>
     `le_round_at su fn (SUC r) = load_elim_one (le_stage_supply su fn r) (le_stage_visit su fn r)
       (cfg_analyze fn) (le_stage_result fn r) fn (le_stage_fn su fn r)` by metis_tac[le_round_at_suc] >>
     `LENGTH ob.bb_instructions <= LENGTH nb.bb_instructions /\
       le_round_body_rewrites (le_stage_fn su fn r) (le_stage_fn su fn (SUC r))` by
       (let val round = Q.INST [`su` |-> `le_stage_supply su fn r`, `ctx` |-> `le_stage_visit su fn r`,
          `g` |-> `cfg_analyze fn`, `result` |-> `le_stage_result fn r`, `original` |-> `fn`,
          `fn` |-> `le_stage_fn su fn r`]
            val fold_round = PURE_REWRITE_RULE [GSYM (ASSUME “le_round_at su fn (SUC r) = load_elim_one
              (le_stage_supply su fn r) (le_stage_visit su fn r) (cfg_analyze fn)
              (le_stage_result fn r) fn (le_stage_fn su fn r)”)]
            val configured = cj 2 (MATCH_MP (Q.INST [`k` |-> `r`] le_stage_snapshot_ok) (ASSUME “r < 5:num”))
        in
          conj_tac
          >- (match_mp_tac (fold_round (Q.INST [`lbl` |-> `s.vs_current_bb`]
                (round loadElimStaticPointClosureTheory.le_round_block_length))) >> metis_tac[]) >>
          ACCEPT_TAC (fold_round (MATCH_MP (round loadElimStaticPointClosureTheory.le_round_body_rewrites_step) configured))
        end) >>
     `EL (states r).vs_inst_idx ob.bb_instructions = insts r /\
       EL (states (SUC r)).vs_inst_idx nb.bb_instructions = insts (SUC r) /\
       (states r).vs_inst_idx < LENGTH ob.bb_instructions` by
       metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup, optionTheory.SOME_11] >>
     qexistsl_tac [`ob`,`nb`] >>
     rename1 `(states r).vs_inst_idx + LENGTH source_bb.bb_instructions = s.vs_inst_idx + LENGTH current_bb.bb_instructions` >>
     `source_bb = bb /\ current_bb = ob` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `source_bb = bb` SUBST_ALL_TAC >> qpat_x_assum `current_bb = ob` SUBST_ALL_TAC >>
     `(states r).vs_inst_idx = LENGTH ob.bb_instructions - LENGTH bb.bb_instructions + s.vs_inst_idx /\
       (states (SUC r)).vs_inst_idx = LENGTH nb.bb_instructions - LENGTH bb.bb_instructions + s.vs_inst_idx` by decide_tac >>
     ntac 6 (conj_tac >- FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
     qpat_assum `!lbl bb tb n. _ ==> le_round_inst_rewrite _ _`
       (qspecl_then [`s.vs_current_bb`,`ob`,`nb`,`(states r).vs_inst_idx`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     `LENGTH nb.bb_instructions - LENGTH ob.bb_instructions + (states r).vs_inst_idx =
       (states (SUC r)).vs_inst_idx` by decide_tac >>
     metis_tac[]) >>
  qabbrev_tac `r = LEAST n. n <= 5 /\ insts n <> i` >>
  mp_tac (BETA_RULE (Q.SPEC `\n. n <= 5 /\ insts n <> (i:instruction)` WhileTheory.LEAST_EXISTS_IMP)) >>
  impl_tac >- (qexists_tac `5` >> simp[] >> metis_tac[]) >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> strip_tac >>
  `r <> 0` by metis_tac[] >> qabbrev_tac `k = PRE r` >>
  `r = SUC k /\ k < 5 /\ k < r /\ SUC k <= 5` by (qunabbrev_tac `k` >> decide_tac) >>
  `insts k = i /\ insts (SUC k) <> i` by
    metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ, arithmeticTheory.LESS_EQ_TRANS] >>
  qpat_assum `!k. k < 5 ==> ?ob nb. _`
    (qx_choosel_then [`ob`,`nb`] (MAP_EVERY assume_tac o CONJUNCTS) o C MATCH_MP (ASSUME “k < 5:num”) o SPEC “k:num”) >>
  `?op. insts (SUC k) = mk_assign_inst i op` by
    (qpat_assum `le_round_inst_rewrite (insts k) (insts (SUC k))`
       (mp_tac o REWRITE_RULE [ASSUME “insts (k:num) = (i:instruction)”] o BETA_RULE) >>
     mp_tac (CONJ (ASSUME “MEM i.inst_opcode [MLOAD; ILOAD; SHA3]”) (ASSUME “insts (SUC k) <> (i:instruction)”)) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> rpt strip_tac >> fs[] >> metis_tac[]) >>
  `!q. SUC k <= q /\ q <= 5 ==> insts q = mk_assign_inst i op` by
    (Induct >> SIMP_TAC (srw_ss()) [] >> strip_tac >>
     Cases_on `SUC k = SUC q` >- metis_tac[] >>
     `q < 5 /\ q <= 5 /\ SUC k <= q` by decide_tac >>
     `insts q = mk_assign_inst i op` by (qpat_assum `SUC k <= q /\ q <= 5 ==> _` match_mp_tac >> simp[]) >>
     qpat_assum `!k. k < 5 ==> ?ob nb. _`
       (qx_choosel_then [`before_block`,`after_block`] (mp_tac o List.last o CONJUNCTS) o
        C MATCH_MP (ASSUME “q < 5:num”) o SPEC “q:num”) >>
     SIMP_TAC (srw_ss()) [ASSUME “insts (q:num) = mk_assign_inst (i:instruction) op”,
       SIMP_RULE (srw_ss()) [] (AP_TERM “(\j:instruction. j.inst_opcode)” (SPEC_ALL passSharedDefsTheory.mk_assign_inst_def))]) >>
  qpat_assum `!q. SUC k <= q /\ q <= 5 ==> _`
    (assume_tac o SIMP_RULE (srw_ss()) [ASSUME “SUC k <= 5:num”, ASSUME “insts 5 = (j:instruction)”] o SPEC “5:num”) >>
  qexistsl_tac [`k`,`op`] >> asm_rewrite_tac[] >>
  qabbrev_tac `collected = le_stage_collected su fn k` >> mp_tac (Q.INST [`fn` |-> `le_stage_fn su fn k`, `original` |-> `fn`,
    `out` |-> `le_stage_fn su fn (SUC k)`, `ctx` |-> `le_stage_visit su fn k`,
    `result` |-> `le_stage_result fn k`, `g` |-> `cfg_analyze fn`, `su` |-> `le_stage_supply su fn k`,
    `actions` |-> `FST (collected:phi_action list # ir_supply # basic_block list)`,
    `su'` |-> `FST (SND (collected:phi_action list # ir_supply # basic_block list))`,
    `blocks` |-> `SND (SND (collected:phi_action list # ir_supply # basic_block list))`,
    `ob` |-> `bb`, `bb` |-> `ob`, `tb` |-> `nb`, `lbl` |-> `s.vs_current_bb`,
    `n` |-> `s.vs_inst_idx`, `i` |-> `i`, `j` |-> `j`]
    loadElimRoundHistoryTheory.le_round_replacement_origin) >>
  qpat_x_assum `insts k = EL _ ob.bb_instructions` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `insts (SUC k) = EL _ nb.bb_instructions` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `j = mk_assign_inst i op` SUBST_ALL_TAC >>
  impl_tac >- simp[Abbr `collected`, le_round_at_suc] >>
  qpat_assum `insts k = i` (PURE_REWRITE_TAC o single) >>
  qpat_assum `(states k).vs_current_bb = s.vs_current_bb` (PURE_REWRITE_TAC o single) >>
  REWRITE_TAC[loadElimDefsTheory.load_context_accfupds,loadElimDefsTheory.load_context_fupdfupds,combinTheory.K_o_THM]
QED

Triviality le_stopped_stage_assign_bound:
  ^le_stage_in /\ MEM (su,fn) (ZIP (supplies,C.ctx_functions)) /\
  ^le_static_in C fn s0 su R /\
  (!r. r <= 5 ==> ^le_round_static C fn s0 su r) /\
  (!r. r < 5 ==>
    le_stage_link C fn s0 su es s r (histories r) (insts r)
      (states r) (states (SUC r))) /\
  histories 0 = es /\ insts 0 = i /\ states 0 = s /\
  states 5 = t /\
  (!r. r <= 5 ==> active_inst (le_stage_fn su fn r) (insts r) (states r)) /\
  (!a. MEM a (fn_insts (le_stage_fn su fn 5)) ==>
    MEM a (fn_insts fn) \/
    (MEM a.inst_opcode [PHI; ASSIGN; NOP] /\
     !v. retpc_var fn v ==> ~MEM v a.inst_outputs /\ ~MEM (Var v) a.inst_operands)) /\
  k < 5 /\ insts k = i /\ (!r. SUC k <= r /\ r <= 5 ==> insts r = j) /\
  active_inst fn i s /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  i <> j /\ j = mk_assign_inst i op /\
  set selected SUBSET set (le_stage_actions su fn k) /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv (le_stage_max_id su fn k)
      (cfg_analyze fn) (le_stage_result fn k)
      (load_get_read_key live (le_stage_snapshot fn k).lctx_bp
        (le_stage_snapshot fn k).lctx_addr_space (normalize_operand live []) i)
      (states k).vs_current_bb i = SOME (pa,recv')) /\
  j = load_elim_inst ((le_stage_snapshot fn k) with lctx_dfg := live) selected
    (df_at NONE (le_stage_result fn k) (states k).vs_current_bb s.vs_inst_idx) i ==>
  !rt.
    (!v. ~retpc_var (le_stage_fn su fn 5) v /\ IS_SOME (lookup_var v t) ==>
      IS_SOME (lookup_var v rt)) ==>
    !out. i.inst_outputs = [out] ==> ?w. step_inst_base j rt = OK (update_var out w rt)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rpt strip_tac >>
  `j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\ j.inst_outputs = [out]` by
    (qpat_assum `j = mk_assign_inst i op` (ONCE_REWRITE_TAC o single) >> simp[passSharedDefsTheory.mk_assign_inst_def]) >>
  `le_occ_prefix C fn s0 es i s` by
    (qpat_assum `!r. r < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o SIMP_RULE (srw_ss()) [le_stage_link_def, le_return_round_zero] o SPEC “0:num”) >> simp[]) >>
  `^le_round_static C fn s0 su k /\ ^le_round_static C fn s0 su (SUC k)` by
    (BETA_TAC >> `k <= 5 /\ SUC k <= 5` by decide_tac >>
     qpat_assum `!r. r <= 5 ==> le_round_closure _ _ _ /\ _`
       (fn rows => ACCEPT_TAC (CONJ
         (MATCH_MP (SPEC “k:num” rows) (ASSUME “k <= 5:num”))
         (MATCH_MP (SPEC “SUC k” rows) (ASSUME “SUC k <= 5:num”))))) >>
  qpat_assum `!r. r < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o REWRITE_RULE [ASSUME “insts (k:num) = (i:instruction)”] o C MATCH_MP (ASSUME “k < 5:num”) o SPEC “k:num”) >>
  `?w. eval_operand op rt = SOME w` suffices_by
    (disch_then (qx_choose_then `w` assume_tac) >> qexists_tac `w` >>
     qspecl_then [`0`,`C`,`i`,`op`,`rt`,`w`,`out`] mp_tac
       passSharedPropsTheory.mk_assign_inst_correct >>
     impl_tac >- asm_rewrite_tac[] >>
     qpat_assum `j = mk_assign_inst i op` (PURE_REWRITE_TAC o single o SYM) >>
     qspecl_then [`0`,`C`,`j`,`rt`] mp_tac venomExecSemanticsTheory.step_inst_non_invoke >>
     simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`original` |-> `fn`, `oes` |-> `es`, `oi` |-> `i`, `os` |-> `s`,
    `es` |-> `histories k`, `s` |-> `states k`, `t` |-> `states (SUC k)`]
    le_stopped_replacement_operand_binding)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  `!v. op = Var v /\ IS_SOME (lookup_var v (states (SUC k))) ==> IS_SOME (lookup_var v rt)` by
    (rpt strip_tac >>
     `!r. SUC k <= r /\ r <= 5 ==> MEM j (fn_insts (le_stage_fn su fn r))` by
       (rpt strip_tac >>
        qpat_assum `!r. r <= 5 ==> active_inst _ _ _`
          (mp_tac o MATCH_MP contextActiveInstPropsTheory.active_inst_mem_fn_insts o
            C MATCH_MP (ASSUME “r <= 5:num”) o SPEC “r:num”) >> simp[]) >>
     `SUC k <= 5` by decide_tac >>
     `MEM i (fn_insts fn) /\ MEM j (fn_insts (le_stage_fn su fn 5))` by
       (qpat_assum `active_inst fn i s` (assume_tac o MATCH_MP contextActiveInstPropsTheory.active_inst_mem_fn_insts) >>
        qpat_assum `!r. SUC k <= r /\ r <= 5 ==> MEM _ _` (mp_tac o SPEC “5:num”) >> simp[]) >>
     `j NOTIN set (fn_insts fn)` by
       (simp[] >> disch_tac >>
        `j = i` suffices_by (strip_tac >> fs[]) >>
        qspecl_then [`fn`,`j`,`i`,`out`] match_mp_tac allocaRemapSSATheory.ssa_unique_output >>
        simp[loadElimReachableSSATheory.le_reachable_ssa_unique]) >>
     `~retpc_var (le_stage_fn su fn 5) v` by
       (strip_tac >>
        qpat_assum `!a. MEM a (fn_insts (le_stage_fn su fn 5)) ==> _`
          (assume_tac o C MATCH_MP (ASSUME “retpc_var (le_stage_fn su fn 5) v”) o SPEC “v:string” o
            MATCH_MP o2WalkLoadElimInstructionsTheory.le_retpc_var_reflect) >>
        qpat_assum `!a. MEM a (fn_insts (le_stage_fn su fn 5)) ==> _`
          (strip_assume_tac o C MATCH_MP (ASSUME “MEM (j:instruction) (fn_insts (le_stage_fn su fn 5))”) o
            SPEC “j:instruction”) >>
        qpat_assum `!v. retpc_var fn v ==> _`
          (mp_tac o CONJUNCT2 o C MATCH_MP (ASSUME “retpc_var (fn:ir_function) v”) o SPEC “v:string”) >>
        asm_rewrite_tac[listTheory.MEM]) >>
     `!r. SUC k <= r /\ r <= 5 ==> IS_SOME (lookup_var v (states r))` by
       (Induct >> simp[] >> strip_tac >> rename1 `SUC r <= 5` >>
        Cases_on `r = k` >- fs[] >>
        `SUC k <= r /\ r < 5 /\ r <= 5` by decide_tac >>
        `MEM v (fn_all_vars (le_stage_fn su fn r))` by
          (qpat_assum `!r. SUC k <= r /\ r <= 5 ==> MEM _ _`
             (qx_choose_then `current_bb` strip_assume_tac o MATCH_MP
               (Q.SPECL [`le_stage_fn su fn r`,`j`] venomFnInstsProofsTheory.fn_insts_mem_block) o
              C MATCH_MP (CONJ (ASSUME “SUC k <= r:num”) (ASSUME “r <= 5:num”)) o SPEC “r:num”) >>
           qspecl_then [`le_stage_fn su fn r`,`current_bb`,`j`,`v`] mp_tac
             cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars >> simp[]) >>
        `v NOTIN le_stage_G su fn r` by
          (qpat_assum `!r. r <= 5 ==> le_round_closure _ _ _ /\ _`
             (mp_tac o cj 9 o CONJUNCT1 o BETA_RULE o C MATCH_MP (ASSUME “r <= 5:num”) o SPEC “r:num”) >>
           disch_then (mp_tac o Q.INST [`visit` |-> `le_stage_visit su fn r`,
             `g` |-> `cfg_analyze fn`, `result` |-> `le_stage_result fn r`] o
             MATCH_MP loadElimRoundCompositionTheory.le_round_disjoint) >>
           BETA_TAC >> simp[pred_setTheory.IN_DISJOINT] >> disch_then (mp_tac o SPEC “v:string” o CONJUNCT2) >> simp[]) >>
        qpat_assum `!r. r < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
          (strip_assume_tac o PURE_REWRITE_RULE [le_stage_link_def] o C MATCH_MP (ASSUME “r < 5:num”) o SPEC “r:num”) >>
        fs[loadElimPaddedCallsTheory.le_padded_control_normalized] >> metis_tac[le_padded_lookup_agree]) >>
     qpat_assum `!v. ~retpc_var _ v /\ IS_SOME (lookup_var v t) ==> _` (match_mp_tac o SPEC “v:string”) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `states 5 = t` (ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `!r. SUC k <= r /\ r <= 5 ==> IS_SOME (lookup_var v (states r))` (match_mp_tac o SPEC “5:num”) >> simp[]) >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `literal` assume_tac)
    (DISJ_CASES_THEN2 (qx_choosel_then [`source_var`,`bound_word`] (MAP_EVERY assume_tac o CONJUNCTS))
      (qx_choosel_then [`pa`,`capture_bb`,`capture_pre`,`capture_post`] (MAP_EVERY assume_tac o CONJUNCTS))))
  >- simp[venomStateTheory.eval_operand_def]
  >- (simp_tac bool_ss [ASSUME “op = Var source_var”, venomStateTheory.eval_operand_def, GSYM optionTheory.IS_SOME_EXISTS] >>
      qpat_assum `!v. op = Var v /\ IS_SOME (lookup_var v (states (SUC k))) ==> _`
        (match_mp_tac o Q.SPEC `source_var`) >> simp[]) >>
  qpat_assum `op = Var pa.pa_phi_out` (PURE_ONCE_REWRITE_TAC o single) >> PURE_REWRITE_TAC [venomStateTheory.eval_operand_def] >>
  mp_tac (Q.ISPECL [`\e. ?bb u p. e = PhiOcc bb u p /\ bb.bb_label = pa.pa_join_lbl`,
    `(histories:num -> le_occurrence list) (k:num)`] loadElimLastWriterTheory.le_last_selected_split) >>
  BETA_TAC >> impl_tac >- (qexists_tac `PhiOcc capture_bb capture_pre capture_post` >> simp[]) >>
  disch_then (qx_choosel_then [`capture_prefix`,`capture_event`,`capture_suffix`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?bb u p. capture_event = PhiOcc bb u p /\ _`
    (qx_choosel_then [`capture_join`,`capture_at`,`capture_after`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `capture_event = PhiOcc capture_join capture_at capture_after` SUBST_ALL_TAC >>
  `?lbl inst key supply supply'. compute_phi_action supply (le_stage_max_id su fn k)
    (cfg_analyze fn) (le_stage_result fn k) key lbl inst = SOME (pa,supply')` by
    (qpat_assum `MEM pa (le_stage_actions su fn k)`
       (mp_tac o MATCH_MP loadElimOriginHelpersTheory.collect_phi_actions_member o BETA_RULE) >>
     strip_tac >> metis_tac[]) >>
  rename1 `compute_phi_action capture_supply _ _ _ capture_key capture_lbl capture_inst = SOME (pa,capture_supply_next)` >>
  `?w. lookup_var pa.pa_phi_out (states (SUC k)) = SOME w` by
    (qpat_assum `le_stage_link _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o cj 7 o PURE_REWRITE_RULE [le_stage_link_def]) >>
     PURE_REWRITE_TAC [loadElimCaptureInvariantTheory.le_latest_captures_def] >>
     disch_then (qspecl_then [`pa`,`capture_key`,`capture_lbl`,`capture_inst`,`capture_supply`,`capture_supply_next`,`capture_prefix`,`capture_join`,`capture_at`,`capture_after`,`capture_suffix`] mp_tac) >>
     impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
        qpat_assum `EVERY _ capture_suffix` (mp_tac o Q.SPEC `PhiOcc b x y` o REWRITE_RULE [listTheory.EVERY_MEM]) >>
        simp[]) >>
     strip_tac >> qexists_tac `w` >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [GSYM optionTheory.IS_SOME_EXISTS] >>
  qpat_assum `!v. op = Var v /\ IS_SOME (lookup_var v (states (SUC k))) ==> _`
    (match_mp_tac o Q.SPEC `pa.pa_phi_out`) >> simp[optionTheory.IS_SOME_EXISTS]
QED

Theorem le_whole_stage_stopped_point:
  ^le_stage_in /\
  MEM (su,fn) (ZIP (supplies,C.ctx_functions)) /\
  ^le_static_in C fn s0 su R /\
  fn_entry_state fn s0 /\
  active_inst fn i s /\ active_inst (le_stage_fn su fn 5) j t /\
  histories 0 = es /\ insts 0 = i /\ states 0 = s /\ states 5 = t /\
  (!k. k < 5 ==>
    le_stage_link C fn s0 su es s k (histories k) (insts k)
      (states k) (states (SUC k))) /\
  le_ghost_history fn PG es gs /\ LAST gs = (G,tn) /\
  le_frame_ghosts (le_stage_H su fn 5) G tn G' tn' /\
  (!k. k < 5 ==> le_ghost_captures (le_stage_actions su fn k) es gs G' tn'.t_var) /\
  frame_reachable_while F ^le_q vs C stk PG G tn fn i s /\
  decode_stop G tn fn s ==>
  decode_stop G' tn' (le_stage_fn su fn 5) t /\
  (?s_stk s_PG s_G s_tn s_fn s_inst u.
    frame_reachable_while F ^le_q vs C s_stk s_PG s_G s_tn s_fn s_inst u /\
    alloc_bound_ok u t)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Q_TAC (C SUBGOAL_THEN (assume_tac o BETA_RULE)) `!k. k <= 5 ==> ^le_round_static C fn s0 su k`
  >- (BETA_TAC >> gen_tac >> disch_tac >>
      match_mp_tac (BETA_RULE (Q.INST [`original` |-> `fn`, `R` |-> `R:string -> bool`] le_whole_stage_round_static)) >>
      asm_rewrite_tac[]) >>
  qabbrev_tac `points = \k. if k = 5 then j else insts k` >>
  `!k. k < 5 ==> le_stage_link C fn s0 su es s k (histories k)
     (points k) (states k) (states (SUC k))` by
    (rpt strip_tac >> `k <> 5` by decide_tac >> simp[Abbr `points`]) >>
  mp_tac (Q.INST [`insts` |-> `points`] le_stopped_stage_position) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac[] >> simp[Abbr `points`]) >>
  disch_then (fn position => assume_tac (BETA_RULE (CONJUNCT1 position)) >>
    assume_tac (CONJUNCT1 (CONJUNCT2 position)) >>
    Q.X_CHOOSE_THEN `source_bb` (qx_choosel_then [`target_bb`,`d`] strip_assume_tac)
      (CONJUNCT2 (CONJUNCT2 position))) >>
  mp_tac (BETA_RULE (Q.INST [`bb` |-> `source_bb`] le_stopped_stage_relocation_support)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ i <> j ==>
     j.inst_opcode = ASSIGN /\ !rt.
       (!v. ~retpc_var (le_stage_fn su fn 5) v /\ IS_SOME (lookup_var v t) ==>
        IS_SOME (lookup_var v rt)) ==>
       !out. i.inst_outputs = [out] ==> ?w. step_inst_base j rt = OK (update_var out w rt)` by
    (strip_tac >> first_x_assum drule_all >> strip_tac >>
     conj_tac
     >- (qpat_assum `j = mk_assign_inst i op` (PURE_ONCE_REWRITE_TAC o single) >>
         simp[passSharedDefsTheory.mk_assign_inst_def]) >>
     mp_tac (BETA_RULE (Q.INST [`insts` |-> `points`] le_stopped_stage_assign_bound)) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `points`]]) >>
     DISCH_THEN ACCEPT_TAC) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure _ _ _ /\ _`
    (assume_tac o CONJUNCT1 o CONJUNCT1 o C MATCH_MP (DECIDE “5 <= 5:num”) o SPEC “5:num”) >>
  mp_tac (BETA_RULE (Q.INST [`target` |-> `le_stage_fn su fn 5`, `H` |-> `le_stage_H su fn 5`,
    `bb` |-> `source_bb`, `tb` |-> `target_bb`] le_stopped_stage_target)) >>
  impl_tac >- rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
  DISCH_THEN ACCEPT_TAC
QED

Triviality le_return_stage_positions:
  (!k. k <= 5 ==> ^le_round_static C caller s0 su k) /\
  states 0 = os /\ histories 0 = oes /\ insts 0 = invoke_inst /\
  (!k. k < 5 ==>
    le_stage_link C caller s0 su oes os k (histories k) (insts k)
      (states k) (states (SUC k))) /\
  active_inst (le_stage_fn su caller 5) invoke_inst (states 5) /\
  invoke_inst.inst_opcode = INVOKE ==>
  (!k. k <= 5 ==>
    active_inst (le_stage_fn su caller k) invoke_inst (states k) /\
    le_round_position caller (le_stage_fn su caller k)
      (le_stage_H su caller k) os (states k) /\
    le_padded_control (le_stage_H su caller k) (os with vs_inst_idx := 0)
      (states k with vs_inst_idx := 0) /\
    (!v. MEM (Var v) invoke_inst.inst_operands ==>
      lookup_var v os = lookup_var v (states k)))
Proof
  BETA_TAC >> strip_tac >>
  `active_inst caller invoke_inst os` by
    (qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP loadElimOccurrenceTheory.le_occ_prefix_active o CONJUNCT1 o
        SIMP_RULE (srw_ss()) [le_stage_link_def, le_return_round_zero] o SPEC “0:num”) >>
     simp[]) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure caller _ _ /\ _`
    (assume_tac o CONJUNCT1 o CONJUNCT1 o
      SIMP_RULE (srw_ss()) [le_return_round_zero] o SPEC “0:num”) >>
  gen_tac >> strip_tac >>
  qpat_assum `!k. k <= 5 ==> le_round_closure caller _ _ /\ _` (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  `active_inst (le_stage_fn su caller k) invoke_inst (states k) /\
   le_round_position caller (le_stage_fn su caller k) (le_stage_H su caller k) os (states k)` by
    (Cases_on `k < 5`
     >- (qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [le_stage_link_def] o C MATCH_MP (ASSUME “k < 5”) o SPEC “k:num”) >>
         drule_then assume_tac loadElimOccurrenceTheory.le_occ_prefix_active >>
         `insts k = invoke_inst` by
           (match_mp_tac (Q.INST [`original` |-> `caller`, `os` |-> `os`, `s` |-> `states (k:num)`,
              `fn` |-> `le_stage_fn su caller k`, `H` |-> `le_stage_H su caller k`]
              le_return_link_instruction) >>
            rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
         BETA_TAC >> fs[] >> qexistsl_tac [`bb`, `tb`] >> asm_rewrite_tac[]) >>
     `k = 5` by decide_tac >>
     qpat_x_assum `k = 5` SUBST_ALL_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
     `le_stage_H su caller 5 = le_stage_H su caller 4 UNION le_stage_G su caller 4` by
       (mp_tac (Q.INST [`su` |-> `su`, `fn` |-> `caller`, `k` |-> `4`] le_stage_H_suc) >> simp[]) >>
     qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
       (fn th => let val link =
                    SIMP_RULE bool_ss [DECIDE “SUC 4 = 5”] (REWRITE_RULE [le_stage_link_def]
                      (MATCH_MP (SPEC “4:num” th) (DECIDE “4 < 5”)))
                  in MAP_EVERY (assume_tac o C cj link) [3,4,5,6] end) >>
     PURE_ASM_REWRITE_TAC[] >>
     match_mp_tac (Q.INST [`fn` |-> `le_stage_fn su caller 4`, `s` |-> `states 4`]
       loadElimRoundHistoryTheory.le_round_position_trans) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >>
  conj_tac >- (qexistsl_tac [`bb`, `tb`] >> asm_rewrite_tac[]) >>
  rpt strip_tac >>
  `MEM v (fn_all_vars caller)` by
    (qpat_assum `active_inst caller invoke_inst os`
       (strip_assume_tac o MATCH_MP (Q.SPECL [`caller`, `invoke_inst`] venomFnInstsProofsTheory.fn_insts_mem_block) o
          MATCH_MP contextActiveInstPropsTheory.active_inst_mem_fn_insts) >>
     rename1 `MEM invoke_inst ib.bb_instructions` >>
     match_mp_tac (Q.SPECL [`caller`, `ib`, `invoke_inst`, `v`]
       cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars) >> asm_rewrite_tac[]) >>
  `v NOTIN le_stage_H su caller k` by
    (mp_tac (ASSUME “DISJOINT (le_stage_H su caller k) (set (fn_all_vars caller))”) >>
     REWRITE_TAC [pred_setTheory.IN_DISJOINT] >>
     disch_then (mp_tac o Q.SPEC `v` o CONV_RULE NOT_EXISTS_CONV) >> simp[]) >>
  qpat_assum `le_padded_control (le_stage_H su caller k) _ _`
    (strip_assume_tac o REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized]) >>
  match_mp_tac (Q.INST [`A` |-> `le_stage_H su caller k`] le_padded_lookup_agree) >> asm_rewrite_tac[]
QED

Triviality le_return_step_posts:
  ^le_return_inputs C os invoke_inst child ret child_end invoke_fuel source_post /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts child) /\
  (!k. k <= 5 ==>
    le_padded_control (le_stage_H su caller k) (os with vs_inst_idx := 0)
      (states k with vs_inst_idx := 0) /\
    (!v. MEM (Var v) invoke_inst.inst_operands ==> lookup_var v os = lookup_var v (states k))) /\
  (!k. k < 5 ==> le_padded_control (le_stage_G su caller k)
    (states k with vs_inst_idx := 0) (states (SUC k) with vs_inst_idx := 0)) /\
  padded_exec_equiv Hchild child_end target_end /\
  bind_outputs invoke_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state (states 5) target_end)) = SOME target_post ==>
  ?posts.
    (!k. k <= 5 ==> step_inst invoke_fuel C invoke_inst (states k) = OK (posts k) /\
      le_padded_control (le_stage_H su caller k) (source_post with vs_inst_idx := 0)
        (posts k with vs_inst_idx := 0)) /\
    padded_exec_equiv {} (posts 5) target_post /\
    (!k. k < 5 ==> le_padded_control (le_stage_G su caller k)
      (posts k with vs_inst_idx := 0)
      ((if SUC k = 5 then target_post else posts (SUC k)) with vs_inst_idx := 0))
Proof
  BETA_TAC >> strip_tac >>
  `~is_terminator invoke_inst.inst_opcode` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
  `invoke_inst.inst_opcode <> MEMTOP` by simp[] >>
  `!k. k <= 5 ==> ?p. step_inst invoke_fuel C invoke_inst (states k) = OK p /\
    le_padded_control (le_stage_H su caller k) (source_post with vs_inst_idx := 0)
      (p with vs_inst_idx := 0)` by
    (rpt strip_tac >>
     qpat_assum `!k. k <= 5 ==> le_padded_control _ _ _ /\ _`
       (strip_assume_tac o C MATCH_MP (ASSUME “k <= 5”) o SPEC “k:num”) >>
     mp_tac (Q.INST [`V` |-> `le_stage_H su caller k`, `s` |-> `os`, `t` |-> `states (k:num)`,
       `i` |-> `invoke_inst`, `fuel` |-> `invoke_fuel`, `C` |-> `C`]
       loadElimPaddedCallsTheory.le_padded_same_step_normalized) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     Cases_on `step_inst invoke_fuel C invoke_inst (states k)` >>
     simp[stateEquivTheory.lift_result_def]) >>
  pop_assum (qx_choose_then `posts` assume_tac o SIMP_RULE bool_ss [GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM]) >>
  `padded_exec_equiv (le_stage_H su caller 5) os (states 5) /\
    (!v. MEM (Var v) invoke_inst.inst_operands ==> lookup_var v os = lookup_var v (states 5))` by
    (qpat_assum `!k. k <= 5 ==> le_padded_control _ _ _ /\ _`
       (strip_assume_tac o REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized] o
         C MATCH_MP (DECIDE “5 <= 5”) o SPEC “5:num”) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `!nm ops. decode_invoke invoke_inst = SOME (nm,ops) ==>
     eval_operands ops os = eval_operands ops (states 5)` by
    (rpt strip_tac >> irule loadElimPaddedNoncallTheory.le_padded_operands_agreement >>
     metis_tac[listTheory.MEM_EL, lowerDloadPtrStaticTheory.decode_invoke_arg_var_mem]) >>
  `padded_exec_equiv {} (posts 5) target_post` by
    (mp_tac (BETA_RULE (Q.INST [`H` |-> `le_stage_H su caller 5`, `t` |-> `states 5`,
        `C` |-> `C`, `os` |-> `os`, `invoke_inst` |-> `invoke_inst`, `child` |-> `child`,
        `ret` |-> `ret`, `child_end` |-> `child_end`, `invoke_fuel` |-> `invoke_fuel`,
        `source_post` |-> `source_post`, `Hchild` |-> `Hchild`,
        `target_end` |-> `target_end`, `target_post` |-> `target_post`] le_return_virtual_bind)) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
     qpat_assum `!k. k <= 5 ==> step_inst _ _ _ (states k) = OK (posts k) /\ _` (qspec_then `5` mp_tac) >>
     simp[] >> metis_tac[]) >>
  qexists_tac `posts` >> simp[] >>
  rpt strip_tac >> `k <= 5 /\ SUC k <= 5` by decide_tac >>
  `!v. MEM (Var v) invoke_inst.inst_operands ==>
    lookup_var v (states k) = lookup_var v (states (SUC k))` by metis_tac[] >>
  `step_inst invoke_fuel C invoke_inst (states k) = OK (posts k) /\
    step_inst invoke_fuel C invoke_inst (states (SUC k)) = OK (posts (SUC k))` by metis_tac[] >>
  `le_padded_control (le_stage_G su caller k)
     (posts k with vs_inst_idx := 0) (posts (SUC k) with vs_inst_idx := 0)` by
    (mp_tac (Q.INST [`V` |-> `le_stage_G su caller k`, `s` |-> `states (k:num)`,
       `t` |-> `states (SUC k)`, `i` |-> `invoke_inst`, `fuel` |-> `invoke_fuel`, `C` |-> `C`]
       loadElimPaddedCallsTheory.le_padded_same_step_normalized) >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >>
     simp[stateEquivTheory.lift_result_def]) >>
  Cases_on `SUC k = 5` >> simp[] >>
  `le_padded_control (le_stage_G su caller k)
    (posts 5 with vs_inst_idx := 0) (target_post with vs_inst_idx := 0)` by
    (simp[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
     metis_tac[loadElimPaddedCallsTheory.le_padded_full_weaken,
       o1LowerDloadRunnerBoundaryTheory.ld_invoke_bind_control, venomInstPropsTheory.step_preserves_control_flow]) >>
  metis_tac[loadElimResultCompositionTheory.le_padded_control_trans]
QED

Theorem le_whole_stage_return_links:
  fn_entry_state caller s0 /\
  ^le_return_inputs C os invoke_inst child ret child_end invoke_fuel source_post /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts child) /\
  (!k. k <= 5 ==> ^le_round_static C caller s0 su k) /\
  states 0 = os /\ histories 0 = oes /\ states 5 = t /\
  insts 0 = invoke_inst /\
  (!k. k < 5 ==>
    le_stage_link C caller s0 su oes os k (histories k) (insts k)
      (states k) (states (SUC k))) /\
  active_inst (le_stage_fn su caller 5) invoke_inst t /\
  padded_exec_equiv Hchild child_end target_end /\
  bind_outputs invoke_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state t target_end)) = SOME target_post /\
  active_inst (le_stage_fn su caller 5) target_next
    (target_post with vs_inst_idx := SUC t.vs_inst_idx) ==>
  ?bb posts histories' insts' states'.
    lookup_block os.vs_current_bb caller.fn_blocks = SOME bb /\
    histories' 0 = oes ++ [StepOcc bb os.vs_inst_idx invoke_fuel os source_post] /\
    states' 0 = (source_post with vs_inst_idx := SUC os.vs_inst_idx) /\
    states' 5 = (target_post with vs_inst_idx := SUC t.vs_inst_idx) /\
    (!k. k < 5 ==>
      step_inst invoke_fuel C invoke_inst (states k) = OK (posts k) /\
      active_inst (le_stage_fn su caller k) (insts' k) (states' k) /\
      le_stage_link C caller s0 su (histories' 0) (states' 0) k
        (histories' k) (insts' k) (states' k) (states' (SUC k)))
Proof
  BETA_TAC >> strip_tac >>
  `~is_terminator invoke_inst.inst_opcode` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `caller` |-> `caller`, `s0` |-> `s0`, `su` |-> `su`,
      `states` |-> `states`, `histories` |-> `histories`, `insts` |-> `insts`, `os` |-> `os`,
      `oes` |-> `oes`, `invoke_inst` |-> `invoke_inst`] le_return_stage_positions)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!k. k < 5 ==> le_padded_control (le_stage_G su caller k)
      (states k with vs_inst_idx := 0) (states (SUC k) with vs_inst_idx := 0)` by
    (rpt strip_tac >> qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o cj 5 o REWRITE_RULE [le_stage_link_def] o
          C MATCH_MP (ASSUME “k < 5”) o SPEC “k:num”)) >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C`, `os` |-> `os`, `invoke_inst` |-> `invoke_inst`,
    `child` |-> `child`, `ret` |-> `ret`, `child_end` |-> `child_end`, `invoke_fuel` |-> `invoke_fuel`,
    `source_post` |-> `source_post`, `su` |-> `su`, `caller` |-> `caller`, `states` |-> `states`,
    `Hchild` |-> `Hchild`, `target_end` |-> `target_end`, `target_post` |-> `target_post`]
    le_return_step_posts)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  disch_then (qx_choose_then `posts` strip_assume_tac) >>
  `posts 0 = source_post` by metis_tac[arithmeticTheory.ZERO_LESS_EQ, venomExecSemanticsTheory.exec_result_11] >>
  qabbrev_tac `ends = \k. if k = 5 then target_post else posts k` >>
  qabbrev_tac `next_states = \k. ends k with vs_inst_idx := SUC (states k).vs_inst_idx` >>
  `!k. k <= 5 ==> (ends k).vs_current_bb = (states k).vs_current_bb` by
    (rpt strip_tac >> simp[Abbr `ends`] >>
     metis_tac[venomInstPropsTheory.step_preserves_control_flow,
               o1LowerDloadRunnerBoundaryTheory.ld_invoke_bind_control]) >>
  `!k. k <= 5 ==> ?bb. lookup_block (states k).vs_current_bb (le_stage_fn su caller k).fn_blocks = SOME bb /\
     (states k).vs_inst_idx < LENGTH bb.bb_instructions /\
     EL (states k).vs_inst_idx bb.bb_instructions = invoke_inst` by
    metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup] >>
  pop_assum (qx_choose_then `bbs` assume_tac o SIMP_RULE bool_ss [GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM]) >>
  `!k. k <= 5 ==> ?i. active_inst (le_stage_fn su caller k) i (next_states k)` by
    (rpt strip_tac >> simp[Abbr `next_states`] >>
     metis_tac[o1LowerDloadReadinessTheory.ld_nonterminator_successor]) >>
  pop_assum (qx_choose_then `next_insts` assume_tac o SIMP_RULE bool_ss [GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM]) >>
  qabbrev_tac `next_histories = \k. histories k ++ [StepOcc (bbs k) (states k).vs_inst_idx
    invoke_fuel (states k) (ends k)]` >>
  `le_stage_fn su caller 0 = caller` by simp[le_return_round_zero] >>
  `fn_entry_label caller = SOME s0.vs_current_bb` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `le_occ_prefix C caller s0 oes invoke_inst os` by
    (qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o cj 1 o REWRITE_RULE [le_stage_link_def, le_return_round_zero] o
         C MATCH_MP (DECIDE “0 < 5”) o SPEC “0:num”) >> asm_rewrite_tac[]) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure caller _ _ /\ _`
    (fn th => MAP_EVERY (assume_tac o C cj (REWRITE_RULE [le_return_round_zero]
      (MATCH_MP (SPEC “0:num” th) (DECIDE “0 <= 5”)))) [1,2]) >>
  qexistsl_tac [`bbs 0`, `posts`, `next_histories`, `next_insts`, `next_states`] >>
  conj_tac >- metis_tac[arithmeticTheory.ZERO_LESS_EQ] >>
  `next_histories 0 = oes ++ [StepOcc (bbs 0) os.vs_inst_idx invoke_fuel os source_post] /\
    next_states 0 = (source_post with vs_inst_idx := SUC os.vs_inst_idx) /\
    next_states 5 = (target_post with vs_inst_idx := SUC t.vs_inst_idx)` by
    simp[Abbr `next_histories`, Abbr `next_states`, Abbr `ends`] >>
  asm_rewrite_tac[] >>
  rpt strip_tac >>
  `k <= 5 /\ SUC k <= 5 /\ k <> 5` by decide_tac >>
  qpat_assum `!k. k < 5 ==> le_stage_link _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `k` (strip_assume_tac o REWRITE_RULE [le_stage_link_def] o
        C MATCH_MP (ASSUME “k < 5”))) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure caller _ _ /\ _` (qspec_then `k` (strip_assume_tac o
    C MATCH_MP (ASSUME “k <= 5”))) >>
  `lookup_block os.vs_current_bb caller.fn_blocks = SOME (bbs 0) /\
    os.vs_inst_idx < LENGTH (bbs 0).bb_instructions` by metis_tac[arithmeticTheory.ZERO_LESS_EQ] >>
  `lookup_block (states k).vs_current_bb (le_stage_fn su caller k).fn_blocks = SOME (bbs k) /\
    (states k).vs_inst_idx < LENGTH (bbs k).bb_instructions /\
    EL (states k).vs_inst_idx (bbs k).bb_instructions = invoke_inst` by metis_tac[] >>
  `insts k = invoke_inst` by
    (qpat_assum `le_occ_prefix C _ _ (histories k) (insts k) (states k)`
       (assume_tac o MATCH_MP loadElimOccurrenceTheory.le_occ_prefix_active) >>
     drule_all (Q.INST [`i` |-> `insts (k:num)`] loadElimOccurrenceTheory.le_active_inst_lookup) >>
     simp[]) >>
  `le_padded_control (le_stage_H su caller k) (source_post with vs_inst_idx := 0)
      (posts k with vs_inst_idx := 0)` by metis_tac[] >>
  `bb = bbs 0 /\ tb = bbs k` by fs[] >>
  qpat_x_assum `bb = bbs 0` SUBST_ALL_TAC >>
  qpat_x_assum `tb = bbs (k:num)` SUBST_ALL_TAC >>
  `MEM (bbs 0) caller.fn_blocks /\ MEM (bbs k) (le_stage_fn su caller k).fn_blocks /\
    (bbs 0).bb_label = (bbs k).bb_label` by
    (qpat_assum `le_padded_control (le_stage_H su caller k) (os with vs_inst_idx := 0) _`
       (strip_assume_tac o REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized]) >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label]) >>
  ASM_SIMP_TAC bool_ss [le_stage_link_def, Abbr `next_histories`, Abbr `next_states`, Abbr `ends`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule (cj 2 loadElimOccurrenceTheory.le_occ_prefix_rules) >> metis_tac[])
  >- (irule listTheory.LIST_REL_APPEND_suff >> ASM_SIMP_TAC bool_ss [listTheory.LIST_REL_def] >>
      match_mp_tac (Q.INST [`C` |-> `C`, `s0` |-> `s0`, `i` |-> `invoke_inst`, `es` |-> `oes`]
        loadElimRoundHistoryTheory.le_round_step_occ_pair) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qpat_assum `!ob rb. MEM ob caller.fn_blocks /\ MEM rb (le_stage_fn su caller k).fn_blocks /\ _ ==>
            LENGTH ob.bb_instructions <= LENGTH rb.bb_instructions /\ _`
            (qspecl_then [`bbs 0`, `bbs k`] mp_tac) >>
          impl_tac >- asm_rewrite_tac[] >> disch_then (ACCEPT_TAC o CONJUNCT1)))
  >- simp[]
  >- (qexistsl_tac [`bbs 0`, `bbs k`] >>
      simp[] >> metis_tac[venomInstPropsTheory.step_preserves_control_flow,
        optionTheory.SOME_11, arithmeticTheory.ADD_CLAUSES, arithmeticTheory.ADD_SUC])
  >- (qpat_assum `!k. k < 5 ==> le_padded_control _ (posts k with vs_inst_idx := 0) _`
        (qspec_then `k` mp_tac) >> simp[])
  >- (qexistsl_tac [`bb'`, `tb'`] >>
      simp[] >> metis_tac[optionTheory.SOME_11, arithmeticTheory.ADD_CLAUSES, arithmeticTheory.ADD_SUC]) >>
  irule loadElimCaptureInvariantTheory.le_latest_captures_lookup_transport >>
  qexists_tac `posts (SUC k)` >> conj_tac
  >- (rpt strip_tac >> simp[blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
      Cases_on `SUC k = 5` >> simp[] >>
      sym_tac >> match_mp_tac (Q.INST [`A` |-> `{}:string set`] le_padded_lookup_agree) >> simp[]) >>
  match_mp_tac (BETA_RULE (Q.INST [`G` |-> `le_stage_G su caller k`, `fn` |-> `le_stage_fn su caller k`,
    `inst` |-> `invoke_inst`, `target` |-> `invoke_inst`, `t` |-> `states (SUC k)`,
    `run_ctx` |-> `C`, `fuel` |-> `invoke_fuel`]
      loadElimCaptureStepsTheory.le_latest_captures_transformed_step)) >>
  qpat_assum `le_latest_captures _ _ _ _ _ _ _ _ _`
    (assume_tac o SIMP_RULE bool_ss [UNWIND_THM2]) >>
  ASM_SIMP_TAC bool_ss [le_stage_action_in_fresh] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (mp_tac (BETA_RULE (Q.INST [`original` |-> `caller`, `fn` |-> `le_stage_fn su caller k`,
        `su` |-> `le_stage_supply su caller k`, `visit` |-> `le_stage_visit su caller k`,
        `g` |-> `cfg_analyze caller`, `result` |-> `le_stage_result caller k`]
        loadElimRoundCompositionTheory.le_round_disjoint)) >> simp[pred_setTheory.DISJOINT_UNION'])
  >- metis_tac[listTheory.EL_MEM] >>
  metis_tac[]
QED

val le_return_ghosts = “\f tn.
  (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)),
   tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))”;

Theorem le_whole_stage_return_restore:
  le_saved_pair vs C C' supplies stk hs h f f' /\
  wf_function f.cf_fn /\
  (!v. v NOTIN le_stage_H su f.cf_fn 5 ==>
    FLOOKUP f.cf_prov v = FLOOKUP f'.cf_prov v /\
    FLOOKUP f.cf_tvar v = FLOOKUP f'.cf_tvar v) /\
  frame_history vs C (f::stk) PG G tn child ri s (h::hs) child_h /\
  frame_reachable_while F ^le_q vs C (f::stk) PG G tn child ri s /\
  active_inst child ri s /\ ^le_q G tn child ri s /\
  step_inst return_fuel C ri s = IntRet ret child_end /\
  ^le_return_inputs C f.cf_state f.cf_inst child ret child_end invoke_fuel source_post /\
  le_occ_prefix C f.cf_fn s0 oes f.cf_inst f.cf_state /\
  EVERY (le_occ_nonexempt mem_check_exempt f.cf_fn) oes /\
  lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
  h = le_occ_visits oes ++ [(f.cf_inst,f.cf_state)] /\
  le_ghost_history f.cf_fn f.cf_params oes gs /\
  LAST gs = (f.cf_prov,caller_tn) /\ caller_tn.t_var = f.cf_tvar /\
  frame_history vs C stk f.cf_params f.cf_prov caller_tn f.cf_fn f.cf_inst f.cf_state hs h /\
  le_history_only_visits vs C stk f.cf_fn f.cf_params oes gs /\
  active_inst f.cf_fn next (source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  DISJOINT (le_stage_H su f.cf_fn 5) (set (fn_all_vars f.cf_fn)) /\
  (!k. k < 5 ==> le_stage_G su f.cf_fn k SUBSET le_stage_H su f.cf_fn 5 /\
    (!pa. MEM pa (le_stage_actions su f.cf_fn k) ==> pa.pa_phi_out IN le_stage_G su f.cf_fn k) /\
    le_ghost_captures (le_stage_actions su f.cf_fn k) oes gs f'.cf_prov f'.cf_tvar) /\
  le_frame_ghosts Hchild G tn G' tn' ==>
  ?oes' gs' u.
    oes' = oes ++ [StepOcc bb f.cf_state.vs_inst_idx invoke_fuel f.cf_state source_post] /\
    gs' = gs ++ [^le_return_ghosts f tn] /\
    u = (source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
    le_occ_prefix C f.cf_fn s0 oes' next u /\
    EVERY (le_occ_nonexempt mem_check_exempt f.cf_fn) oes' /\
    le_ghost_history f.cf_fn f.cf_params oes' gs' /\
    le_history_only_visits vs C stk f.cf_fn f.cf_params oes' gs' /\
    frame_history vs C stk f.cf_params (FST (^le_return_ghosts f tn))
      (SND (^le_return_ghosts f tn)) f.cf_fn next u hs
      (le_occ_visits oes' ++ [(next,u)]) /\
    frame_reachable_while F ^le_q vs C stk f.cf_params
      (FST (^le_return_ghosts f tn)) (SND (^le_return_ghosts f tn)) f.cf_fn next u /\
    le_frame_ghosts (le_stage_H su f.cf_fn 5)
      (FST (^le_return_ghosts f tn)) (SND (^le_return_ghosts f tn))
      (FST (^le_return_ghosts f' tn')) (SND (^le_return_ghosts f' tn')) /\
    (!k. k < 5 ==>
      le_ghost_captures (le_stage_actions su f.cf_fn k) oes' gs'
        (FST (^le_return_ghosts f' tn')) (SND (^le_return_ghosts f' tn')).t_var)
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `le_saved_pair _ _ _ _ _ _ _ _ _`
    (fn th => MAP_EVERY (assume_tac o C cj (REWRITE_RULE [le_saved_pair_def] th)) [1,3]) >>
  `active_inst f.cf_fn f.cf_inst f.cf_state` by
    metis_tac[loadElimOccurrenceTheory.le_occ_prefix_active] >>
  `f.cf_state.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL f.cf_state.vs_inst_idx bb.bb_instructions = f.cf_inst` by
    metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup, optionTheory.SOME_11] >>
  `~is_terminator f.cf_inst.inst_opcode` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
  qabbrev_tac `occ = StepOcc bb f.cf_state.vs_inst_idx invoke_fuel f.cf_state source_post` >>
  qexistsl [`oes ++ [occ]`,`gs ++ [^le_return_ghosts f tn]`,
    `source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx`] >>
  BETA_TAC >> simp[] >>
  `LENGTH gs = LENGTH oes /\ oes <> [] /\ gs <> []` by
    (fs[le_ghost_history_def] >> Cases_on `gs` >> fs[]) >>
  `!n. SUC n = LENGTH oes ==> EL n gs = (f.cf_prov,caller_tn)` by
    (rpt strip_tac >> `n = PRE (LENGTH gs)` by decide_tac >>
     metis_tac[listTheory.LAST_EL]) >>
  `taint_var_bounded f.cf_tvar` by
    metis_tac[frameExecutionHistoryTheory.frame_history_erasure,
      frameRelocationTaintBoundsTheory.frame_reachable_taint_var_bounded] >>
  `DISJOINT (le_stage_H su f.cf_fn 5) (set f.cf_inst.inst_outputs)` by
    (fs[pred_setTheory.IN_DISJOINT] >>
     metis_tac[venomExecPropsTheory.lookup_block_MEM, listTheory.EL_MEM,
       cfgTransformProofsTheory.inst_output_in_fn_all_vars]) >>
  rpt conj_tac
  >- (simp[Abbr `occ`] >> metis_tac[cj 2 loadElimOccurrenceTheory.le_occ_prefix_rules])
  >- (`EVERY (le_occ_nonexempt mem_check_exempt f.cf_fn) [occ]` suffices_by simp[] >>
      PURE_REWRITE_TAC [loadElimSitesTheory.le_occ_nonexempt_visits] >>
      simp[o2HistoryTraceBridgeTheory.le_occ_visits_def, Abbr `occ`])
  >- (qpat_assum `le_ghost_history _ _ oes gs` (strip_assume_tac o REWRITE_RULE [le_ghost_history_def]) >>
      simp[le_ghost_history_def, listTheory.EVERY_APPEND,
        frameRelocationTaintBoundsTheory.taint_var_bounded_restrict] >>
      conj_tac >> rpt gen_tac >> strip_tac
      >- (Cases_on `SUC n < LENGTH oes`
          >- (fs[listTheory.EL_APPEND_EQN] >> metis_tac[prim_recTheory.LESS_SUC]) >>
          `SUC n = LENGTH oes /\ n < LENGTH gs` by decide_tac >>
          fs[listTheory.EL_APPEND_EQN, Abbr `occ`])
      >- (Cases_on `SUC n < LENGTH oes`
          >- (fs[listTheory.EL_APPEND_EQN] >> metis_tac[prim_recTheory.LESS_SUC]) >>
          `SUC n = LENGTH oes` by decide_tac >>
          fs[listTheory.EL_APPEND_EQN, Abbr `occ`] >> metis_tac[]))
  >- (PURE_REWRITE_TAC [le_history_only_visits_def] >> rpt gen_tac >> strip_tac >>
      Cases_on `SUC n < LENGTH oes`
      >- (`n < LENGTH gs` by decide_tac >>
          fs[listTheory.EL_APPEND_EQN, listTheory.TAKE_APPEND1, le_history_only_visits_def] >>
          metis_tac[]) >>
      `SUC n = LENGTH oes /\ n < LENGTH gs` by fs[] >>
      fs[listTheory.EL_APPEND_EQN, listTheory.TAKE_APPEND1, Abbr `occ`] >>
      metis_tac[])
  >- (`le_occ_visits (oes ++ [occ]) = h` by
        simp[o2HistoryTraceBridgeTheory.le_occ_visits_append, o2HistoryTraceBridgeTheory.le_occ_visits_def,
             Abbr `occ`] >>
      asm_rewrite_tac[] >> metis_tac[cj 5 frameExecutionHistoryTheory.frame_history_rules])
  >- (irule (cj 5 (Q.SPEC `F` ptrDisciplineTheory.frame_reachable_while_rules)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl [`G`,`PG`,`child`,`return_fuel`,`ret`,`ri`,`s`,`child_end`] >> simp[])
  >- (fs[le_frame_ghosts_def, finite_mapTheory.FLOOKUP_DRESTRICT] >> rpt strip_tac >>
      Cases_on `v IN set f.cf_inst.inst_outputs` >> simp[] >>
      metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!k. k < 5 ==> _ /\ _ /\ le_ghost_captures _ _ _ _ _`
    (strip_assume_tac o C MATCH_MP (ASSUME “k < 5”) o SPEC “k:num”) >>
  PURE_REWRITE_TAC [le_ghost_captures_def] >>
  MAP_EVERY qx_gen_tac [`pa`,`pre`,`join`,`u`,`p`,`suffix`,`y`] >> strip_tac >>
  `pa.pa_phi_out IN le_stage_G su f.cf_fn k` by
    (qpat_assum `!pa. MEM pa _ ==> _` (qspec_then `pa` mp_tac) >> simp[]) >>
  `pa.pa_phi_out IN le_stage_H su f.cf_fn 5` by
    (qpat_assum `le_stage_G su f.cf_fn k SUBSET _`
       (qspec_then `pa.pa_phi_out` mp_tac o REWRITE_RULE [pred_setTheory.SUBSET_DEF]) >> simp[]) >>
  `pa.pa_phi_out NOTIN set f.cf_inst.inst_outputs` by
    (qpat_assum `DISJOINT (le_stage_H su f.cf_fn 5) (set f.cf_inst.inst_outputs)`
       (mp_tac o REWRITE_RULE [pred_setTheory.DISJOINT_ALT]) >>
     disch_then (qspec_then `pa.pa_phi_out` mp_tac) >> asm_rewrite_tac[]) >>
  qspec_then `suffix` strip_assume_tac listTheory.SNOC_CASES
  >- (qpat_x_assum `oes ++ [occ] = _` (mp_tac o Q.AP_TERM `LAST`) >>
      simp[Abbr `occ`, rich_listTheory.LAST_APPEND_NOT_NIL, GSYM listTheory.APPEND_ASSOC]) >>
  rename1 `suffix = SNOC last tail` >>
  `pre ++ PhiOcc join u p :: suffix = (pre ++ PhiOcc join u p :: tail) ++ [last]` by
    (qpat_assum `suffix = SNOC last tail` SUBST1_TAC >>
     PURE_REWRITE_TAC [listTheory.SNOC_APPEND, GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >> REFL_TAC) >>
  `oes = pre ++ PhiOcc join u p :: tail /\ last = occ` by
    (qpat_x_assum `oes ++ [occ] = _` mp_tac >>
     qpat_assum `pre ++ PhiOcc join u p :: suffix = _` SUBST1_TAC >>
     PURE_REWRITE_TAC [GSYM listTheory.SNOC_APPEND, listTheory.SNOC_11] >> metis_tac[]) >>
  `PRE (LENGTH pre) < LENGTH gs` by fs[] >>
  simp[finite_mapTheory.FLOOKUP_DRESTRICT, listTheory.EL_APPEND_EQN] >>
  qpat_assum `le_ghost_captures _ oes gs _ _`
    (qspecl_then [`pa`,`pre`,`join`,`u`,`p`,`tail`,`y`] mp_tac o
      REWRITE_RULE [le_ghost_captures_def]) >>
  simp[] >> fs[listTheory.MEM_SNOC] >>
  disch_then match_mp_tac >> rpt strip_tac >>
  qpat_assum `!b x z. MEM (PhiOcc b x z) tail \/ _ ==> _`
    (qspecl_then [`b`,`x`,`z`] mp_tac) >> simp[]
QED

Theorem le_round_revert_forward_pair:
  wf_function fn /\ fn_inst_wf fn /\ le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  d = LENGTH tb.bb_instructions - LENGTH bb.bb_instructions /\
  revert_forward_pair bb k j ==>
  revert_forward_pair tb (d + k) (d + j)
Proof
  strip_tac >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb`
    (mp_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `ctx`,
      `g` |-> `g`, `result` |-> `result`, `original` |-> `original`]
      loadElimStaticPointClosureTheory.le_round_block_coordinates)) >>
  disch_then (qx_choosel_then [`round_block`, `tail`] strip_assume_tac) >>
  `round_block = tb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `round_block = tb` SUBST_ALL_TAC >>
  qmatch_asmsub_abbrev_tac `tb.bb_instructions = prefix ++ tail` >>
  `LENGTH tail = LENGTH bb.bb_instructions` by metis_tac[listTheory.LIST_REL_LENGTH] >>
  `d = LENGTH prefix` by simp[] >>
  qabbrev_tac `body_block = tb with bb_instructions := tail` >>
  `!n. get_instruction tb (d + n) = get_instruction body_block n` by
    (gen_tac >> asm_rewrite_tac[] >> irule simplifyCfgFrameRfTheory.scfg_get_instruction_prepend >>
     simp[Abbr `body_block`]) >>
  `revert_forward_pair body_block k j` suffices_by
    (strip_tac >> qpat_x_assum `d = LENGTH prefix` SUBST1_TAC >>
     irule simplifyCfgFrameRfTheory.scfg_revert_forward_pair_prepend >>
     qexists_tac `body_block` >> simp[Abbr `body_block`]) >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `fn_inst_ids_distinct fn` by fs[venomWfTheory.wf_function_def] >>
  qabbrev_tac `image = \x. if MEM x bb.bb_instructions then
    EL (@n. n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = x) tail
    else x` >>
  `!n. n < LENGTH bb.bb_instructions ==> image (EL n bb.bb_instructions) = EL n tail` by
    (rpt strip_tac >> simp[Abbr `image`, listTheory.EL_MEM] >>
     SELECT_ELIM_TAC >> metis_tac[venomExecProofsTheory.inst_ids_el_eq]) >>
  `!n. n < LENGTH bb.bb_instructions ==>
    EL (d + n) tb.bb_instructions = EL n tail` by simp[listTheory.EL_APPEND_EQN] >>
  `le_round_body_rewrites fn (FST (load_elim_one su ctx g result original fn))` by
    metis_tac[loadElimStaticPointClosureTheory.le_round_body_rewrites_step] >>
  `body_block.bb_instructions = MAP image bb.bb_instructions` by
    simp[Abbr `body_block`, listTheory.LIST_EQ_REWRITE, listTheory.EL_MAP] >>
  irule simplifyCfgFrameRfTheory.scfg_revert_forward_pair_image_endpoints >>
  qexistsl_tac [`bb`, `image`] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >~ [`!x. x.inst_opcode = ASSIGN ==> image x = x`] >-
    (rpt strip_tac >> Cases_on `MEM x bb.bb_instructions`
      >- (`?n. n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = x` by
            metis_tac[listTheory.MEM_EL] >>
          `image x = EL (d + n) tb.bb_instructions` by metis_tac[] >>
          `le_round_inst_rewrite x (image x)` by
            (qpat_assum `le_round_body_rewrites fn _`
               (qspecl_then [`lbl`, `bb`, `tb`, `n`] mp_tac) >>
             PURE_REWRITE_TAC[GSYM (ASSUME ``d = LENGTH tb.bb_instructions - LENGTH bb.bb_instructions``)] >>
             metis_tac[]) >>
          qpat_x_assum `x.inst_opcode = ASSIGN` SUBST_ALL_TAC >> gvs[]) >>
      simp[Abbr `image`])
  >~ [`!x. (get_instruction bb k = SOME x \/ get_instruction bb j = SOME x) ==> image x = x`] >-
    (`k <= j` by fs[contextCodegenRelTheory.revert_forward_pair_def] >>
     `!n x. k <= n /\ n <= j /\ get_instruction bb n = SOME x ==> image x = x` by
       (rpt strip_tac >>
        `get_instruction body_block n = SOME x` by
          metis_tac[loadElimFrozenStepTheory.le_round_revert_forward_lookup] >>
        drule simplifyCfgFrameRfTheory.scfg_get_instruction_map >>
        disch_then (qspec_then `n` mp_tac) >> simp[]) >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL])
  >- (gen_tac >> Cases_on `MEM x bb.bb_instructions`
      >- (`?n. n < LENGTH bb.bb_instructions /\ EL n bb.bb_instructions = x` by
            metis_tac[listTheory.MEM_EL] >>
          `image x = EL n tail` by metis_tac[] >>
          `MEM x (fn_insts fn)` by
            metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
          `inst_wf x` by metis_tac[mem2varProofsTheory.fn_inst_wf_MEM] >>
          qpat_assum `LIST_REL _ _ tail` (mp_tac o REWRITE_RULE[listTheory.LIST_REL_EL_EQN]) >>
          strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> BETA_TAC >>
          asm_rewrite_tac[] >> strip_tac >>
          asm_rewrite_tac[] >>
          irule loadElimStaticPhiClosureTheory.le_configured_outputs_retained >>
          simp[le_configured_context_dfg]) >>
      simp[Abbr `image`])
QED

Triviality le_reached_round_static_input:
  ^le_stage_in /\
  MEM (su,fn) (ZIP (supplies,C.ctx_functions)) /\
  fn_entry_state fn s0 /\ enters_block fn s0 s0 /\
  frame_reachable F vs C stk PG G tn fn i0 s0 ==>
  ?R. ^le_static_in C fn s0 su R
Proof
  BETA_TAC >> strip_tac >>
  qpat_assum `o1_ctx_shape_at ShapeO2 C`
    (assume_tac o cj 3 o REWRITE_RULE [fnScheduleContextShapeTheory.o1_ctx_shape_at_components]) >>
  `EVERY wf_function C.ctx_functions` by
    (fs[listTheory.EVERY_MEM, o2PassContractTheory.o1_fn_shape_at_components] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by
    (`MAP SND (ZIP (supplies,C.ctx_functions)) = C.ctx_functions` by simp[listTheory.MAP_ZIP] >>
     pop_assum (ONCE_REWRITE_TAC o single o SYM) >>
     simp[listTheory.MEM_MAP] >> qexists_tac `(su,fn)` >> simp[]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn` by
    (fs[listTheory.EVERY_MEM, o2PassContractTheory.o1_fn_shape_at_components] >> metis_tac[]) >>
  `EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
    wf_ssa fn /\ EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)` by
    (fs[o2FnRowCheckTheory.o2_fn_row_djmp_inv_def, o2FnRowCheckTheory.o2_fn_row_def,
        listTheory.EVERY_MEM] >> metis_tac[]) >>
  `raw_reachable vs C fn i0 s0` by
    (irule frameRawProjectionTheory.frame_reachable_raw >> metis_tac[]) >>
  `fn_entry_inv (raw_reachable vs) C fn s0` by
    (simp[contextCodegenRelTheory.fn_entry_inv_def] >> rpt strip_tac >>
     `s1 = s0` by (gvs[contextCodegenRelTheory.enters_block_def]) >>
     `active_inst fn i0 s0` by drule_then ACCEPT_TAC contextRawReachableTheory.raw_reachable_active >>
     `inst = i0` by metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup, optionTheory.SOME_11] >>
     asm_rewrite_tac[]) >>
  `le_round_name_bound fn fn su` by
    (irule loadElimRoundNamesTheory.le_round_name_bound_covers_fn >>
     qpat_assum `MEM (su,fn) (ZIP _)` (strip_assume_tac o REWRITE_RULE [listTheory.MEM_EL]) >>
     qpat_assum `LIST_REL _ (ZIP _) _` (strip_assume_tac o REWRITE_RULE [listTheory.LIST_REL_EL_EQN]) >>
     qpat_assum `!m. m < LENGTH (ZIP _) ==> _` (qspec_then `n` mp_tac) >>
     qpat_assum `(su,fn) = EL n (ZIP _)` (ONCE_REWRITE_TAC o single o SYM) >>
     simp[] >> metis_tac[lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn]) >>
  qpat_assum `src_inv_of F o2_ptr_ok D C vs`
    (strip_assume_tac o cj 4 o REWRITE_RULE [o2PtrRowTheory.src_inv_of_def]) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok _ C vs`
    (strip_assume_tac o cj 2 o REWRITE_RULE [o2PtrRowTheory.ptr_discipline_of_run_ok]) >>
  rename1 `EVERY (\f. o2_ptr_ok P f /\ o2_ptr_ok P (reachable_fn f)) C.ctx_functions` >>
  `o2_ptr_ok P fn` by
    (qpat_assum `EVERY (\f. o2_ptr_ok P f /\ o2_ptr_ok P (reachable_fn f)) C.ctx_functions`
       (ACCEPT_TAC o CONJUNCT1 o BETA_RULE o C MATCH_MP (ASSUME “MEM fn C.ctx_functions”) o
        Q.SPEC `fn` o CONV_RULE (REWR_CONV listTheory.EVERY_MEM))) >>
  qexists_tac `ptr_roots P fn` >> BETA_TAC >>
  mp_tac (Q.INST [`P` |-> `P`, `fn` |-> `fn`]
    o2DseKeyRoundTheory.o2_ptr_ok_fn_key_untracked) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[loadElimReachableSSATheory.le_wf_ssa_reachable]
  >- (qpat_assum `o2_ptr_ok P fn` (ACCEPT_TAC o cj 3 o REWRITE_RULE [o2PtrRowTheory.o2_ptr_ok_def]))
  >- (PURE_REWRITE_TAC [o2DynRootsDefsTheory.non_mem_addr_ok_def, LET_THM,
        o2DynRootsDefsTheory.le_nonmemory_opcodes_def] >> BETA_TAC >> first_assum ACCEPT_TAC)
  >- metis_tac[loadElimSitesTheory.le_sites_at_landed]
  >- (simp[o2DynRootsDefsTheory.non_ptr_store_ok_def, GSYM ptrDisciplineTheory.fn_pv_def] >>
      rpt gen_tac >> disch_then strip_assume_tac >> irule o2Mem2VarPtrKeepScratchTheory.o2_ptr_ok_mstore_value_untracked >> metis_tac[])
  >- (drule dftGasInvOracleFrameTheory.raw_reachable_call_ctx >>
      fs[o1PassContractTheory.o1_run_state_ok_def])
QED

Triviality le_whole_stage_return_rebundle:
  ^le_stage_in /\
  MEM (su,f.cf_fn) (ZIP (supplies,C.ctx_functions)) /\
  f'.cf_params = f.cf_params /\ f'.cf_fn = le_stage_fn su f.cf_fn 5 /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
  active_inst f'.cf_fn inst' (target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) /\
  fn_entry_state f.cf_fn s0 /\ enters_block f.cf_fn s0 s0 /\
  frame_reachable F vs C stk f.cf_params G0 tn0 f.cf_fn i0 s0 /\
  LENGTH stk' = LENGTH stk /\ LENGTH hs = LENGTH stk /\
  (!k. k < LENGTH stk ==>
    le_saved_pair vs C C' supplies (DROP (SUC k) stk) (DROP (SUC k) hs)
      (EL k hs) (EL k stk) (EL k stk')) /\
  next_histories 0 = oes ++ [StepOcc bb f.cf_state.vs_inst_idx invoke_fuel f.cf_state source_post] /\
  next_states 0 = (source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  next_states 5 = (target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) /\
  (!k. k < 5 ==>
    active_inst (le_stage_fn su f.cf_fn k) (next_insts k) (next_states k) /\
    le_stage_link C f.cf_fn s0 su (next_histories 0) (next_states 0) k
      (next_histories k) (next_insts k) (next_states k) (next_states (SUC k))) /\
  oes' = oes ++ [StepOcc bb f.cf_state.vs_inst_idx invoke_fuel f.cf_state source_post] /\
  gs' = gs ++ [^le_return_ghosts f tn] /\
  u = (source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  le_occ_prefix C f.cf_fn s0 oes' (next_insts 0) u /\
  EVERY (le_occ_nonexempt mem_check_exempt f.cf_fn) oes' /\
  le_ghost_history f.cf_fn f.cf_params oes' gs' /\
  le_history_only_visits vs C stk f.cf_fn f.cf_params oes' gs' /\
  frame_history vs C stk f.cf_params (FST (^le_return_ghosts f tn))
    (SND (^le_return_ghosts f tn)) f.cf_fn (next_insts 0) u hs
    (le_occ_visits oes' ++ [(next_insts 0,u)]) /\
  frame_reachable_while F ^le_q vs C stk f.cf_params
    (FST (^le_return_ghosts f tn)) (SND (^le_return_ghosts f tn)) f.cf_fn (next_insts 0) u /\
  le_frame_ghosts (le_stage_H su f.cf_fn 5)
    (FST (^le_return_ghosts f tn)) (SND (^le_return_ghosts f tn))
    (FST (^le_return_ghosts f' tn')) (SND (^le_return_ghosts f' tn')) /\
  (!k. k < 5 ==>
    le_ghost_captures (le_stage_actions su f.cf_fn k) oes' gs'
      (FST (^le_return_ghosts f' tn')) (SND (^le_return_ghosts f' tn')).t_var) ==>
  ^le_back stk' f'.cf_params
    (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn inst' (target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  BETA_TAC >> strip_tac >>
  `next_histories 0 = oes' /\ next_states 0 = u` by metis_tac[] >>
  `active_inst f.cf_fn (next_insts 0) u` by
    (qpat_assum `!k. k < 5 ==> active_inst _ _ _ /\ le_stage_link _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o CONJUNCT1 o C MATCH_MP (DECIDE “0 < 5:num”) o SPEC “0:num”) >>
     asm_rewrite_tac[le_return_round_zero]) >>
  `LAST gs' = ^le_return_ghosts f tn` by (BETA_TAC >> simp[listTheory.LAST_APPEND_CONS]) >>
  `!k. k < 5 ==> le_stage_link C f.cf_fn s0 su oes' u k
    (next_histories k) (next_insts k) (next_states k) (next_states (SUC k))` by
    (gen_tac >> disch_tac >> qpat_assum `!k. k < 5 ==> active_inst _ _ _ /\ le_stage_link _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o CONJUNCT2 o C MATCH_MP (ASSUME “k < 5”) o SPEC “k:num”) >>
     qpat_assum `next_histories 0 = oes'` (PURE_REWRITE_TAC o single) >>
     qpat_assum `next_states 0 = u` (PURE_REWRITE_TAC o single) >> DISCH_THEN ACCEPT_TAC) >>
  Cases_on `decode_stop (FST (^le_return_ghosts f tn))
    (SND (^le_return_ghosts f tn)) f.cf_fn u` >> rule_assum_tac (SIMP_RULE bool_ss [pairTheory.FST, pairTheory.SND] o BETA_RULE)
  >- (mp_tac (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `PG` |-> `f.cf_params`, `G` |-> `G0`, `tn` |-> `tn0`]
        le_reached_round_static_input)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then `R` strip_assume_tac) >>
      mp_tac (SIMP_RULE bool_ss [pairTheory.FST, pairTheory.SND] (BETA_RULE (Q.INST [`fn` |-> `f.cf_fn`, `i` |-> `next_insts 0`, `s` |-> `u`, `R` |-> `R`,
        `G` |-> `FST (^le_return_ghosts f tn)`, `tn` |-> `SND (^le_return_ghosts f tn)`,
        `G'` |-> `FST (^le_return_ghosts f' tn')`, `tn'` |-> `SND (^le_return_ghosts f' tn')`,
        `PG` |-> `f.cf_params`, `es` |-> `oes'`, `gs` |-> `gs'`,
        `histories` |-> `next_histories`, `insts` |-> `next_insts`, `states` |-> `next_states`,
        `j` |-> `inst'`, `t` |-> `target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx`]
        le_whole_stage_stopped_point))) >>
      impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC,
        qpat_assum `f'.cf_fn = le_stage_fn su f.cf_fn 5` (fn eq =>
          first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))]) >>
      simp[pullback_or_stopped_def] >> metis_tac[]) >>
  PURE_REWRITE_TAC [pullback_or_stopped_def, pullback_at_def] >> DISJ1_TAC >>
  qexistsl [`stk`, `f.cf_params`, `FST (^le_return_ghosts f tn)`, `SND (^le_return_ghosts f tn)`,
    `f.cf_fn`, `next_insts 0`, `u`] >>
  BETA_TAC >> SIMP_TAC bool_ss [le_run_pair_def, pairTheory.FST, pairTheory.SND] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl [`su`, `hs`, `le_occ_visits oes' ++ [(next_insts 0,u)]`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[le_stage_frame_core_def] >>
  PURE_REWRITE_TAC [le_stage_frame_def] >>
  qexistsl [`s0`, `i0`, `G0`, `tn0`, `oes'`, `gs'`,
    `next_histories`, `next_insts`, `next_states`] >>
  simp[] >> metis_tac[]
QED

Triviality le_whole_stage_return_finish:
  ^le_stage_in /\
  MEM (su,f.cf_fn) (ZIP (supplies,C.ctx_functions)) /\
  (!k. k <= 5 ==> ^le_round_static C f.cf_fn s0 su k) /\
  f'.cf_params = f.cf_params /\ f'.cf_fn = le_stage_fn su f.cf_fn 5 /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME f'.cf_fn /\
  active_inst f'.cf_fn inst' (target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) /\
  fn_entry_state f.cf_fn s0 /\ enters_block f.cf_fn s0 s0 /\
  frame_reachable F vs C stk f.cf_params G0 tn0 f.cf_fn i0 s0 /\
  LENGTH stk' = LENGTH stk /\ LENGTH hs = LENGTH stk /\
  (!k. k < LENGTH (f::stk) ==>
    le_saved_pair vs C C' supplies (DROP (SUC k) (f::stk)) (DROP (SUC k) (h::hs))
      (EL k (h::hs)) (EL k (f::stk)) (EL k (f'::stk'))) /\
  le_saved_pair vs C C' supplies stk hs h f f' /\
  (!v. v NOTIN le_stage_H su f.cf_fn 5 ==>
    FLOOKUP f.cf_prov v = FLOOKUP f'.cf_prov v /\
    FLOOKUP f.cf_tvar v = FLOOKUP f'.cf_tvar v) /\
  frame_history vs C (f::stk) PG G tn child ri s (h::hs) child_h /\
  frame_reachable_while F ^le_q vs C (f::stk) PG G tn child ri s /\
  active_inst child ri s /\ ^le_q G tn child ri s /\
  step_inst return_fuel C ri s = IntRet ret child_end /\
  ^le_return_inputs C f.cf_state f.cf_inst child ret child_end invoke_fuel source_post /\
  le_occ_prefix C f.cf_fn s0 oes f.cf_inst f.cf_state /\
  EVERY (le_occ_nonexempt mem_check_exempt f.cf_fn) oes /\
  lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
  h = le_occ_visits oes ++ [(f.cf_inst,f.cf_state)] /\
  le_ghost_history f.cf_fn f.cf_params oes gs /\
  LAST gs = (f.cf_prov,caller_tn) /\ caller_tn.t_var = f.cf_tvar /\
  frame_history vs C stk f.cf_params f.cf_prov caller_tn f.cf_fn f.cf_inst f.cf_state hs h /\
  le_history_only_visits vs C stk f.cf_fn f.cf_params oes gs /\
  (!k. k < 5 ==>
    le_ghost_captures (le_stage_actions su f.cf_fn k) oes gs f'.cf_prov f'.cf_tvar) /\
  le_frame_ghosts Hchild G tn G' tn' /\
  next_histories 0 = oes ++ [StepOcc bb f.cf_state.vs_inst_idx invoke_fuel f.cf_state source_post] /\
  next_states 0 = (source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx) /\
  next_states 5 = (target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) /\
  (!k. k < 5 ==>
    active_inst (le_stage_fn su f.cf_fn k) (next_insts k) (next_states k) /\
    le_stage_link C f.cf_fn s0 su (next_histories 0) (next_states 0) k
      (next_histories k) (next_insts k) (next_states k) (next_states (SUC k))) ==>
  ^le_back stk' f'.cf_params
    (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn inst' (target_post with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure _ _ _ /\ _`
    (assume_tac o CONJUNCT1 o CONJUNCT1 o
      SIMP_RULE (srw_ss()) [le_return_round_zero] o SPEC “0:num”) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure _ _ _ /\ _`
    (assume_tac o CONJUNCT1 o CONJUNCT2 o C MATCH_MP (DECIDE “5 <= 5:num”) o SPEC “5:num”) >>
  `active_inst f.cf_fn (next_insts 0)
     (source_post with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` by
    (qpat_assum `!k. k < 5 ==> active_inst _ _ _ /\ _`
      (mp_tac o CONJUNCT1 o C MATCH_MP (DECIDE “0 < 5:num”) o SPEC “0:num”) >>
     asm_rewrite_tac[le_return_round_zero]) >>
  `!k. k < LENGTH stk ==>
     le_saved_pair vs C C' supplies (DROP (SUC k) stk) (DROP (SUC k) hs)
       (EL k hs) (EL k stk) (EL k stk')` by
    (gen_tac >> disch_tac >>
     qpat_assum `!k. k < LENGTH (f::stk) ==> le_saved_pair _ _ _ _ _ _ _ _ _`
       (mp_tac o SPEC “SUC k”) >>
     simp_tac bool_ss [listTheory.LENGTH, listTheory.EL_restricted, listTheory.DROP_cons,
       DECIDE “0 < SUC (SUC k)”, DECIDE “SUC (SUC k) - 1 = SUC k”,
       prim_recTheory.LESS_MONO_EQ] >>
     asm_rewrite_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`next` |-> `next_insts 0`] le_whole_stage_return_restore)) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     gen_tac >> disch_tac >> rpt conj_tac
     >- (simp[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_BIGUNION, PULL_EXISTS] >>
         gen_tac >> disch_tac >> qexists_tac `k` >> asm_rewrite_tac[]) >>
     simp[le_stage_action_in_fresh] >>
     qpat_assum `!k. k < 5 ==> le_ghost_captures _ oes gs _ _` (drule_then ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`oes'`, `gs'`, `u`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  mp_tac (BETA_RULE le_whole_stage_return_rebundle) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  DISCH_THEN ACCEPT_TAC
QED

Theorem le_whole_stage_return_case:
  ^le_stage_in ==>
  (!f stk PG G tn fn rinst s ret s_end s' inst' fuel.
     ^le_back (f::stk) PG G tn fn rinst s /\
     active_inst fn rinst s /\ ^le_q G tn fn rinst s /\
     step_inst fuel C' rinst s = IntRet ret s_end /\
     bind_outputs f.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state f.cf_state s_end)) =
       SOME s' /\
     active_inst f.cf_fn inst'
       (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx) ==>
     ^le_back stk f.cf_params
       (DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs)))
       f.cf_fn inst' (s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qx_genl_tac [`f'`, `target_stack`, `target_pg`, `G'`, `tn'`, `target`, `j`,
    `t`, `ret`, `target_end`, `target_post`, `target_next`, `return_fuel`] >>
  BETA_TAC >> strip_tac >>
  qpat_x_assum `pullback_or_stopped _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [pullback_or_stopped_def, pullback_at_def]) >>
  TRY (qpat_x_assum `decode_stop G' tn' target t` (fn th => fs[th])) >>
  rename1 `frame_reachable_while F _ vs C source_stack PG G tn child ri s` >>
  qpat_x_assum `le_run_pair _ _ _ _ source_stack PG G tn child ri s _ _ G' tn' target j t`
    (strip_assume_tac o REWRITE_RULE [le_run_pair_def]) >>
  rename1 `le_stage_frame_core C' su_child child ri s target j t` >>
  qpat_x_assum `le_stage_frame_core C' su_child _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_stage_frame_core_def]) >>
  rename1 `le_stage_frame vs C source_stack child_hs child_h su_child PG G tn child ri s t G' tn'.t_var` >>
  qpat_x_assum `le_stage_frame vs C source_stack child_hs child_h su_child _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`child_s0`, `child_i0`, `child_G0`, `child_tn0`, `child_es`, `child_gs`,
       `child_histories`, `child_insts`, `child_states`] strip_assume_tac o
     REWRITE_RULE [le_stage_frame_def]) >>
  Cases_on `source_stack` >> Cases_on `child_hs` >> fs[] >>
  rename1 `frame_history vs C (src_frame::stk) PG G tn child ri s (saved_h::hs) child_h` >>
  `le_saved_pair vs C C' supplies stk hs saved_h src_frame f'` by
    (qpat_assum `!k. k < SUC (LENGTH stk) ==> le_saved_pair _ _ _ _ _ _ _ _ _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o SPEC “0:num”)) >>
  qpat_assum `le_saved_pair vs C C' supplies stk hs saved_h src_frame f'`
    (strip_assume_tac o REWRITE_RULE [le_saved_pair_def]) >>
  rename1 `le_stage_frame_core C' su src_frame.cf_fn src_frame.cf_inst src_frame.cf_state f'.cf_fn _ f'.cf_state` >>
  qpat_x_assum `le_stage_frame_core C' su src_frame.cf_fn _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_stage_frame_core_def]) >>
  qpat_x_assum `le_stage_frame vs C stk hs saved_h su _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_stage_frame_def]) >>
  let
    fun final_position pattern =
      qpat_assum pattern (mp_tac o REWRITE_RULE [le_stage_link_def] o CONJUNCT1 o
        C MATCH_MP (DECIDE “4 < 5:num”) o SPEC “4:num”) >>
      disch_then (fn link => mp_tac (MATCH_MP loadElimRoundHistoryTheory.le_round_position_trans
        (CONJ (CONJ (cj 3 link) (cj 4 link)) (CONJ (cj 5 link) (cj 6 link))))) >>
      PURE_ASM_REWRITE_TAC [GSYM le_stage_H_suc, DECIDE “SUC 4 = 5:num”] >> simp[]
  in
    `le_round_position child (le_stage_fn su_child child 5) (le_stage_H su_child child 5) s t` by
      final_position `!k. k < 5 ==> le_stage_link C child _ _ _ _ _ _ _ _ _ /\ _` >>
    `le_round_position src_frame.cf_fn (le_stage_fn su src_frame.cf_fn 5)
       (le_stage_H su src_frame.cf_fn 5) src_frame.cf_state f'.cf_state` by
      final_position `!k. k < 5 ==> le_stage_link C src_frame.cf_fn _ _ _ _ _ _ _ _ _ /\ _`
  end >>
  let
    fun entry_static f su entry subs root =
      mp_tac (BETA_RULE (Q.INST ([`fn` |-> f, `su` |-> su, `s0` |-> entry] @ subs)
        le_reached_round_static_input)) >>
      impl_tac >- (asm_rewrite_tac[listTheory.MEM] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then root (fn th =>
        assume_tac (GEN “k:num” (DISCH “k <= 5:num” (MATCH_MP
          (BETA_RULE (Q.INST [`original` |-> f, `su` |-> su, `s0` |-> entry, `R` |-> root]
           le_whole_stage_round_static)) (CONJ th (ASSUME “k <= 5:num”))))) >>
        MAP_EVERY assume_tac (CONJUNCTS th)))
  in
    entry_static `child` `su_child` `child_s0`
      [`stk` |-> `src_frame::stk`, `G` |-> `child_G0`, `tn` |-> `child_tn0`, `i0` |-> `child_i0`] `child_roots` >>
    entry_static `src_frame.cf_fn` `su` `s0`
      [`PG` |-> `src_frame.cf_params`, `G` |-> `G0`, `tn` |-> `tn0`] `caller_roots`
  end >>
  `EVERY wf_function C.ctx_functions` by
    (fs[fnScheduleContextShapeTheory.o1_ctx_shape_at_components, listTheory.EVERY_MEM,
        o2PassContractTheory.o1_fn_shape_at_components] >> metis_tac[]) >>
  `MAP SND (ZIP (supplies,C.ctx_functions)) = C.ctx_functions` by simp[listTheory.MAP_ZIP] >>
  `MEM child C.ctx_functions /\ MEM src_frame.cf_fn C.ctx_functions` by
    (qpat_assum `MAP SND (ZIP _) = _` (ONCE_REWRITE_TAC o single o SYM) >>
     simp[listTheory.MEM_MAP] >> conj_tac
     >- (qexists_tac `(su_child,child)` >> simp[]) >>
     qexists_tac `(su,src_frame.cf_fn)` >> simp[]) >>
  `~MEM j.inst_opcode [PHI; ASSIGN; NOP]` by
    (`j.inst_opcode <> INVOKE` by metis_tac[ptrSafeRunTheory.step_inst_intret_not_invoke] >>
     `step_inst_base j t = IntRet ret target_end` by fs[step_inst_non_invoke] >>
     drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >> simp[]) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure child _ _ /\ _`
    (strip_assume_tac o BETA_RULE o C MATCH_MP (DECIDE “5 <= 5:num”) o SPEC “5:num”) >>
  `ri = j` by
    (match_mp_tac (Q.INST [`original` |-> `child`, `fn` |-> `le_stage_fn su_child child 5`,
       `os` |-> `s`, `s` |-> `t`, `oi` |-> `ri`, `i` |-> `j`, `G` |-> `le_stage_H su_child child 5`]
       loadElimRoundHistoryTheory.le_round_unchanged_access_at_position) >>
     rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, fs[listTheory.EVERY_MEM], metis_tac[]]) >>
  `frame_reachable F vs C (src_frame::stk) PG G tn child ri s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted] >>
  (mp_tac (Q.INST [`f` |-> `src_frame`, `tcaller` |-> `f'.cf_state`,
    `Hcaller` |-> `le_stage_H su src_frame.cf_fn 5`]
    le_whole_stage_return_source) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum MATCH_ACCEPT_TAC,
    qpat_assum `f'.cf_inst = src_frame.cf_inst` (ONCE_REWRITE_TAC o single o SYM) >>
      first_assum ACCEPT_TAC,
    rename1 `t.vs_inst_idx + LENGTH child_bb.bb_instructions =
      s.vs_inst_idx + LENGTH target_bb.bb_instructions` >>
    qexistsl_tac [`child_bb`, `target_bb`] >> asm_rewrite_tac[]]) >>
  DISCH_THEN (qx_choosel_then [`invoke_fuel`, `child_end`, `source_post`]
    (MAP_EVERY assume_tac o CONJUNCTS o BETA_RULE))) >>
  (mp_tac (BETA_RULE (Q.INST [`caller` |-> `src_frame.cf_fn`, `os` |-> `src_frame.cf_state`,
    `invoke_inst` |-> `src_frame.cf_inst`, `t` |-> `f'.cf_state`, `oes` |-> `es`,
    `Hchild` |-> `le_stage_H su_child child 5`] le_whole_stage_return_links)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    qpat_assum `f'.cf_fn = le_stage_fn su src_frame.cf_fn 5`
      (ONCE_REWRITE_TAC o single o SYM) >>
    qpat_assum `f'.cf_inst = src_frame.cf_inst`
      (ONCE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC,
    qpat_assum `EVERY (\f. EVERY _ (fn_insts f)) C.ctx_functions`
      (ACCEPT_TAC o BETA_RULE o C MATCH_MP (ASSUME “MEM child C.ctx_functions”) o
       Q.SPEC `child` o CONV_RULE (REWR_CONV listTheory.EVERY_MEM)),
    gen_tac >> strip_tac >>
    qpat_assum `!k. k < 5 ==> le_stage_link C src_frame.cf_fn _ _ _ _ _ _ _ _ _ /\ _`
      (ACCEPT_TAC o CONJUNCT1 o C MATCH_MP (ASSUME “k < 5”) o SPEC “k:num”)]) >>
  disch_then (qx_choosel_then [`return_bb`, `posts`, `next_histories`, `next_insts`, `next_states`] strip_assume_tac)) >>
  rename1 `LAST gs = (src_frame.cf_prov,caller_tn)` >>
  MAP_EVERY (fn pat => qpat_assum pat (assume_tac o GEN “k:num” o DISCH “k < 5:num” o
    CONJUNCT2 o C MATCH_MP (ASSUME “k < 5:num”) o SPEC “k:num”))
    [`!k. k < 5 ==> step_inst invoke_fuel C src_frame.cf_inst _ = OK (posts k) /\ _`,
     `!k. k < 5 ==> le_stage_link C src_frame.cf_fn _ _ _ _ _ _ _ _ _ /\ _`] >>
  match_mp_tac (BETA_RULE (Q.INST [`f` |-> `src_frame`, `stk'` |-> `target_stack`, `h` |-> `saved_h`,
    `inst'` |-> `target_next`, `oes` |-> `es`, `bb` |-> `return_bb`, `Hchild` |-> `le_stage_H su_child child 5`]
    le_whole_stage_return_finish)) >>
  BETA_TAC >> rpt conj_tac >> FIRST [first_assum (ACCEPT_TAC o BETA_RULE), first_assum (ACCEPT_TAC o SYM),
    simp_tac (srw_ss()) [] >> FIRST [first_assum ACCEPT_TAC, DISJ1_TAC >> first_assum ACCEPT_TAC, DISJ2_TAC >> first_assum ACCEPT_TAC]]
QED

Theorem le_whole_stage_revert_forward:
  (!k. k < 5 ==>
    wf_function (le_stage_fn su original k) /\
    fn_inst_wf (le_stage_fn su original k) /\
    le_configured_context (le_stage_visit su original k) /\
    le_round_position (le_stage_fn su original k) (le_stage_fn su original (SUC k))
      (le_stage_G su original k) (states k) (states (SUC k))) /\
  states 0 = s /\ states 5 = t /\ in_revert_forward original s ==>
  in_revert_forward (le_stage_fn su original 5) t
Proof
  strip_tac >>
  `!n. n <= 5 ==> in_revert_forward (le_stage_fn su original n) (states n)` suffices_by
    (disch_then (qspec_then `5` mp_tac) >> simp[]) >>
  Induct
  >- simp[le_round_at_def] >>
  strip_tac >>
  `n < 5` by decide_tac >>
  qpat_x_assum `!k. k < 5 ==> _` (mp_tac o Q.SPEC `n`) >> asm_rewrite_tac[] >> strip_tac >>
  `in_revert_forward (le_stage_fn su original n) (states n)` by (first_x_assum irule >> decide_tac) >>
  `(states n).vs_current_bb = (states (SUC n)).vs_current_bb` by
    metis_tac[loadElimPaddedCallsTheory.le_padded_control_normalized] >>
  qpat_x_assum `in_revert_forward _ (states n)`
    (strip_assume_tac o REWRITE_RULE[contextCodegenRelTheory.in_revert_forward_def]) >>
  `revert_forward_at bb (states n).vs_inst_idx` by metis_tac[optionTheory.SOME_11] >>
  drule le_round_at_suc >> disch_then (qspecl_then [`su`, `original`] assume_tac) >>
  `lookup_block (states (SUC n)).vs_current_bb
     (FST (load_elim_one (le_stage_supply su original n) (le_stage_visit su original n)
       (cfg_analyze original) (le_stage_result original n) original (le_stage_fn su original n))).fn_blocks =
     SOME tb` by metis_tac[] >>
  `LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions` by
    metis_tac[loadElimStaticPointClosureTheory.le_round_block_length] >>
  qabbrev_tac `d = LENGTH tb.bb_instructions - LENGTH bb.bb_instructions` >>
  `(states (SUC n)).vs_inst_idx = d + (states n).vs_inst_idx` by
    (fs[Abbr `d`] >> decide_tac) >>
  simp[contextCodegenRelTheory.in_revert_forward_def] >>
  qpat_x_assum `revert_forward_at bb _`
    (qx_choose_then `j` strip_assume_tac o REWRITE_RULE[contextCodegenRelTheory.revert_forward_at_def]) >>
  PURE_REWRITE_TAC[contextCodegenRelTheory.revert_forward_at_def] >>
  qexists_tac `d + j` >> qunabbrev_tac `d` >>
  metis_tac[le_round_revert_forward_pair]
QED

Theorem le_whole_stage_boundary:
  ^le_pullback_in /\ ^le_supply_match /\ ptr_discipline_of F o2_ptr_ok lo C vs ==>
  boundary_run_ok F lo vs C (le_run_pair vs C C' supplies)
Proof
  PURE_REWRITE_TAC [o2PtrRunDriverTheory.boundary_run_ok_def] >>
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qx_genl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`stk'`,`PG'`,`G'`,`tn'`,`target`,`j`,`t`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `le_run_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_run_pair_def]) >>
  rename1 `le_stage_frame_core C' su fn i s target j t` >>
  qpat_x_assum `le_stage_frame_core _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_stage_frame_core_def]) >>
  qpat_x_assum `le_stage_frame vs C stk _ _ su _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`s0`,`i0`,`G0`,`tn0`,`es`,`gs`,`histories`,`insts`,`states`] strip_assume_tac o
     REWRITE_RULE [le_stage_frame_def]) >>
  Q_TAC (C SUBGOAL_THEN (assume_tac o BETA_RULE))
    `le_round_position fn (le_stage_fn su fn 5) (le_stage_H su fn 5) s t`
  >- (qpat_assum `!k. k < 5 ==> le_stage_link C fn _ _ _ _ _ _ _ _ _ /\ _`
      (mp_tac o REWRITE_RULE [le_stage_link_def] o CONJUNCT1 o
        C MATCH_MP (DECIDE “4 < 5:num”) o SPEC “4:num”) >>
     disch_then (fn link => mp_tac (MATCH_MP loadElimRoundHistoryTheory.le_round_position_trans
        (CONJ (CONJ (cj 3 link) (cj 4 link)) (CONJ (cj 5 link) (cj 6 link))))) >>
     SIMP_TAC bool_ss [GSYM le_stage_H_suc, DECIDE “SUC 4 = 5:num”] >> asm_rewrite_tac[]) >>
  REVERSE conj_tac
  >- (qpat_assum `le_round_position fn _ _ s t`
        (ACCEPT_TAC o MATCH_MP (BETA_RULE le_stopped_position_alloc_bound))) >>
  DISJ1_TAC >>
  mp_tac (BETA_RULE (Q.INST [`G` |-> `G0`, `tn` |-> `tn0`] le_reached_round_static_input)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `R` assume_tac) >>
  Q_TAC (C SUBGOAL_THEN (assume_tac o BETA_RULE)) `!k. k <= 5 ==> ^le_round_static C fn s0 su k`
  >- (BETA_TAC >> gen_tac >> disch_tac >>
      match_mp_tac (BETA_RULE (Q.INST [`original` |-> `fn`, `R` |-> `R:string -> bool`] le_whole_stage_round_static)) >>
      asm_rewrite_tac[]) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure _ _ _ /\ _`
    (assume_tac o CONJUNCT1 o CONJUNCT1 o SIMP_RULE (srw_ss()) [le_return_round_zero] o SPEC “0:num”) >>
  qpat_assum `!k. k <= 5 ==> le_round_closure _ _ _ /\ _`
    (strip_assume_tac o BETA_RULE o C MATCH_MP (DECIDE “5 <= 5:num”) o SPEC “5:num”) >>
  Q_TAC (C SUBGOAL_THEN (assume_tac o BETA_RULE)) `le_round_inst_rewrite i j`
  >- (mp_tac (Q.INST [`target` |-> `le_stage_fn su fn 5`, `H` |-> `le_stage_H su fn 5`]
        le_stopped_body_coordinates) >>
     impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[DECIDE “5 <= 5:num”]]) >>
     disch_then (qx_choosel_then [`src_bb`,`dst_bb`,`d`] strip_assume_tac) >>
     `s.vs_inst_idx < LENGTH src_bb.bb_instructions /\ EL s.vs_inst_idx src_bb.bb_instructions = i /\
       EL t.vs_inst_idx dst_bb.bb_instructions = j` by
       metis_tac[loadElimOccurrenceTheory.le_active_inst_lookup, optionTheory.SOME_11] >>
     BETA_TAC >> metis_tac[]) >>
  REVERSE (qpat_x_assum `le_round_inst_rewrite i j` (strip_assume_tac o BETA_RULE))
  >- (PURE_REWRITE_TAC [ptrDisciplineTheory.ptr_state_ok_def] >>
      irule decodeStopReachTheory.empty_nop_ptr_state_ok >>
      asm_simp_tac (srw_ss()) [passSharedDefsTheory.mk_nop_inst_def])
  >- (`j.inst_opcode = ASSIGN` by asm_simp_tac (srw_ss()) [passSharedDefsTheory.mk_assign_inst_def] >>
      PURE_REWRITE_TAC [ptrDisciplineTheory.ptr_state_ok_def] >>
      metis_tac[lowerDloadPtrTerminalTheory.dload_terminal_assign_access,
        lowerDloadPtrTerminalTheory.dload_terminal_assign_taint]) >>
  `!v. MEM (Var v) i.inst_operands ==> v NOTIN le_stage_H su fn 5` by
    (rpt strip_tac >>
     `MEM v (fn_all_vars fn)` by
       (qpat_assum `active_inst fn i s`
          (strip_assume_tac o MATCH_MP (Q.SPECL [`fn`,`i`] venomFnInstsProofsTheory.fn_insts_mem_block) o
           MATCH_MP contextActiveInstPropsTheory.active_inst_mem_fn_insts) >>
        rename1 `MEM i bb.bb_instructions` >>
        match_mp_tac (Q.SPECL [`fn`,`bb`,`i`,`v`] cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars) >>
        asm_rewrite_tac[]) >>
     qpat_assum `DISJOINT (le_stage_H su fn 5) (set (fn_all_vars fn))`
       (mp_tac o Q.SPEC `v` o CONV_RULE NOT_EXISTS_CONV o PURE_REWRITE_RULE [pred_setTheory.IN_DISJOINT]) >>
     simp[]) >>
  `in_revert_forward fn s ==> in_revert_forward target t` by
    (strip_tac >> qpat_assum `target = le_stage_fn su fn 5` (PURE_REWRITE_TAC o single) >>
     match_mp_tac (BETA_RULE (Q.INST [`original` |-> `fn`, `s` |-> `s`, `states` |-> `states`]
       le_whole_stage_revert_forward)) >>
     asm_rewrite_tac[] >> qx_gen_tac `k` >> strip_tac >>
     `k <= 5` by decide_tac >>
     qpat_assum `!k. k <= 5 ==> le_round_closure fn _ _ /\ _`
       (strip_assume_tac o BETA_RULE o C MATCH_MP (ASSUME “k <= 5:num”) o SPEC “k:num”) >>
     qpat_assum `!k. k < 5 ==> le_stage_link C fn _ _ _ _ _ _ _ _ _ /\ _`
       (strip_assume_tac o REWRITE_RULE [le_stage_link_def] o CONJUNCT1 o
         C MATCH_MP (ASSUME “k < 5:num”) o SPEC “k:num”) >>
     drule le_stage_snapshot_ok >> simp[]) >>
  `padded_exec_equiv (le_stage_H su fn 5) s t` by
    (qpat_assum `le_round_position fn _ _ s t`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [loadElimPaddedCallsTheory.le_padded_control_normalized] o CONJUNCT1)) >>
  `s.vs_call_entry_fmp = t.vs_call_entry_fmp` by
    (qpat_assum `padded_exec_equiv _ s t`
      (mp_tac o MATCH_MP o1FrameLockstepTheory.execution_frame_fields o cj 3 o
        REWRITE_RULE [loadElimMemoryRelTheory.padded_exec_equiv_def]) >> simp[]) >>
  qpat_assum `le_frame_ghosts _ G tn G' tn'` (strip_assume_tac o REWRITE_RULE [le_frame_ghosts_def]) >>
  `!op. MEM op i.inst_operands ==>
      eval_operand op s = eval_operand op t /\ op_prov G op = op_prov G' op /\
      op_taint tn op = op_taint tn' op` by
    (rpt strip_tac
     >- (irule loadElimPaddedNoncallTheory.le_padded_operand_agreement >>
         metis_tac[le_padded_lookup_agree])
     >> Cases_on `op` >> fs[ptrDisciplineTheory.op_prov_def, ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
  `contextCodegenRel$source_memory_read_ranges i s = contextCodegenRel$source_memory_read_ranges i t /\
    source_memory_write_ranges i s = source_memory_write_ranges i t` by
    metis_tac[o1ContractCfgNormTheory.supply_read_ranges_cong, o1ContractCfgNormTheory.supply_write_ranges_cong] >>
  `!v. MEM (Var v) i.inst_operands ==> FLOOKUP G v = FLOOKUP G' v` by metis_tac[] >>
  qpat_x_assum `i = j` (SUBST_ALL_TAC o SYM) >>
  MAP_EVERY (fn pat => qpat_assum pat mp_tac)
    [`ptr_state_ok lo G tn fn i s`, `in_revert_forward fn s ==> in_revert_forward target t`,
     `!op. MEM op i.inst_operands ==> _ /\ _ /\ _`, `!v. MEM (Var v) i.inst_operands ==> FLOOKUP G v = FLOOKUP G' v`,
     `tn.t_mem = tn'.t_mem`,
     `contextCodegenRel$source_memory_read_ranges i s = contextCodegenRel$source_memory_read_ranges i t`,
     `source_memory_write_ranges i s = source_memory_write_ranges i t`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> rpt disch_tac >>
  qpat_x_assum `ptr_state_ok lo G tn fn i s`
    (strip_assume_tac o REWRITE_RULE [ptrDisciplineTheory.ptr_state_ok_def]) >>
  simp[ptrDisciplineTheory.ptr_state_ok_def] >> conj_tac
  >- (qpat_x_assum `access_ok lo G fn i s`
        (strip_assume_tac o REWRITE_RULE [ptrDisciplineTheory.access_ok_def]) >>
      PURE_REWRITE_TAC [ptrDisciplineTheory.access_ok_def] >> conj_tac
      >- (strip_tac >> `~in_revert_forward fn s` by metis_tac[] >>
          conj_tac >> rpt strip_tac >>
          metis_tac[lowerDloadDescriptorObservationTheory.ld_descriptor_offset_operand])
      >> rpt strip_tac >>
      `FLOOKUP G' u = FLOOKUP G u /\ FLOOKUP G' w = FLOOKUP G w` by fs[] >>
      fs[finite_mapTheory.TO_FLOOKUP] >> metis_tac[]) >>
  qpat_x_assum `taint_ok fn tn i s` (strip_assume_tac o REWRITE_RULE [ptrDisciplineTheory.taint_ok_def]) >>
  PURE_REWRITE_TAC [ptrDisciplineTheory.taint_ok_def] >> conj_tac >> rpt strip_tac
  >- (qpat_x_assum `!op. MEM op _ /\ op_taint tn op <> {} ==> _` (qspec_then `op` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> fs[] >> metis_tac[])
  >> metis_tac[]
QED

Theorem le_whole_stage_pulls_back:
  ^le_pullback_in ==>
  ?supplies. ^le_supply_match /\
    pulls_back F vs vs C C' (le_run_pair vs C C' supplies)
Proof
  strip_tac >>
  `?supplies. ^le_supply_match` by
    (qpat_assum `ctx_pass_stage _ _ _ C C'`
       (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [ctx_pass_stage_def]) >>
     qspec_tac (`C'.ctx_functions`, `ys`) >>
     qspec_tac (`C.ctx_functions`, `xs`) >>
     ho_match_mp_tac listTheory.LIST_REL_ind >> simp[] >> rpt strip_tac >>
     qexists_tac `s::supplies` >> simp[] >> metis_tac[]) >>
  qexists_tac `supplies` >> asm_rewrite_tac[pulls_back_def] >>
  match_mp_tac (BETA_RULE (Q.INST [`retaint` |-> `F`, `Q'` |-> `^le_q`,
    `vs'` |-> `vs`, `R` |-> `^le_back`] frame_pullback_rel)) >>
  SIMP_TAC bool_ss [pullback_cases_def, pullback_return_case_def] >>
  rpt conj_tac
  >- (mp_tac le_whole_stage_entry_case >> simp[])
  >- (mp_tac le_whole_stage_next_case >> simp[])
  >- (mp_tac le_whole_stage_block_case >> simp[])
  >- (mp_tac le_whole_stage_call_case >> simp[])
  >- (mp_tac le_whole_stage_return_case >> simp[])
QED

Theorem le_whole_stage_ptr_run_carry:
  ^le_pullback_in /\
  ptr_discipline_of F o2_ptr_ok lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  strip_tac >>
  mp_tac le_whole_stage_pulls_back >> impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by
    (simp[ctx_has_dalloca_def, listTheory.EXISTS_MEM] >> strip_tac >>
     qpat_x_assum `MEM _ C'.ctx_functions` (strip_assume_tac o REWRITE_RULE [listTheory.MEM_EL]) >>
     qpat_assum `LIST_REL _ (ZIP _) _` (mp_tac o REWRITE_RULE [listTheory.LIST_REL_EL_EQN]) >>
     simp[listTheory.LENGTH_ZIP] >> strip_tac >>
     qpat_x_assum `!m. m < LENGTH C.ctx_functions ==> _` (qspec_then `n` mp_tac) >>
     impl_tac >- metis_tac[] >>
     simp[listTheory.EL_ZIP] >> strip_tac >>
     qabbrev_tac `source = EL n C.ctx_functions` >>
     qabbrev_tac `su = EL n supplies` >>
     rename1 `i.inst_opcode = DALLOCA` >>
     `out.fpo_function = FST (load_elim_function_supplied su source)` by
       (Cases_on `load_elim_function_supplied su source` >>
        gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
     `MEM i (fn_insts (FST (load_elim_function_supplied su source)))` by metis_tac[] >>
     `MEM i (fn_insts source)` by
       (pop_assum mp_tac >>
        PURE_REWRITE_TAC [loadElimDefsTheory.load_elim_function_supplied_def,
          LET_THM, pairTheory.UNCURRY] >> BETA_TAC >> strip_tac >>
        `~MEM i.inst_opcode [PHI; ASSIGN; NOP]` by simp[] >>
        ntac 5 (drule_all loadElimRoundStructureTheory.le_round_unchanged_opcode_origin >> strip_tac) >>
        first_assum ACCEPT_TAC) >>
     qexists_tac `source` >> conj_tac
     >- fs[Abbr `source`, listTheory.EL_MEM] >>
     qexists_tac `i` >> asm_rewrite_tac[]) >>
  irule driver_ptr_run_carry >>
  `ptr_run_ok F lo C vs` by fs[ptr_discipline_of_run_ok] >>
  conj_tac >- fs[ptr_run_ok_def] >>
  qexistsl_tac [`le_run_pair vs C C' supplies`, `C`, `vs`] >>
  asm_rewrite_tac[] >>
  match_mp_tac (Q.INST [`pos` |-> `pos`, `rpolicy` |-> `rpolicy`,
    `view` |-> `view`, `D` |-> `D`] le_whole_stage_boundary) >>
  asm_rewrite_tac[]
QED
