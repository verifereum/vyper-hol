(*
 * Range analysis soundness across block execution.
 *
 * range_transfer_sound: the per-instruction transfer is sound.
 * range_exit_sound: soundness at block entry gives soundness at block exit.
 * range_successor_sound: soundness at block entry, with DFG soundness,
 *   gives soundness at the successor's entry.
 * range_pass_correct: a 1:1 pass whose instruction rewrite uses the widened
 *   range at each index and simulates the original instruction there is
 *   correct for run_blocks.  assert_elim and overflow_elim are instances.
 *)

Theory rangePassProofs
Ancestors
  venomExecProofs
  analysisSimDefs
  analysisSimProps
  analysisSimProofsWiden
  dfAnalyzeWidenDefs
  dfgAnalysisProps
  dfgSoundDefs
  dfgSoundProofs
  execEquivParamProps
  finite_map
  indexedLists
  list
  passSimulationDefs
  passSimulationProps
  rangeAnalysisDefs
  rangeAnalysisProofs rangeIterationProofs venomFnInstsProofs
  rangeEvalDefs
  rangeEvalProofs
  stateEquiv
  stateEquivProps
  valueRangeDefs
  venomExecProofs
  venomExecProps
  venomExecSemantics
  venomInst
  venomInstProps
  venomState
  venomWf
  worklistDefs cfgCorrectnessProof
Libs
  pairLib

(* transfer_sound for range analysis — shared by all range-based passes *)
Theorem range_transfer_sound:
  !fn. transfer_sound range_sound range_transfer_opt
         (dfg_build_function fn, fn.fn_blocks)
Proof
  simp[transfer_sound_def] >> rpt strip_tac >>
  Cases_on `v` >> fs[range_sound_def, range_transfer_opt_def, LET_THM] >>
  irule per_inst_range_sound
  >- (qexistsl_tac [`run_ctx`, `fuel`, `s`] >>
      simp[in_range_state_def, FLOOKUP_DEF])
  >- (qexistsl_tac [`run_ctx`, `fuel`, `s`] >> simp[])
QED

(* range_sound stable under state_equiv {} *)
Theorem range_sound_state_equiv:
  !v s1 s2. state_equiv {} s1 s2 /\ range_sound v s1 ==>
             range_sound v s2
Proof
  rpt strip_tac >> Cases_on `v` >> fs[range_sound_def] >>
  fs[in_range_state_def] >> rpt strip_tac >>
  `FLOOKUP s1.vs_vars v = SOME w` by
    (qpat_x_assum `state_equiv _ _ _` mp_tac >>
     simp[state_equiv_def, execution_equiv_def, lookup_var_def] >>
     metis_tac[]) >>
  res_tac
QED

Theorem range_entry_eq:
  !fn lbl bb.
    wf_function fn /\
    MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
    lookup_block lbl fn.fn_blocks = SOME bb ==>
    df_widen_at NONE (range_analyze fn) lbl 0 =
    df_widen_entry NONE (range_analyze fn) lbl
Proof
  rpt strip_tac >> drule_all range_fixpoint >> simp[]
QED

Theorem range_boundary_eq:
  ∀fn lbl bb.
    wf_function fn ∧ MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧
    lookup_block lbl fn.fn_blocks = SOME bb ⇒
    df_widen_boundary NONE (range_analyze fn) lbl =
    df_widen_at NONE (range_analyze fn) lbl (LENGTH bb.bb_instructions)
Proof
  rpt strip_tac >> drule_all range_fixpoint >> simp[]
QED

Theorem range_writer_count:
  ∀fn bb.
    wf_function fn ∧ MEM bb fn.fn_blocks ∧
    (∀v i j. MEM i (fn_insts fn) ∧ MEM j (fn_insts fn) ∧
      MEM v i.inst_outputs ∧ MEM v j.inst_outputs ⇒ i = j) ⇒
    ∀v. LENGTH (FILTER (λi. MEM v i.inst_outputs) bb.bb_instructions) ≤ 1
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, fn_inst_ids_block_distinct] >>
  `ALL_DISTINCT bb.bb_instructions` by metis_tac[listTheory.ALL_DISTINCT_MAP] >>
  qabbrev_tac `writers = FILTER (λi. MEM v i.inst_outputs) bb.bb_instructions` >>
  `ALL_DISTINCT writers` by
    (qunabbrev_tac `writers` >> irule listTheory.FILTER_ALL_DISTINCT >> simp[]) >>
  `∀i. MEM i writers ⇒ MEM i (fn_insts fn) ∧ MEM v i.inst_outputs` by
    (simp[Abbr `writers`, listTheory.MEM_FILTER] >> metis_tac[MEM_fn_insts]) >>
  Cases_on `writers` >> simp[] >> Cases_on `t` >> gvs[] >>
  metis_tac[]
QED

Theorem range_sound_inst_idx:
  !X n s. range_sound X (s with vs_inst_idx := n) = range_sound X s
Proof
  rw[range_sound_def] >> Cases_on `X` >> simp[]
QED

Theorem range_step_query_sound:
  ∀fn bb i fuel ctx s t.
    wf_function fn ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
    lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
    i < LENGTH bb.bb_instructions ∧
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label i) s ∧
    step_inst fuel ctx (EL i bb.bb_instructions) s = OK t ⇒
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label (SUC i)) t
Proof
  rpt strip_tac >>
  `(EL i bb.bb_instructions).inst_opcode ≠ PHI` by
    metis_tac[step_inst_ok_imp_not_phi] >>
  mp_tac (Q.SPECL [`fn`, `bb.bb_label`, `bb`, `i`] range_intra_transfer) >>
  simp[] >> strip_tac >> simp[range_sound_fempty] >>
  mp_tac (Q.SPECL [`fn`, `fuel`, `ctx`,
    `df_widen_at NONE (range_analyze fn) bb.bb_label i`,
    `EL i bb.bb_instructions`, `s`, `t`]
    (REWRITE_RULE [transfer_sound_def] range_transfer_sound)) >> simp[]
QED

Triviality range_exec_block_sound:
  ∀fn bb n fuel ctx s v.
    wf_function fn ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
    lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
    n = LENGTH bb.bb_instructions - s.vs_inst_idx ∧
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label s.vs_inst_idx) s ∧
    exec_block fuel ctx bb s = OK v ⇒
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label
        (LENGTH bb.bb_instructions)) v
Proof
  ntac 2 gen_tac >> completeInduct_on `n` >> rpt strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  qabbrev_tac `i = s.vs_inst_idx` >>
  qpat_x_assum `exec_block _ _ _ _ = OK _` mp_tac >>
  ONCE_REWRITE_TAC[exec_block_def] >>
  simp[get_instruction_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
    (ASSUME ``Abbrev (i = s.vs_inst_idx)``))] >>
  Cases_on `i < LENGTH bb.bb_instructions` >> simp[] >>
  Cases_on `step_inst fuel ctx (EL i bb.bb_instructions) s` >> simp[] >>
  rename1 `step_inst _ _ _ _ = OK step_st` >> strip_tac >>
  `range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label (SUC i)) step_st` by
    (irule range_step_query_sound >> simp[] >>
     qexistsl_tac [`ctx`, `fuel`, `s`] >> simp[Abbr `i`]) >>
  Cases_on `is_terminator (EL i bb.bb_instructions).inst_opcode`
  >- (gvs[] >> `SUC i = LENGTH bb.bb_instructions` by
        (fs[bb_well_formed_def] >> res_tac >> decide_tac) >>
      Cases_on `step_st.vs_halted` >> gvs[]) >>
  fs[] >>
  qpat_x_assum `∀m. m < _ ⇒ _` (qspec_then `LENGTH bb.bb_instructions - SUC i` mp_tac) >>
  impl_tac >- (fs[Abbr `i`] >> decide_tac) >>
  disch_then (qspecl_then [`fuel`, `ctx`, `step_st with vs_inst_idx := SUC i`, `v`] mp_tac) >>
  simp[range_sound_inst_idx]
QED

(* Exit soundness: range_sound at block entry ==> range_sound at block exit.
   PHI-prefix evaluation advances the analysis point before exec_block. *)
Theorem range_exit_sound:
  ∀fn bb fuel run_ctx s v.
    wf_function fn ∧ fn_inst_wf fn ∧
    (∀v i j. MEM i (fn_insts fn) ∧ MEM j (fn_insts fn) ∧
      MEM v i.inst_outputs ∧ MEM v j.inst_outputs ⇒ i = j) ∧
    MEM bb fn.fn_blocks ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label 0) s ∧
    (∀p. s.vs_prev_bb = SOME p ⇒
       MEM p (cfg_preds_of (cfg_analyze fn) bb.bb_label) ∧
       in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
         (range_analyze fn) p bb.bb_label) s.vs_vars) ∧
    run_block fuel run_ctx bb s = OK v ⇒
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label
      (LENGTH bb.bb_instructions)) v
Proof
  rpt strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecPropsTheory.MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `∀v. LENGTH (FILTER (λi. MEM v i.inst_outputs) bb.bb_instructions) ≤ 1` by
    (irule range_writer_count >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `run_block _ _ _ _ = OK _` mp_tac >>
  ONCE_REWRITE_TAC[run_block_def] >>
  DISJ_CASES_THEN STRIP_ASSUME_TAC
    (Q.SPECL [`s`, `bb.bb_instructions`] eval_phis_ok_or_error_defs) >>
  gvs[] >> rename1 `eval_phis s bb.bb_instructions = OK s_phi` >>
  strip_tac >>
  `range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label
      (phi_prefix_length bb.bb_instructions)) s_phi` by
    (mp_tac (Q.SPECL [`fn`, `bb`, `s`, `s_phi`] eval_phis_range_sound) >>
     simp[range_sound_inst_idx]) >>
  irule range_exec_block_sound >> simp[] >>
  qexistsl_tac [`run_ctx`, `fuel`,
    `s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`] >>
  simp[range_sound_inst_idx]
QED

(* ===== Successor soundness (main) ===== *)

(* df_widen_at is SOME at any position >= 1 in a non-empty block,
   since range_transfer_opt always produces SOME. *)
Theorem range_widen_at_some:
  !fn bb n.
    let ra = range_analyze fn in
      wf_function fn /\
      MEM bb fn.fn_blocks /\
      MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
      ALL_DISTINCT (fn_labels fn) /\
      0 < n /\ n <= LENGTH bb.bb_instructions ==>
      ?rs. df_widen_at NONE ra bb.bb_label n = SOME rs
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >> strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecPropsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
  drule_all range_fixpoint >> simp[]
QED

Theorem jnz_branch_condition_from_run_block:
  !fn bb fuel run_ctx s v succ.
    run_block fuel run_ctx bb s = OK v /\
    succ = v.vs_current_bb /\
    s.vs_inst_idx = 0 /\
    EVERY inst_wf bb.bb_instructions /\
    bb.bb_instructions <> [] /\
    (!i. i < LENGTH bb.bb_instructions - 1 ==>
      ~is_terminator (EL i bb.bb_instructions).inst_opcode) /\
    MEM bb fn.fn_blocks /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    (!bb cond true_lbl false_lbl. MEM bb fn.fn_blocks /\
      (LAST bb.bb_instructions).inst_opcode = JNZ /\
      (LAST bb.bb_instructions).inst_operands =
        [cond; Label true_lbl; Label false_lbl] ==>
      true_lbl <> false_lbl) ==>
    !bb' cond_op true_lbl false_lbl.
      lookup_block bb.bb_label fn.fn_blocks = SOME bb' /\
      bb'.bb_instructions <> [] /\
      (LAST bb'.bb_instructions).inst_opcode = JNZ /\
      (LAST bb'.bb_instructions).inst_operands =
        [cond_op; Label true_lbl; Label false_lbl] ==>
      !var. cond_op = Var var ==>
        ?w. FLOOKUP v.vs_vars var = SOME w /\
            (succ = true_lbl ==> w <> 0w) /\
            (succ = false_lbl ==> w = 0w)
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >>
  `bb' = bb` by fs[] >> BasicProvers.VAR_EQ_TAC >>
  `true_lbl <> false_lbl` by (
    CCONTR_TAC >> fs[] >> res_tac) >>
  mp_tac run_block_jnz_condition >>
  disch_then (qspecl_then [`fuel`, `run_ctx`, `bb`, `s`, `v`,
    `var`, `true_lbl`, `false_lbl`] mp_tac) >>
  simp[]
QED

(* Helper: combines jnz_branch_condition_from_run_block with
   range_branch_refine_sound to get in_range_state of the refined range
   at a successor, given run_block + boundary soundness. *)
Theorem range_branch_refine_after_run_block:
  !fn bb fuel run_ctx s v succ boundary_rs.
    run_block fuel run_ctx bb s = OK v /\
    succ = v.vs_current_bb /\
    s.vs_inst_idx = 0 /\
    EVERY inst_wf bb.bb_instructions /\
    bb.bb_instructions <> [] /\
    (!i. i < LENGTH bb.bb_instructions - 1 ==>
      ~is_terminator (EL i bb.bb_instructions).inst_opcode) /\
    MEM bb fn.fn_blocks /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    (!bb cond true_lbl false_lbl. MEM bb fn.fn_blocks /\
      (LAST bb.bb_instructions).inst_opcode = JNZ /\
      (LAST bb.bb_instructions).inst_operands =
        [cond; Label true_lbl; Label false_lbl] ==>
      true_lbl <> false_lbl) /\
    in_range_state boundary_rs v.vs_vars /\
    dfg_sound (dfg_build_function fn) v.vs_vars ==>
    in_range_state (range_branch_refine (dfg_build_function fn)
      fn.fn_blocks bb.bb_label succ boundary_rs) v.vs_vars
Proof
  rpt strip_tac >>
  mp_tac range_branch_refine_sound >>
  disch_then (qspecl_then [`dfg_build_function fn`, `fn.fn_blocks`,
    `bb.bb_label`, `succ`, `boundary_rs`, `v.vs_vars`] mp_tac) >>
  `!bb' cond_op true_lbl false_lbl.
      lookup_block bb.bb_label fn.fn_blocks = SOME bb' /\
      bb'.bb_instructions <> [] /\
      (LAST bb'.bb_instructions).inst_opcode = JNZ /\
      (LAST bb'.bb_instructions).inst_operands =
        [cond_op; Label true_lbl; Label false_lbl] ==>
      !var. cond_op = Var var ==>
        ?w. FLOOKUP v.vs_vars var = SOME w /\
            (succ = true_lbl ==> w <> 0w) /\
            (succ = false_lbl ==> w = 0w)` by (
    mp_tac jnz_branch_condition_from_run_block >>
    disch_then (qspecl_then [`fn`, `bb`, `fuel`, `run_ctx`, `s`, `v`,
      `succ`] mp_tac) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    strip_tac >> first_assum ACCEPT_TAC)
  \\ impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)
  \\ strip_tac
QED

Triviality range_block_entry_edge_sound:
  ∀cfg dfg bbs st lbl count p env.
    MEM p (cfg_preds_of cfg lbl) ∧
    in_range_state (range_edge_state dfg bbs st p lbl) env ⇒
    in_range_state (range_block_entry cfg dfg bbs st lbl count) env
Proof
  rpt strip_tac >>
  `in_range_state (range_join_states
       (MAP (λp. range_edge_state dfg bbs st p lbl) (cfg_preds_of cfg lbl))) env` by
    (irule range_join_states_sound >>
     qexists_tac `range_edge_state dfg bbs st p lbl` >> simp[MEM_MAP] >> metis_tac[]) >>
  simp[range_block_entry_def] >>
  Cases_on `cfg_preds_of cfg lbl` >> gvs[] >>
  Cases_on `df_widen_entry NONE st lbl` >> simp[] >>
  IF_CASES_TAC >> simp[] >> irule range_widen_states_sound >> simp[]
QED

Theorem range_edge_entry_sound:
  ∀fn bb p s.
    wf_function fn ∧ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ∧
    lookup_block bb.bb_label fn.fn_blocks = SOME bb ∧
    MEM p (cfg_preds_of (cfg_analyze fn) bb.bb_label) ∧
    in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
      (range_analyze fn) p bb.bb_label) s.vs_vars ⇒
    range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label 0) s
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`fn`, `bb.bb_label`, `bb`] range_fixpoint) >>
  simp[] >> strip_tac
  >- (mp_tac (Q.SPECL [`fn`, `bb`] range_unknown_block) >>
      impl_tac >- metis_tac[lookup_block_MEM] >> simp[range_sound_fempty]) >>
  `df_widen_boundary NONE (range_analyze fn) p = df_widen_boundary NONE before p` by res_tac >>
  `in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
       before p bb.bb_label) s.vs_vars` by fs[range_edge_state_def] >>
  gvs[range_sound_def] >>
  qpat_assum `SOME _ = df_widen_entry _ _ _` (REWRITE_TAC o single o SYM) >>
  simp[] >> irule range_block_entry_edge_sound >> qexists_tac `p` >> simp[]
QED

Theorem range_sound_at_successor:
  !fn bb fuel run_ctx s v.
    let ra = range_analyze fn in
      wf_function fn /\
      fn_inst_wf fn /\
      (!v i1 i2. MEM i1 (fn_insts fn) /\ MEM i2 (fn_insts fn) /\
         MEM v i1.inst_outputs /\ MEM v i2.inst_outputs ==> (i1 = i2)) /\
      ALL_DISTINCT (fn_labels fn) /\
      dfg_block_local fn /\
      (!bb. MEM bb fn.fn_blocks ==>
        !i. i < LENGTH bb.bb_instructions - 1 ==>
          ~is_terminator (EL i bb.bb_instructions).inst_opcode) /\
      (!bb cond true_lbl false_lbl. MEM bb fn.fn_blocks /\
        (LAST bb.bb_instructions).inst_opcode = JNZ /\
        (LAST bb.bb_instructions).inst_operands =
          [cond; Label true_lbl; Label false_lbl] ==>
        true_lbl <> false_lbl) /\
      MEM bb fn.fn_blocks /\
      MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
      s.vs_inst_idx = 0 /\ s.vs_current_bb = bb.bb_label /\
      range_sound (df_widen_at NONE ra bb.bb_label 0) s /\
      (∀p. s.vs_prev_bb = SOME p ⇒
         MEM p (cfg_preds_of (cfg_analyze fn) bb.bb_label) ∧
         in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
           ra p bb.bb_label) s.vs_vars) /\
      dfg_sound (dfg_build_function fn) s.vs_vars /\
      (!vv dinst u. dfg_get_def (dfg_build_function fn) vv = SOME dinst /\
         vv IN FDOM s.vs_vars /\ dfg_tracked_opcode dinst.inst_opcode /\
         MEM (Var u) dinst.inst_operands ==>
         u IN FDOM s.vs_vars) /\
      run_block fuel run_ctx bb s = OK v /\
      dfg_sound (dfg_build_function fn) v.vs_vars /\
      MEM v.vs_current_bb (cfg_succs_of (cfg_analyze fn) bb.bb_label) ==>
      range_sound (df_widen_at NONE ra v.vs_current_bb 0) v /\
      (∀p. v.vs_prev_bb = SOME p ⇒
         MEM p (cfg_preds_of (cfg_analyze fn) v.vs_current_bb) ∧
         in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
           ra p v.vs_current_bb) v.vs_vars)
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >> strip_tac >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[]) >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule venomExecPropsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
  `range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label
       (LENGTH bb.bb_instructions)) v` by
    (mp_tac (Q.SPECL [`fn`, `bb`, `fuel`, `run_ctx`, `s`, `v`] range_exit_sound) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `df_widen_boundary NONE (range_analyze fn) bb.bb_label =
       df_widen_at NONE (range_analyze fn) bb.bb_label (LENGTH bb.bb_instructions)` by
    (irule range_boundary_eq >> simp[]) >>
  `MEM bb.bb_label (cfg_preds_of (cfg_analyze fn) v.vs_current_bb)` by
    metis_tac[cfgAnalysisPropsTheory.cfg_edge_symmetry_uncond] >>
  `in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
        (range_analyze fn) bb.bb_label v.vs_current_bb) v.vs_vars` by
    (simp[range_edge_state_def] >>
     Cases_on `df_widen_at NONE (range_analyze fn) bb.bb_label (LENGTH bb.bb_instructions)` >>
     gvs[range_sound_def] >- simp[in_range_state_def, finite_mapTheory.FLOOKUP_EMPTY] >>
     rename1 `SOME boundary_rs` >>
     `∀i. i < LENGTH bb.bb_instructions - 1 ⇒
         ¬is_terminator (EL i bb.bb_instructions).inst_opcode` by metis_tac[] >>
     irule range_branch_refine_after_run_block >> simp[] >>
     qexistsl_tac [`fuel`, `run_ctx`, `s`] >> simp[] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `v.vs_prev_bb = SOME bb.bb_label` by metis_tac[run_block_ok_prev_bb_exact] >>
  `MEM v.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    (imp_res_tac cfgHelpersTheory.cfg_dfs_pre_succs_closed >> gvs[EVERY_MEM]) >>
  `∃succ_bb. lookup_block v.vs_current_bb fn.fn_blocks = SOME succ_bb` by
    (mp_tac (Q.SPEC `fn` dfAnalyzeProofsTheory.cfg_dfs_pre_subset_fn_labels) >>
     simp[] >> fs[fn_labels_def, MEM_MAP] >>
     metis_tac[venomExecPropsTheory.MEM_lookup_block]) >>
  conj_tac
  >- (`succ_bb.bb_label = v.vs_current_bb` by metis_tac[lookup_block_label] >>
      mp_tac (Q.SPECL [`fn`, `succ_bb`, `bb.bb_label`, `v`] range_edge_entry_sound) >>
      simp[]) >>
  simp[]
QED

Theorem range_successor_sound:
  !fn bb fuel run_ctx s v.
    let ra = range_analyze fn in
      wf_function fn /\
      fn_inst_wf fn /\
      (!v i1 i2. MEM i1 (fn_insts fn) /\ MEM i2 (fn_insts fn) /\
         MEM v i1.inst_outputs /\ MEM v i2.inst_outputs ==> (i1 = i2)) /\
      ALL_DISTINCT (fn_labels fn) /\
      dfg_block_local fn /\
      (!bb. MEM bb fn.fn_blocks ==>
        !i. i < LENGTH bb.bb_instructions - 1 ==>
          ~is_terminator (EL i bb.bb_instructions).inst_opcode) /\
      (!bb cond true_lbl false_lbl. MEM bb fn.fn_blocks /\
        (LAST bb.bb_instructions).inst_opcode = JNZ /\
        (LAST bb.bb_instructions).inst_operands =
          [cond; Label true_lbl; Label false_lbl] ==>
        true_lbl <> false_lbl) /\
      MEM bb fn.fn_blocks /\
      MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
      s.vs_inst_idx = 0 /\ s.vs_current_bb = bb.bb_label /\
      range_sound (df_widen_at NONE ra bb.bb_label 0) s /\
      (∀p. s.vs_prev_bb = SOME p ⇒
         MEM p (cfg_preds_of (cfg_analyze fn) bb.bb_label) ∧
         in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
           ra p bb.bb_label) s.vs_vars) /\
      dfg_sound (dfg_build_function fn) s.vs_vars /\
      (!vv dinst u. dfg_get_def (dfg_build_function fn) vv = SOME dinst /\
         vv IN FDOM s.vs_vars /\ dfg_tracked_opcode dinst.inst_opcode /\
         MEM (Var u) dinst.inst_operands ==>
         u IN FDOM s.vs_vars) /\
      run_block fuel run_ctx bb s = OK v ==>
      MEM v.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
      range_sound (df_widen_at NONE ra v.vs_current_bb 0) v /\
      (∀p. v.vs_prev_bb = SOME p ⇒
         MEM p (cfg_preds_of (cfg_analyze fn) v.vs_current_bb) ∧
         in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
           ra p v.vs_current_bb) v.vs_vars) /\
      dfg_sound (dfg_build_function fn) v.vs_vars /\
      (!vv dinst u. dfg_get_def (dfg_build_function fn) vv = SOME dinst /\
         vv IN FDOM v.vs_vars /\ dfg_tracked_opcode dinst.inst_opcode /\
         MEM (Var u) dinst.inst_operands ==>
         u IN FDOM v.vs_vars)
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >> strip_tac >>
  (* Derive block well-formedness *)
  `bb_well_formed bb` by fs[wf_function_def] >>
  `bb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[EVERY_MEM, fn_inst_wf_def] >> metis_tac[]) >>
  (* Successor in cfg_dfs_pre *)
  `!i. i < LENGTH bb.bb_instructions - 1 ==>
      ~is_terminator (EL i bb.bb_instructions).inst_opcode` by metis_tac[] >>
  `MEM v.vs_current_bb (bb_succs bb)` by
    metis_tac[venomExecPropsTheory.run_block_current_bb_in_succs] >>
  `MEM v.vs_current_bb (cfg_succs_of (cfg_analyze fn) bb.bb_label)` by
    metis_tac[cfgAnalysisPropsTheory.bb_succs_in_cfg_succs] >>
  `MEM v.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
    (imp_res_tac cfgHelpersTheory.cfg_dfs_pre_succs_closed >>
     gvs[EVERY_MEM]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  (* dfg_sound + ops_defined *)
  `dfg_sound (dfg_build_function fn) v.vs_vars /\
   (!vv dinst u. dfg_get_def (dfg_build_function fn) vv = SOME dinst /\
      vv IN FDOM v.vs_vars /\ dfg_tracked_opcode dinst.inst_opcode /\
         MEM (Var u) dinst.inst_operands ==>
      u IN FDOM v.vs_vars)` by (
    mp_tac dfg_sound_run_block >>
    disch_then (qspecl_then [`fn`, `bb`, `fuel`, `run_ctx`, `s`, `v`] mp_tac) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    simp[]) >>
  mp_tac (SIMP_RULE std_ss [LET_THM] range_sound_at_successor) >>
  disch_then (qspecl_then [`fn`, `bb`, `fuel`, `run_ctx`, `s`, `v`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Correctness of a 1:1 transform g guided by the range analysis.  Each
   instruction's simulation may use an index-indexed invariant P, which
   holds at every block's PHI boundary and is preserved by each
   non-terminator step.  Across blocks the lift carries DFG soundness and
   the operand closure, with range_successor_sound. *)
Theorem range_pass_correct:
  !fn P g.
    wf_function fn /\ fn_inst_wf fn /\
    (!v i1 i2. MEM i1 (fn_insts fn) /\ MEM i2 (fn_insts fn) /\
       MEM v i1.inst_outputs /\ MEM v i2.inst_outputs ==> (i1 = i2)) /\
    ALL_DISTINCT (fn_labels fn) /\
    dfg_block_local fn /\
    (!bb. MEM bb fn.fn_blocks ==>
      !i. i < LENGTH bb.bb_instructions - 1 ==>
        ~is_terminator (EL i bb.bb_instructions).inst_opcode) /\
    (!bb cond true_lbl false_lbl. MEM bb fn.fn_blocks /\
      (LAST bb.bb_instructions).inst_opcode = JNZ /\
      (LAST bb.bb_instructions).inst_operands =
        [cond; Label true_lbl; Label false_lbl] ==>
      true_lbl <> false_lbl) /\
    inst_transform_structural_1 g /\
    (!bb t. MEM bb fn.fn_blocks ==>
       P bb (phi_prefix_length bb.bb_instructions) t) /\
    (!bb idx fuel ctx t t'.
       MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
       t.vs_inst_idx = idx /\ P bb idx t /\
       ~is_terminator (EL idx bb.bb_instructions).inst_opcode /\
       step_inst fuel ctx (EL idx bb.bb_instructions) t = OK t' ==>
       P bb (SUC idx) (t' with vs_inst_idx := SUC idx)) /\
    (!bb idx fuel ctx t.
       MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
       t.vs_inst_idx = idx /\ P bb idx t /\
       range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label idx) t ==>
       (?e. step_inst fuel ctx (EL idx bb.bb_instructions) t = Error e) \/
       lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
         (step_inst fuel ctx (EL idx bb.bb_instructions) t)
         (step_inst fuel ctx
            (g (df_widen_at NONE (range_analyze fn) bb.bb_label idx)
               (EL idx bb.bb_instructions)) t)) ==>
    !fuel ctx s.
      s.vs_inst_idx = 0 /\ fn_entry_label fn = SOME s.vs_current_bb /\
      s.vs_prev_bb = NONE /\
      dfg_sound (dfg_build_function fn) s.vs_vars /\
      (!vv dinst u. dfg_get_def (dfg_build_function fn) vv = SOME dinst /\
         vv IN FDOM s.vs_vars /\ dfg_tracked_opcode dinst.inst_opcode /\
         MEM (Var u) dinst.inst_operands ==> u IN FDOM s.vs_vars) /\
      range_sound (df_widen_at NONE (range_analyze fn) s.vs_current_bb 0) s ==>
      (?e. run_blocks fuel ctx fn s = Error e) \/
      lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
        (run_blocks fuel ctx fn s)
        (run_blocks fuel ctx
          (analysis_function_transform_widen NONE (range_analyze fn)
             (\v inst. [g v inst]) fn) s)
Proof
  rpt gen_tac >> strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> lookup_block bb.bb_label fn.fn_blocks = SOME bb`
    by (rpt strip_tac >> irule MEM_lookup_block >>
        qpat_assum `ALL_DISTINCT _` mp_tac >>
        simp_tac std_ss [fn_labels_def] >> metis_tac[]) >>
  `!lbl idx. df_at NONE (widen_to_df (range_analyze fn)) lbl idx =
             df_widen_at NONE (range_analyze fn) lbl idx`
    by simp[widen_to_df_def, df_widen_at_def, dfAnalyzeDefsTheory.df_at_def] >>
  mp_tac (BETA_RULE (PURE_REWRITE_RULE [LET_DEF]
    (ISPECL [
      ``state_equiv {} : venom_state -> venom_state -> bool``,
      ``execution_equiv {} : venom_state -> venom_state -> bool``,
      ``NONE : (string |-> value_range) option``,
      ``range_analyze fn``,
      ``fn : ir_function``,
      ``range_sound``,
      ``\s:venom_state. dfg_sound (dfg_build_function fn) s.vs_vars /\
          (!vv dinst u. dfg_get_def (dfg_build_function fn) vv = SOME dinst /\
            vv IN FDOM s.vs_vars /\ dfg_tracked_opcode dinst.inst_opcode /\
            MEM (Var u) dinst.inst_operands ==> u IN FDOM s.vs_vars) /\
          (∀p. s.vs_prev_bb = SOME p ⇒
             MEM p (cfg_preds_of (cfg_analyze fn) s.vs_current_bb) ∧
             in_range_state (range_edge_state (dfg_build_function fn) fn.fn_blocks
               (range_analyze fn) p s.vs_current_bb) s.vs_vars)``,
      ``\v inst. [(g : (string |-> value_range) option -> instruction ->
                       instruction) v inst]``]
    analysisSimProofsWidenTheory.df_analysis_pass_correct_widen_block_sim_proof))) >>
  impl_tac
  >- (rpt conj_tac
      >- simp[state_equiv_execution_equiv_valid_state_rel]
      >- metis_tac[state_equiv_trans]
      >- metis_tac[execution_equiv_trans]
      >- suspend "successor"
      >- suspend "block_sim"
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- metis_tac[range_sound_state_equiv]
      >- (rpt strip_tac >> imp_res_tac state_equiv_empty_eq >> gvs[] >>
          metis_tac[])
      >> rpt strip_tac >> fs[state_equiv_def, execution_equiv_def, lookup_var_def]) >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> first_assum ACCEPT_TAC
QED

Resume range_pass_correct[successor]:
  rpt gen_tac >> strip_tac >>
  mp_tac (SIMP_RULE std_ss [LET_THM] range_successor_sound) >>
  disch_then (qspecl_then [`fn`, `bb`, `fuel`, `run_ctx`, `s`, `v`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt strip_tac >> CCONTR_TAC >> gvs[] >> metis_tac[]) >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume range_pass_correct[block_sim]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `range_sound _ s` mp_tac >>
  REWRITE_TAC [abt_singleton_eq_mapi] >>
  qpat_assum `!lbl idx. df_at _ _ _ _ = _` (fn th => REWRITE_TAC [th]) >>
  strip_tac >>
  mp_tac (ISPECL [
    ``g : (string |-> value_range) option -> instruction -> instruction``,
    ``df_widen_at NONE (range_analyze fn) (bb : basic_block).bb_label``,
    ``(bb : basic_block).bb_instructions``] inst_transform_structural_1_mapi_phis) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  simp[run_block_def] >>
  qpat_x_assum `!s. eval_phis _ _ = _` (fn th => REWRITE_TAC [th]) >>
  qpat_x_assum `phi_prefix_length _ = _` (fn th => REWRITE_TAC [th]) >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac
    eval_phis_ok_or_error_defs >>
  qpat_assum `eval_phis s _ = _` (fn th => REWRITE_TAC [th]) >> simp[] >>
  rename1 `eval_phis s bb.bb_instructions = OK s_phi` >>
  mp_tac (BETA_RULE (Q.SPECL [
    `\i t. P bb i t /\
           range_sound (df_widen_at NONE (range_analyze fn) bb.bb_label i) t`,
    `\idx inst. g (df_widen_at NONE (range_analyze fn) bb.bb_label idx) inst`,
    `bb`, `fuel`, `run_ctx`,
    `s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`]
    exec_block_mapi_sim)) >>
  disch_then match_mp_tac >> rpt conj_tac
  >- (rpt gen_tac >> irule inst_transform_structural_1_terminator >>
      first_assum ACCEPT_TAC)
  >- (rpt strip_tac >>
      qpat_x_assum `!bb idx fuel ctx t. _ ==> (?e. _) \/ _`
        (qspecl_then [`bb`, `i`, `fuel`, `run_ctx`, `t`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (qpat_x_assum `!bb idx fuel ctx t t'. _`
            (qspecl_then [`bb`, `i`, `fuel`, `run_ctx`, `t`, `t'`] mp_tac) >>
          impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then ACCEPT_TAC) >>
      REWRITE_TAC [range_sound_inst_idx] >>
      mp_tac (Q.SPECL [`fn`, `bb`, `i`, `fuel`, `run_ctx`, `t`, `t'`] range_step_query_sound) >>
      simp[])
  >- (simp_tac (srw_ss()) [] >>
      qpat_x_assum `!bb t. MEM bb fn.fn_blocks ==> P _ _ _` irule >>
      first_assum ACCEPT_TAC) >>
  REWRITE_TAC [range_sound_inst_idx] >>
  simp_tac (srw_ss()) [] >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `∀v. LENGTH (FILTER (λi. MEM v i.inst_outputs) bb.bb_instructions) ≤ 1` by
    (irule range_writer_count >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`fn`, `bb`, `s`, `s_phi`] eval_phis_range_sound) >>
  simp[range_sound_inst_idx] >> metis_tac[]
QED

Finalise range_pass_correct
