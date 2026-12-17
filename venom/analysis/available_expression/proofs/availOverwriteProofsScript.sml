Theory availOverwriteProofs
Ancestors
  availExprDefs availExprProofs dfAnalyzeOptDefs worklistDefs cfgAnalysisProps cfgHelpers
  cfgDefs cfgCorrectnessProof venomInst venomExecProofs venomWf venomWfProps
  venomInstIdsProps venomFnInstsProofs

Theorem avail_analyze_invariant:
  (∀next. invariant <|aw_inputs := FEMPTY; aw_outputs := FEMPTY;
             aw_snapshots := FEMPTY; aw_reps := FEMPTY;
             aw_keys := FEMPTY; aw_next := next|>) ∧
  (∀lbl st. invariant st ⇒ invariant (avail_process_block
    <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|>
    (cfg_analyze fn) (fn_entry_label fn) fn.fn_blocks lbl st)) ∧
  avail_analyze fn = SOME result ⇒ invariant result
Proof
  strip_tac >> fs[avail_analyze_def, wl_iterate_opt_def] >>
  rename1 `OWHILE _ _ _ = SOME final` >>
  PairCases_on `final` >> gvs[] >>
  qmatch_asmsub_abbrev_tac `OWHILE guard advance init = SOME _` >>
  mp_tac (WhileTheory.OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:string list # avail_work_state``]
    |> Q.INST [`P` |-> `λp. (invariant:avail_work_state -> bool) (SND p)`]) >>
  disch_then (qspecl_then [`guard`, `advance`, `init`] mp_tac) >>
  impl_tac
  >- (conj_tac >- simp[Abbr `init`] >>
      Cases >> Cases_on `q` >>
      simp[Abbr `advance`, wl_step_def, boolTheory.COND_RAND]) >>
  disch_then (qspec_then `(final0,final1)` mp_tac) >> simp[]
QED

Theorem avail_transfer_inst_boundaries:
  (SND (avail_transfer_inst ctx (ae, st) inst)).aw_inputs = st.aw_inputs ∧
  (SND (avail_transfer_inst ctx (ae, st) inst)).aw_outputs = st.aw_outputs
Proof
  rw[avail_transfer_inst_def] >>
  pairarg_tac >> gvs[]
QED

Theorem avail_output_changed_iff:
  avail_output_changed lbl st st' ⇔
  FLOOKUP st.aw_outputs lbl ≠ FLOOKUP st'.aw_outputs lbl
Proof
  Cases_on `FLOOKUP st.aw_outputs lbl` >>
  Cases_on `FLOOKUP st'.aw_outputs lbl` >>
  simp[avail_output_changed_def]
QED

Theorem avail_block_input_cong:
  (∀pred. MEM pred (cfg_preds_of cfg lbl) ⇒
     FLOOKUP old.aw_outputs pred = FLOOKUP new.aw_outputs pred) ⇒
  avail_block_input cfg entry old lbl = avail_block_input cfg entry new lbl
Proof
  strip_tac >>
  `MAP (avail_block_output old) (cfg_preds_of cfg lbl) =
   MAP (avail_block_output new) (cfg_preds_of cfg lbl)` by
    simp[listTheory.MAP_EQ_f, avail_block_output_def] >>
  simp[avail_block_input_def]
QED

Theorem avail_transfer_fold_boundaries:
  ∀insts ae st.
    (SND (FOLDL (avail_transfer_inst ctx) (ae, st) insts)).aw_inputs = st.aw_inputs ∧
    (SND (FOLDL (avail_transfer_inst ctx) (ae, st) insts)).aw_outputs = st.aw_outputs
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `avail_transfer_inst ctx (ae, st) h` >>
  mp_tac (Q.INST [`ae` |-> `ae`, `inst` |-> `h`] avail_transfer_inst_boundaries) >>
  gvs[]
QED

Theorem avail_transfer_snapshot_lookup:
  FLOOKUP (SND (avail_transfer_inst ctx (ae, st) inst)).aw_snapshots id =
    if id = inst.inst_id ∧ ¬is_pseudo inst.inst_opcode ∧
       inst.inst_opcode ≠ ASSIGN ∧ ¬is_terminator inst.inst_opcode ∧
       LENGTH inst.inst_outputs ≤ 1
    then SOME <|as_exprs := ae; as_reps := st.aw_reps|>
    else FLOOKUP st.aw_snapshots id
Proof
  rw[avail_transfer_inst_def] >> gvs[] >> pairarg_tac >>
  gvs[finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem avail_transfer_fold_snapshot_unchanged:
  ∀insts ae st.
    ¬MEM id (MAP (λinst. inst.inst_id) insts) ⇒
    FLOOKUP (SND (FOLDL (avail_transfer_inst ctx) (ae, st) insts)).aw_snapshots id =
    FLOOKUP st.aw_snapshots id
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `avail_transfer_inst ctx (ae, st) h` >>
  `FLOOKUP (SND (avail_transfer_inst ctx (ae, st) h)).aw_snapshots id =
   FLOOKUP st.aw_snapshots id` by simp[avail_transfer_snapshot_lookup] >>
  metis_tac[pairTheory.SND]
QED

Theorem avail_transfer_fold_snapshot:
  ¬MEM inst.inst_id (MAP (λi. i.inst_id) suffix) ∧
  ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
  FOLDL (avail_transfer_inst ctx) (ae, st) prefix_insts = (prefix_table, visit) ⇒
  FLOOKUP (SND (FOLDL (avail_transfer_inst ctx) (ae, st)
                    (prefix_insts ++ inst::suffix))).aw_snapshots inst.inst_id =
    SOME <|as_exprs := prefix_table; as_reps := visit.aw_reps|>
Proof
  strip_tac >>
  simp[rich_listTheory.FOLDL_APPEND] >>
  Cases_on `avail_transfer_inst ctx (prefix_table, visit) inst` >>
  simp[avail_transfer_fold_snapshot_unchanged] >>
  mp_tac (Q.INST [`id` |-> `inst.inst_id`, `ae` |-> `prefix_table`, `st` |-> `visit`]
            avail_transfer_snapshot_lookup) >>
  simp[]
QED

Theorem avail_process_block_boundaries:
  (avail_process_block ctx cfg entry bbs lbl st).aw_inputs =
    (if ∃bb. lookup_block lbl bbs = SOME bb then
       st.aw_inputs |+ (lbl, avail_block_input cfg entry st lbl)
     else st.aw_inputs) ∧
  (∀other. other ≠ lbl ⇒
    FLOOKUP (avail_process_block ctx cfg entry bbs lbl st).aw_outputs other =
    FLOOKUP st.aw_outputs other)
Proof
  `(case FLOOKUP st.aw_inputs lbl of NONE => F
      | SOME previous => previous = avail_block_input cfg entry st lbl) ⇔
    FLOOKUP st.aw_inputs lbl = SOME (avail_block_input cfg entry st lbl)` by
    (Cases_on `FLOOKUP st.aw_inputs lbl` >> simp[]) >>
  Cases_on `lookup_block lbl bbs` >> simp[avail_process_block_def] >>
  IF_CASES_TAC >> simp[finite_mapTheory.FLOOKUP_UPDATE]
  >- (simp[finite_mapTheory.fmap_eq_flookup, finite_mapTheory.FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  pairarg_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
  rename1 `lookup_block lbl bbs = SOME bb` >>
  mp_tac (Q.SPECL [`bb.bb_instructions`, `avail_block_input cfg entry st lbl`, `st`]
            avail_transfer_fold_boundaries) >>
  simp[]
QED

Theorem avail_process_block_input_unchanged:
  (¬MEM lbl (cfg_preds_of cfg other) ∨
   ¬avail_output_changed lbl st (avail_process_block ctx cfg entry bbs lbl st)) ⇒
  avail_block_input cfg entry (avail_process_block ctx cfg entry bbs lbl st) other =
  avail_block_input cfg entry st other
Proof
  strip_tac >> irule avail_block_input_cong >> rpt strip_tac >>
  Cases_on `pred = lbl` >>
  fs[avail_process_block_boundaries, avail_output_changed_iff]
QED

Theorem avail_process_block_domains:
  FDOM st.aw_inputs = FDOM st.aw_outputs ⇒
  FDOM (avail_process_block ctx cfg entry bbs lbl st).aw_inputs =
  FDOM (avail_process_block ctx cfg entry bbs lbl st).aw_outputs
Proof
  strip_tac >>
  simp[avail_process_block_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block lbl bbs` >> simp[] >>
  pairarg_tac >>
  rename1 `lookup_block lbl bbs = SOME bb` >>
  mp_tac (Q.SPECL [`bb.bb_instructions`, `avail_block_input cfg entry st lbl`, `st`]
            avail_transfer_fold_boundaries) >>
  simp[]
QED

Theorem avail_process_block_stored_input:
  lookup_block lbl bbs = SOME bb ⇒
  FLOOKUP (avail_process_block ctx cfg entry bbs lbl st).aw_inputs other =
    if other = lbl then SOME (avail_block_input cfg entry st lbl)
    else FLOOKUP st.aw_inputs other
Proof
  strip_tac >>
  Cases_on `other = lbl` >>
  simp[avail_process_block_boundaries, finite_mapTheory.FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem avail_process_first_scan_changed:
  lookup_block lbl bbs = SOME bb ∧
  FDOM st.aw_inputs = FDOM st.aw_outputs ∧
  FLOOKUP st.aw_inputs lbl = NONE ⇒
  avail_output_changed lbl st (avail_process_block ctx cfg entry bbs lbl st)
Proof
  strip_tac >>
  qabbrev_tac `new = avail_process_block ctx cfg entry bbs lbl st` >>
  `FLOOKUP new.aw_inputs lbl = SOME (avail_block_input cfg entry st lbl)` by
    simp[Abbr `new`, avail_process_block_stored_input] >>
  `FDOM new.aw_inputs = FDOM new.aw_outputs` by
    simp[Abbr `new`, avail_process_block_domains] >>
  simp[avail_output_changed_iff] >>
  metis_tac[finite_mapTheory.flookup_thm]
QED

Definition avail_scan_inv_def[local]:
  avail_scan_inv cfg entry initial valid (pending, st) ⇔
    FDOM st.aw_inputs = FDOM st.aw_outputs ∧ EVERY valid pending ∧
    (∀l. MEM l initial ⇒ FLOOKUP st.aw_inputs l ≠ NONE ∨ MEM l pending) ∧
    (∀l k. FLOOKUP st.aw_inputs l ≠ NONE ∧ MEM k (cfg_succs_of cfg l) ⇒
       FLOOKUP st.aw_inputs k ≠ NONE ∨ MEM k pending) ∧
    (∀l. FLOOKUP st.aw_inputs l ≠ NONE ∧
         FLOOKUP st.aw_inputs l ≠ SOME (avail_block_input cfg entry st l) ⇒
       MEM l pending)
End

Theorem avail_scan_step[local]:
  (∀l. valid l ⇒ ∃bb. lookup_block l bbs = SOME bb) ∧
  (∀l. valid l ⇒ EVERY valid (cfg_succs_of cfg l)) ∧
  (∀a b. MEM a (cfg_preds_of cfg b) ⇒ MEM b (cfg_succs_of cfg a)) ∧
  avail_scan_inv cfg entry initial valid (h::pending, st) ⇒
  avail_scan_inv cfg entry initial valid
    (wl_step avail_output_changed (avail_process_block ctx cfg entry bbs)
       (cfg_succs_of cfg) (h::pending, st))
Proof
  simp[avail_scan_inv_def] >> strip_tac >>
  `∃bb. lookup_block h bbs = SOME bb` by metis_tac[] >>
  qabbrev_tac `new = avail_process_block ctx cfg entry bbs h st` >>
  qabbrev_tac `w = if avail_output_changed h st new then
                      pending ++ cfg_succs_of cfg h else pending` >>
  `∀l. FLOOKUP new.aw_inputs l =
       if l = h then SOME (avail_block_input cfg entry st h)
       else FLOOKUP st.aw_inputs l` by
    simp[Abbr `new`, avail_process_block_stored_input] >>
  `∀l. FLOOKUP new.aw_inputs l ≠ NONE ⇔
       l = h ∨ FLOOKUP st.aw_inputs l ≠ NONE` by
    (gen_tac >> Cases_on `l = h` >> simp[]) >>
  `∀l. MEM l w ⇔ MEM l pending ∨
                    avail_output_changed h st new ∧ MEM l (cfg_succs_of cfg h)` by
    (rw[Abbr `w`] >> simp[]) >>
  `wl_step avail_output_changed (avail_process_block ctx cfg entry bbs)
     (cfg_succs_of cfg) (h::pending, st) = (w, new)` by
    rw[wl_step_def, Abbr `w`, Abbr `new`] >>
  simp[avail_scan_inv_def] >>
  rpt conj_tac
  >- simp[Abbr `new`, avail_process_block_domains]
  >- rw[Abbr `w`, listTheory.EVERY_APPEND]
  >- metis_tac[]
  >- (rpt strip_tac >>
      Cases_on `l = h` >> Cases_on `FLOOKUP st.aw_inputs h = NONE` >>
      fs[] >> metis_tac[avail_process_first_scan_changed, markerTheory.Abbrev_def])
  >- (rpt gen_tac >> CCONTR_TAC >> gvs[] >>
      `avail_block_input cfg entry new l = avail_block_input cfg entry st l` by
        (simp[Abbr `new`] >> irule avail_process_block_input_unchanged >>
         metis_tac[markerTheory.Abbrev_def]) >>
      Cases_on `l = h` >> gvs[] >> metis_tac[])
QED

Theorem avail_worklist_consistent:
  (∀l. valid l ⇒ ∃bb. lookup_block l bbs = SOME bb) ∧
  (∀l. valid l ⇒ EVERY valid (cfg_succs_of cfg l)) ∧
  (∀a b. MEM a (cfg_preds_of cfg b) ⇒ MEM b (cfg_succs_of cfg a)) ∧
  EVERY valid initial ∧ seed.aw_inputs = FEMPTY ∧
  seed.aw_outputs = FEMPTY ∧
  wl_iterate_opt avail_output_changed (avail_process_block ctx cfg entry bbs)
    (cfg_succs_of cfg) initial seed = SOME (done, result) ⇒
  ∀start lbl. MEM start initial ∧ RTC (λa b. MEM b (cfg_succs_of cfg a)) start lbl ⇒
    FLOOKUP result.aw_inputs lbl = SOME (avail_block_input cfg entry result lbl)
Proof
  simp[wl_iterate_opt_def] >> strip_tac >>
  `done = []` by (drule WhileTheory.OWHILE_ENDCOND >> simp[]) >>
  `avail_scan_inv cfg entry initial valid (done, result)` by
    (mp_tac (WhileTheory.OWHILE_INV_IND
       |> INST_TYPE [alpha |-> ``:string list # avail_work_state``]
       |> Q.INST [`P` |-> `avail_scan_inv cfg entry initial valid`]) >>
     disch_then (qspecl_then
       [`λp. FST p ≠ []`,
        `wl_step avail_output_changed (avail_process_block ctx cfg entry bbs)
           (cfg_succs_of cfg)`, `(initial, seed)`] mp_tac) >>
     impl_tac
     >- (conj_tac >- simp[avail_scan_inv_def] >>
         Cases_on `x` >> Cases_on `q` >> simp[] >>
         metis_tac[avail_scan_step]) >>
     disch_then irule >> simp[]) >>
  gvs[avail_scan_inv_def] >>
  `∀start lbl. RTC (λa b. MEM b (cfg_succs_of cfg a)) start lbl ⇒
       FLOOKUP result.aw_inputs start ≠ NONE ⇒ FLOOKUP result.aw_inputs lbl ≠ NONE` by
    (ho_match_mp_tac relationTheory.RTC_INDUCT >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem avail_analyze_stored_input:
  wf_function fn ∧ MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧
  avail_analyze fn = SOME result ⇒
  FLOOKUP result.aw_inputs lbl =
    SOME (avail_block_input (cfg_analyze fn) (fn_entry_label fn) result lbl)
Proof
  Cases_on `entry_block fn` >> simp[avail_analyze_def, fn_entry_label_def] >>
  strip_tac >-
    gvs[cfg_analyze_def, listTheory.MEM] >>
  rename1 `entry_block fn = SOME bb` >>
  `∀l. MEM l (cfg_analyze fn).cfg_dfs_pre ⇒ ∃b. lookup_block l fn.fn_blocks = SOME b` by
    (drule cfg_analyze_reachable_sets >>
     simp[pred_setTheory.EXTENSION] >> strip_tac >> rpt strip_tac >>
     `cfg_reachable_of (cfg_analyze fn) l` by metis_tac[] >>
     drule cfg_analyze_reachable_in_labels >>
     simp[fn_labels_def, listTheory.MEM_MAP] >>
     metis_tac[wf_lookup_block]) >>
  `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
    (drule cfg_analyze_preorder_entry_first >>
     Cases_on `(cfg_analyze fn).cfg_dfs_pre` >> simp[]) >>
  `cfg_path (cfg_analyze fn) bb.bb_label lbl` by
    (drule cfg_analyze_reachable_sets >>
     simp[pred_setTheory.EXTENSION] >> strip_tac >>
     metis_tac[cfg_analyze_semantic_reachability]) >>
  irule avail_worklist_consistent >>
  rename1 `wl_iterate_opt _ _ _ _ _ = SOME finished` >>
  PairCases_on `finished` >> gvs[] >>
  conj_tac >- simp[cfg_edge_symmetry_uncond] >>
  qmatch_asmsub_abbrev_tac `wl_iterate_opt _ _ _ _ seed = SOME _` >>
  qexistsl_tac [`fn.fn_blocks`,
    `<|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|>`,
    `finished0`, `[bb.bb_label]`, `seed`, `bb.bb_label`,
    `λl. MEM l (cfg_analyze fn).cfg_dfs_pre`] >>
  fs[Abbr `seed`, cfg_path_def, cfg_dfs_pre_succs_closed]
QED

Theorem avail_meet_fold_source[local]:
  ∀rest table.
   (∃xs. FLOOKUP (FOLDL avail_meet_two table rest) key = SOME xs ∧ MEM src xs) ⇔
   (∃xs. FLOOKUP table key = SOME xs ∧ MEM src xs) ∧
   EVERY (λtbl. ∃xs. FLOOKUP tbl key = SOME xs ∧ MEM src xs) rest
Proof
  Induct >> simp[avail_meet_two_source_member] >> metis_tac[]
QED

Theorem avail_block_input_source:
  (∃xs. FLOOKUP (avail_block_input cfg entry st lbl) key = SOME xs ∧ MEM src xs) ⇒
  entry ≠ SOME lbl ∧ cfg_preds_of cfg lbl ≠ [] ∧
  ∀pred. MEM pred (cfg_preds_of cfg lbl) ⇒
    ∃xs. FLOOKUP (avail_block_output st pred) key = SOME xs ∧ MEM src xs
Proof
  Cases_on `entry = SOME lbl` >> Cases_on `cfg_preds_of cfg lbl` >>
  simp[avail_block_input_def, avail_empty_def, avail_meet_fold_source,
       listTheory.EVERY_MAP, listTheory.EVERY_MEM] >>
  metis_tac[]
QED

Theorem avail_other_block_omits_inst_id[local]:
  wf_function fn ∧ lookup_block a fn.fn_blocks = SOME ba ∧
  lookup_block b fn.fn_blocks = SOME bb ∧ a ≠ b ∧ MEM inst ba.bb_instructions ⇒
  ¬MEM inst.inst_id (MAP (λi. i.inst_id) bb.bb_instructions)
Proof
  simp[listTheory.MEM_MAP] >> rpt strip_tac >>
  `MEM ba fn.fn_blocks ∧ MEM bb fn.fn_blocks` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  rename1 `MEM other bb.bb_instructions` >>
  `inst = other` by metis_tac[fn_inst_ids_distinct_inj, MEM_fn_insts] >>
  `ba = bb` by metis_tac[inst_in_unique_block] >>
  metis_tac[venomExecPropsTheory.lookup_block_label]
QED

Definition avail_saved_scan_def[local]:
  avail_saved_scan ctx fn st ⇔
    ∀lbl bb input. lookup_block lbl fn.fn_blocks = SOME bb ∧
       FLOOKUP st.aw_inputs lbl = SOME input ⇒
       ∃seed table scanned.
         FOLDL (avail_transfer_inst ctx) (input, seed) bb.bb_instructions =
           (table, scanned) ∧
         FLOOKUP st.aw_outputs lbl = SOME table ∧
         ∀inst. MEM inst bb.bb_instructions ⇒
           FLOOKUP st.aw_snapshots inst.inst_id =
           FLOOKUP scanned.aw_snapshots inst.inst_id
End

Theorem avail_process_preserves_saved_scan[local]:
  wf_function fn ∧ avail_saved_scan ctx fn st ⇒
  avail_saved_scan ctx fn (avail_process_block ctx cfg entry fn.fn_blocks visited st)
Proof
  simp[avail_saved_scan_def] >> strip_tac >>
  simp[avail_process_block_def] >> IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block visited fn.fn_blocks` >> simp[] >>
  pairarg_tac >> simp[finite_mapTheory.FLOOKUP_UPDATE] >>
  rename1 `lookup_block visited fn.fn_blocks = SOME block_scanned` >>
  rename1 `FOLDL _ _ block_scanned.bb_instructions = (after_table, after_scan)` >>
  `after_scan.aw_inputs = st.aw_inputs ∧ after_scan.aw_outputs = st.aw_outputs` by
    (mp_tac (Q.SPECL [`block_scanned.bb_instructions`,
                       `avail_block_input cfg entry st visited`, `st`]
              avail_transfer_fold_boundaries) >> simp[]) >>
  rpt gen_tac >> Cases_on `lbl = visited` >> gvs[]
  >- (strip_tac >> gvs[] >>
      qexistsl_tac [`st`, `after_scan`] >> simp[]) >>
  strip_tac >>
  first_x_assum (qspecl_then [`lbl`, `bb`, `input`] mp_tac) >> simp[] >>
  strip_tac >>
  qexistsl_tac [`seed`, `table`, `scanned`] >> simp[] >>
  rpt strip_tac >>
  `¬MEM inst.inst_id (MAP (λi. i.inst_id) block_scanned.bb_instructions)` by
    metis_tac[avail_other_block_omits_inst_id] >>
  mp_tac (Q.INST [`id` |-> `inst.inst_id`] avail_transfer_fold_snapshot_unchanged
          |> Q.SPECL [`block_scanned.bb_instructions`,
                       `avail_block_input cfg entry st visited`, `st`]) >>
  simp[]
QED

Theorem avail_analyze_block_scan:
  wf_function fn ∧ avail_analyze fn = SOME result ∧
  MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧ lookup_block lbl fn.fn_blocks = SOME bb ⇒
  ∃seed table scanned.
    FOLDL (avail_transfer_inst
      <|ac_dfg := dfg_build_function fn; ac_bp := bp_analyze (cfg_analyze fn) fn|>)
      (avail_block_input (cfg_analyze fn) (fn_entry_label fn) result lbl, seed)
      bb.bb_instructions = (table, scanned) ∧
    FLOOKUP result.aw_outputs lbl = SOME table ∧
    ∀inst. MEM inst bb.bb_instructions ⇒
      FLOOKUP result.aw_snapshots inst.inst_id =
      FLOOKUP scanned.aw_snapshots inst.inst_id
Proof
  strip_tac >> drule_all avail_analyze_stored_input >> strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL (avail_transfer_inst ctx) _ _` >>
  `avail_saved_scan ctx fn result` suffices_by
    (simp[avail_saved_scan_def] >> metis_tac[]) >>
  irule avail_analyze_invariant >> simp[] >>
  conj_tac >- simp[avail_saved_scan_def] >>
  qexists_tac `fn` >>
  simp[Abbr `ctx`, avail_process_preserves_saved_scan]
QED

Theorem avail_analyze_output_source:
  wf_function fn ∧ avail_analyze fn = SOME result ∧
  MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
  FLOOKUP (avail_block_output result lbl) key = SOME sources ∧ MEM src sources ⇒
  (∃xs. FLOOKUP (avail_block_input (cfg_analyze fn) (fn_entry_label fn) result lbl)
           key = SOME xs ∧ MEM src xs) ∨ MEM src bb.bb_instructions
Proof
  strip_tac >> drule_all avail_analyze_block_scan >> strip_tac >>
  fs[avail_block_output_def] >>
  metis_tac[avail_transfer_fold_source_origin, pairTheory.FST]
QED

Theorem avail_analyze_snapshot_source:
  wf_function fn ∧ avail_analyze fn = SOME result ∧
  MEM lbl (cfg_analyze fn).cfg_dfs_pre ∧ lookup_block lbl fn.fn_blocks = SOME bb ∧
  bb.bb_instructions = prefix_insts ++ inst::suffix ∧
  ¬is_pseudo inst.inst_opcode ∧ inst.inst_opcode ≠ ASSIGN ∧
  ¬is_terminator inst.inst_opcode ∧ LENGTH inst.inst_outputs ≤ 1 ∧
  FLOOKUP result.aw_snapshots inst.inst_id = SOME snapshot ∧
  FLOOKUP snapshot.as_exprs key = SOME sources ∧ MEM src sources ⇒
  (∃xs. FLOOKUP (avail_block_input (cfg_analyze fn) (fn_entry_label fn) result lbl)
           key = SOME xs ∧ MEM src xs) ∨ MEM src prefix_insts
Proof
  strip_tac >>
  drule_all avail_analyze_block_scan >> strip_tac >>
  `ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)` by
    (irule fn_inst_ids_block_distinct >> qexists_tac `fn` >>
     fs[wf_function_def] >> metis_tac[venomExecPropsTheory.lookup_block_MEM]) >>
  `¬MEM inst.inst_id (MAP (λi. i.inst_id) suffix)` by
    gvs[listTheory.ALL_DISTINCT_APPEND] >>
  qmatch_asmsub_abbrev_tac `FOLDL (avail_transfer_inst ctx) _ _ = _` >>
  qabbrev_tac `input = avail_block_input (cfg_analyze fn) (fn_entry_label fn) result lbl` >>
  Cases_on `FOLDL (avail_transfer_inst ctx) (input, seed) prefix_insts` >>
  drule_all avail_transfer_fold_snapshot >> strip_tac >>
  `MEM inst bb.bb_instructions` by simp[] >>
  `FLOOKUP scanned.aw_snapshots inst.inst_id =
    SOME <|as_exprs := q; as_reps := r.aw_reps|>` by
    gvs[rich_listTheory.FOLDL_APPEND] >>
  `snapshot = <|as_exprs := q; as_reps := r.aw_reps|>` by
    metis_tac[optionTheory.SOME_11] >>
  gvs[] >> metis_tac[avail_transfer_fold_source_origin, pairTheory.FST]
QED
