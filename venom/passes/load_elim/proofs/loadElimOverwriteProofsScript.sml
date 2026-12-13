Theory loadElimOverwriteProofs
Ancestors
  loadElimDefs loadElimOrderHelpers loadElimTransferProvenance
  loadElimJoinProps dfAnalyzeDefs dfOverwriteProofs worklistWfProofs
  worklistDefs cfgDefs cfgAnalysisProps cfgHelpers
  venomWf finite_map list pred_set

Overload "load_iteration"[local] = ``
  <| di_missing_neighbor := SOME (SOME FEMPTY);
     di_overwrite := T;
     di_entry_only := F |>
``

Definition le_overwrite_process_def:
  le_overwrite_process ctx fn =
    df_process_block_with load_iteration Forward NONE load_join load_transfer
      load_edge_transfer ctx
      (OPTION_MAP (\lbl. (lbl, SOME FEMPTY)) (fn_entry_label fn))
      (cfg_analyze fn) fn.fn_blocks
End

Definition le_input_map_def:
  le_input_map fn st lbl =
    if fn_entry_label fn = SOME lbl then FEMPTY
    else
      case MAP (unwrap_load_lattice o df_boundary NONE st)
               (cfg_preds_of (cfg_analyze fn) lbl) of
        [] => FEMPTY
      | first::rest => FOLDL load_join_raw first rest
End

Theorem le_fold_join_some[local]:
  !xs m. FOLDL load_join (SOME m) (MAP (\p. SOME (get p)) xs) =
         SOME (FOLDL load_join_raw m (MAP get xs))
Proof
  Induct >> simp[load_join_def]
QED

Theorem le_normalize_unvisited[local]:
  (if value = NONE then SOME FEMPTY else value) =
  SOME (unwrap_load_lattice value)
Proof
  Cases_on `value` >> simp[unwrap_load_lattice_def]
QED

Theorem le_joined_with_entry:
  df_joined_val_with load_iteration Forward NONE load_join load_edge_transfer
    ctx (OPTION_MAP (\l. (l, SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) st lbl = SOME (le_input_map fn st lbl)
Proof
  simp[df_joined_val_with_def, load_edge_transfer_def, le_input_map_def] >>
  simp[le_normalize_unvisited] >>
  Cases_on `fn_entry_label fn`
  >- (Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
      simp[load_join_def, le_fold_join_some, combinTheory.o_DEF]) >>
  Cases_on `lbl = x` >> gvs[] >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[load_join_def, le_fold_join_some, combinTheory.o_DEF,
       load_join_raw_def, FUN_FMAP_EMPTY]
QED

Overload "block_insts"[local] = ``
  \fn lbl. case lookup_block lbl fn.fn_blocks of
      NONE => [] | SOME bb => bb.bb_instructions
``

Theorem le_overwrite_boundary:
  df_boundary NONE (le_overwrite_process ctx fn lbl st) other =
  if other = lbl then
    FOLDL (\ll inst. load_transfer ctx inst ll)
      (SOME (le_input_map fn st lbl)) (block_insts fn lbl)
  else df_boundary NONE st other
Proof
  simp[le_overwrite_process_def, df_process_overwrite_boundary,
       df_fold_block_def, df_fold_forward_final, le_joined_with_entry]
QED

Theorem le_overwrite_visited:
  df_boundary NONE (le_overwrite_process ctx fn lbl st) lbl <> NONE
Proof
  simp[le_overwrite_boundary, le_transfer_fold_some]
QED

Definition le_meet_values_def:
  le_meet_values a b =
    case (a,b) of
      (SOME xs,SOME ys) => SOME (operand_list_union xs ys)
    | _ => NONE
End

Theorem le_fold_map_lookup[local]:
  !maps m. FLOOKUP (FOLDL load_join_raw m maps) key =
    FOLDL le_meet_values (FLOOKUP m key) (MAP (\m. FLOOKUP m key) maps)
Proof
  Induct >> simp[le_join_raw_lookup_eq, le_meet_values_def]
QED

Theorem le_fold_values_present[local]:
  !values initial. FOLDL le_meet_values initial values <> NONE <=>
    initial <> NONE /\ EVERY (\v. v <> NONE) values
Proof
  Induct >> simp[le_meet_values_def] >> rpt gen_tac >>
  Cases_on `initial` >> Cases_on `h` >> simp[]
QED

Definition le_read_values_def:
  le_read_values ps value =
    case MAP value ps of
      [] => NONE
    | first::rest => FOLDL le_meet_values first rest
End

Theorem le_read_values_present:
  le_read_values ps value <> NONE <=>
  ps <> [] /\ !p. MEM p ps ==> value p <> NONE
Proof
  Cases_on `ps` >>
  simp[le_read_values_def, le_fold_values_present, EVERY_MAP, EVERY_MEM] >>
  metis_tac[]
QED

Theorem le_input_lookup:
  FLOOKUP (le_input_map fn st lbl) key =
  if fn_entry_label fn = SOME lbl then NONE else
    le_read_values (cfg_preds_of (cfg_analyze fn) lbl)
      (\p. FLOOKUP (unwrap_load_lattice (df_boundary NONE st p)) key)
Proof
  Cases_on `fn_entry_label fn = SOME lbl` >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[le_input_map_def, le_read_values_def, le_fold_map_lookup,
       MAP_MAP_o, combinTheory.o_DEF]
QED

Definition le_key_reads_def:
  le_key_reads ctx fn key lbl =
    if fn_entry_label fn <> SOME lbl /\
       le_fold_preserves ctx (block_insts fn lbl) key
    then set (cfg_preds_of (cfg_analyze fn) lbl)
    else {}
End

Definition le_key_result_def:
  le_key_result ctx fn key lbl input =
    if fn_entry_label fn <> SOME lbl /\
       le_fold_preserves ctx (block_insts fn lbl) key
    then le_read_values (cfg_preds_of (cfg_analyze fn) lbl) input
    else FLOOKUP (unwrap_load_lattice
      (FOLDL (\ll inst. load_transfer ctx inst ll)
        (SOME FEMPTY) (block_insts fn lbl))) key
End

Theorem le_key_result_cong[local]:
  (!p. p IN le_key_reads ctx fn key lbl ==> input p = input' p) ==>
  le_key_result ctx fn key lbl input = le_key_result ctx fn key lbl input'
Proof
  rw[le_key_result_def, le_key_reads_def, le_read_values_def] >>
  `MAP input (cfg_preds_of (cfg_analyze fn) lbl) =
   MAP input' (cfg_preds_of (cfg_analyze fn) lbl)` by
     (irule MAP_CONG >> simp[]) >>
  simp[]
QED

Theorem le_key_result_reads[local]:
  le_key_result ctx fn key lbl input <> NONE ==>
  !p. p IN le_key_reads ctx fn key lbl ==> input p <> NONE
Proof
  rw[le_key_result_def, le_key_reads_def, le_read_values_present] >>
  metis_tac[]
QED

Theorem le_overwrite_key[local]:
  FLOOKUP (unwrap_load_lattice
    (df_boundary NONE (le_overwrite_process ctx fn lbl st) lbl)) key =
  le_key_result ctx fn key lbl
    (\p. FLOOKUP (unwrap_load_lattice (df_boundary NONE st p)) key)
Proof
  simp[le_overwrite_boundary, le_key_result_def] >>
  Cases_on `fn_entry_label fn = SOME lbl`
  >- simp[le_input_map_def] >>
  simp[] >> Cases_on `le_fold_preserves ctx (block_insts fn lbl) key`
  >- simp[le_fold_preserves_lookup, unwrap_load_lattice_def, le_input_lookup] >>
  mp_tac (le_fold_lookup_classification |> Q.INST [`k` |-> `key`]
          |> Q.SPEC `block_insts fn lbl`) >>
  simp[] >> strip_tac >>
  fs[le_fold_constant_def, le_fold_deletes_def]
QED

Overload "load_changed"[local] = ``
  \lbl old new. df_boundary NONE new lbl <> df_boundary NONE old lbl
``

Definition le_overwrite_trace_def:
  le_overwrite_trace ctx fn n =
    FUNPOW (wl_step load_changed (le_overwrite_process ctx fn)
      (cfg_succs_of (cfg_analyze fn))) n
      ((cfg_analyze fn).cfg_dfs_pre, init_df_state NONE (fn_labels fn))
End

Theorem le_overwrite_trace_step[local]:
  le_overwrite_trace ctx fn (SUC n) =
    wl_step load_changed (le_overwrite_process ctx fn)
      (cfg_succs_of (cfg_analyze fn)) (le_overwrite_trace ctx fn n)
Proof
  simp[le_overwrite_trace_def, arithmeticTheory.FUNPOW_SUC]
QED

Overload "load_key_trace"[local] = ``
  \ctx fn key lbl n.
    FLOOKUP (unwrap_load_lattice
      (df_boundary NONE (SND (le_overwrite_trace ctx fn n)) lbl)) key
``

Theorem le_trace_support[local]:
  EVERY (\lbl. MEM lbl (cfg_analyze fn).cfg_dfs_pre)
    (FST (le_overwrite_trace ctx fn n)) /\
  (SND (le_overwrite_trace ctx fn n)).ds_inst = FEMPTY /\
  (!lbl. ~MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
    FLOOKUP (SND (le_overwrite_trace ctx fn n)).ds_boundary lbl =
    FLOOKUP (init_df_state NONE (fn_labels fn)).ds_boundary lbl)
Proof
  Induct_on `n` >- simp[le_overwrite_trace_def, init_df_state_def, EVERY_MEM] >>
  simp[le_overwrite_trace_step] >>
  Cases_on `le_overwrite_trace ctx fn n` >> Cases_on `q` >>
  fs[wl_step_def] >>
  Cases_on `load_changed h r (le_overwrite_process ctx fn h r)` >>
  gvs[EVERY_APPEND, le_overwrite_process_def, df_process_block_with_inst] >>
  simp[cfg_dfs_pre_succs_closed] >>
  rpt strip_tac >> `lbl <> h` by metis_tac[] >>
  simp[df_process_block_with_other]
QED

Theorem le_key_trace_step[local]:
  load_key_trace ctx fn key lbl (SUC n) = load_key_trace ctx fn key lbl n \/
  (MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
   load_key_trace ctx fn key lbl (SUC n) =
     le_key_result ctx fn key lbl (\p. load_key_trace ctx fn key p n))
Proof
  mp_tac (Q.INST [`n` |-> `n`] le_trace_support) >>
  simp[le_overwrite_trace_step] >>
  Cases_on `le_overwrite_trace ctx fn n` >> Cases_on `q` >>
  simp[wl_step_def] >> Cases_on `load_changed h r (le_overwrite_process ctx fn h r)` >>
  simp[] >> Cases_on `h = lbl` >> gvs[le_overwrite_key, le_overwrite_boundary]
QED

Theorem le_key_stabilizes:
  !lbl. ?n. !m. n <= m ==>
    load_key_trace ctx fn key lbl m = load_key_trace ctx fn key lbl n
Proof
  mp_tac (overwrite_coordinates_stabilize |>
    Q.GENL [`trace`, `transfer`, `reads`] |>
    Q.ISPECL [`load_key_trace ctx fn key`, `le_key_result ctx fn key`,
              `le_key_reads ctx fn key`]) >>
  impl_tac >-
    (rpt conj_tac
     >- simp[le_overwrite_trace_def, df_init_boundary, unwrap_load_lattice_def]
     >- metis_tac[le_key_trace_step]
     >- (rw[le_key_reads_def] >> simp[])
     >- metis_tac[le_key_result_cong] >>
     metis_tac[le_key_result_reads]) >>
  simp[]
QED

Overload "load_visit_trace"[local] = ``
  \ctx fn lbl n. OPTION_MAP IS_SOME
    (FLOOKUP (SND (le_overwrite_trace ctx fn n)).ds_boundary lbl)
``

Theorem le_visit_trace_step[local]:
  load_visit_trace ctx fn lbl (SUC n) = load_visit_trace ctx fn lbl n \/
  load_visit_trace ctx fn lbl (SUC n) = SOME T
Proof
  simp[le_overwrite_trace_step] >>
  Cases_on `le_overwrite_trace ctx fn n` >> Cases_on `q` >>
  simp[wl_step_def] >>
  Cases_on `load_changed h r (le_overwrite_process ctx fn h r)` >>
  simp[] >>
  assume_tac (Q.INST [`lbl` |-> `h`, `st` |-> `r`] le_overwrite_visited) >>
  fs[le_overwrite_process_def, df_process_block_with_def] >>
  pairarg_tac >> gvs[] >>
  IF_CASES_TAC >> gvs[df_boundary_def, FLOOKUP_UPDATE] >>
  Cases_on `final_val` >> Cases_on `h = lbl` >> gvs[]
QED

Theorem le_visits_stabilize[local]:
  !lbl. ?n. !m. n <= m ==>
    load_visit_trace ctx fn lbl m = load_visit_trace ctx fn lbl n
Proof
  gen_tac >>
  ho_match_mp_tac (stable_from_constant_update |> Q.GENL [`k`, `v`] |>
    Q.ISPECL [`0:num`, `SOME T`]) >>
  simp[le_visit_trace_step]
QED

Overload "load_generated_keys"[local] = ``
  \ctx fn. BIGUNION (IMAGE
    (\lbl. FDOM (unwrap_load_lattice
      (FOLDL (\ll inst. load_transfer ctx inst ll) (SOME FEMPTY)
        (block_insts fn lbl))))
    (set (cfg_analyze fn).cfg_dfs_pre))
``

Theorem le_key_outside_support[local]:
  key NOTIN load_generated_keys ctx fn ==>
  !n lbl. load_key_trace ctx fn key lbl n = NONE
Proof
  strip_tac >> Induct >-
    simp[le_overwrite_trace_def, df_init_boundary, unwrap_load_lattice_def] >>
  gen_tac >> mp_tac (Q.INST [`n` |-> `n`] le_key_trace_step) >>
  simp[le_key_result_def] >> strip_tac >>
  Cases_on `fn_entry_label fn <> SOME lbl /\
    le_fold_preserves ctx (block_insts fn lbl) key` >> gvs[]
  >- (CCONTR_TAC >> fs[le_read_values_present] >>
      Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> fs[] >>
      qpat_x_assum `!p. p <> h /\ _` (qspec_then `h` mp_tac) >> simp[]) >>
  qabbrev_tac `generated = unwrap_load_lattice
    (FOLDL (\ll inst. load_transfer ctx inst ll) (SOME FEMPTY)
      (block_insts fn lbl))` >>
  `FDOM generated IN IMAGE (\l. FDOM (unwrap_load_lattice
    (FOLDL (\ll inst. load_transfer ctx inst ll) (SOME FEMPTY)
      (block_insts fn l)))) (set (cfg_analyze fn).cfg_dfs_pre)` by
    (simp[PULL_EXISTS] >> qexists_tac `lbl` >> simp[Abbr `generated`]) >>
  fs[IN_BIGUNION, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem le_boundary_cell_ext[local]:
  OPTION_MAP IS_SOME (FLOOKUP a.ds_boundary lbl) =
  OPTION_MAP IS_SOME (FLOOKUP b.ds_boundary lbl) /\
  (!key. FLOOKUP (unwrap_load_lattice (df_boundary NONE a lbl)) key =
         FLOOKUP (unwrap_load_lattice (df_boundary NONE b lbl)) key) ==>
  FLOOKUP a.ds_boundary lbl = FLOOKUP b.ds_boundary lbl
Proof
  Cases_on `FLOOKUP a.ds_boundary lbl` >>
  Cases_on `FLOOKUP b.ds_boundary lbl` >>
  simp[df_boundary_def, unwrap_load_lattice_def] >>
  Cases_on `x` >> Cases_on `x'` >>
  simp[fmap_eq_flookup]
QED

Theorem le_overwrite_state_stabilizes[local]:
  ?k. !n. k <= n ==>
    SND (le_overwrite_trace ctx fn n) = SND (le_overwrite_trace ctx fn k)
Proof
  qabbrev_tac `labels = set (cfg_analyze fn).cfg_dfs_pre` >>
  qabbrev_tac `keys = load_generated_keys ctx fn` >>
  `FINITE labels /\ FINITE keys` by (simp[Abbr `labels`, Abbr `keys`] >> metis_tac[FDOM_FINITE]) >>
  `?visit_start. !n lbl. visit_start <= n /\ lbl IN labels ==>
    load_visit_trace ctx fn lbl n = load_visit_trace ctx fn lbl visit_start` by
    (ho_match_mp_tac finite_stable_coordinates >> simp[le_visits_stabilize]) >>
  `?key_start. !n cell. key_start <= n /\ cell IN labels CROSS keys ==>
    load_key_trace ctx fn (SND cell) (FST cell) n =
    load_key_trace ctx fn (SND cell) (FST cell) key_start` by
    (ho_match_mp_tac finite_stable_coordinates >> simp[le_key_stabilizes]) >>
  qexists_tac `MAX visit_start key_start` >> rpt strip_tac >>
  qabbrev_tac `k = MAX visit_start key_start` >>
  `visit_start <= n /\ visit_start <= k /\ key_start <= n /\ key_start <= k`
    by fs[Abbr `k`, arithmeticTheory.MAX_LE] >>
  `!lbl. lbl IN labels ==>
    load_visit_trace ctx fn lbl n = load_visit_trace ctx fn lbl k` by metis_tac[] >>
  `!lbl key. lbl IN labels ==>
    load_key_trace ctx fn key lbl n = load_key_trace ctx fn key lbl k` by
    (rpt strip_tac >> Cases_on `key IN keys`
     >- (qpat_x_assum `!i cell. _ ==> _`
           (fn th => mp_tac (Q.SPECL [`n`, `(lbl,key)`] th) >>
                     mp_tac (Q.SPECL [`k`, `(lbl,key)`] th)) >>
         simp[]) >>
     `key NOTIN load_generated_keys ctx fn` by fs[Abbr `keys`, Abbr `labels`] >>
     drule le_key_outside_support >> simp[]) >>
  mp_tac (Q.INST [`n` |-> `k`] le_trace_support) >>
  mp_tac (Q.INST [`n` |-> `n`] le_trace_support) >>
  rpt strip_tac >>
  qabbrev_tac `a = SND (le_overwrite_trace ctx fn n)` >>
  qabbrev_tac `b = SND (le_overwrite_trace ctx fn k)` >>
  `a.ds_boundary = b.ds_boundary` by
    (simp[fmap_eq_flookup] >> qx_gen_tac `lbl` >>
     Cases_on `lbl IN labels` >-
       (irule le_boundary_cell_ext >>
        fs[Abbr `a`, Abbr `b`]) >>
     fs[Abbr `labels`] >> metis_tac[]) >>
  Cases_on `a` >> Cases_on `b` >> gvs[]
QED

Theorem le_overwrite_terminates:
  ?n. FST (FUNPOW (wl_step load_changed (le_overwrite_process ctx fn)
    (cfg_succs_of (cfg_analyze fn))) n
    ((cfg_analyze fn).cfg_dfs_pre, init_df_state NONE (fn_labels fn))) = []
Proof
  irule wl_terminates_stable >>
  simp[GSYM le_overwrite_trace_def, le_overwrite_state_stabilizes]
QED

Theorem le_overwrite_changed:
  load_changed lbl st (le_overwrite_process ctx fn lbl st) <=>
  le_overwrite_process ctx fn lbl st <> st
Proof
  simp[le_overwrite_process_def] >> metis_tac[df_process_block_with_changed]
QED

Theorem le_overwrite_result_invariant:
  P (init_df_state NONE (fn_labels fn)) /\
  (!st lbl. MEM lbl (cfg_analyze fn).cfg_dfs_pre /\ P st ==>
    P (le_overwrite_process ctx fn lbl st)) ==>
  P (SND (wl_iterate load_changed (le_overwrite_process ctx fn)
    (cfg_succs_of (cfg_analyze fn)) (cfg_analyze fn).cfg_dfs_pre
    (init_df_state NONE (fn_labels fn))))
Proof
  strip_tac >>
  qspecl_then [`load_changed`, `le_overwrite_process ctx fn`,
    `cfg_succs_of (cfg_analyze fn)`, `(cfg_analyze fn).cfg_dfs_pre`,
    `init_df_state NONE (fn_labels fn)`,
    `λp. EVERY (λl. MEM l (cfg_analyze fn).cfg_dfs_pre) (FST p) /\ P (SND p)`]
    mp_tac wl_iterate_exit_invariant >>
  simp[le_overwrite_terminates, EVERY_MEM] >>
  impl_tac
  >- (gen_tac >> Cases_on `p` >> Cases_on `q` >>
      simp[wl_step_def] >> strip_tac >>
      Cases_on `load_changed h r (le_overwrite_process ctx fn h r)` >>
      gvs[MEM_APPEND] >> metis_tac[SRULE [EVERY_MEM] cfg_dfs_pre_succs_closed]) >>
  simp[]
QED
