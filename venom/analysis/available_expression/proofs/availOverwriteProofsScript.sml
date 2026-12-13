Theory availOverwriteProofs
Ancestors
  availExprProofs availExprDefs worklistWfProofs dfOverwriteProofs dfAnalyzeDefs
  worklistDefs cfgAnalysisProps cfgHelpers cfgDefs venomWf venomInst
  venomFnInstsProofs venomExecProofs finite_map list rich_list pred_set arithmetic

Overload "avail_iteration"[local] = ``
  <| di_missing_neighbor := SOME (SOME avail_empty);
     di_overwrite := T;
     di_entry_only := T |>
``

Overload "avail_insts"[local] = ``
  \fn lbl. case lookup_block lbl fn.fn_blocks of
      NONE => [] | SOME bb => bb.bb_instructions
``

Overload "avail_boundary"[local] = ``
  \st lbl. avail_unwrap (df_boundary NONE st lbl)
``

Definition avail_input_def:
  avail_input fn st lbl =
    if fn_entry_label fn = SOME lbl then avail_empty
    else
      case MAP (avail_boundary st) (cfg_preds_of (cfg_analyze fn) lbl) of
        [] => avail_empty
      | first::rest => FOLDL avail_meet_two first rest
End

Definition avail_overwrite_process_def:
  avail_overwrite_process fn =
    df_process_block_with avail_iteration Forward NONE avail_meet_opt
      avail_transfer_opt avail_edge_transfer (dfg_build_function fn)
      (OPTION_MAP (\lbl. (lbl, SOME avail_empty)) (fn_entry_label fn))
      (cfg_analyze fn) fn.fn_blocks
End

Theorem avail_meet_empty[local]:
  avail_meet_two avail_empty ae = avail_empty /\
  avail_meet_two ae avail_empty = avail_empty
Proof
  simp[avail_empty_def, fmap_eq_flookup, avail_meet_two_lookup] >>
  gen_tac >> Cases_on `FLOOKUP ae x` >> simp[]
QED

Theorem avail_meet_fold[local]:
  !xs start.
    FOLDL avail_meet_opt (SOME start) (MAP (\p. SOME (value p)) xs) =
    SOME (FOLDL avail_meet_two start (MAP value xs))
Proof
  Induct >> simp[avail_meet_opt_def]
QED

Theorem avail_meet_fold_empty[local]:
  !xs. FOLDL avail_meet_two avail_empty xs = avail_empty
Proof
  Induct >> simp[avail_meet_empty]
QED

Theorem avail_normalize_missing[local]:
  (if value = NONE then SOME avail_empty else value) =
  SOME (avail_unwrap value)
Proof
  Cases_on `value` >> simp[avail_unwrap_def]
QED

Theorem avail_joined_with_entry:
  df_joined_val_with avail_iteration Forward NONE avail_meet_opt
    avail_edge_transfer (dfg_build_function fn)
    (OPTION_MAP (\l. (l, SOME avail_empty)) (fn_entry_label fn))
    (cfg_analyze fn) st lbl = SOME (avail_input fn st lbl)
Proof
  simp[df_joined_val_with_def, avail_edge_transfer_def, avail_input_def,
       avail_normalize_missing] >>
  Cases_on `fn_entry_label fn`
  >- (Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
      simp[avail_meet_opt_def, avail_meet_fold]) >>
  Cases_on `lbl = x` >> gvs[] >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[avail_meet_opt_def, avail_meet_fold, avail_meet_empty]
QED

Theorem avail_transfer_fold_some[local]:
  !xs start. FOLDL (\ae inst. avail_transfer_opt dfg inst ae) (SOME start) xs =
    SOME (FOLDL (\ae inst. avail_transfer_inst dfg inst ae) start xs)
Proof
  Induct >> simp[] >> rpt gen_tac >>
  `avail_transfer_opt dfg h (SOME start) =
    SOME (avail_transfer_inst dfg h start)` by simp[avail_transfer_opt_def] >>
  simp[]
QED

Theorem avail_overwrite_boundary:
  df_boundary NONE (avail_overwrite_process fn lbl st) other =
  if other = lbl then
    SOME (FOLDL (\ae inst. avail_transfer_inst (dfg_build_function fn) inst ae)
      (avail_input fn st lbl) (avail_insts fn lbl))
  else df_boundary NONE st other
Proof
  simp[avail_overwrite_process_def, df_process_overwrite_boundary,
       df_fold_block_def, df_fold_forward_final, avail_joined_with_entry,
       avail_transfer_fold_some]
QED

Overload "avail_has_source"[local] = ``
  \ae i. ?e xs. FLOOKUP ae e = SOME xs /\ MEM i xs
``

Theorem avail_meet_fold_source[local]:
  !rest a.
    avail_has_source (FOLDL avail_meet_two a rest) i ==>
    avail_has_source a i /\ !b. MEM b rest ==> avail_has_source b i
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `avail_meet_two a h` mp_tac) >>
  impl_tac >- metis_tac[] >>
  simp[avail_meet_two_source_member] >> metis_tac[]
QED

Theorem avail_input_source[local]:
  avail_has_source (avail_input fn st lbl) i ==>
  fn_entry_label fn <> SOME lbl /\
  cfg_preds_of (cfg_analyze fn) lbl <> [] /\
  (!p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ==>
       avail_has_source (avail_boundary st p) i)
Proof
  Cases_on `fn_entry_label fn = SOME lbl` >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[avail_input_def, avail_empty_def, MEM_MAP] >>
  disch_then (mp_tac o MATCH_MP (SPEC_ALL avail_meet_fold_source)) >>
  simp[MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem avail_fold_source[local]:
  !xs a.
    avail_has_source (FOLDL (\ae inst. avail_transfer_inst dfg inst ae) a xs) i ==>
    avail_has_source a i \/ MEM i xs
Proof
  Induct >> simp[] >> metis_tac[avail_transfer_inst_source_inversion]
QED

Definition avail_path_sources_def:
  avail_path_sources fn st <=>
    !path entry i. path <> [] /\ is_fn_path fn path /\
      fn_entry_label fn = SOME entry /\ HD path = entry /\
      EVERY (\lbl. ~MEM i (avail_insts fn lbl)) path ==>
      ~avail_has_source (avail_boundary st (LAST path)) i
End

Theorem avail_input_avoids_path[local]:
  wf_function fn /\ avail_path_sources fn st /\
  is_fn_path fn (path ++ [lbl]) /\ fn_entry_label fn = SOME entry /\
  HD (path ++ [lbl]) = entry /\ EVERY (\p. ~MEM i (avail_insts fn p)) path ==>
  ~avail_has_source (avail_input fn st lbl) i
Proof
  strip_tac >> disch_then (strip_assume_tac o MATCH_MP avail_input_source) >>
  `path <> []` by (Cases_on `path` >> gvs[]) >>
  `is_fn_path fn path /\ fn_cfg_edge fn (LAST path) lbl` by
    metis_tac[GSYM SNOC_APPEND, is_fn_path_init, is_fn_path_last_edge] >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) (LAST path))` by
    (gvs[fn_cfg_edge_def, wf_function_def] >> metis_tac[bb_succs_in_cfg_succs]) >>
  `MEM (LAST path) (cfg_preds_of (cfg_analyze fn) lbl)` by
    metis_tac[cfg_edge_symmetry_uncond] >>
  fs[avail_path_sources_def, HD_APPEND_NOT_NIL] >> metis_tac[]
QED

Theorem avail_process_path_sources[local]:
  wf_function fn /\ avail_path_sources fn st ==>
  avail_path_sources fn (avail_overwrite_process fn lbl st)
Proof
  strip_tac >> simp[avail_path_sources_def, avail_overwrite_boundary] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `LAST path = lbl` >> simp[avail_unwrap_def]
  >- (rpt strip_tac >>
      mp_tac (avail_fold_source
        |> Q.INST [`dfg` |-> `dfg_build_function fn`, `i` |-> `i`]
        |> Q.SPECL [`avail_insts fn lbl`, `avail_input fn st lbl`]) >>
      impl_tac >- metis_tac[] >>
      Cases_on `path` using SNOC_CASES >> gvs[SNOC_APPEND, EVERY_APPEND] >>
      metis_tac[avail_input_avoids_path]) >>
  fs[avail_path_sources_def] >> metis_tac[]
QED

Theorem avail_insts_source_unique[local]:
  fn_inst_ids_distinct fn /\
  MEM i (avail_insts fn a) /\ MEM i (avail_insts fn b) ==> a = b
Proof
  Cases_on `lookup_block a fn.fn_blocks` >>
  Cases_on `lookup_block b fn.fn_blocks` >>
  simp[] >> rpt strip_tac >>
  metis_tac[inst_in_unique_block, lookup_block_MEM, lookup_block_label]
QED

Theorem avail_input_excludes_local_sources[local]:
  wf_function fn /\ fn_reachable fn lbl /\ avail_path_sources fn st /\
  MEM i (avail_insts fn lbl) ==> ~avail_has_source (avail_input fn st lbl) i
Proof
  rpt strip_tac >>
  fs[fn_reachable_def] >>
  drule rtc_to_fn_path >> strip_tac >>
  drule_all is_fn_path_first_arrival >> strip_tac >>
  `EVERY (\p. ~MEM i (avail_insts fn p)) pre` by
    (simp[EVERY_MEM] >> fs[wf_function_def] >>
     metis_tac[avail_insts_source_unique]) >>
  metis_tac[avail_input_avoids_path]
QED

Definition avail_distinct_sources_def:
  avail_distinct_sources ae <=>
    !e xs. FLOOKUP ae e = SOME xs ==> ALL_DISTINCT xs
End

Theorem avail_meet_distinct[local]:
  avail_distinct_sources a ==> avail_distinct_sources (avail_meet_two a b)
Proof
  rw[avail_distinct_sources_def, avail_meet_two_lookup] >>
  Cases_on `FLOOKUP a e` >> Cases_on `FLOOKUP b e` >>
  gvs[] >> irule FILTER_ALL_DISTINCT >> metis_tac[]
QED

Theorem avail_input_distinct[local]:
  (!p. avail_distinct_sources (avail_boundary st p)) ==>
  avail_distinct_sources (avail_input fn st lbl)
Proof
  `!xs a. avail_distinct_sources a ==>
    avail_distinct_sources (FOLDL avail_meet_two a xs)` by
    (Induct >> simp[avail_meet_distinct]) >>
  Cases_on `fn_entry_label fn = SOME lbl` >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[avail_input_def, avail_distinct_sources_def, avail_empty_def] >>
  metis_tac[avail_distinct_sources_def]
QED

Theorem avail_remove_distinct[local]:
  avail_distinct_sources ae ==> avail_distinct_sources (avail_remove_effect ae eff)
Proof
  simp[avail_remove_effect_def] >> IF_CASES_TAC >>
  rw[avail_distinct_sources_def, FLOOKUP_DRESTRICT] >>
  gvs[] >> metis_tac[]
QED

Theorem avail_add_distinct[local]:
  avail_distinct_sources ae /\ ~avail_has_source ae i ==>
  avail_distinct_sources (avail_add ae e i)
Proof
  simp[avail_distinct_sources_def, avail_add_def] >>
  Cases_on `FLOOKUP ae e` >>
  rw[FLOOKUP_UPDATE] >> Cases_on `e = e'` >>
  gvs[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem avail_transfer_distinct[local]:
  avail_distinct_sources ae /\ ~avail_has_source ae i ==>
  avail_distinct_sources (avail_transfer_inst dfg i ae)
Proof
  rw[avail_transfer_inst_def] >>
  metis_tac[avail_remove_distinct, avail_add_distinct,
            avail_remove_effect_source_member]
QED

Theorem avail_transfer_fold_distinct[local]:
  !xs ae. ALL_DISTINCT xs /\ avail_distinct_sources ae /\
    (!i. MEM i xs ==> ~avail_has_source ae i) ==>
    avail_distinct_sources
      (FOLDL (\ae inst. avail_transfer_inst dfg inst ae) ae xs)
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >> simp[] >>
  metis_tac[avail_transfer_distinct, avail_transfer_inst_source_inversion]
QED

Theorem avail_insts_distinct[local]:
  fn_inst_ids_distinct fn ==> ALL_DISTINCT (avail_insts fn lbl)
Proof
  Cases_on `lookup_block lbl fn.fn_blocks` >> simp[] >>
  metis_tac[fn_inst_ids_block_distinct, lookup_block_MEM, ALL_DISTINCT_MAP]
QED

Theorem avail_overwrite_distinct[local]:
  wf_function fn /\ fn_reachable fn lbl /\ avail_path_sources fn st /\
  (!p. avail_distinct_sources (avail_boundary st p)) ==>
  !p. avail_distinct_sources (avail_boundary (avail_overwrite_process fn lbl st) p)
Proof
  strip_tac >> gen_tac >> Cases_on `p = lbl` >>
  simp[avail_overwrite_boundary, avail_unwrap_def] >>
  irule avail_transfer_fold_distinct >>
  metis_tac[avail_insts_distinct, avail_input_distinct,
            avail_input_excludes_local_sources, wf_function_def]
QED

Theorem avail_sublist_refl[local]:
  avail_sublist ae ae
Proof
  simp[avail_sublist_def, sublist_refl]
QED

Theorem avail_sublist_trans[local]:
  avail_sublist a b /\ avail_sublist b c ==> avail_sublist a c
Proof
  simp[avail_sublist_def] >> metis_tac[sublist_trans]
QED

Definition avail_boundary_le_def:
  avail_boundary_le a b <=>
    case a of NONE => T | SOME ae =>
      ?ae'. b = SOME ae' /\ avail_sublist ae ae'
End

Theorem avail_boundary_le_refl[local]:
  avail_boundary_le a a
Proof
  Cases_on `a` >> simp[avail_boundary_le_def, avail_sublist_refl]
QED

Theorem avail_boundary_le_trans[local]:
  avail_boundary_le a b /\ avail_boundary_le b c ==> avail_boundary_le a c
Proof
  Cases_on `a` >> rw[avail_boundary_le_def] >>
  fs[avail_boundary_le_def] >> metis_tac[avail_sublist_trans]
QED

Theorem avail_unwrap_mono[local]:
  avail_boundary_le a b ==> avail_sublist (avail_unwrap a) (avail_unwrap b)
Proof
  Cases_on `a` >> rw[avail_boundary_le_def, avail_unwrap_def] >>
  fs[avail_empty_def, avail_sublist_def, avail_unwrap_def]
QED

Theorem avail_meet_fold_mono[local]:
  !ps a b.
    avail_sublist a b /\
    (!p. MEM p ps ==> avail_sublist (left p) (right p)) ==>
    avail_sublist (FOLDL avail_meet_two a (MAP left ps))
                  (FOLDL avail_meet_two b (MAP right ps))
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
  metis_tac[avail_meet_two_sublist]
QED

Theorem avail_input_mono[local]:
  (!p. avail_boundary_le (df_boundary NONE st p) (df_boundary NONE st' p)) ==>
  avail_sublist (avail_input fn st lbl) (avail_input fn st' lbl)
Proof
  Cases_on `fn_entry_label fn = SOME lbl` >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[avail_input_def, avail_sublist_refl] >>
  strip_tac >> irule avail_meet_fold_mono >>
  metis_tac[avail_unwrap_mono]
QED

Theorem avail_transfer_fold_mono[local]:
  !xs a b. avail_sublist a b ==>
    avail_sublist (FOLDL (\ae inst. avail_transfer_inst dfg inst ae) a xs)
                  (FOLDL (\ae inst. avail_transfer_inst dfg inst ae) b xs)
Proof
  Induct >> simp[avail_transfer_inst_sublist]
QED

Theorem avail_overwrite_mono[local]:
  (!p. avail_boundary_le (df_boundary NONE st p) (df_boundary NONE st' p)) ==>
  avail_boundary_le (df_boundary NONE (avail_overwrite_process fn lbl st) lbl)
                    (df_boundary NONE (avail_overwrite_process fn lbl st') lbl)
Proof
  simp[avail_overwrite_boundary, avail_boundary_le_def] >>
  strip_tac >> irule avail_transfer_fold_mono >>
  irule avail_input_mono >> simp[avail_boundary_le_def]
QED

Theorem avail_overwrite_step_le[local]:
  (!p. avail_boundary_le (df_boundary NONE st p)
         (df_boundary NONE (avail_overwrite_process fn p st) p)) ==>
  !p. avail_boundary_le (df_boundary NONE st p)
        (df_boundary NONE (avail_overwrite_process fn lbl st) p)
Proof
  strip_tac >> gen_tac >> Cases_on `p = lbl` >>
  fs[avail_overwrite_boundary, avail_boundary_le_refl]
QED

Theorem avail_overwrite_keeps_step_le[local]:
  (!p. avail_boundary_le (df_boundary NONE st p)
         (df_boundary NONE (avail_overwrite_process fn p st) p)) ==>
  !p. avail_boundary_le (df_boundary NONE (avail_overwrite_process fn lbl st) p)
    (df_boundary NONE
       (avail_overwrite_process fn p (avail_overwrite_process fn lbl st)) p)
Proof
  strip_tac >> gen_tac >>
  drule avail_overwrite_step_le >> strip_tac >>
  `avail_boundary_le (df_boundary NONE (avail_overwrite_process fn p st) p)
    (df_boundary NONE
       (avail_overwrite_process fn p (avail_overwrite_process fn lbl st)) p)`
    by (irule avail_overwrite_mono >> simp[]) >>
  Cases_on `p = lbl` >- gvs[] >>
  `df_boundary NONE (avail_overwrite_process fn lbl st) p = df_boundary NONE st p`
    by simp[avail_overwrite_boundary] >>
  metis_tac[avail_boundary_le_trans]
QED

Definition avail_sources_supported_def:
  avail_sources_supported fn ae <=>
    !e xs. FLOOKUP ae e = SOME xs ==>
      e IN IMAGE (mk_expr (dfg_build_function fn)) (set (fn_insts fn)) /\
      EVERY (\i. MEM i (fn_insts fn)) xs
End

Theorem avail_meet_supported[local]:
  avail_sources_supported fn a ==> avail_sources_supported fn (avail_meet_two a b)
Proof
  rw[avail_sources_supported_def, avail_meet_two_lookup] >>
  Cases_on `FLOOKUP a e` >> Cases_on `FLOOKUP b e` >>
  gvs[EVERY_FILTER, EVERY_MEM] >> metis_tac[]
QED

Theorem avail_input_supported[local]:
  (!p. avail_sources_supported fn (avail_boundary st p)) ==>
  avail_sources_supported fn (avail_input fn st lbl)
Proof
  `!xs a. avail_sources_supported fn a ==>
    avail_sources_supported fn (FOLDL avail_meet_two a xs)` by
    (Induct >> simp[avail_meet_supported]) >>
  Cases_on `fn_entry_label fn = SOME lbl` >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >>
  simp[avail_input_def]
  >- simp[avail_sources_supported_def, avail_empty_def]
  >- simp[avail_sources_supported_def, avail_empty_def]
  >- simp[avail_sources_supported_def, avail_empty_def] >>
  metis_tac[]
QED

Theorem avail_remove_supported[local]:
  avail_sources_supported fn ae ==>
  avail_sources_supported fn (avail_remove_effect ae eff)
Proof
  simp[avail_remove_effect_def] >> IF_CASES_TAC >>
  rw[avail_sources_supported_def, FLOOKUP_DRESTRICT] >> gvs[] >> metis_tac[]
QED

Theorem avail_add_supported[local]:
  avail_sources_supported fn ae /\ MEM i (fn_insts fn) ==>
  avail_sources_supported fn (avail_add ae (mk_expr (dfg_build_function fn) i) i)
Proof
  simp[avail_sources_supported_def, avail_add_def] >>
  Cases_on `FLOOKUP ae (mk_expr (dfg_build_function fn) i)` >>
  rw[FLOOKUP_UPDATE] >> Cases_on `e = mk_expr (dfg_build_function fn) i` >>
  gvs[EVERY_APPEND, PULL_EXISTS] >> metis_tac[]
QED

Theorem avail_transfer_supported[local]:
  avail_sources_supported fn ae /\ MEM i (fn_insts fn) ==>
  avail_sources_supported fn (avail_transfer_inst (dfg_build_function fn) i ae)
Proof
  rw[avail_transfer_inst_def] >>
  metis_tac[avail_remove_supported, avail_add_supported]
QED

Theorem avail_transfer_fold_supported[local]:
  !xs ae. EVERY (\i. MEM i (fn_insts fn)) xs /\ avail_sources_supported fn ae ==>
  avail_sources_supported fn
    (FOLDL (\ae inst. avail_transfer_inst (dfg_build_function fn) inst ae) ae xs)
Proof
  Induct >> simp[avail_transfer_supported]
QED

Theorem avail_overwrite_supported[local]:
  (!p. avail_sources_supported fn (avail_boundary st p)) ==>
  !p. avail_sources_supported fn (avail_boundary (avail_overwrite_process fn lbl st) p)
Proof
  strip_tac >> gen_tac >> Cases_on `p = lbl` >>
  simp[avail_overwrite_boundary, avail_unwrap_def] >>
  irule avail_transfer_fold_supported >> simp[avail_input_supported] >>
  Cases_on `lookup_block lbl fn.fn_blocks` >>
  simp[EVERY_MEM] >> metis_tac[MEM_fn_insts, lookup_block_MEM]
QED

Theorem avail_cfg_succ_edge[local]:
  wf_function fn /\ MEM b (cfg_succs_of (cfg_analyze fn) a) ==>
  fn_cfg_edge fn a b
Proof
  rw[wf_function_def, cfg_analyze_succs] >>
  `MEM a (fn_labels fn)` by metis_tac[cfg_succs_of_not_in_labels, fn_labels_def, MEM] >>
  fs[fn_labels_def, MEM_MAP] >>
  drule_all cfg_succs_of_build_succs >> simp[] >>
  metis_tac[fn_cfg_edge_def]
QED

Theorem avail_valid_succs[local]:
  wf_function fn /\ fn_reachable fn lbl ==>
  EVERY (fn_reachable fn) (cfg_succs_of (cfg_analyze fn) lbl)
Proof
  rw[EVERY_MEM, fn_reachable_def] >>
  qexists_tac `entry` >> simp[] >>
  metis_tac[avail_cfg_succ_edge, relationTheory.RTC_RULES_RIGHT1]
QED

Theorem avail_reachable_label[local]:
  wf_function fn /\ fn_reachable fn lbl ==> MEM lbl (fn_labels fn)
Proof
  rw[fn_reachable_def] >>
  qpat_x_assum `(fn_cfg_edge fn)^* entry lbl` mp_tac >>
  simp[Once relationTheory.RTC_CASES2] >>
  strip_tac >-
    (Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  fs[fn_cfg_edge_def, wf_function_def, fn_succs_closed_def] >> metis_tac[]
QED

Definition avail_solver_inv_def:
  avail_solver_inv fn st <=>
    st.ds_inst = FEMPTY /\ FDOM st.ds_boundary = set (fn_labels fn) /\
    avail_path_sources fn st /\
    (!p. avail_distinct_sources (avail_boundary st p)) /\
    (!p. avail_sources_supported fn (avail_boundary st p)) /\
    (!p. avail_boundary_le (df_boundary NONE st p)
          (df_boundary NONE (avail_overwrite_process fn p st) p))
End

Theorem avail_solver_init[local]:
  avail_solver_inv fn (init_df_state NONE (fn_labels fn))
Proof
  simp[avail_solver_inv_def, init_df_state_def, avail_path_sources_def,
       avail_distinct_sources_def, avail_sources_supported_def,
       avail_boundary_le_def, avail_unwrap_def, avail_empty_def, df_init_boundary_domain,
       df_init_boundary] >>
  simp[GSYM init_df_state_def, df_init_boundary_domain, df_init_boundary,
       avail_unwrap_def, avail_empty_def, avail_boundary_le_def]
QED

Theorem avail_solver_step[local]:
  wf_function fn /\ fn_reachable fn lbl /\ avail_solver_inv fn st ==>
  avail_solver_inv fn (avail_overwrite_process fn lbl st)
Proof
  rw[avail_solver_inv_def]
  >- fs[avail_overwrite_process_def, df_process_block_with_inst]
  >- (`lbl IN FDOM st.ds_boundary` by metis_tac[avail_reachable_label] >>
      simp[avail_overwrite_process_def, df_process_block_with_domain])
  >- metis_tac[avail_process_path_sources]
  >- metis_tac[avail_overwrite_distinct]
  >- metis_tac[avail_overwrite_supported] >>
  metis_tac[avail_overwrite_keeps_step_le]
QED

Overload "avail_keys"[local] = ``
  \fn. IMAGE (mk_expr (dfg_build_function fn)) (set (fn_insts fn))
``

Definition avail_lookup_rank_def:
  avail_lookup_rank value = case value of NONE => 0 | SOME xs => SUC (LENGTH xs)
End

Definition avail_boundary_rank_def:
  avail_boundary_rank fn boundary =
    case boundary of NONE => 0
    | SOME ae => SUC (SIGMA (\e. avail_lookup_rank (FLOOKUP ae e)) (avail_keys fn))
End

Definition avail_solver_rank_def:
  avail_solver_rank fn st =
    SIGMA (\lbl. avail_boundary_rank fn (df_boundary NONE st lbl)) (set (fn_labels fn))
End

Theorem avail_sublist_length_eq[local]:
  !xs ys. sublist xs ys ==> LENGTH xs = LENGTH ys ==> xs = ys
Proof
  ho_match_mp_tac sublist_induct >> simp[] >>
  rpt strip_tac >> drule sublist_length >> simp[]
QED

Theorem avail_lookup_rank_mono[local]:
  avail_sublist a b ==>
  avail_lookup_rank (FLOOKUP a e) <= avail_lookup_rank (FLOOKUP b e)
Proof
  strip_tac >> Cases_on `FLOOKUP a e` >> simp[avail_lookup_rank_def] >>
  fs[avail_sublist_def] >> first_x_assum drule >> strip_tac >>
  simp[avail_lookup_rank_def, sublist_length]
QED

Theorem avail_lookup_rank_strict[local]:
  avail_sublist a b /\ FLOOKUP a e <> FLOOKUP b e ==>
  avail_lookup_rank (FLOOKUP a e) < avail_lookup_rank (FLOOKUP b e)
Proof
  strip_tac >> Cases_on `FLOOKUP a e`
  >- (Cases_on `FLOOKUP b e` >> gvs[avail_lookup_rank_def]) >>
  fs[avail_sublist_def] >> first_x_assum drule >> strip_tac >>
  simp[avail_lookup_rank_def] >>
  `LENGTH x <= LENGTH ys` by simp[sublist_length] >>
  `LENGTH x <> LENGTH ys` by metis_tac[avail_sublist_length_eq] >>
  decide_tac
QED

Theorem avail_boundary_rank_mono[local]:
  avail_boundary_le a b ==> avail_boundary_rank fn a <= avail_boundary_rank fn b
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[avail_boundary_le_def, avail_boundary_rank_def] >>
  strip_tac >> irule SUM_IMAGE_MONO_LESS_EQ >>
  simp[avail_lookup_rank_mono]
QED

Theorem avail_boundary_rank_strict[local]:
  avail_boundary_le a b /\ a <> b /\
  avail_sources_supported fn (avail_unwrap a) /\
  avail_sources_supported fn (avail_unwrap b) ==>
  avail_boundary_rank fn a < avail_boundary_rank fn b
Proof
  Cases_on `a` >> Cases_on `b` >>
  simp[avail_boundary_le_def, avail_boundary_rank_def, avail_unwrap_def] >>
  strip_tac >> irule SUM_IMAGE_MONO_LESS >> simp[avail_lookup_rank_mono] >>
  `?e. FLOOKUP x e <> FLOOKUP x' e` by metis_tac[fmap_eq_flookup] >>
  qexists_tac `e` >> simp[avail_lookup_rank_strict] >>
  fs[avail_sources_supported_def] >>
  Cases_on `FLOOKUP x e` >> Cases_on `FLOOKUP x' e` >> fs[] >> metis_tac[]
QED

Theorem avail_lookup_rank_bound[local]:
  avail_distinct_sources ae /\ avail_sources_supported fn ae ==>
  avail_lookup_rank (FLOOKUP ae e) <= SUC (LENGTH (fn_insts fn))
Proof
  Cases_on `FLOOKUP ae e` >>
  simp[avail_lookup_rank_def, avail_distinct_sources_def, avail_sources_supported_def] >>
  strip_tac >>
  `ALL_DISTINCT x /\ set x SUBSET set (fn_insts fn)` by
    (simp[SUBSET_DEF, GSYM EVERY_MEM] >> metis_tac[]) >>
  `CARD (set x) <= CARD (set (fn_insts fn))` by simp[CARD_SUBSET] >>
  drule ALL_DISTINCT_CARD_LIST_TO_SET >>
  strip_tac >> mp_tac (Q.ISPEC `fn_insts fn` (GEN_ALL CARD_LIST_TO_SET)) >> decide_tac
QED

Theorem avail_boundary_rank_bound[local]:
  avail_distinct_sources (avail_unwrap a) /\
  avail_sources_supported fn (avail_unwrap a) ==>
  avail_boundary_rank fn a <= SUC (SUC (LENGTH (fn_insts fn)) * CARD (avail_keys fn))
Proof
  Cases_on `a` >> simp[avail_unwrap_def, avail_boundary_rank_def] >>
  strip_tac >>
  `SIGMA (\e. avail_lookup_rank (FLOOKUP x e)) (avail_keys fn) <=
   SIGMA (K (SUC (LENGTH (fn_insts fn)))) (avail_keys fn)`
    suffices_by simp[SUM_IMAGE_CONSTANT] >>
  irule SUM_IMAGE_MONO_LESS_EQ >> simp[avail_lookup_rank_bound]
QED

Theorem avail_solver_rank_bound[local]:
  avail_solver_inv fn st ==>
  avail_solver_rank fn st <=
    SUC (SUC (LENGTH (fn_insts fn)) * CARD (avail_keys fn)) * CARD (set (fn_labels fn))
Proof
  simp[avail_solver_inv_def, avail_solver_rank_def] >> strip_tac >>
  `SIGMA (\lbl. avail_boundary_rank fn (df_boundary NONE st lbl)) (set (fn_labels fn)) <=
   SIGMA (K (SUC (SUC (LENGTH (fn_insts fn)) * CARD (avail_keys fn)))) (set (fn_labels fn))`
    suffices_by simp[SUM_IMAGE_CONSTANT] >>
  irule SUM_IMAGE_MONO_LESS_EQ >> simp[] >> rpt strip_tac >>
  mp_tac (avail_boundary_rank_bound
          |> Q.INST [`a` |-> `df_boundary NONE st x`]) >>
  simp[]
QED

Overload "avail_changed"[local] = ``
  \lbl old new. df_boundary NONE new lbl <> df_boundary NONE old lbl
``

Theorem avail_overwrite_unchanged[local]:
  (df_boundary NONE (avail_overwrite_process fn lbl st) lbl =
    df_boundary NONE st lbl) <=>
  avail_overwrite_process fn lbl st = st
Proof
  simp[avail_overwrite_process_def] >>
  metis_tac[df_process_block_with_changed]
QED

Theorem avail_solver_rank_step[local]:
  wf_function fn /\ fn_reachable fn lbl /\ avail_solver_inv fn st /\
  avail_overwrite_process fn lbl st <> st ==>
  avail_solver_rank fn st < avail_solver_rank fn (avail_overwrite_process fn lbl st)
Proof
  strip_tac >>
  `avail_solver_inv fn (avail_overwrite_process fn lbl st)` by metis_tac[avail_solver_step] >>
  `avail_changed lbl st (avail_overwrite_process fn lbl st)` by
    metis_tac[avail_overwrite_unchanged] >>
  `MEM lbl (fn_labels fn)` by metis_tac[avail_reachable_label] >>
  simp[avail_solver_rank_def] >> irule SUM_IMAGE_MONO_LESS >>
  simp[] >> reverse conj_tac
  >- (qexists_tac `lbl` >> simp[] >> irule avail_boundary_rank_strict >>
      fs[avail_solver_inv_def]) >>
  rpt strip_tac >> irule avail_boundary_rank_mono >>
  fs[avail_solver_inv_def] >> metis_tac[avail_overwrite_step_le]
QED

Theorem avail_overwrite_terminates:
  wf_function fn ==>
  ?n. FST (FUNPOW (wl_step avail_changed (avail_overwrite_process fn)
    (cfg_succs_of (cfg_analyze fn))) n
    ((case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]),
     init_df_state NONE (fn_labels fn))) = []
Proof
  strip_tac >>
  qspecl_then [`measure (I:num -> num)`,
    `\st. SUC (SUC (LENGTH (fn_insts fn)) * CARD (avail_keys fn)) *
      CARD (set (fn_labels fn)) - avail_solver_rank fn st`,
    `avail_changed`, `avail_overwrite_process fn`,
    `cfg_succs_of (cfg_analyze fn)`, `avail_solver_inv fn`, `fn_reachable fn`]
    mp_tac wl_terminates_wf >>
  simp[prim_recTheory.WF_measure, avail_solver_init, avail_solver_step, avail_valid_succs] >>
  simp[avail_overwrite_unchanged] >>
  impl_tac
  >- (rpt strip_tac >>
      drule_all avail_solver_rank_step >>
      drule_all avail_solver_step >>
      disch_then (mp_tac o MATCH_MP avail_solver_rank_bound) >>
      simp[prim_recTheory.measure_def, relationTheory.inv_image_def] >> decide_tac) >>
  disch_then (qspecl_then [`case fn_entry_label fn of NONE => [] | SOME lbl => [lbl]`,
    `init_df_state NONE (fn_labels fn)`] mp_tac) >>
  simp[avail_solver_init] >>
  Cases_on `fn_entry_label fn` >> simp[fn_reachable_def] >>
  qexists_tac `x` >> simp[]
QED

Theorem avail_overwrite_fixpoint:
  wf_function fn ==>
  is_fixpoint (avail_overwrite_process fn) (cfg_analyze fn).cfg_dfs_pre
    (SND (wl_iterate avail_changed (avail_overwrite_process fn)
      (cfg_succs_of (cfg_analyze fn))
      (case fn_entry_label fn of NONE => [] | SOME lbl => [lbl])
      (init_df_state NONE (fn_labels fn))))
Proof
  strip_tac >>
  irule wl_iterate_scanned_fixpoint >>
  simp[avail_overwrite_terminates, avail_overwrite_unchanged] >>
  rpt conj_tac
  >- (qexists_tac `λlbl st. df_boundary NONE st lbl <> NONE` >>
      simp[avail_overwrite_boundary, df_init_boundary])
  >- (rpt strip_tac >>
      `?bb. entry_block fn = SOME bb` by
        (fs[wf_function_def, fn_has_entry_def, entry_block_def] >>
         Cases_on `fn.fn_blocks` >> gvs[]) >>
      `cfg_reachable_of (cfg_analyze fn) l` by
        (drule cfg_analyze_reachable_sets >> simp[EXTENSION] >> metis_tac[]) >>
      drule_all cfg_analyze_semantic_reachability >>
      simp[fn_entry_label_def, cfg_path_def] >> metis_tac[])
  >- (simp[avail_overwrite_process_def] >>
      irule df_process_overwrite_deps_complete >> simp[cfg_edge_symmetry_uncond])
QED

Theorem avail_analyze_overwrite_fixpoint:
  wf_function fn ==>
  is_fixpoint (avail_overwrite_process fn) (cfg_analyze fn).cfg_dfs_pre
    (avail_analyze fn)
Proof
  strip_tac >>
  simp[avail_analyze_def, df_analyze_with_def, fn_labels_def,
       avail_overwrite_process_def] >>
  irule df_overwrite_fixpoint_populate >>
  simp[GSYM avail_overwrite_process_def,
       SRULE [fn_labels_def] avail_overwrite_fixpoint]
QED
