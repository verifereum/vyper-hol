Theory loadElimJoinPlacement
Ancestors
  loadElimDefs loadElimStaticGeneration loadElimOccurrenceCoverage
  loadElimReachableBoundary loadElimTransferProvenance
  loadElimGeneratedSupport loadElimSolverProvenance loadElimBoundaryProvenance
  loadElimPopulation loadElimOverwriteProofs venomInst
  cfgDefs venomWf list rich_list pred_set finite_map

(* Finite paths oriented from entry to consumer, using predecessor edges. *)
Definition le_pred_path_def:
  le_pred_path cfg [] = T /\
  le_pred_path cfg [x] = T /\
  le_pred_path cfg (x::y::xs) =
    (MEM x (cfg_preds_of cfg y) /\ le_pred_path cfg (y::xs))
End

Theorem le_pred_path_snoc:
  !xs x. le_pred_path cfg (SNOC x xs) <=>
    le_pred_path cfg xs /\
    (xs = [] \/ MEM (LAST xs) (cfg_preds_of cfg x))
Proof
  Induct_on `xs` >- simp[le_pred_path_def] >>
  Cases_on `xs` >> fs[le_pred_path_def, SNOC] >> metis_tac[]
QED

Theorem le_find_join_path_aux:
  !xs visited. xs <> [] /\ le_pred_path cfg xs ==>
    MEM (find_join_block cfg visited (LAST xs)) xs \/
    find_join_block cfg visited (LAST xs) IN visited \/
    (?p. cfg_preds_of cfg (HD xs) = [p])
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `xs = []`
  >- (gvs[SNOC, le_pred_path_def] >>
      simp[Once find_join_block_def] >>
      Cases_on `x IN visited` >> simp[] >>
      Cases_on `cfg_preds_of cfg x` >> simp[] >>
      Cases_on `t` >> simp[]) >>
  gvs[le_pred_path_snoc] >>
  `HD (SNOC x xs) = HD xs` by (Cases_on `xs` >> gvs[SNOC]) >>
  simp[LAST_SNOC] >>
  Cases_on `x IN visited` >- simp[Once find_join_block_def] >>
  Cases_on `?p. cfg_preds_of cfg x = [p]`
  >- (pop_assum strip_assume_tac >>
      `p = LAST xs` by gvs[] >> gvs[] >>
      `find_join_block cfg visited x =
       find_join_block cfg (x INSERT visited) (LAST xs)` by
        simp[Once find_join_block_def] >>
      asm_rewrite_tac[] >>
      first_x_assum (qspec_then `x INSERT visited` mp_tac) >>
      simp[] >> metis_tac[]) >>
  simp[Once find_join_block_def] >>
  Cases_on `cfg_preds_of cfg x` >> simp[] >>
  Cases_on `t` >> gvs[]
QED

Theorem le_find_join_path:
  xs <> [] /\ le_pred_path cfg xs /\ visited SUBSET set xs ==>
  MEM (find_join_block cfg visited (LAST xs)) xs \/
  (?p. cfg_preds_of cfg (HD xs) = [p])
Proof
  strip_tac >> drule_all le_find_join_path_aux >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem le_find_join_path_escape:
  xs <> [] /\ le_pred_path cfg xs /\
  ~MEM (find_join_block cfg {} (LAST xs)) xs ==>
  ?p. cfg_preds_of cfg (HD xs) = [p]
Proof
  strip_tac >> drule_all le_find_join_path_aux >>
  disch_then (qspec_then `{}` mp_tac) >> simp[]
QED

Theorem le_find_join_path_placement:
  xs <> [] /\ le_pred_path cfg xs /\
  (!p. cfg_preds_of cfg (HD xs) <> [p]) ==>
  MEM (find_join_block cfg {} (LAST xs)) xs
Proof
  metis_tac[le_find_join_path_escape]
QED

Theorem le_fn_path_pred_path:
  !xs. wf_function fn /\ is_fn_path fn xs ==>
    le_pred_path (cfg_analyze fn) xs
Proof
  Induct >> simp[le_pred_path_def] >>
  Cases_on `xs` >> simp[is_fn_path_def, le_pred_path_def] >>
  metis_tac[le_static_edge_pred]
QED

Theorem le_occ_prefix_pred_route:
  le_occ_prefix C fn s0 es i s /\
  wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb ==>
  le_occ_route es <> [] /\
  le_pred_path (cfg_analyze fn) (le_occ_route es) /\
  HD (le_occ_route es) = s0.vs_current_bb /\
  LAST (le_occ_route es) = s.vs_current_bb
Proof
  metis_tac[le_occ_prefix_route, le_fn_path_pred_path]
QED

Theorem le_two_distinct_boundary_preserves:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) bb.bb_label)) k = SOME ops /\
  MEM a ops /\ MEM b ops /\ a <> b ==>
  le_fold_preserves ctx bb.bb_instructions k
Proof
  strip_tac >>
  qspec_then `bb.bb_instructions` strip_assume_tac le_fold_lookup_classification
  >- (metis_tac[le_analyze_boundary_deleted, optionTheory.NOT_NONE_SOME]) >>
  drule_all le_analyze_boundary_constant >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem le_two_distinct_boundary_nonentry:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) bb.bb_label)) k = SOME ops /\
  MEM a ops /\ MEM b ops /\ a <> b ==>
  fn_entry_label fn <> SOME bb.bb_label
Proof
  strip_tac >>
  `le_fold_preserves ctx bb.bb_instructions k` by
    metis_tac[le_two_distinct_boundary_preserves] >>
  metis_tac[le_analyze_boundary_entry, optionTheory.NOT_NONE_SOME]
QED

Theorem le_two_distinct_find_join_aux:
  !xs ops visited. wf_function fn /\ xs <> [] /\
  le_pred_path (cfg_analyze fn) xs /\
  EVERY (\l. ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = l) xs /\
  fn_entry_label fn = SOME (HD xs) /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) (LAST xs))) k = SOME ops /\
  MEM a ops /\ MEM b ops /\ a <> b /\
  (!l. l IN visited ==> fn_entry_label fn <> SOME l) ==>
  (MEM (find_join_block (cfg_analyze fn) visited (LAST xs)) xs \/
   find_join_block (cfg_analyze fn) visited (LAST xs) IN visited) /\
  fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) visited (LAST xs))
Proof
  Induct using SNOC_INDUCT >- simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `xs = []`
  >- (gvs[SNOC] >> metis_tac[le_two_distinct_boundary_nonentry]) >>
  gvs[le_pred_path_snoc, EVERY_SNOC] >>
  `HD (SNOC bb.bb_label xs) = HD xs` by (Cases_on `xs` >> gvs[SNOC]) >>
  `fn_entry_label fn <> SOME bb.bb_label` by
    metis_tac[le_two_distinct_boundary_nonentry] >>
  Cases_on `bb.bb_label IN visited`
  >- metis_tac[find_join_block_def] >>
  Cases_on `?p. cfg_preds_of (cfg_analyze fn) bb.bb_label = [p]`
  >- (pop_assum strip_assume_tac >>
      `p = LAST xs` by gvs[] >> gvs[] >>
      `le_fold_preserves ctx bb.bb_instructions k` by
        metis_tac[le_two_distinct_boundary_preserves] >>
      `fn_entry_label fn <> SOME bb.bb_label` by
        metis_tac[le_two_distinct_boundary_nonentry] >>
      drule_all le_analyze_boundary_preserving_reverse >> strip_tac >>
      `MEM a ys /\ MEM b ys` by (fs[SUBSET_DEF] >> metis_tac[]) >>
      `find_join_block (cfg_analyze fn) visited bb.bb_label =
       find_join_block (cfg_analyze fn) (bb.bb_label INSERT visited) (LAST xs)` by
        simp[Once find_join_block_def] >>
      asm_rewrite_tac[] >>
      first_x_assum (qspecl_then [`ys`, `bb.bb_label INSERT visited`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  `find_join_block (cfg_analyze fn) visited bb.bb_label = bb.bb_label` by
    (simp[Once find_join_block_def] >>
     Cases_on `cfg_preds_of (cfg_analyze fn) bb.bb_label` >> simp[] >>
     Cases_on `t` >> gvs[]) >>
  simp[] >> metis_tac[]
QED

Theorem le_two_distinct_find_join:
  wf_function fn /\ xs <> [] /\ le_pred_path (cfg_analyze fn) xs /\
  EVERY (\l. ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = l) xs /\
  fn_entry_label fn = SOME (HD xs) /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) (LAST xs))) k = SOME ops /\
  MEM a ops /\ MEM b ops /\ a <> b ==>
  MEM (find_join_block (cfg_analyze fn) {} (LAST xs)) xs /\
  fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) {} (LAST xs))
Proof
  strip_tac >>
  qspecl_then [`xs`, `ops`, `{}`] mp_tac le_two_distinct_find_join_aux >>
  simp[]
QED

Theorem le_entry_sole_pred_boundary:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fn_entry_label fn <> SOME lbl /\ cfg_preds_of (cfg_analyze fn) lbl = [p] ==>
  df_at NONE (load_analyze ctx fn) lbl 0 =
    df_boundary NONE (load_analyze ctx fn) p
Proof
  strip_tac >>
  `?entry. entry_block fn = SOME entry` by
    (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  `lbl <> entry.bb_label` by gvs[fn_entry_label_def] >>
  `MEM p (cfg_analyze fn).cfg_dfs_pre` by metis_tac[le_reached_predecessor, MEM] >>
  `?m. df_boundary NONE (load_analyze ctx fn) p = SOME m` by
    metis_tac[le_analyze_boundary_some] >>
  drule_all le_analyze_entry_join >>
  disch_then (qspec_then `ctx` SUBST1_TAC) >>
  simp[le_input_map_def, unwrap_load_lattice_def]
QED

Theorem le_two_distinct_entry_find_join:
  !xs. wf_function fn /\ xs <> [] /\ le_pred_path (cfg_analyze fn) xs /\
  EVERY (\l. ?b. MEM b fn.fn_blocks /\ b.bb_label = l) xs /\
  fn_entry_label fn = SOME (HD xs) /\
  MEM (LAST xs) (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block (LAST xs) fn.fn_blocks = SOME bb /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) (LAST xs) 0)) k = SOME ops /\
  MEM a ops /\ MEM b ops /\ a <> b ==>
  MEM (find_join_block (cfg_analyze fn) {} (LAST xs)) xs /\
  fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) {} (LAST xs))
Proof
  Induct using SNOC_INDUCT >- simp[] >> rpt gen_tac >> strip_tac >>
  `fn_entry_label fn <> SOME x` by metis_tac[loadElimActualGenerationTheory.le_analyze_entry_no_lookup,
      LAST_SNOC, optionTheory.NOT_NONE_SOME] >>
  Cases_on `xs = []` >- gvs[SNOC] >>
  gvs[le_pred_path_snoc, EVERY_SNOC] >>
  rename1 `MEM (LAST xs) (cfg_preds_of (cfg_analyze fn) lbl)` >>
  `HD (SNOC lbl xs) = HD xs` by (Cases_on `xs` >> gvs[SNOC]) >>
  Cases_on `?p. cfg_preds_of (cfg_analyze fn) lbl = [p]`
  >- (pop_assum strip_assume_tac >>
      `p = LAST xs` by gvs[] >> gvs[] >>
      `df_at NONE (load_analyze ctx fn) lbl 0 =
       df_boundary NONE (load_analyze ctx fn) (LAST xs)` by
        simp[le_entry_sole_pred_boundary] >>
      `(MEM (find_join_block (cfg_analyze fn) {lbl} (LAST xs)) xs \/
        find_join_block (cfg_analyze fn) {lbl} (LAST xs) IN {lbl}) /\
       fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) {lbl} (LAST xs))` by
        (irule le_two_distinct_find_join_aux >> simp[] >> metis_tac[]) >>
      `find_join_block (cfg_analyze fn) {} lbl =
       find_join_block (cfg_analyze fn) {lbl} (LAST xs)` by
        simp[Once find_join_block_def] >>
      asm_rewrite_tac[] >> fs[] >> metis_tac[]) >>
  `find_join_block (cfg_analyze fn) {} lbl = lbl` by
    (simp[Once find_join_block_def] >>
     Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> simp[] >>
     Cases_on `t` >> gvs[]) >>
  simp[] >> metis_tac[]
QED

Theorem le_multivalue_point_find_join:
  wf_function fn /\ xs <> [] /\ le_pred_path (cfg_analyze fn) xs /\
  EVERY (\l. ?b. MEM b fn.fn_blocks /\ b.bb_label = l) xs /\
  fn_entry_label fn = SOME (HD xs) /\
  MEM (LAST xs) (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block (LAST xs) fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) (LAST xs) n)) k = SOME ops /\
  1 < LENGTH ops ==>
  MEM (find_join_block (cfg_analyze fn) {} (LAST xs)) xs /\
  fn_entry_label fn <> SOME (find_join_block (cfg_analyze fn) {} (LAST xs))
Proof
  strip_tac >>
  `is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn)` by
    simp[le_analyze_accumulating_fixpoint] >>
  `ALL_DISTINCT ops` by
    (drule_all le_analyze_point_supported >>
     simp[loadElimSupportHelpersTheory.le_lattice_supported_def] >> metis_tac[]) >>
  drule_all le_analyze_multivalue_origin >> strip_tac >>
  `?a b. MEM a ops /\ MEM b ops /\ a <> b` by
    (Cases_on `ops` >> gvs[] >> Cases_on `t` >> gvs[] >> metis_tac[]) >>
  irule le_two_distinct_entry_find_join >> metis_tac[]
QED
