Theory loadElimPointReachability
Ancestors
  loadElimAllBlockPopulation loadElimOverwriteProofs
  loadElimReachableBoundary loadElimTransferProvenance loadElimConvergence
  loadElimDefs cfgAnalysisProps cfgDefs dfAnalyzeDefs venomWf venomInst
  finite_map list pred_set

Theorem le_unvisited_joined_input:
  wf_function fn /\ ~MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
  le_input_map fn (load_analyze ctx fn) lbl = FEMPTY
Proof
  strip_tac >>
  `!p. MEM p (cfg_preds_of (cfg_analyze fn) lbl) ==>
       ~MEM p (cfg_analyze fn).cfg_dfs_pre` by
    (rpt strip_tac >> drule_all le_preorder_successors >>
     simp[EVERY_MEM, EXISTS_MEM] >> metis_tac[cfg_edge_symmetry_uncond]) >>
  simp[fmap_eq_flookup, le_input_lookup] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[] >> spose_not_then assume_tac >>
  fs[le_read_values_present] >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> gvs[] >>
  `df_boundary NONE (load_analyze ctx fn) h = NONE` by
    metis_tac[le_analyze_boundary_unvisited, MEM] >>
  qpat_x_assum `!p. _ ==> FLOOKUP _ _ <> NONE` (qspec_then `h` mp_tac) >>
  simp[unwrap_load_lattice_def]
QED

Theorem le_analyze_point_multivalue_reachable:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME vs /\
  1 < LENGTH vs ==> MEM lbl (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >> spose_not_then assume_tac >>
  drule_all le_unvisited_joined_input >>
  disch_then (qspec_then `ctx` assume_tac) >>
  drule_all le_analyze_all_block_multivalue_origin >> simp[]
QED
