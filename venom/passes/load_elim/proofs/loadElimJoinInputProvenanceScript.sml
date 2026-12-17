Theory loadElimJoinInputProvenance
Ancestors
  loadElimDefs loadElimBoundaryProvenance loadElimJoinInputContext
  loadElimSolverProvenance loadElimOverwriteProofs loadElimTransferProvenance
  dfAnalyzeDefs venomWf cfgDefs finite_map list

Theorem le_analyze_join_input_provenance:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
  le_fold_preserves ctx bb.bb_instructions k ==>
  FLOOKUP (unwrap_load_lattice
    (df_boundary NONE (load_analyze ctx fn) bb.bb_label)) k =
  FLOOKUP (le_input_map fn (load_analyze ctx fn) bb.bb_label) k
Proof
  strip_tac >> drule_all le_analyze_boundary_fold >>
  disch_then (qspec_then `ctx` SUBST1_TAC) >>
  simp[le_fold_preserves_lookup, unwrap_load_lattice_def]
QED
