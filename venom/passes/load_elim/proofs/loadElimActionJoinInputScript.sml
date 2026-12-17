Theory loadElimActionJoinInput
Ancestors
  loadElimDefs loadElimJoinInputProvenance loadElimReachableBoundary
  loadElimOverwriteProofs loadElimTransferProvenance
  dfAnalyzeDefs cfgDefs venomWf finite_map

Theorem le_compute_action_join_input:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  le_fold_preserves ctx bb.bb_instructions k /\
  FLOOKUP (unwrap_load_lattice
    (df_boundary NONE (load_analyze ctx fn) bb.bb_label)) k = SOME xs /\
  compute_phi_action m (cfg_analyze fn) (load_analyze ctx fn) k lbl inst = SOME pa /\
  pa.pa_join_lbl = bb.bb_label ==>
  FLOOKUP (le_input_map fn (load_analyze ctx fn) bb.bb_label) k = SOME xs
Proof
  strip_tac >>
  `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_analyze_lookup_reachable] >>
  metis_tac[le_analyze_join_input_provenance]
QED
