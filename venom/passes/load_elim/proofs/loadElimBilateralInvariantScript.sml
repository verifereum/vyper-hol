Theory loadElimBilateralInvariant
Ancestors
  loadElimDefs loadElimOverwriteProofs dfAnalyzeProofs dfAnalyzeDefs
  cfgDefs venomInst finite_map

Theorem le_df_analyze_invariant_bilateral:
  P NONE /\ P (SOME FEMPTY) /\
  (!a b. P a /\ P b ==> P (load_join a b)) /\
  (!inst a. P a ==> P (load_transfer ctx inst a)) ==>
  (!lbl idx. P (df_at NONE (load_analyze ctx fn) lbl idx)) /\
  (!lbl. P (df_boundary NONE (load_analyze ctx fn) lbl))
Proof
  strip_tac >> simp_tac bool_ss [load_analyze_def, LET_THM] >>
  irule df_analyze_with_values_valid >> simp[load_edge_transfer_def] >>
  reverse conj_tac
  >- (Cases_on `fn_entry_label fn` >> simp[]) >>
  simp[GSYM le_overwrite_process_def, le_overwrite_terminates]
QED
