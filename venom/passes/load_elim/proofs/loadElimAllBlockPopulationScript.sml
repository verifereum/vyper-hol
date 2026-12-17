Theory loadElimAllBlockPopulation
Ancestors
  loadElimDefs loadElimSolverProvenance loadElimOverwriteProofs
  loadElimTransferProvenance dfAnalyzeDefs venomWf list finite_map

Theorem le_analyze_all_block_prefix:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions ==>
  df_at NONE (load_analyze ctx fn) lbl n =
  FOLDL (λa i. load_transfer ctx i a)
    (SOME (le_input_map fn (load_analyze ctx fn) lbl))
    (TAKE n bb.bb_instructions)
Proof
  metis_tac[le_analyze_prefix_fold, le_analyze_entry_join]
QED

Theorem le_analyze_all_block_multivalue_origin:
  wf_function fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME ops /\
  1 < LENGTH ops ==>
  FLOOKUP (le_input_map fn (load_analyze ctx fn) lbl) k = SOME ops
Proof
  strip_tac >> drule_all le_analyze_all_block_prefix >>
  disch_then (qspec_then `ctx` SUBST_ALL_TAC) >>
  mp_tac (Q.SPECL [`TAKE n bb.bb_instructions`,
    `SOME (le_input_map fn (load_analyze ctx fn) lbl)`]
    (Q.INST [`vs` |-> `ops`] le_transfer_fold_multivalue_origin)) >>
  gvs[unwrap_load_lattice_def]
QED
