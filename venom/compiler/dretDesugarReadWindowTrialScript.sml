Theory dretDesugarReadWindowTrial
Ancestors
  dretDesugarDefs decodeAbortDefs venomInst

Theorem dret_desugar_function_read_window_anchored:
  no_dret f /\ dret_desugar_function target supply f = SOME (f',supply') /\
  lookup_block lbl f.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m ==>
  lookup_block lbl f'.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m
Proof
  rw[dret_desugar_function_def] >> first_assum ACCEPT_TAC
QED
