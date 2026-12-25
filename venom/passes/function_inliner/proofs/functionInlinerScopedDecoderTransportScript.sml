Theory functionInlinerScopedDecoderTransport
Ancestors
  functionInlinerScopedBoundary functionInlinerRestoreDiscipline
  functionInlinerDefs functionInlinerContract fcgDefs o1PassContract ptrDiscipline

Theorem inl_scoped_site_decode_windows_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok f b a m k r) ==>
  !f b a m k r.
    MEM f (functionInlinerContract$reachable_ctx (C with ctx_functions := fns)).ctx_functions ==>
    extend_decode_window_ok f b a m k r
Proof
  cheat
QED

Theorem inl_scoped_round_decode_windows_at:
  function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  (!f b a m k r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok f b a m k r) ==>
  !f b a m k r. MEM f (functionInlinerContract$reachable_ctx C').ctx_functions ==>
    extend_decode_window_ok f b a m k r
Proof
  cheat
QED
