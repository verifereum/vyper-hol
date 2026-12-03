Theory functionInlinerSiteFit
Ancestors
  functionInlinerSiteReach functionInlinerSiteRun functionInlinerSiteShape
  functionInlinerSiteInv functionInlinerSiteGuard
  functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs list

Theorem inline_site_fit_back:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C
Proof
  cheat
QED
