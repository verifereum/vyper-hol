Theory functionInlinerSiteDiscipline
Ancestors
  functionInlinerSiteReach functionInlinerSiteInv functionInlinerSitePtr
  functionInlinerSiteGuard
  functionInlinerDefs functionInlinerContract o1PassContract ptrDiscipline
  unitMemInv lowerDloadDefs fcgDefs list

Theorem inline_site_guarded_inv:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D (C with ctx_functions := fns) vs ist'
Proof
  cheat
QED

Theorem inline_site_guarded_access:
  !D C vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs ==>
    inliner_guarded_access lo (C with ctx_functions := fns) vs
Proof
  cheat
QED

Theorem inline_site_fixed_region_reserved:
  !lo C fns.
    fixed_region_reserved lo C ==>
    fixed_region_reserved lo (C with ctx_functions := fns)
Proof
  simp[fixed_region_reserved_def]
QED
