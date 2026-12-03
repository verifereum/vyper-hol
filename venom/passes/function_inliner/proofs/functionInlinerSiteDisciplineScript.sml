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

Theorem inline_site_ptr_discipline:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    !lo. ptr_discipline lo C vs /\ fixed_region_reserved lo C /\
         inliner_uncut_rfp_checked lo C vs ==>
      ptr_discipline lo (C with ctx_functions := fns) vs
Proof
  cheat
QED

Theorem inline_site_taint_within:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    taint_within D (C with ctx_functions := fns) vs
Proof
  cheat
QED

Theorem inline_site_raw_mem_ok:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    mem_inv raw_mem_ok (C with ctx_functions := fns) vs
Proof
  cheat
QED

Theorem inline_site_dload_offset_ok:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    mem_inv dload_offset_ok (C with ctx_functions := fns) vs
Proof
  cheat
QED

Theorem inline_site_uncut_rfp_checked:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    !lo. ptr_discipline lo C vs /\ fixed_region_reserved lo C /\
         inliner_uncut_rfp_checked lo C vs ==>
      inliner_uncut_rfp_checked lo (C with ctx_functions := fns) vs
Proof
  cheat
QED
