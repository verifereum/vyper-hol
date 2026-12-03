Theory functionInlinerSiteCorrect
Ancestors
  functionInlinerSiteFit functionInlinerSiteDiscipline
  functionInlinerSiteInv functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs venomExecSemantics list

Theorem inline_site_correct:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    ctx_sim D C (C with ctx_functions := fns) vs vs /\
    inliner_site_inv D (C with ctx_functions := fns) vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t.
        run_context fuel' (C with ctx_functions := fns) vs =
          Abort Revert_abort t /\
        t.vs_returndata = s.vs_returndata
Proof
  cheat
QED
