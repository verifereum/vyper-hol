Theory functionInlinerSiteReach
Ancestors
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerDefs functionInlinerContract o1PassContract
  o1LowerDloadOccurrence ptrDiscipline contextRawReachable fcgDefs
  venomState list

Theorem inline_site_reach_back:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) ==>
    !lo. ptr_discipline lo C vs ==>
      (!tstk tPG tG ttn tfn ti t.
        frame_reachable vs (C with ctx_functions := fns) tstk tPG tG ttn tfn ti t ==>
        ?stk PG G tn fn inst s n a U B HP H sites dyn clone_ids frames.
          occ_frame_reachable vs C stk PG G tn fn inst s n a U B HP H /\
          (HD frames).if_fn = fn /\ (HD frames).if_state = s /\
          (HD frames).if_owner = a /\ (HD frames).if_occ = H /\
          (HD frames).if_prov = G /\ (HD frames).if_tvar = tn.t_var /\
          inl_R lo D tn sites dyn clone_ids frames t) /\
      (!tfn ti t. raw_reachable vs (C with ctx_functions := fns) tfn ti t ==>
        ?fn inst s tn sites dyn clone_ids frames.
          raw_reachable vs C fn inst s /\
          (HD frames).if_fn = fn /\ (HD frames).if_state = s /\
          inl_R lo D tn sites dyn clone_ids frames t)
Proof
  cheat
QED
