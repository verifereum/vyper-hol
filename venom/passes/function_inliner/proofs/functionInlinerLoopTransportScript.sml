Theory functionInlinerLoopTransport
Ancestors
  functionInlinerRound functionInlinerDefs functionInlinerSiteGuard
  functionInlinerSiteInv o1PassContract ptrDiscipline fcgDefs list pair

Theorem function_inliner_loop_guarded_transport:
  !D vs threshold R.
    o1_run_state_ok vs /\ dead_wf D /\
    (!A j. inliner_guarded_site_inv D A vs j ==> R A A) /\
    (!A B F. R A B /\ R B F ==> R A F) /\
    (!A walk j B next k.
       function_inliner_round A walk threshold j = SOME (B,next,k) /\
       EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) walk /\
       inliner_guarded_site_inv D A vs j /\
       inlined_frames_fit vs B /\ inlined_dallocas_fit vs B ==>
       inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ R A B) ==>
    !n C walk ist F.
      function_inliner_loop n C walk threshold ist = F /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
      inliner_guarded_site_inv D C vs ist /\
      inlined_frames_fit vs F /\ inlined_dallocas_fit vs F ==>
      inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ R C F /\
      (?k. inliner_site_inv D F vs k)
Proof
  rpt gen_tac >> strip_tac >>
  `!A j. inliner_guarded_site_inv D A vs j /\
         inlined_frames_fit vs A /\ inlined_dallocas_fit vs A ==>
         R A A /\ (?k. inliner_site_inv D A vs k)` by
    metis_tac[inliner_guarded_site_inv_full] >>
  Induct_on `n`
  >- (simp[function_inliner_loop_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `function_inliner_round C walk threshold ist`
  >- (simp[function_inliner_loop_def] >> metis_tac[]) >>
  PairCases_on `x` >>
  rename1 `function_inliner_round C walk threshold ist = SOME (B,next,k)` >>
  simp[function_inliner_loop_def] >> strip_tac >>
  drule_all function_inliner_round_guarded_inv >> strip_tac >>
  qpat_assum `!A w j Z. function_inliner_loop _ A w _ j = Z /\ _ ==> _`
    drule_all >> strip_tac >>
  qpat_assum `!A w j B w' k. function_inliner_round A w _ j = _ /\ _ ==> _`
    drule_all >> strip_tac >>
  metis_tac[]
QED
