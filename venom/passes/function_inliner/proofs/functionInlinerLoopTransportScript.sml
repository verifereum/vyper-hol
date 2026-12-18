Theory functionInlinerLoopTransport
Ancestors
  functionInlinerRound functionInlinerDefs functionInlinerSiteGuard
  functionInlinerSiteInv functionInlinerResultTransport o1PassContract ptrDiscipline fcgDefs list pair

Theorem function_inliner_loop_guarded_transport:
  !D vs threshold R.
    o1_run_state_ok vs /\ dead_wf D /\
    (!A j. inliner_guarded_site_inv D A vs j ==> R A A) /\
    (!A B F. R A B /\ R B F ==> R A F) /\
    (!A walk j B next k.
       function_inliner_round A walk threshold j = SOME (B,next,k) /\
       EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm) walk /\
       inliner_guarded_site_inv D A vs j /\
       inlined_frames_fit vs B /\ inlined_dallocas_fit vs B /\ inliner_headroom_ok vs B ==>
       inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ inliner_headroom_ok vs A /\ R A B) ==>
    !n C walk ist F.
      function_inliner_loop n C walk threshold ist = F /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
      inliner_guarded_site_inv D C vs ist /\
      inlined_frames_fit vs F /\ inlined_dallocas_fit vs F /\ inliner_headroom_ok vs F ==>
      inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\ R C F /\
      (?k. inliner_site_inv D F vs k)
Proof
  rpt gen_tac >> strip_tac >>
  `!A j. inliner_guarded_site_inv D A vs j /\
         inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\ inliner_headroom_ok vs A ==>
         R A A /\ (?k. inliner_site_inv D A vs k)` by
    metis_tac[inliner_guarded_site_inv_full] >>
  Induct_on `n`
  >- (simp[CONJUNCT1 function_inliner_loop_def] >> metis_tac[]) >>
  rpt gen_tac >> Cases_on `function_inliner_round C walk threshold ist`
  >- (`function_inliner_loop (SUC n) C walk threshold ist = C` by
        simp[Once function_inliner_loop_def] >>
      qpat_assum `function_inliner_loop (SUC n) C _ _ _ = C`
        (fn th => PURE_REWRITE_TAC [th]) >>
      strip_tac >>
      qpat_x_assum `C = (_:venom_context)` (SUBST_ALL_TAC o SYM) >>
      qpat_assum `!A j. inliner_guarded_site_inv _ A _ j /\ _ ==> _`
        drule_all >> strip_tac >> metis_tac[]) >>
  PairCases_on `x` >>
  rename1 `function_inliner_round C walk threshold ist = SOME (B,next,k)` >>
  `function_inliner_loop (SUC n) C walk threshold ist =
    function_inliner_loop n B next threshold k` by
    simp[Once function_inliner_loop_def] >>
  qpat_assum `function_inliner_loop (SUC n) C _ _ _ = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  strip_tac >>
  drule_all function_inliner_round_guarded_inv >> strip_tac >>
  qpat_assum `!A w j Z. function_inliner_loop _ A w _ j = Z /\ _ ==> _`
    drule_all >> strip_tac >>
  qpat_assum `!A w j B w' k. function_inliner_round A w _ j = _ /\ _ ==> _`
    drule_all >> strip_tac >>
  metis_tac[]
QED

Theorem function_inliner_loop_correct:
  !n D C vs walk threshold ist C'.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
    ctx_sim D C C' vs vs /\ (?ist'. inliner_site_inv D C' vs ist') /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> strip_tac >>
  drule inliner_result_transport_laws >>
  disch_then (qspec_then `vs` mp_tac) >> simp[LET_THM] >> strip_tac >>
  qspecl_then [`D`, `vs`, `threshold`,
    `\A B. ctx_sim D A B vs vs /\
      (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
        ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
                  t.vs_returndata = s.vs_returndata)`]
    mp_tac function_inliner_loop_guarded_transport >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- metis_tac[inliner_guarded_site_inv_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     drule_all function_inliner_round_correct >> strip_tac >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then [`n`, `C`, `walk`, `ist`, `C'`] mp_tac) >>
  simp[] >> metis_tac[]
QED
