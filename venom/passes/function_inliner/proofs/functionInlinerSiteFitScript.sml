Theory functionInlinerSiteFit
Ancestors
  functionInlinerSiteFitPrefix functionInlinerSiteFitOrdinaryNext
  functionInlinerSiteFitHistoryRet functionInlinerSiteFitHistory
  functionInlinerSiteRun functionInlinerSiteShape
  functionInlinerSiteInv functionInlinerSiteGuard
  functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs list words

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
  rpt gen_tac >> strip_tac >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist /\
   ?lo. inliner_guarded_access lo C vs` by
    (fs[inliner_guarded_site_inv_def] >> metis_tac[]) >>
  drule_all inl_site_layout >> strip_tac
  >- gvs[] >>
  drule inline_at_site_has_dalloca >> strip_tac >>
  `!ef ei es. raw_reachable vs C ef ei es ==>
     inliner_allocation_fits vs C ei es /\ vs.vs_alloca_next < dimword (:256) /\
     (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (rpt gen_tac >> disch_tac >> irule inl_fit_raw_prefix_from_edges >>
     simp[] >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`C with ctx_functions := fns`, `D`, `site_id`, `ist`, `ist'`, `lo`, `site`] >>
     simp[] >> conj_tac
     >- (rpt gen_tac >> strip_tac >> drule_all inl_fit_live_history_ret >> simp[]) >>
     rpt gen_tac >> strip_tac >> irule inl_fit_live_history_ordinary_next >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `!ef ei es. raw_reachable _ _ _ _ _ ==> _`
    (assume_tac o REWRITE_RULE [inliner_allocation_fits_def]) >>
  simp[inlined_frames_fit_def, inlined_dallocas_fit_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED
