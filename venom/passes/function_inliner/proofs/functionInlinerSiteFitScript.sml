Theory functionInlinerSiteFit
Ancestors
  functionInlinerSiteFitPrefix
  functionInlinerSiteRun functionInlinerSiteShape
  functionInlinerSiteInv functionInlinerSiteGuard
  functionInlinerContract functionInlinerDefs
  unitMemInv o1PassContract ptrDiscipline fcgDefs list words

Theorem inline_site_fit_back:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) /\
    inliner_headroom_ok vs (C with ctx_functions := fns) ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C
Proof
  rpt gen_tac >> strip_tac >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist /\
   (?name fn lbl. C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
                  fn_entry_label fn = SOME lbl) /\
   (?lo. inliner_guarded_access lo C vs)` by
    (fs[inliner_guarded_site_inv_def] >> metis_tac[]) >>
  drule_all inl_site_layout >> strip_tac
  >- gvs[] >>
  drule inline_at_site_has_dalloca >> strip_tac >>
  `!ef ei es. raw_reachable vs C ef ei es ==>
     inliner_allocation_fits vs C ei es /\ inliner_headroom_at C es /\
     vs.vs_alloca_next < dimword (:256) /\
     (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (rpt gen_tac >> disch_tac >> irule inl_fit_raw_prefix >>
     simp[] >> conj_tac >- (qexists_tac `lo` >> simp[]) >>
     conj_tac >- (qexists_tac `ef` >> simp[]) >>
     qexistsl_tac [`C with ctx_functions := fns`, `D`, `site_id`, `ist`, `ist'`, `site`] >>
     simp[]) >>
  qpat_x_assum `!ef ei es. raw_reachable _ _ _ _ _ ==> _`
    (assume_tac o REWRITE_RULE [inliner_allocation_fits_def]) >>
  simp[inlined_frames_fit_def, inlined_dallocas_fit_def,
       inliner_headroom_ok_def, mem_inv_raw_reachable] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED
