Theory functionInlinerSiteCorrect
Ancestors
  functionInlinerSiteDiscipline functionInlinerSiteShape
  functionInlinerSiteInv functionInlinerContract functionInlinerDefs
  o1PassContract fcgDefs venomExecSemantics
  functionInlinerSiteReplayTerminalCut functionInlinerSiteRun functionInlinerSiteGuard
  contextCodegenRel passSimulationDefs unitTransformDefs stateEquiv

Theorem inline_site_correct:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) /\
    inliner_headroom_ok vs (C with ctx_functions := fns) ==>
    ctx_sim D C (C with ctx_functions := fns) vs vs /\
    inliner_site_inv D (C with ctx_functions := fns) vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t.
        run_context fuel' (C with ctx_functions := fns) vs =
          Abort Revert_abort t /\
        t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_guarded_site_inv D C vs ist` by metis_tac[inliner_site_inv_guarded] >>
  `inliner_site_inv D (C with ctx_functions := fns) vs ist'` by
    (drule_all inline_site_guarded_inv >> strip_tac >>
     irule inliner_guarded_site_inv_full >> simp[]) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `!fuel. terminates (run_context fuel C vs) ==>
     inl_target_result D (C with ctx_functions := fns) vs (run_context fuel C vs)` by
    (gen_tac >> disch_tac >> drule_all inl_site_layout >> strip_tac
     >- (gvs[inl_target_result_def] >> qexists_tac `fuel` >> conj_tac
         >- (`(?post. run_context fuel C vs = Halt post) \/
               (?tag post. run_context fuel C vs = Abort tag post)` by
               (irule inl_context_result_cases >> simp[] >>
                qexistsl_tac [`C`,`fuel`,`vs`] >> simp[]) >>
             irule unit_result_rel_dead_result_rel >>
             simp[unit_result_rel_def, observable_equiv_def]) >>
         metis_tac[]) >>
     drule inline_at_site_has_dalloca >> strip_tac >>
     irule inl_fit_splice_result >> simp[] >>
     qexistsl_tac [`C`,`fuel`,`site_id`,`ist`,`ist'`,`site`] >> simp[]) >>
  simp[ctx_sim_def] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp[inl_target_result_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[terminates_def, inl_target_result_def] >> metis_tac[]
QED
