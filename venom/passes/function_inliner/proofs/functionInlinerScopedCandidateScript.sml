Theory functionInlinerScopedCandidate
Ancestors
  o2FunctionInlinerContract
  functionInlinerCandidateFold functionInlinerCandidateMask
  functionInlinerScopedSiteInv functionInlinerScopedBoundary
  functionInlinerResultTransport functionInlinerRestoreContract
  functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs list pair

Overload scoped_fits[local] = ``\vs C.
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs``

Overload inliner_sim[local] = ``\D vs A B.
  ctx_sim D A B vs vs /\
  (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
     ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
               t.vs_returndata = s.vs_returndata)``

Triviality scoped_candidate_site_at:
  o1_run_state_ok vs /\ dead_wf D /\
  inliner_scoped_site_inv_at shape lo D A vs j /\
  MEM callee (reachable_ctx A).ctx_functions /\
  inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) /\
  scoped_fits vs (A with ctx_functions := fs) ==>
  scoped_fits vs A /\ inliner_sim D vs A (A with ctx_functions := fs)
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm)
    (fcg_analyze A).fcg_reachable` by simp[EVERY_MEM, fcg_is_reachable_def] >>
  drule_all_then strip_assume_tac inl_scoped_site_fit_back_at >>
  drule_all_then strip_assume_tac inl_scoped_site_correct_at >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inline_candidate_scoped_transport_at:
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_candidate C (fcg_analyze C) callee ist = (Z,ist') ==>
  inliner_scoped_site_inv_at shape lo D Z vs ist' /\
  (!nm. nm <> callee.fn_name ==>
        (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze Z) nm)) /\
  (scoped_fits vs Z ==> scoped_fits vs C /\ inliner_sim D vs C Z)
Proof
  PURE_REWRITE_TAC [inline_candidate_def, LET_THM] >> pairarg_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `FOLDL _ _ _ = _` (fn fold_eq =>
    qpat_x_assum `(\(a,b). _) _ = _`
      (strip_assume_tac o SIMP_RULE bool_ss [fold_eq, UNCURRY, PAIR_EQ, FST, SND])) >>
  qpat_x_assum `_ = Z` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = ist'` (SUBST_ALL_TAC o SYM) >>
  `!A j. inliner_scoped_site_inv_at shape lo D A vs j ==> inliner_shape_ok_at shape A` by
    simp[inliner_scoped_site_inv_at_def] >>
  `inliner_shape_ok_at shape C` by metis_tac[] >>
  drule_all_then strip_assume_tac inliner_reachable_callee_lookup_at >>
  qpat_assum `dead_wf D`
    (strip_assume_tac o BETA_RULE o MATCH_MP (Q.SPECL [`D`, `vs`] inliner_result_transport_laws_at)) >>
  `!A j id fs k.
    inliner_scoped_site_inv_at shape lo D A vs j /\ MEM callee (reachable_ctx A).ctx_functions /\
    inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) ==>
    inliner_scoped_site_inv_at shape lo D (A with ctx_functions := fs) vs k` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm)
       (fcg_analyze A).fcg_reachable` by simp[EVERY_MEM, fcg_is_reachable_def] >>
     drule_all_then ACCEPT_TAC inl_scoped_site_inv_preserved_at) >>
  `!A j. inliner_scoped_site_inv_at shape lo D A vs j ==>
          scoped_fits vs A ==> scoped_fits vs A /\ inliner_sim D vs A A` by
    (BETA_TAC >> rpt gen_tac >> disch_tac >>
     `inliner_shape_ok_at shape A` by metis_tac[] >> simp[] >> metis_tac[]) >>
  `!A j id fs k F (l:inline_state).
    inliner_scoped_site_inv_at shape lo D A vs j /\ MEM callee (reachable_ctx A).ctx_functions /\
    inline_at_site (fcg_analyze A).fcg_reachable callee id A.ctx_functions j = (fs,k) /\
    (scoped_fits vs F ==>
     scoped_fits vs (A with ctx_functions := fs) /\ inliner_sim D vs (A with ctx_functions := fs) F) ==>
    scoped_fits vs F ==> scoped_fits vs A /\ inliner_sim D vs A F` by
    (BETA_TAC >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> disch_tac >>
     qpat_x_assum `scoped_fits vs _ ==> scoped_fits vs (A with ctx_functions := fs) /\ _`
       (fn th => qpat_assum `scoped_fits vs _`
          (CONJUNCTS_THEN2 (MAP_EVERY assume_tac o CONJUNCTS) assume_tac o MATCH_MP th)) >>
     drule_all_then strip_assume_tac (BETA_RULE scoped_candidate_site_at) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  qpat_assum `FOLDL _ _ _ = _`
    (mp_then (Pat `FOLDL _ _ _ = _`) mp_tac
       (BETA_RULE (Q.INST [`Inv` |-> `\A j. inliner_scoped_site_inv_at shape lo D A vs j`,
         `R` |-> `\A j B k. scoped_fits vs B ==> scoped_fits vs A /\ inliner_sim D vs A B`]
         (SPEC_ALL inliner_snapshot_fold_with_inv_at)))) >>
  disch_then (qspecl_then [`vs`,`shape`,`lo`,`D`] mp_tac) >> BETA_TAC >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[fcg_is_reachable_def]) >>
  PURE_REWRITE_TAC [fcg_is_reachable_def] >> DISCH_THEN ACCEPT_TAC
QED

Theorem inline_candidate_scoped_transport:
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv lo D C vs ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  inline_candidate C (fcg_analyze C) callee ist = (Z,ist') ==>
  inliner_scoped_site_inv lo D Z vs ist' /\
  (!nm. nm <> callee.fn_name ==>
        (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze Z) nm)) /\
  (scoped_fits vs Z ==> scoped_fits vs C /\ inliner_sim D vs C Z)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inline_candidate_scoped_transport_at))
QED
