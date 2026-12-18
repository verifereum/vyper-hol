Theory functionInlinerScopedRemoval
Ancestors
  o2FunctionInlinerContract
  functionInlinerRemovalShape functionInlinerRemovalAgree
  functionInlinerScopedBoundary functionInlinerScopedRoom
  functionInlinerSiteGuard functionInlinerSiteInv functionInlinerRestoreContract
  functionInlinerContract functionInlinerDefs functionInlinerPtrCheck
  functionInlinerSiteStep functionInlinerSiteRun
  fcgReachableContext o1PassContract ptrDiscipline ptrDisciplineAgree
  ctxLookupAgree unitMemInv lowerDloadDefs list

Triviality scoped_checked_removal_back:
  ctx_agree R C E /\ E.ctx_entry = C.ctx_entry /\
  (!entry. C.ctx_entry = SOME entry ==> R entry) /\
  (ctx_has_dalloca E <=> ctx_has_dalloca C) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs E stk PG G tn fn i s ==>
  inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
  (!fuel. active_inst fn i s ==> step_inst fuel E i s = step_inst fuel C i s)
Proof
  strip_tac >>
  `!i s. inliner_allocation_fits vs E i s <=> inliner_allocation_fits vs C i s` by
    simp[inliner_allocation_fits_def] >>
  `!fn i s.
      inl_scoped_headroom_at (inl_restore_interior_at fn s) E fn i s <=>
      inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    simp[inl_scoped_headroom_at_def] >>
  fs[inl_scoped_checked_reachable_def] >>
  drule_all frame_reachable_while_ctx_agree_back >> simp[]
QED

Theorem remove_function_scoped_inv_at:
  inliner_scoped_site_inv_at shape lo D C vs ist /\
  ~fcg_is_reachable (fcg_analyze C) name /\
  (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
  inliner_scoped_site_inv_at shape lo D (remove_function name C) vs ist /\
  (!fuel. run_context fuel (remove_function name C) vs = run_context fuel C vs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inliner_scoped_site_inv_at shape _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  drule_all_then strip_assume_tac remove_function_shape_transport_at >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  qabbrev_tac `E = remove_function name C` >>
  `E.ctx_entry = C.ctx_entry /\ E.ctx_global_reserved = C.ctx_global_reserved` by
    simp[Abbr `E`, remove_function_def] >>
  `ctx_has_dalloca E <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `!fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) E fn i s <=>
            inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    simp[inl_scoped_headroom_at_def] >>
  `!stk PG G tn fn i s.
    inl_scoped_checked_reachable inl_restore_interior_at vs E stk PG G tn fn i s ==>
    inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
    (!fuel. active_inst fn i s ==> step_inst fuel E i s = step_inst fuel C i s)` by
    (rpt gen_tac >> disch_tac >> drule_all_then ACCEPT_TAC scoped_checked_removal_back) >>
  reverse conj_tac
  >- (gen_tac >> sym_tac >> irule run_context_ctx_agree >> metis_tac[]) >>
  PURE_REWRITE_TAC [inliner_scoped_site_inv_at_def] >> BETA_TAC >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[]
  >- simp[Abbr `E`, remove_function_def, EVERY_FILTER_IMP]
  >- fs[fmp_free_ctx_def, Abbr `E`, remove_function_def, EVERY_FILTER_IMP]
  >- fs[fixed_region_reserved_def]
  >- (qexistsl_tac [`P`,`writes`] >>
      simp[] >> simp[Abbr `E`, remove_function_def, EVERY_FILTER_IMP])
  >- simp[]
  >- simp[]
  >- (first_assum irule >> first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `!stk PG G tn fn i s. inl_scoped_checked_reachable _ _ E _ _ _ _ _ _ _ ==> _`
        (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
      `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (qpat_assum `!fn i s. inl_scoped_headroom_at _ E fn i s <=> _`
      (irule o iffLR o Q.SPECL [`fn`,`i`,`s`]) >> first_assum ACCEPT_TAC) >>
      qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _`
        (drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!stk PG G tn fn i s. inl_scoped_checked_reachable _ _ E _ _ _ _ _ _ _ ==> _`
    (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (qpat_assum `!fn i s. inl_scoped_headroom_at _ E fn i s <=> _`
      (irule o iffLR o Q.SPECL [`fn`,`i`,`s`]) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!stk PG G tn fn i s. _ ==> dload_offset_ok C fn i s /\ _`
    (drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  conj_tac >- (PURE_REWRITE_TAC [dload_offset_ok_def] >>
    first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [dload_offset_ok_def])) >>
  first_assum ACCEPT_TAC
QED

Theorem remove_function_scoped_inv:
  inliner_scoped_site_inv lo D C vs ist /\
  ~fcg_is_reachable (fcg_analyze C) name /\
  (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
  inliner_scoped_site_inv lo D (remove_function name C) vs ist /\
  (!fuel. run_context fuel (remove_function name C) vs = run_context fuel C vs)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] remove_function_scoped_inv_at))
QED

Theorem remove_function_scoped_fits:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name /\
  (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
  (inlined_frames_fit vs (remove_function name C) <=> inlined_frames_fit vs C) /\
  (inlined_dallocas_fit vs (remove_function name C) <=> inlined_dallocas_fit vs C) /\
  (mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
      (remove_function name C) vs <=>
   mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `!fn i s. raw_reachable vs (remove_function name C) fn i s <=> raw_reachable vs C fn i s` by
    metis_tac[raw_reachable_ctx_agree, ctx_agree_sym] >>
  conj_tac >- simp[inlined_frames_fit_def] >>
  conj_tac >- simp[inlined_dallocas_fit_def] >>
  eq_tac >> disch_tac >> irule mem_inv_ctx_agree
  >- (qexistsl_tac [`R`,`remove_function name C`] >>
      fs[inl_scoped_headroom_at_def, ctx_agree_sym]) >>
  qexistsl_tac [`R`,`C`] >> fs[inl_scoped_headroom_at_def]
QED
