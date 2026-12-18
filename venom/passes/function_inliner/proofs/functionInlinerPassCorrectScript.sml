Theory functionInlinerPassCorrect
Ancestors
  functionInlinerRoundShape functionInlinerRemovalShape
  functionInlinerContract functionInlinerDefs
  functionInlinerSiteInv functionInlinerSiteGuard functionInlinerSiteShape
  functionInlinerScopedBoundary functionInlinerScopedLoop functionInlinerScopedSiteInv
  functionInlinerRestoreContract o2FunctionInlinerContract
  o1PassContract ptrDiscipline unitMemInv lowerDloadDefs unitShapeDefs
  fcgDefs venomExecSemantics venomWf venomState list words functionInlinerPassEntry

Theorem function_inliner_loop_shape:
  !n C walk threshold ist C' P W.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    EVERY wf_function C'.ctx_functions
Proof
  Induct >- simp[function_inliner_loop_def, inliner_shape_ok_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `function_inliner_loop (SUC _) _ _ _ _ = _` mp_tac >>
  simp[function_inliner_loop_def, function_inliner_round_def] >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk`
  >- (strip_tac >> gvs[inliner_shape_ok_def]) >>
  rename1 `select_inline_candidate _ _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions`
  >- (simp[] >> strip_tac >> gvs[inliner_shape_ok_def]) >>
  rename1 `lookup_function _ _ = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >>
  rename1 `inline_candidate _ _ _ _ = (G,st)` >>
  simp[] >> strip_tac >>
  drule_all_then assume_tac select_inline_candidate_not_entry >>
  drule_all_then strip_assume_tac inline_nonentry_candidate_shape >>
  drule_all_then strip_assume_tac remove_function_shape_transport >>
  drule_all_then assume_tac remove_function_reachable_names >>
  rename1 `inline_ptr_ok P writes (reachable_ctx C)` >>
  first_x_assum (drule_then (qspecl_then [`P`, `writes`] mp_tac)) >>
  simp[fmp_free_ctx_def, remove_function_def, EVERY_FILTER_IMP] >> disch_then irule >>
  conj_tac
  >- fs[fmp_free_ctx_def, EVERY_FILTER_IMP] >>
  fs[EVERY_FILTER, EVERY_MEM] >> metis_tac[]
QED

Theorem function_inliner_ctx_guarded_fit_entry:
  !D C vs threshold.
    inliner_stage_inv D C vs /\ inliner_input_guard C /\
    inliner_input_memory_ok C vs /\
    inlined_allocas_fit vs (function_inliner_ctx threshold C) ==>
    ?walk ist.
      function_inliner_ctx threshold C =
        function_inliner_loop (LENGTH C.ctx_functions) C walk threshold ist /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
      inliner_guarded_site_inv D C vs ist /\
      inlined_frames_fit vs (function_inliner_ctx threshold C)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all function_inliner_ctx_loop_entry >>
  disch_then (qspec_then `threshold` strip_assume_tac) >>
  qexistsl_tac [`walk`, `ist`] >>
  simp[inliner_site_inv_guarded] >>
  irule inlined_allocas_fit_frames_fit >> conj_tac
  >- (irule function_inliner_loop_shape >>
      fs[inliner_site_inv_def] >> metis_tac[]) >>
  fs[]
QED

Triviality inliner_ctx_scoped_correct_at:
  o1_run_state_ok vs /\ dead_wf D /\
  inliner_stage_inv_at shape D C vs /\ inliner_input_guard C /\
  inliner_input_memory_ok C vs /\
  inlined_allocas_fit vs (function_inliner_ctx threshold C) /\
  inlined_dallocas_fit vs (function_inliner_ctx threshold C) /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (function_inliner_ctx threshold C) vs ==>
  ctx_sim D C (function_inliner_ctx threshold C) vs vs /\
  (?k. inliner_site_inv_at shape D (function_inliner_ctx threshold C) vs k) /\
  (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
     ?fuel' t. run_context fuel' (function_inliner_ctx threshold C) vs = Abort Revert_abort t /\
               t.vs_returndata = s.vs_returndata)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all function_inliner_ctx_loop_entry_at >>
  disch_then (qspec_then `threshold` (qx_choosel_then [`walk`,`ist`]
    (MAP_EVERY assume_tac o CONJUNCTS))) >>
  drule inliner_site_inv_scoped_at >> disch_then (qx_choose_then `lo` assume_tac) >>
  qpat_assum `function_inliner_ctx _ _ = _` (assume_tac o SYM) >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)
    (BETA_RULE function_inliner_loop_scoped_transport_at) >>
  `inlined_frames_fit vs (function_inliner_ctx threshold C)` by
    (irule inlined_allocas_fit_frames_fit >> conj_tac
     >- (qpat_assum `?k. inliner_scoped_site_inv_at shape lo D _ vs k`
           (qx_choose_then `k` (strip_assume_tac o PURE_REWRITE_RULE
             [inliner_scoped_site_inv_at_def])) >>
         drule_then (ACCEPT_TAC o CONJUNCT1) inliner_shape_context_functions_at) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `_ ==> _ /\ ctx_sim _ _ _ _ _ /\ _` mp_tac >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_x_assum `?k. inliner_scoped_site_inv_at shape lo D _ vs k`
       (qx_choose_then `k` assume_tac) >>
     qexists_tac `k` >> drule_all_then ACCEPT_TAC inliner_scoped_site_inv_full_at) >>
  first_assum ACCEPT_TAC
QED

Theorem function_inliner_pass_correct_at:
  !shape. function_inliner_pass_correct_stmt_at shape
Proof
  gen_tac >>
  PURE_REWRITE_TAC [function_inliner_pass_correct_stmt_at_def, LET_THM] >> BETA_TAC >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (function_inliner_ctx threshold C) vs` by (fs[mem_inv_raw_reachable] >> metis_tac[]) >>
  `mem_inv (\ctx fn i s. s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254)
    (function_inliner_ctx threshold C) vs` by (fs[mem_inv_raw_reachable] >> metis_tac[]) >>
  drule_all_then strip_assume_tac inliner_ctx_scoped_correct_at >>
  conj_tac >- first_assum ACCEPT_TAC >>
  drule_all_then ACCEPT_TAC inliner_site_inv_stage_inv_static_at
QED

Theorem function_inliner_pass_correct:
  function_inliner_pass_correct_stmt
Proof
  ACCEPT_TAC (REWRITE_RULE [function_inliner_pass_correct_stmt_at_o1]
    (Q.SPEC `ShapeO1` function_inliner_pass_correct_at))
QED

Theorem function_inliner_pass_correct_at_o1:
  function_inliner_pass_correct_stmt_at ShapeO1
Proof
  simp[function_inliner_pass_correct_stmt_at_o1, function_inliner_pass_correct]
QED

Theorem function_inliner_revert_payload:
  !D C vs threshold fuel s.
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_stage_inv D C vs /\ inliner_input_guard C /\
    inliner_input_memory_ok C vs /\
    inlined_allocas_fit vs (function_inliner_ctx threshold C) /\
    inlined_dallocas_fit vs (function_inliner_ctx threshold C) /\
    mem_inv (\ctx fn inst t.
      t.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n t.vs_fmp < 2 ** 254))
      (function_inliner_ctx threshold C) vs /\
    run_context fuel C vs = Abort Revert_abort s ==>
    ?fuel' t.
      run_context fuel' (function_inliner_ctx threshold C) vs =
        Abort Revert_abort t /\
      t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (function_inliner_ctx threshold C) vs` by
    (irule mem_inv_mono >> qexists_tac `\ctx fn inst t.
       t.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
       (ctx_has_dalloca ctx ==> w2n t.vs_fmp < 2 ** 254)` >>
     simp[inl_scoped_headroom_at_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
  drule_all_then strip_assume_tac (REWRITE_RULE
    [inliner_stage_inv_at_o1, inliner_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_ctx_scoped_correct_at)) >>
  first_x_assum drule >> simp[]
QED
