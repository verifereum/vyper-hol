Theory functionInlinerPassCorrect
Ancestors
  functionInlinerRound functionInlinerRemovalShape
  functionInlinerContract functionInlinerDefs
  functionInlinerSiteInv functionInlinerSiteGuard
  functionInlinerLoopTransport functionInlinerResultTransport
  o1PassContract ptrDiscipline unitMemInv lowerDloadDefs unitShapeDefs
  fcgDefs venomExecSemantics venomWf venomState list words functionInlinerPassEntry

Theorem function_inliner_loop_shape:
  !n C walk threshold ist C' P W.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> SETFMP) (fn_insts fn))
      (reachable_ctx C).ctx_functions /\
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
  simp[] >> disch_then irule >>
  conj_tac
  >- simp[remove_function_def, EVERY_FILTER_IMP] >>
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

val inliner_pass_loop_tac =
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac inliner_headroom_ok_from_mem_inv >>
  drule_all function_inliner_ctx_guarded_fit_entry >> strip_tac >>
  qpat_x_assum `function_inliner_ctx _ _ = _` (assume_tac o SYM) >>
  drule_all function_inliner_loop_correct >> strip_tac;

Theorem function_inliner_pass_correct:
  function_inliner_pass_correct_stmt
Proof
  PURE_REWRITE_TAC [function_inliner_pass_correct_stmt_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  inliner_pass_loop_tac >>
  simp[] >> irule inliner_site_inv_stage_inv >> simp[] >> metis_tac[]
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
  inliner_pass_loop_tac >>
  first_x_assum drule >> simp[]
QED
