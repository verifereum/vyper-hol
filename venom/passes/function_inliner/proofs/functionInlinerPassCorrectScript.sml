Theory functionInlinerPassCorrect
Ancestors
  functionInlinerRound functionInlinerRemovalShape
  functionInlinerContract functionInlinerDefs
  functionInlinerSiteInv functionInlinerSiteGuard
  o1PassContract ptrDiscipline unitShapeDefs
  fcgDefs venomExecSemantics venomWf venomState list

Theorem function_inliner_loop_shape:
  !n C walk threshold ist C' P W.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\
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

Theorem function_inliner_loop_correct:
  !n D C vs walk threshold ist C'.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    ctx_sim D C C' vs vs /\ (?ist'. inliner_site_inv D C' vs ist') /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  cheat
QED

Theorem function_inliner_pass_correct:
  function_inliner_pass_correct_stmt
Proof
  cheat
QED

Theorem function_inliner_revert_payload:
  !D C vs threshold fuel s.
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_stage_inv D C vs /\ inliner_input_guard C /\
    inlined_allocas_fit vs (function_inliner_ctx threshold C) /\
    inlined_dallocas_fit vs (function_inliner_ctx threshold C) /\
    run_context fuel C vs = Abort Revert_abort s ==>
    ?fuel' t.
      run_context fuel' (function_inliner_ctx threshold C) vs =
        Abort Revert_abort t /\
      t.vs_returndata = s.vs_returndata
Proof
  cheat
QED
