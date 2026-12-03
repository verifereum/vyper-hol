Theory functionInlinerPassCorrect
Ancestors
  functionInlinerRound functionInlinerContract functionInlinerDefs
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
  cheat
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
