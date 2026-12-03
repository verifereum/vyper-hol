Theory functionInlinerRound
Ancestors
  functionInlinerSiteCorrect functionInlinerSiteFit functionInlinerSiteInv
  functionInlinerSiteGuard
  functionInlinerContract functionInlinerDefs o1PassContract
  ptrDiscipline unitShapeDefs fcgDefs venomExecSemantics venomWf venomState list

Theorem inline_candidate_shape:
  !C walk threshold ist name callee C' ist' P W.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok C' /\ ctx_wf C' /\
    ~fcg_is_reachable (fcg_analyze C') name
Proof
  cheat
QED

Theorem inline_candidate_guarded_inv:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D C' vs ist'
Proof
  cheat
QED

Theorem inline_candidate_fits_back:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C
Proof
  cheat
QED

Theorem inline_candidate_correct:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  cheat
QED

Theorem remove_function_fits:
  !C vs name.
    ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    (inlined_dallocas_fit vs (remove_function name C) <=> inlined_dallocas_fit vs C) /\
    ((ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
     (inlined_frames_fit vs (remove_function name C) <=> inlined_frames_fit vs C))
Proof
  cheat
QED

Theorem remove_function_guarded_inv:
  !D C vs ist name.
    inliner_guarded_site_inv D C vs ist /\
    ~fcg_is_reachable (fcg_analyze C) name /\
    (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
    inliner_guarded_site_inv D (remove_function name C) vs ist
Proof
  cheat
QED

Theorem remove_function_correct:
  !D C vs ist name.
    inliner_site_inv D C vs ist /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    inliner_site_inv D (remove_function name C) vs ist /\
    (!fuel. run_context fuel (remove_function name C) vs = run_context fuel C vs)
Proof
  cheat
QED

Theorem function_inliner_round_has_dalloca:
  !C walk threshold ist name callee C' ist'.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok C /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    ctx_has_dalloca C' ==>
    ctx_has_dalloca (remove_function name C')
Proof
  cheat
QED

Theorem function_inliner_round_correct:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  cheat
QED

Theorem function_inliner_round_guarded_inv:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inliner_guarded_site_inv D C' vs ist'
Proof
  cheat
QED

Theorem function_inliner_round_fits_back:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C
Proof
  cheat
QED
