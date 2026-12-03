Theory functionInlinerPassCorrect
Ancestors
  functionInlinerRound functionInlinerContract functionInlinerDefs
  o1PassContract ptrDiscipline venomExecSemantics venomState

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
