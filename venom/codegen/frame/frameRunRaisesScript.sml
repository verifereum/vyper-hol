Theory frameRunRaises
Ancestors
  frameGas frameOutcome frameRootReach frameRootTerminal
  vfmExecution vfmExecutionProp vfmContext vfmAccountFrame relation

Theorem run_call_root_exception_raises:
  wf_state es /\ LENGTH es.contexts = 1 /\
  ~vfm_abort (SOME exc) /\ run_call es = SOME (INR (SOME exc),es') ==>
  frame_raises es exc
Proof
  strip_tac >>
  drule_all root_run_nonabort_terminal_source >> strip_tac >>
  `?c rb. s.contexts = [(c,rb)]` by
    (Cases_on `s.contexts` >> gvs[] >> Cases_on `h` >> simp[]) >>
  drule_all root_step_exception_raises >> strip_tac >>
  `es.contexts <> []` by (Cases_on `es.contexts` >> gvs[]) >>
  `run_frame es = run_frame s` by
    (irule run_frame_prefix >> gvs[run_call_reaches_def, arithmeticTheory.GREATER_EQ]) >>
  gvs[frame_raises_def]
QED

Theorem run_call_frame_outcome_raises:
  wf_state es /\ ~vfm_abort (SOME exc) /\
  run_call es = SOME (r,es') /\ frame_outcome es r es' (SOME exc) out lgs ==>
  frame_raises es exc
Proof
  rw[frame_outcome_def] >> Cases_on `rest` >> gvs[frame_raises_def] >>
  `LENGTH es.contexts = 1` by simp[] >>
  drule_all run_call_root_exception_raises >> simp[frame_raises_def]
QED

Theorem add_frame_gas_length:
  LENGTH (add_frame_gas g es).contexts = LENGTH es.contexts
Proof
  Cases_on `es.contexts` >> simp[add_frame_gas_def] >>
  Cases_on `h` >> simp[add_frame_gas_def]
QED
