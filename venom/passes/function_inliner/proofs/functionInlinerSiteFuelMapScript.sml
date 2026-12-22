Theory functionInlinerSiteFuelMap
Ancestors frameJointTrace frameJointTraceBound functionInlinerSiteRun
  o2FunctionInlinerContract venomExecSemantics passSimulationDefs venomWf
  ctorDeployRunBounded[qualified,ignore_grammar] list While arithmetic

Definition inline_site_fuel_def:
  inline_site_fuel C n =
    LEAST b. n <= b /\
      !vs q0 es qs q.
        terminates (run_context n C vs) /\
        joint_trace vs C q0 es qs q ==> LENGTH es < b
End

Theorem inline_site_fuel_spec_at:
  inliner_shape_ok_at shape C ==>
  n <= inline_site_fuel C n /\
  !vs q0 es qs q.
    terminates (run_context n C vs) /\ joint_trace vs C q0 es qs q ==>
    LENGTH es < inline_site_fuel C n
Proof
  strip_tac >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  `EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions` by
    fs[EVERY_MEM, wf_function_def] >>
  qspecl_then [`<|cu_context := C; cu_data_segment := []|>`, `n`]
    mp_tac joint_trace_length_bound >>
  simp[] >> disch_then (qx_choose_then `bound` assume_tac) >>
  mp_tac (Q.SPECL [
    `\b. n <= b /\ !vs q0 es qs q.
      terminates (run_context n C vs) /\ joint_trace vs C q0 es qs q ==>
      LENGTH es < b`,
    `MAX n (SUC bound)`] LEAST_INTRO) >>
  simp[inline_site_fuel_def] >>
  disch_then irule >>
  rpt strip_tac >> disj2_tac >>
  `LENGTH es <= bound` by metis_tac[] >> decide_tac
QED

Theorem inline_site_fuel_unchanged_at:
  inliner_shape_ok_at shape C /\ terminates (run_context fuel C vs) ==>
  run_context (inline_site_fuel C fuel) C vs = run_context fuel C vs
Proof
  strip_tac >> irule ctorDeployRunBoundedTheory.run_context_terminates_mono >>
  simp[] >> metis_tac[inline_site_fuel_spec_at]
QED
