Theory contextRawReachableLabels
Ancestors
  contextRawReachable contextCodegenRel venomExecProps venomExecSemantics

Theorem raw_reachable_labels:
  !vs C fn inst s. raw_reachable vs C fn inst s ==> s.vs_labels = vs.vs_labels
Proof
  ho_match_mp_tac raw_reachable_ind >>
  rw[contextCodegenRelTheory.enters_block_def, setup_callee_def] >>
  imp_res_tac venomExecPropsTheory.eval_phis_preserves_labels >>
  imp_res_tac venomExecPropsTheory.step_inst_preserves_labels_always >>
  gvs[setup_callee_def, AllCaseEqs()]
QED
