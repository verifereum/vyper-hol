Theory algebraicOptMainEntryProofs
Ancestors
  algebraicOptMainPhiProofs algebraicOptMainLayoutProofs algebraicOptTraceProofs
  algebraicOptMainResidualProofs analysisSimProofsBase venomExecSemantics venomState venomWf
  list

Theorem ao_eval_phis_initial_prefix:
  s.vs_prev_bb = NONE /\ eval_phis s insts = OK p ==>
  phi_prefix_length insts = 0
Proof
  Cases_on `insts` >> simp[phi_prefix_length_def, eval_phis_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[phi_prefix_length_def, eval_phis_def] >>
  strip_tac >> gvs[eval_one_phi_def, AllCaseEqs()]
QED
