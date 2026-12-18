Theory frameGasExternalBaseErrors
Ancestors
  gasOracleReplay venomExecSemantics venomState

(* Only the output-arity check in the external helpers can return Error.
   The call outcome is irrelevant to this check. *)
Theorem exec_ext_call_error_iff[local]:
  exec_ext_call i s g a v ao az ro rz st = Error e <=>
  ~(?out. i.inst_outputs = [out]) /\ "ext_call requires single output" = e
Proof
  namedCases_on `i.inst_outputs` ["", "out rest"] >>
  simp[exec_ext_call_def, pairTheory.ELIM_UNCURRY, AllCaseEqs(), Excl "consume_call_outcome_eq"] >>
  Cases_on `rest` >>
  simp[exec_ext_call_def, pairTheory.ELIM_UNCURRY, AllCaseEqs(), Excl "consume_call_outcome_eq"]
QED

Theorem exec_delegatecall_error_iff[local]:
  exec_delegatecall i s g a ao az ro rz = Error e <=>
  ~(?out. i.inst_outputs = [out]) /\ "delegatecall requires single output" = e
Proof
  namedCases_on `i.inst_outputs` ["", "out rest"] >>
  simp[exec_delegatecall_def, pairTheory.ELIM_UNCURRY, AllCaseEqs(), Excl "consume_call_outcome_eq"] >>
  Cases_on `rest` >>
  simp[exec_delegatecall_def, pairTheory.ELIM_UNCURRY, AllCaseEqs(), Excl "consume_call_outcome_eq"]
QED

Theorem exec_create_error_iff[local]:
  exec_create i s v off sz salt = Error e <=>
  ~(?out. i.inst_outputs = [out]) /\ "create requires single output" = e
Proof
  namedCases_on `i.inst_outputs` ["", "out rest"] >>
  simp[exec_create_def, pairTheory.ELIM_UNCURRY, AllCaseEqs()] >>
  Cases_on `rest` >> simp[exec_create_def, pairTheory.ELIM_UNCURRY, AllCaseEqs()]
QED

Theorem gas_base_external_error_replay:
  MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst_base i s = Error e ==>
  step_inst_base i (s with vs_gas_readings := zs) = Error e
Proof
  simp[listTheory.MEM, GSYM AND_IMP_INTRO] >> strip_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs(), exec_ext_call_error_iff,
       exec_delegatecall_error_iff, exec_create_error_iff]
QED
