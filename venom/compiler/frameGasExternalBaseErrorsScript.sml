Theory frameGasExternalBaseErrors
Ancestors
  gasOracleReplay venomExecSemantics venomState
  readonlyInvokeCopyFwdStepsExternalErrors[qualified,ignore_grammar]

Theorem gas_base_external_error_replay:
  MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst_base i s = Error e ==>
  step_inst_base i (s with vs_gas_readings := zs) = Error e
Proof
  simp[listTheory.MEM, GSYM AND_IMP_INTRO] >> strip_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs(),
       readonlyInvokeCopyFwdStepsExternalErrorsTheory.ricf_ext_call_error_iff,
       readonlyInvokeCopyFwdStepsExternalErrorsTheory.ricf_delegatecall_error_iff,
       readonlyInvokeCopyFwdStepsExternalErrorsTheory.ricf_create_error_iff]
QED
