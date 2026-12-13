Theory requestCutDftExternal
Ancestors
  dftGasInvObservationOracle
  requestCutDftStaticRequest dftStaticAbortCompletion dftGasInvExtraction
  dftGasInvPrefixReach dftGasInvRequestFields dftGasInvFlexibleTrace
  dftGasInvCrossingProbe dftGasInvOracleFrame
  dftGasFromListRestore dftGasToListReachBoundary dftRunRel dftGasOracleDefs o1PassContract unitShapeDefs
  contextCodegenRel jointRequestCut venomExecSemantics venomExecProofs venomWf venomInst venomState list

(* A reached scheduled call uses the same request fields in the original
   order. The static branch excludes a preceding write in this block. *)
Theorem request_cut_recording_restore:
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
  step_inst fuel C inst s = OK u ==>
  step_inst fuel' C' inst (s with vs_gas_readings := gs) =
    OK (u with vs_gas_readings := gs)
Proof
  strip_tac >>
  `step_inst_base inst s = OK u` by metis_tac[step_inst_non_invoke] >>
  simp[step_inst_non_invoke] >>
  mp_tac (Q.INST [`inst` |-> `inst`, `gs` |-> `gs`, `s` |-> `s`] step_base_restore) >>
  Cases_on `step_inst_base inst (s with vs_gas_readings := gs)` >>
  simp[restore_rel_def]
QED

(* At the recording site only the remaining GAS tail changes when the
   event state is projected back to the selected native filling. *)
