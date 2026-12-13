Theory requestCutRetainedGuard
Ancestors
  requestCutCfgFrontierGuard requestCutAbortGuard requestCutAbortObservation
  requestCutReplaySuffix unitMemInv stateFrame contextCodegenRel
  dftGasOracleDefs dftGasInvMemoryObservation dftRunRel dftDefs
  o1PassContract frameJointTransition venomInst venomState words list

(* A successful C7 cut supplies the observation even when the C9 walk
   stops at a failed spill guard before attempting the next instruction. *)
