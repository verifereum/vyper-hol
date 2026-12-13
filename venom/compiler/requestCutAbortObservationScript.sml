Theory requestCutAbortObservation
Ancestors
  requestCutEventAbort requestCutNativeEventCover dftStaticAbortCompletion dftStaticAbortExtension
  dftGasInvMemoryObservation dftGasToListReachBoundary dftGasOracleDefs
  dftContractGas dftRunRel dftWf dftCorrectness o1PassContract unitShapeDefs
  venomExecSemantics venomExecProofs venomInst venomWf venomState list arithmetic

(* On an OK rooted cut the retained source observation exists. This rules
   out the prior-static-write arm of the DFT pointwise correspondence. *)
