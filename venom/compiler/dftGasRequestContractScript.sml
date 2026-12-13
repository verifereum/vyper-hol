(* One gas-reading witness for both the ordinary simulation and its
 * request companion.  The event request simulation is deliberately a
 * premise here: scheduling and fuel proofs discharge it independently.
 *)
Theory dftGasRequestContract
Ancestors
  o1CtxShapeProps
  dftGasRequestRel dftContractGas dftGasOracleFromList dftGasOracleToList
  dftGasOracleSim dftGasOracleInv dftGasOracleDefs contextRawReachable
  o1RequestContract o1PassContract o1PassLift unitMemInv unitShapeDefs
  dftRunRel dftDefs dftScheduleOrder dftWf venomExecSemantics venomState list
  venomRetProps passSimulationDefs stackPlanGen venomInst dftCorrectnessFinal
