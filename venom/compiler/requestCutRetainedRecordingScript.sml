Theory requestCutRetainedRecording
Ancestors
  requestCutDftExternal requestCutNativeEventCover requestCutDftPacketVisit
  requestCutPacketOracle requestCutEventCoverUpto jointRequestCut
  dftGasFromListTraceDefs dftGasOracleDefs dftRunRel contextCodegenRel
  dftContractGas dftWf dftFinitePacket venomExecSemantics venomState venomInst
  unitShapeDefs list rich_list finite_map alist arithmetic

(* The rooted C7 cut provides the native state. The request field proof
   can use its event witness because both visits have the same key. *)
(* The historical row and crossing identify one common visit on the mask. *)
