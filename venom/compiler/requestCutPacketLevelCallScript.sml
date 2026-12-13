Theory requestCutPacketLevelCall
Ancestors
  requestCutPacketCallTail requestCutPacketInvoke dftFinitePacket
  dftGasFromListTraceDefs dftIndexedExec venomExecSemantics venomState
  gasEvents list rich_list arithmetic finite_map

(* Finish a selected level at the suspended call. The caller's partial
   block already contributed exactly the keys before that INVOKE. *)
