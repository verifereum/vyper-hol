Theory requestCutPacketFrontierKeys
Ancestors
  requestCutPacketSelectedKeys requestCutPacketFresh
  dftFinitePacket dftGasFromListTraceDefs dftIndexedExec
  venomExecSemantics venomState gasEvents list finite_map

(* The locked frontier gives the last row by lookup. The body guard is
   already on that row, and the fresh arm is still inside the pseudos. *)
