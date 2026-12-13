Theory requestCutPacketLevel
Ancestors
  requestCutPacketPlan requestCutPacketActive requestCutPacketExecution
  dftPacketFillingBoundary dftFinitePacket dftGasFromListTraceDefs dftIndexedExec
  venomExecSemantics venomState list rich_list arithmetic finite_map

(* Split one activation into completed predecessor blocks and its cut row.
   A stopped activation has already emitted its entire native key prefix. *)
