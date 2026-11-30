(* A local-memory suffix consumes the full RHS's own source run. *)
Theory bodyFullAssignMemoryCompose
Ancestors
  gasOutcomeFullCompose gasOutcomeFull gasExemptCert gasSummaryCompose gasSummary
  stmtSimAssignSource stmtSimDefs exprSimDefs bodyPtrDefs
  fragGasOriginPtr fragExec gasContext vyperStorageTrace vyperStorageFootprint
  vyperInterpreter vyperState vyperLookup venomState
  stmtSimProps
Libs monadsyntax
