Theory forCapturedStorageCons
Ancestors
  forCapturedStorageLive gasOutcomeFullCompose gasOutcomeFull gasContext
  gasExemptCert bodyFullIfExpReach exprSimMemorySource stmtSimForParts
  stmtSimDefs fragExec fragGasOriginPtr vyperStorageTrace vyperStorageFootprint
  vyperInterpreter vyperState finite_map forConsBodyGas

(* The head and cleanup run on the same endpoint. Only a continuing cleanup
   executes the (zero-GAS-mark) increment, with its original index. *)
