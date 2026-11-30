(* Joint forced-read composition across a single selected Boolean edge. *)
Theory boolChainFullSelect
Ancestors
  boolChainSource boolChainFullControl gasOutcomeFullCompose gasOutcomeFullGuarded
  gasOutcomeFull exprSimDefs loweringPosts bodyPtrDefs vyperStorageTrace vyperStorageFootprint
  vyperInterpreter vyperState venomState

(* P is the head post supplied by the caller, including any retained frames.
   Only its control-relevant fields are needed to run the emitted JNZ. *)
