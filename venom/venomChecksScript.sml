(* Concrete checks of Venom execution, the passes and codegen, as one build
   root: regressions of observed bugs and interface checks on small
   programs. The results they check are in vyperHol. *)
Theory venomChecks
Ancestors
  (* codegen: call activation, frames, encoding, oracles, function boundaries *)
  codegenFrameChecks codegenOracleRegression contextReachabilityChecks
  asmEncodingRegression fnBoundaryRegression sourceMemoryRangeChecks
  fnBlockPlanStaticNopWitness fnBlockPlanStaticRetWitness
  (* final assembly optimizer rule branches against Python's results *)
  asmOptimizerChecks
  (* generated deep-DUP assembly at the spill/restore boundaries *)
  deepDupChecks
  (* internal-frame allocation, cleanup and join-spill regressions *)
  calleeMemoryWitness cleanupPromiseWitness joinSpillWitness
  (* the compiler's unit-shape and unit-transform hypotheses *)
  unitShapeChecks unitTransformChecks
  (* CFG successor order with repeated labels *)
  bbSuccsOrderTest
  (* passes: call-frame allocation, effect and abort order in DFT, FMP aliasing, DSE checks *)
  concretizeCallFrameRegression concretizeEscapeOrderRegression
  dftEffectOrderTest dftAbortOrderTest fmpAliasProbe dsePassChecks
  o1CreateSizeTransport
  mem2varWitness functionInlinerReturnPcWitness phiElimNonVacuity
  assertCombinerNonVacuity
  cfgNormJumpTableChecks
  (* the function inliner's target statement, its checkers and witnesses *)
  functionInlinerShapeCheck functionInlinerReviewWitness
  functionInlinerPtrWitness functionInlinerIdWitness functionInlinerSiteWitness
  (* branch_opt's output checker accepts and runs a rewritten function *)
  branchOptCheckWitness
  mmMergeWitness
  (* execution of INVOKE with no arguments and of STOP after a call *)
  invokeEmptyArgs stopReturndata
  (* native pass dispatch and its executable equations *)
  compilerNativeEmit
