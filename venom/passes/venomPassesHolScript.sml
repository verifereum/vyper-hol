(* Roll-up theory for all venom compiler passes *)
Theory venomPassesHol
Ancestors
  venomPassDispatcherProps
  (* phi elimination *)
  phiElim o2ContractPhiElimination phiElimReachability
  (* revert-to-assert *)
  rta rtaWeakSsa
  (* simple rewrite passes *)
  assertElim
  overflowElim
  literalsCodesize
  removeUnused removeUnusedCarries
  concretizeMemLoc concretizeReachability
  (* FmpLowering stage proof *)
  ctxSealAgree
  fmpStageReclaimSound
  fmpStageOpSteps
  fmpStageFmpSteps
  fmpStageBlockSim
  o2FmpLoweringContext o2FmpInvokeSplice o2FmpBlockEntry o2FmpBlockExit o2FmpBackward
  o2FmpHandoffDynProof
  (* FmpPrune (O2/O3/Os) *)
  fmpPruneSim
  (* lower dload/dloadbytes *)
  lowerDload
  (* branch optimization *)
  branchOpt branchOptCarries
  (* single use expansion *)
  singleUseExpansion
  (* assert combiner *)
  assertCombiner acReachability
  (* affine folding *)
  affineFolding o2ContractAffineFolding affineFoldingWfSsa
  (* algebraic optimization *)
  algebraicOpt algebraicOptWfSsa
  (* mem2var promotion *)
  mem2var mem2varDefiniteAssignment
  (* CFG structural passes *)
  tailMerge
  simplifyCfg
  o2ScfgDjumpEqualFuel
  o1SimplifyCfgGasEvents
  cfgNorm
  o1ContractCfgNormCursorBlocks
  o1ContractCfgNormCursorReturns
  o1ContractCfgNormCursorProjection
  o1ContractCfgNormJointCursors
  (* O2 data-section layout and the split-DJMP CFGNormalization stage *)
  o2CfgNormCorrectness
  o2ScfgDjumpLayout
  o2ContractCfgNormCursorCalls o2ContractCfgNormCursorProjection
  o2ContractCfgNormCursorReturns o2ContractCfgNormJointCursors
  (* O2 instruction shape, pass contracts and data-reference obligation *)
  o2FunctionInlinerContract o2PassDataRefs
  o2FinalDataLabelResolve[qualified,ignore_grammar]
  o2PtrAddr[qualified,ignore_grammar]
  o2EntrySections[qualified,ignore_grammar]
  o2LinearDataRefs[qualified,ignore_grammar]
  o2RevertPayloadInstances
  decodeWindowRun[qualified,ignore_grammar] decodeWindowStutter[qualified,ignore_grammar]
  o2ScheduleDecomp[qualified,ignore_grammar]
  (* O2 per-function passes between FmpLowering and FmpPrune *)
  o2MiddleStretch
  o2FrameRunner
  o2PassLabelRefs[qualified,ignore_grammar]
  o2LateFmp[qualified,ignore_grammar] o2LateMakeSsa[qualified,ignore_grammar]
  o2LatePhiElim[qualified,ignore_grammar] o2LateSccp[qualified,ignore_grammar]
  o2LateSimplifyCfg[qualified,ignore_grammar] o2LateMemMerge[qualified,ignore_grammar]
  o2RunRemoveUnusedKeepGas[qualified,ignore_grammar]
  o2PinWalkInput[qualified,ignore_grammar]
  (* O2 per-function walk step contracts *)
  o2WalkAlgebraicContracts[qualified,ignore_grammar]
  o2WalkCfgContracts[qualified,ignore_grammar]
  o2WalkCleanupContracts[qualified,ignore_grammar]
  o2WalkDseContracts[qualified,ignore_grammar]
  o2WalkLoadElimContracts[qualified,ignore_grammar]
  o2WalkLowerDloadContracts[qualified,ignore_grammar]
  o2WalkPhiSccpContracts[qualified,ignore_grammar]
  o2WalkRewriteContracts[qualified,ignore_grammar]
  o2WalkTailContracts[qualified,ignore_grammar]
  (* O2 frame gas replay and middle-stretch pass proofs *)
  fmpStretchEntryGasReplay[qualified,ignore_grammar]
  gasPadFrameReplay[qualified,ignore_grammar]
  gasEventPaddingCompose[qualified,ignore_grammar] gasZeroExtend[qualified,ignore_grammar]
  midAc49Complete[qualified,ignore_grammar] midAc49Error[qualified,ignore_grammar]
  midRu45Close[qualified,ignore_grammar] o2StretchParamLayout[qualified,ignore_grammar]
  o2DynSepTransport[qualified,ignore_grammar]
  o2DynSepGuards[qualified,ignore_grammar]
  o2TransportDrop[qualified,ignore_grammar]
  (* O2 AssignElimination and RemoveUnused keep-run proofs *)
  o2RunRemoveUnusedKeep[qualified,ignore_grammar]
  o2DseKeyRound[qualified,ignore_grammar]
  (* memory passes *)
  loadElim o2DynRootsDefs loadElimRootDominance loadElimFrameVisits loadElimTableRootFresh
  loadElimDynArith loadElimTraceOccurrences loadElimDynRooted
  o2HistoryTraceBridge loadElimStaticRooted
  deadStoreElim
  o2DsePair[qualified,ignore_grammar] o2DseCandidates[qualified,ignore_grammar]
  o2DseLivenessWalk[qualified,ignore_grammar]
  o2DseStaleSupplier[qualified,ignore_grammar]
  lowerDloadReachableEndpoints
  memoryCopyElision
  mmSsaCarries
  (* dataflow-driven passes *)
  assignElim
  cse cseWfSsa cseReachability
  sccp sccpWeakSsa
  o2SimplifyCfgPtr[qualified,ignore_grammar] o2SccpPtr[qualified,ignore_grammar] o2AssignElimPtr[qualified,ignore_grammar]
  (* interprocedural *)
  functionInliner functionInlinerSiteInv
  functionInlinerNamespace functionInlinerPhiTransport functionInlinerSourcePrefix
  functionInlinerPassCorrect
  functionInlinerScopedFit functionInlinerScopedTerminal
  functionInlinerSpliceHistory functionInlinerRestoreLive
  functionInlinerScopedBoundary
  functionInlinerLoweredSeedHistory functionInlinerBlueprintSuffix
  frameCountedSuffix[qualified,ignore_grammar]
  (* configured pipeline runner structural guarantees *)
  venomPipelineRunnerProps venomPipelineData
  o2ScfgOpcodeChain
  (* dead function traversal *)
  dftCorrectnessFinal
  dftGasPrefixProvider
  dftFinitePacketHol
  (* invoke copy forwarding *)
  internalReturnCopyFwdProofs
  copyForwardingBlockDefs
  readonlyInvokeCopyFwdProofs
  readonlyInvokeCopyFwdExecutionFamily readonlyInvokeCopyFwdExecutionAssembly readonlyInvokeCopyFwdZeroSite
  copyFwdOpcodes
  forwardingPairParamLayout
  (* SSA insertion for variables absent from liveness *)
  o1LabelFlowOwnPreWalk
  o1LabelFlowOwnFirstSsa
  o1LabelFlowOwnLowerDload
  o1LabelFlowOwnConcretize
  o1LabelFlowOwnFmp
  o1LabelFlowOwnWalk
  o1LabelFlowOwnCompose
  (* symbolic layout and label flow through the O1 pipeline *)
  o1CodeEndPipelineLift o1CodeEndWalkCompose
  o2FmpProtectedLifetime o1LabelFlowCompose o1SymStaticPipeline o1SymStaticData
  o1LabelFlowOwnLate
  (* symbolic assembly finalizers and their codegen correctness bridge *)
  asmOptNonemptyFinalizer codegenAsmOpt
  codegenAsmOptRevert
  codegenGasAsmOpt
