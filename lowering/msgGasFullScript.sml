(* msg.gas at the joint full judgments: one checked GAS step fixes the
   endpoint, ghost and post at every finite horizon. *)
Theory msgGasFull
Ancestors
  bodyFullBuiltinCalldataSlice bodyFullBuiltinPrecompileRecoveryArgs
  bodyFullBuiltinPrecompileRecoveryBuffers bodyFullBuiltinECRecover
  bodyFullBuiltinUint2Str bodyFullPop
  bodySimFull gasOutcomeFull gasOutcomeFullCompose msgGasOrigin msgGasPost
  msgGasSim bodyMemBiEnvMsgGas bodyPtrEnvBuiltinsGas bodyPtrEnvBuiltinsEdges
  fragGasSeqPtr fragGasSeqPtrContext fragGasOriginPtr bodyPtrDefs ptrSafeRun
  ptrDiscipline gasShadow gasSummary gasOracleReplay allocaHistory
  exprSimMemDefs exprSimStack exprSimIfExp exprSimProps exprLoweringProps
  loweringPosts exprLowering compileEnv emitHelper vyperStorageTrace
  venomExecSemantics venomInst venomState memSafeRun context
  codegenRel contextCodegenRel unitTransformDefs loweringStateRelDefs
  vyperTypeSystem vyperAST
  vyperInterpreter vyperState pred_set list

