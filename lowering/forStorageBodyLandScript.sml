(* Pointwise cleanup after a storage-loop body. The saved operand is old at
   body entry; nothing here depends on which storage region it denotes. *)
Theory forStorageBodyLand
Ancestors
  bodyFullForFrame bodyFullShared bodyFullPreds bodyFullMemoryFrames
  bodyExprPreFacts bodySimDeclCases stmtSimForArrayLoop stmtSimProps
  stmtLowering stmtLoweringMono exprLoweringProps placeTypedCopyPath fragGasOriginPtrLoop
  decoderGhostFramePtr assignTuplePtrCopyLen ptrSafeRun venomExecSemantics
  venomExecProps venomState ptrDiscipline vyperState words vyperAST exprLowering
  gasExplicitSites bodyMemoryDefs allocaHistory finite_map list pred_set arithmetic
  compileEnv context bodyPtrDefs loweringStateRelDefs stmtSimDefs loweringPosts
  bodySimFull fragGasOriginPtr venomInst fragExecMem instMemFrontier
  emitHelper codegenRel contextCodegenRel memSafeRun
  vyperEvalPreservesScopes vyperStorageTrace vyperStorageFootprint
  exprSimHypsDefs unitTransformDefs vyperInterpreter[qualified]
Libs
  monadsyntax
