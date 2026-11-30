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

Theorem storage_body_trace_extension[local]:
  !cx stmts es raw ef. eval_stmts cx stmts es = (raw,ef) ==>
  ?delta. ef.storage_trace = es.storage_trace ++ delta
Proof
  metis_tac[storage_trace_frame_prefix, cj 2 evaluate_storage_trace_frame]
QED

Theorem storage_body_saved_operand[local]:
  (∀x. bop ≠ Label x) /\ (∀x. bop = Var x ==> not_fresh_at sb0 x) /\
  (∀x w. not_fresh_at sb0 x /\ lookup_var x s = SOME w ==>
     lookup_var x t = SOME w) /\
  (∀x. not_fresh_at sb0 x ==> op_taint tn1 (Var x) = op_taint tn (Var x)) /\
  eval_operand bop s = SOME slot /\ op_taint tn bop = {} ==>
  eval_operand bop t = SOME slot /\ op_taint tn1 bop = {}
Proof
  Cases_on `bop` >> simp[eval_operand_def, op_taint_def]
QED
