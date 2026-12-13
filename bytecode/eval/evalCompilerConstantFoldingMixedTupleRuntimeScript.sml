Theory evalCompilerConstantFoldingMixedTupleRuntime
Ancestors evalCompilerConstantFoldingMixedTupleLowering compileVyper codegenReadyCompute alist integer_word
Libs compilerParityCompsetLib constantFoldingEvalLib wordsLib

val () = compilerParityCompsetLib.prepare {byte_updates = false}
val pipeline = constantFoldingEvalLib.runtime_pipeline mixed_tuple_runtime_lowering

Theorem mixed_tuple_runtime_pipeline:
  ^(concl pipeline)
Proof
  ACCEPT_TAC pipeline
QED
