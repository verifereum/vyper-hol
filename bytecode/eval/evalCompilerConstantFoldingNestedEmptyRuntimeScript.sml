Theory evalCompilerConstantFoldingNestedEmptyRuntime
Ancestors evalCompilerConstantFoldingNestedEmptyLowering compileVyper codegenReadyCompute alist integer_word
Libs compilerParityCompsetLib constantFoldingEvalLib wordsLib

val () = compilerParityCompsetLib.prepare {byte_updates = false}
val pipeline = constantFoldingEvalLib.runtime_pipeline nested_empty_runtime_lowering

Theorem nested_empty_runtime_pipeline:
  ^(concl pipeline)
Proof
  ACCEPT_TAC pipeline
QED
