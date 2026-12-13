Theory evalCompilerConstantFoldingNestedEmptyLowering
Ancestors compileVyper codegenReadyCompute
  alist integer_word
Libs memoryStoreWitnessLib compilerParityCompsetLib constantFoldingEvalLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../getters-constants/folding/nested_empty.json"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}

val tops = memoryStoreWitnessLib.program "../getters-constants/folding" "nested_empty"
val lowering = constantFoldingEvalLib.lower_runtime tops

Theorem nested_empty_runtime_lowering:
  ^(concl lowering)
Proof
  ACCEPT_TAC lowering
QED
