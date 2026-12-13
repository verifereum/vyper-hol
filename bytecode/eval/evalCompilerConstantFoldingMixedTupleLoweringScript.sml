Theory evalCompilerConstantFoldingMixedTupleLowering
Ancestors compileVyper codegenReadyCompute
  alist integer_word
Libs memoryStoreWitnessLib compilerParityCompsetLib constantFoldingEvalLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../getters-constants/folding/mixed_tuple.json"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}

val tops = memoryStoreWitnessLib.program "../getters-constants/folding" "mixed_tuple"
val lowering = constantFoldingEvalLib.lower_runtime tops

Theorem mixed_tuple_runtime_lowering:
  ^(concl lowering)
Proof
  ACCEPT_TAC lowering
QED
