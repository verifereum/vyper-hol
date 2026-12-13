Theory evalCompilerConstantFoldingMixedTuple
Ancestors evalCompilerConstantFoldingMixedTupleLowering evalCompilerConstantFoldingMixedTupleRuntime
  compileVyper asmOptimizer concretizeMemLocDefs codegenReadyCompute
  alist byte integer_word option vfmTypes
Libs memoryStoreWitnessLib evalCompilerBytecodeLib compilerParityCompsetLib wordsLib constantFoldingEvalLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../getters-constants/folding/mixed_tuple.json", "../getters-constants/folding/mixed_tuple.hex"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}
val root = "../getters-constants/folding"

val tops = memoryStoreWitnessLib.program root "mixed_tuple"
val compile = ``compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^tops``
val evaluation = constantFoldingEvalLib.compile
  [mixed_tuple_runtime_lowering, mixed_tuple_runtime_pipeline] compile

Theorem mixed_tuple_matches_python_oracle:
  ^compile = SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
    (OS.Path.concat (root, "mixed_tuple.hex")))
Proof
  CONV_TAC (LAND_CONV (K evaluation)) >> EVAL_TAC
QED
