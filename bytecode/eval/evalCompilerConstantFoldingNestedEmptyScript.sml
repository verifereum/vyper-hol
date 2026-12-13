Theory evalCompilerConstantFoldingNestedEmpty
Ancestors evalCompilerConstantFoldingNestedEmptyLowering evalCompilerConstantFoldingNestedEmptyRuntime
  compileVyper asmOptimizer concretizeMemLocDefs codegenReadyCompute
  alist byte integer_word option vfmTypes
Libs memoryStoreWitnessLib evalCompilerBytecodeLib compilerParityCompsetLib wordsLib constantFoldingEvalLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../getters-constants/folding/nested_empty.json"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}
val root = "../getters-constants/folding"

val tops = memoryStoreWitnessLib.program root "nested_empty"
val compile = ``compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^tops``
val evaluation = constantFoldingEvalLib.compile
  [nested_empty_runtime_lowering, nested_empty_runtime_pipeline] compile

Theorem nested_empty_getter_lowers_with_declared_return_type:
  IS_SOME ^compile /\
  MAP (λ(_,_,_,name,_,_,ret,_). (name, ret))
    (FST (classify_functions ^tops)) = [("G", BaseT (UintT 256))]
Proof
  CONV_TAC (LAND_CONV (RAND_CONV (K evaluation))) >> EVAL_TAC
QED
