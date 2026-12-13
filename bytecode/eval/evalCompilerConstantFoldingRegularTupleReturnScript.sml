Theory evalCompilerConstantFoldingRegularTupleReturn
Ancestors compileVyper asmOptimizer concretizeMemLocDefs codegenReadyCompute
  alist byte integer_word option vfmTypes
Libs memoryStoreWitnessLib evalCompilerBytecodeLib compilerParityCompsetLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps
  ["../getters-constants/folding/regular_tuple_return.json",
   "../getters-constants/folding/regular_tuple_return.hex"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}
val root = "../getters-constants/folding"

val tops = memoryStoreWitnessLib.program root "regular_tuple_return"
val compile = ``compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^tops``
val evaluation = evalCompilerBytecodeLib.weak_eval compile

Theorem regular_tuple_return_matches_python_oracle:
  ^compile = SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
    (OS.Path.concat (root, "regular_tuple_return.hex")))
Proof
  CONV_TAC (LAND_CONV (K evaluation)) >> EVAL_TAC
QED
