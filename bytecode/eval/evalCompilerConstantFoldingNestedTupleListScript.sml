Theory evalCompilerConstantFoldingNestedTupleList
Ancestors compileVyper asmOptimizer concretizeMemLocDefs codegenReadyCompute
  alist byte integer_word option vfmTypes
Libs memoryStoreWitnessLib evalCompilerBytecodeLib compilerParityCompsetLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps
  ["../getters-constants/folding/nested_tuple_list.json",
   "../getters-constants/folding/nested_tuple_list.hex"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}
val root = "../getters-constants/folding"

val tops = memoryStoreWitnessLib.program root "nested_tuple_list"
val compile = ``compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^tops``
val evaluation = evalCompilerBytecodeLib.weak_eval compile

Theorem nested_tuple_list_matches_python_oracle:
  ^compile = SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
    (OS.Path.concat (root, "nested_tuple_list.hex")))
Proof
  CONV_TAC (LAND_CONV (K evaluation)) >> EVAL_TAC
QED
