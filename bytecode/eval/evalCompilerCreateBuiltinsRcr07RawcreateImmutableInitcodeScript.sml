Theory evalCompilerCreateBuiltinsRcr07RawcreateImmutableInitcode
Ancestors
  compileVyper supportedProgram concretizeMemLocDefs codegenReadyCompute
  alist byte integer_word option
Libs
  memoryStoreWitnessLib vyperCheckContractFrontendLib jsonASTLib
  evalCompilerBytecodeLib compilerParityCompsetLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../create-builtins"]
val () = compilerParityCompsetLib.prepare {byte_updates = true}
val fixture_root = "../create-builtins/oracle"

val fixture = "rcr07_rawcreate_immutable_initcode"
val compiled = memoryStoreWitnessLib.evaluate fixture_root fixture
Theorem rcr07_rawcreate_immutable_initcode_matches_python_oracle:
  ^(#term compiled) = SOME ^(memoryStoreWitnessLib.oracle fixture_root fixture)
Proof
  CONV_TAC (LAND_CONV (K (#evaluation compiled))) >> EVAL_TAC
QED
