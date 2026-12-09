Theory evalCompilerConstantFolding
Ancestors compileVyper asmOptimizer concretizeMemLocDefs codegenReadyCompute
  alist byte integer_word option vfmTypes
Libs vyperCheckContractFrontendLib jsonASTLib evalCompilerBytecodeLib
  compilerParityCompsetLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../getters-constants/folding"]
val () = compilerParityCompsetLib.prepare {byte_updates = false}
val root = "../getters-constants/folding"

fun fixture name = let
  val path = OS.Path.concat (root, name ^ ".json")
  val input = vyperCheckContractFrontendLib.prepare_check_input
    {in_deploy = true, address = ``0w : address``,
     annotated_ast = JSONDecode.decodeFile jsonASTLib.annotated_ast path,
     storage_layout = JSONDecode.decodeFile jsonASTLib.storage_layout path}
  val _ = vyperCheckContractLib.check_contract input
  val _ = vyperCheckContractLib.check_contract
    {in_deploy = false, address = #address input,
     modules = #modules input, layouts = #layouts input}
  val [entry] = #1 (listSyntax.dest_list (#modules input))
  val tops = #2 (pairSyntax.dest_pair entry)
  val compile = ``compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^tops``
in {tops = tops, compile = compile, evaluation = EVAL compile} end

fun oracle name = evalCompilerBytecodeLib.read_hex_bytes_from
  (OS.Path.concat (root, name ^ ".hex"))

val nested_tuple_list = fixture "nested_tuple_list"
Theorem nested_tuple_list_matches_python_oracle:
  ^(#compile nested_tuple_list) = SOME ^(oracle "nested_tuple_list")
Proof
  CONV_TAC (LAND_CONV (K (#evaluation nested_tuple_list))) >> EVAL_TAC
QED

val mixed_tuple = fixture "mixed_tuple"
Theorem mixed_tuple_matches_python_oracle:
  ^(#compile mixed_tuple) = SOME ^(oracle "mixed_tuple")
Proof
  CONV_TAC (LAND_CONV (K (#evaluation mixed_tuple))) >> EVAL_TAC
QED

val string_join = fixture "string_join"
Theorem string_join_matches_python_oracle:
  ^(#compile string_join) = SOME ^(oracle "string_join")
Proof
  CONV_TAC (LAND_CONV (K (#evaluation string_join))) >> EVAL_TAC
QED

val nested_empty = fixture "nested_empty"
Theorem nested_empty_getter_lowers_with_declared_return_type:
  IS_SOME ^(#compile nested_empty) /\
  MAP (λ(_,_,_,name,_,_,ret,_). (name, ret))
    (FST (classify_functions ^(#tops nested_empty))) = [("G", BaseT (UintT 256))]
Proof
  CONV_TAC (LAND_CONV (RAND_CONV (K (#evaluation nested_empty)))) >> EVAL_TAC
QED

val regular_tuple_return = fixture "regular_tuple_return"
Theorem regular_tuple_return_matches_python_oracle:
  ^(#compile regular_tuple_return) = SOME ^(oracle "regular_tuple_return")
Proof
  CONV_TAC (LAND_CONV (K (#evaluation regular_tuple_return))) >> EVAL_TAC
QED
