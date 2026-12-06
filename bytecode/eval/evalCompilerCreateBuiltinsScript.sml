(* Every retained creation fixture has an exact Python parity theorem.
   Reuse the compiler certificates already needed by creation execution tests. *)
Theory evalCompilerCreateBuiltins
Ancestors
  evalCompilerCreateBuiltins1 evalCompilerCreateBuiltins2
  createProxyCompileTest createCopyCompileTest createBlueprintCompileTest createRawCompileTest
  evalCompilerCreateBuiltinsCb02BlueprintArgs
  evalCompilerCreateBuiltinsCb05BlueprintRof
  evalCompilerCreateBuiltinsCb07BlueprintArgsSalt
  evalCompilerCreateBuiltinsRcr04RawcreateStorage
  evalCompilerCreateBuiltinsCb06BlueprintDynOffset
  evalCompilerCreateBuiltinsRcr03RawcreateRof
  evalCompilerCreateBuiltinsRcr06RawcreateSalt
  evalCompilerCreateBuiltinsRcr02RawcreateArgsSalt
  evalCompilerCreateBuiltinsRcr05RawcreateArgs
  evalCompilerCreateBuiltinsRcr07RawcreateImmutableInitcode
  evalCompilerCreateBuiltinsRcr08RawcreateImmutableRuntime
Libs
  evalCompilerBytecodeLib wordsLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps ["../create-builtins"]

Theorem cp01_proxy_matches_python_oracle:
  ^(lhs (concl create_proxy_compiled)) =
    SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
      "../create-builtins/oracle/cp01_proxy.hex")
Proof
  CONV_TAC (LAND_CONV (K create_proxy_compiled)) >> EVAL_TAC
QED

Theorem cc01_copy_matches_python_oracle:
  ^(lhs (concl create_copy_compiled)) =
    SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
      "../create-builtins/oracle/cc01_copy.hex")
Proof
  CONV_TAC (LAND_CONV (K create_copy_compiled)) >> EVAL_TAC
QED

Theorem cb01_blueprint_matches_python_oracle:
  ^(lhs (concl create_blueprint_compiled)) =
    SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
      "../create-builtins/oracle/cb01_blueprint.hex")
Proof
  CONV_TAC (LAND_CONV (K create_blueprint_compiled)) >> EVAL_TAC
QED

Theorem rcr01_rawcreate_matches_python_oracle:
  ^(lhs (concl create_raw_compiled)) =
    SOME ^(evalCompilerBytecodeLib.read_hex_bytes_from
      "../create-builtins/oracle/rcr01_rawcreate.hex")
Proof
  CONV_TAC (LAND_CONV (K create_raw_compiled)) >> EVAL_TAC
QED

val suffix = "_matches_python_oracle"
val checked_names = List.concat (map DB.theorems
  ["evalCompilerCreateBuiltins1",
   "evalCompilerCreateBuiltins2",
   "evalCompilerCreateBuiltinsNest01CreateInCall",
   "evalCompilerCreateBuiltinsCc02CopySaltValue",
   "evalCompilerCreateBuiltinsCc03CopyRof",
   "evalCompilerCreateBuiltinsNest02StmtCreate",
   "evalCompilerCreateBuiltinsCp02ProxyValueSalt",
   "evalCompilerCreateBuiltinsCp03ProxyRof",
   "evalCompilerCreateBuiltinsCp04ForwarderAlias",
   "evalCompilerCreateBuiltinsCb04BlueprintOffsetSaltValue",
   "evalCompilerCreateBuiltinsCb03BlueprintRawargs",
   "evalCompilerCreateBuiltinsCb08BlueprintRuntimeOffset",
   "evalCompilerCreateBuiltinsCb09BlueprintFoldedOffset",
   "evalCompilerCreateBuiltinsCb10BlueprintFlagOffset",
   "evalCompilerCreateBuiltinsCb11BlueprintFoldedWeiOffset",
   "evalCompilerCreateBuiltinsCb12BlueprintUnsafeOffset",
   "evalCompilerCreateBuiltinsCb13BlueprintMixedBytesOffset",
   "evalCompilerCreateBuiltinsCb14BlueprintMixedHighOffset",
   "evalCompilerCreateBuiltinsCb15BlueprintMembershipFlag",
   "evalCompilerCreateBuiltinsCb02BlueprintArgs",
   "evalCompilerCreateBuiltinsCb05BlueprintRof",
   "evalCompilerCreateBuiltinsCb07BlueprintArgsSalt",
   "evalCompilerCreateBuiltinsRcr04RawcreateStorage",
   "evalCompilerCreateBuiltinsCb06BlueprintDynOffset",
   "evalCompilerCreateBuiltinsRcr03RawcreateRof",
   "evalCompilerCreateBuiltinsRcr06RawcreateSalt",
   "evalCompilerCreateBuiltinsRcr02RawcreateArgsSalt",
   "evalCompilerCreateBuiltinsRcr05RawcreateArgs",
   "evalCompilerCreateBuiltinsRcr07RawcreateImmutableInitcode",
   "evalCompilerCreateBuiltinsRcr08RawcreateImmutableRuntime",
   "evalCompilerCreateBuiltins"])
  |> map #1
  |> List.filter (String.isSuffix suffix)
  |> map (fn name => String.substring (name, 0, size name - size suffix))
val listed_names = evalCompilerBytecodeLib.read_all "../create-builtins/parity-fixtures.txt"
  |> String.tokens (fn c => c = #"\n" orelse c = #"\r")
  |> map evalCompilerBytecodeLib.strip_comment
  |> List.filter (fn name => name <> "")
val ordered = Lib.sort (fn a => fn b => String.compare (a, b) = LESS)
val () = if ordered checked_names = ordered listed_names then ()
  else raise Fail ("create-builtins parity manifest differs from checked fixtures: listed=" ^
    String.concatWith "," (ordered listed_names) ^ "; checked=" ^
    String.concatWith "," (ordered checked_names))
