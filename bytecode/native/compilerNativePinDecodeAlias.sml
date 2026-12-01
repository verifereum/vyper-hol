(* The swapped-decoder runner (bytecode_parity_json_pindecode.mlb) links the
   compiler emitted with the test copy of the decoder in place of main's
   compilerNativeML; the parity and JSON runners read it under that name. *)
structure compilerNativeML = compilerNativePinDecodeML
