(* Entry point of the swapped-decoder runner, bytecode_parity_json_pindecode.exe:
   the compiler with only the bounded decoder swapped for the test copy in the
   pinned compiler's order (decodePinOrderScript.sml).

   --fixtures BYTECODE_DIR   the decoder_divergent native fixtures, each of
                             which must match its oracle exactly
   anything else             as bytecode_parity_json.exe *)
fun main () =
  if not compilerNativePinDecodeML.decoder_copy_current then
    (print ("main's decoder changed since its test copy was made: update " ^
            "decodePinOrderScript.sml and its fingerprint\n");
     OS.Process.exit OS.Process.failure)
  else case CommandLine.arguments () of
    ["--fixtures", root] => compilerNativeParity.run_swapped root
  | _ => compilerNativeJson.main ()
