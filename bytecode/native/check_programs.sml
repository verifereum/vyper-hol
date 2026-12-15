(* check_contract, in deploy mode, on each annotated-AST JSON file
   listed in the staged check-list.txt, as
   memoryStoreWitnessLib.program checks a witness before compiling it.
   Prints "CHECKED <path>" or "CHECKER-REJECT <path>: <reason>" per file; the
   reason starts with "frontend: " when the JSON could not be read or
   translated, so check_contract never ran.  tools/bytecode_fuzz.py and
   tools/native_export_parity.py call it through the staged script runner. *)
load "vyperCheckContractFrontendLib";

(* holbuild run starts with no current theory, and TAC_PROOF refuses to prove
   without one; cv's translation of record literals (raw_call flags) proves
   lemmas as it goes. *)
val () = Theory.new_theory "check_programs";

exception Frontend of string

fun check path = let
  val input = vyperCheckContractFrontendLib.prepare_check_input
    {in_deploy = true, address = ``0w : address``,
     annotated_ast = JSONDecode.decodeFile jsonASTLib.annotated_ast path,
     storage_layout = JSONDecode.decodeFile jsonASTLib.storage_layout path}
    handle e => raise Frontend (General.exnMessage e)
  (* check_contract_deploy_implies_runtime. Keep the runtime error first. *)
  val _ = vyperCheckContractLib.check_contract input
    handle deploy_error =>
      (ignore (vyperCheckContractLib.check_contract
        {in_deploy = false, address = #address input,
         modules = #modules input, layouts = #layouts input});
       raise deploy_error)
in "CHECKED " ^ path end
handle e => "CHECKER-REJECT " ^ path ^ ": " ^
  String.translate (fn #"\n" => " " | c => str c)
    (case e of Frontend s => "frontend: " ^ s | _ => General.exnMessage e)

val paths = String.tokens (fn c => c = #"\n")
  (let val listing = TextIO.openIn (OS.Path.concat (holInputDir, "check-list.txt"))
   in TextIO.inputAll listing before TextIO.closeIn listing end)
val () = List.app (fn p =>
  (print (check (OS.Path.concat (holInputDir, p)) ^ "\n"); TextIO.flushOut TextIO.stdOut)) paths
val () = OS.Process.exit OS.Process.success
