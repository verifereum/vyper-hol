(*
 * Bytecode parity for programs read at run time as annotated-AST JSON.
 *
 * For each <name>.json (the output of `vyper -f annotated_ast,layout`, as the
 * witness suites store it) this does natively what the witness theories do
 * by EVAL through vyperCheckContractFrontendLib.prepare_check_input and
 * memoryStoreWitnessLib.program: decode the JSON, translate it with the
 * emitted CV translation of translate_annotated_ast, drop empty interface
 * sources, annotate storage slots, and compile the one remaining module with
 * compile_vyper, or several modules with compile_vyper_mods and the
 * program's exports. The deploy and runtime bytes are compared with
 * <name>.hex. It does not run check_contract.
 *
 * Usage: bytecode_parity_json.exe DIR [NAME ...]
 * Without names, every <name>.json in DIR with a <name>.hex runs.  Each
 * fixture prints PASS, FAIL (bytes differ, or the compiler failed), or REJECT
 * (the frontend could not decode or rejected the program).  A single-module
 * fixture that reached the compiler also prints sp=T or sp=F: whether the
 * program is in supported_program and supported_program_deploy; a linked unit
 * prints sp=F modules=N.  Exits
 * non-zero unless every fixture passes.  With NATIVE_PARITY_DUMP=<dir> set, the
 * native bytes of each compiled fixture are written to <dir>/<name>.hex.
 * With NATIVE_PARITY_SELECTOR=asm-opt, both paths use asm_opt_finalizer
 * instead of the default K SOME. With NATIVE_PARITY_SELECTOR=sparse, a
 * single module compiles with
 * compile_vyper_dispatch_for_testing Sparse instead (the selector the pinned
 * Vyper emits at O2), and a linked unit fails, having no such entry.
 *)
structure compilerNativeJson = struct
  structure AST = JsonASTDecodeFn (JsonImportCV)
  structure P = compilerNativeParity

  exception Reject of string

  datatype compiler_mode = Default | AsmOpt | Sparse

  fun compiler_mode () =
    case OS.Process.getEnv "NATIVE_PARITY_SELECTOR" of
      NONE => Default
    | SOME "asm-opt" => AsmOpt
    | SOME "sparse" => Sparse
    | SOME s => raise Fail ("NATIVE_PARITY_SELECTOR is " ^ s ^
                            ", expected asm-opt, sparse or unset")

  (* ---- CV values from the emitted frontend ---- *)
  fun cv_list (RunTestML.Num _) = []
    | cv_list (RunTestML.Pair (x, rest)) = x :: cv_list rest
  fun cv_of_list xs = List.foldr RunTestML.Pair (RunTestML.Num 0) xs
  fun cv_fst (RunTestML.Pair (a, _)) = a
    | cv_fst _ = raise Fail "expected a CV pair"
  fun cv_snd (RunTestML.Pair (_, b)) = b
    | cv_snd _ = raise Fail "expected a CV pair"

  (* The emitted compiler's own copy of the CV datatype. *)
  fun to_compiler (RunTestML.Num n) = compilerNativeML.cv_num n
    | to_compiler (RunTestML.Pair (a, b)) =
        compilerNativeML.cv_pair (to_compiler a) (to_compiler b)

  (* ---- vyperCheckContractFrontendLib.remove_interface_sources ---- *)
  fun import_fields import_tm =
    case JsonImportCV.strip_comb import_tm of
      (_, fields as [_, _, _, _, _]) => fields
    | _ => raise Fail "malformed imported module"
  fun import_path import_tm =
    case List.nth (import_fields import_tm, 1) of
      JsonImportCV.StringValue s => s
    | _ => raise Fail "malformed import path"
  fun remove_repeated_imports imports = let
    fun identity tm = case import_fields tm of
        [src_id, _, resolved, nr_default, body] => [src_id, resolved, nr_default, body]
      | _ => raise Fail "malformed imported module"
    fun keep _ [] = []
      | keep seen (tm :: rest) =
          if List.exists (fn s => identity s = identity tm) seen then keep seen rest
          else tm :: keep (tm :: seen) rest
  in keep [] imports end

  fun normalize_sources sources = let
    fun unique _ [] = []
      | unique seen (source :: rest) = let
          val id = cv_fst source
        in case List.find (fn (sid, _) => sid = id) seen of
             NONE => source :: unique ((id, source) :: seen) rest
           | SOME (_, previous) =>
               if previous = source then unique seen rest
               else raise Reject "conflicting definitions for one source ID"
        end
  in unique [] sources end

  fun remove_interface_sources annotated_ast sources = let
    val _ = normalize_sources sources
    val imports = case JsonImportCV.strip_comb annotated_ast of
        (_, [_, imports]) => remove_repeated_imports (#1 (JsonImportCV.dest_list imports))
      | _ => raise Fail "expected a JAnnotatedAST term"
    val (main, imported) = case sources of
        main :: others => (main, others)
      | [] => raise Fail "translation has no main source"
    fun is_empty source = case cv_snd source of RunTestML.Num _ => true | _ => false
    val kept = List.mapPartial (fn (import_tm, source) =>
        if String.isSuffix ".vyi" (import_path import_tm) andalso is_empty source
        then NONE else SOME source)
      (ListPair.zipEq (imports, imported))
      handle ListPair.UnequalLengths => raise Fail "import/source count mismatch"
  in main :: kept end

  fun has_shift_call (node as JSON.OBJECT fields) = let
    open JSONUtil
    fun string_field key text =
      testField key (fn JSON.STRING value => value = text | _ => false)
    val shift_call = string_field "ast_type" "Call" node andalso
      testField "func" (fn callee =>
        string_field "ast_type" "Name" callee andalso
        string_field "id" "shift" callee andalso
        testField "type" (string_field "typeclass" "builtin_function") callee) node
  in
    shift_call orelse
    List.exists (fn (key, child) => key <> "folded_value" andalso has_shift_call child)
      fields
  end
    | has_shift_call (JSON.ARRAY nodes) = List.exists has_shift_call nodes
    | has_shift_call _ = false

  (* The program's one module, as memoryStoreWitnessLib.program, or a linked
     unit's modules, each annotated with its slots, with its exports: what to
     print about it, and its compilation. *)
  fun program path = let
    val json = jsonDocumentLib.parse_file path
    val (annotated_ast, layout) =
      (JSONDecode.decode AST.annotated_ast json, JSONDecode.decode AST.storage_layout json)
      handle JSONDecode.JSONError (e, _) =>
        raise Reject ("frontend could not decode the JSON: " ^ General.exnMessage e)
    val translated =
      case RunTestML.translate_annotated_ast (JsonImportCV.encode annotated_ast) of
        RunTestML.Pair (RunTestML.Num 1, result) => result
      | _ => raise Reject "frontend rejected the annotated AST"
    val () =
      if (JSONUtil.testField "ast" has_shift_call json orelse
          JSONUtil.testField "imports" has_shift_call json) andalso
         compilerNativeML.has_rejected_expr (to_compiler (cv_fst translated))
      then raise Reject "frontend rejected an expression (runtime shift() is unsupported)"
      else ()
    val sources = normalize_sources
      (remove_interface_sources annotated_ast (cv_list (cv_fst translated)))
  in case sources of
       [_] => (case compilerNativeML.annotate_sources_slots
                      (to_compiler (JsonImportCV.encode layout))
                      (to_compiler (cv_of_list sources)) of
                 [(_, tops)] =>
                   (fn () => if compilerNativeML.supported tops then " sp=T"
                             else " sp=F",
                    fn () =>
                      (case compiler_mode () of
                         Default => compilerNativeML.compile
                       | AsmOpt => compilerNativeML.compile_asm_opt
                       | Sparse => compilerNativeML.compile_sparse) tops)
               | _ => raise Fail "annotation changed the module count")
     | _ => let
         (* translated = (sources, (exports, layout import map)) *)
         val exports = cv_fst (cv_snd translated)
         val lmap = cv_snd (cv_snd translated)
         val mods = compilerNativeML.annotate_sources_slots_mods
                      (to_compiler (JsonImportCV.encode layout)) (to_compiler lmap)
                      (to_compiler (cv_of_list sources))
       (* supported_program is over one module, so a unit is outside it. *)
       in (fn () => " sp=F modules=" ^ Int.toString (length mods),
           fn () =>
             (case compiler_mode () of
                Default => compilerNativeML.compile_mods
              | AsmOpt => compilerNativeML.compile_mods_asm_opt
              | Sparse => raise Fail "no sparse selector for a linked unit")
             mods (to_compiler exports))
       end
  end

  (* With NATIVE_PARITY_DUMP=<dir>, write the native bytes there as <name>.hex. *)
  fun dump name deploy runtime =
    case OS.Process.getEnv "NATIVE_PARITY_DUMP" of
      NONE => ()
    | SOME out => let
        val os = TextIO.openOut (OS.Path.concat (out, name ^ ".hex"))
      in TextIO.output (os, "deploy=" ^ deploy ^ "\nruntime=" ^ runtime ^ "\n");
         TextIO.closeOut os end

  val finish_fixture = ref (fn (_ : string, _ : bool) => ())

  fun run_one strict_io dir name = let
    val t0 = Time.now ()
    val supported = ref ""
    val emitted = ref false
    val oracle_path = OS.Path.concat (dir, name ^ ".hex")
    val checked_oracle = if strict_io then SOME (P.checked_oracle oracle_path) else NONE
    fun exception_outcome e = ("FAIL", "exception: " ^ General.exnMessage e)
    fun io_outcome e = if strict_io then raise e else exception_outcome e
    val outcome =
      (case (fn (info, comp) => (supported := info (); comp ()))
              (program (OS.Path.concat (dir, name ^ ".json"))) of
         NONE => ("FAIL", "compiler returned NONE")
       | SOME (deploy, runtime) => let
           val () = emitted := true
           val (d, r) = case checked_oracle of SOME bytes => bytes | NONE => P.oracle oracle_path
           val () = dump name (P.hex_bytes deploy) (P.hex_bytes runtime)
         in case P.compare "deploy" d (P.hex_bytes deploy) of
              SOME e => ("FAIL", e)
            | NONE => (case P.compare "runtime" r (P.hex_bytes runtime) of
                         SOME e => ("FAIL", e)
                       | NONE => ("PASS", ""))
         end)
      handle Reject s => ("REJECT", s)
           | compilerNativeRuntime.Stuck s => ("FAIL", "stuck: " ^ s)
           | e as IO.Io _ => io_outcome e
           | e as OS.SysErr _ => io_outcome e
           | e => exception_outcome e
    val () = (!finish_fixture) (name, !emitted)
    val dt = Time.toReal (Time.- (Time.now (), t0))
  in
    print (#1 outcome ^ " " ^ name ^ " " ^ Real.fmt (StringCvt.FIX (SOME 3)) dt ^ "s" ^
           !supported ^
           (if #2 outcome = "" then "" else ": " ^ #2 outcome) ^ "\n");
    #1 outcome
  end

  exception Usage of string

  fun fixture_exists dir file = OS.FileSys.access (OS.Path.concat (dir, file), [])

  fun missing_fixture file = raise Usage ("missing fixture " ^ file)

  fun fixture_names strict_io dir = let
    val d = OS.FileSys.openDir dir
    fun stem suffix file = String.substring (file, 0, size file - size suffix)
    fun paired file suffix peer = let
      val expected = stem suffix file ^ peer
    in
      if fixture_exists dir expected then true
      else if strict_io then missing_fixture expected
      else false
    end
    fun loop acc = case OS.FileSys.readDir d of
        NONE => acc
      | SOME f =>
          if String.isSuffix ".json" f andalso paired f ".json" ".hex" then
            loop (stem ".json" f :: acc)
          else if strict_io andalso String.isSuffix ".hex" f then
            (ignore (paired f ".hex" ".json"); loop acc)
          else loop acc
    fun insert (x, []) = [x]
      | insert (x, y :: ys) = if x <= y then x :: y :: ys else y :: insert (x, ys)
    val names = (loop [] handle e => (OS.FileSys.closeDir d; raise e))
      before OS.FileSys.closeDir d
  in List.foldl insert [] names end

  fun explicit_fixtures strict_io dir names =
    if null names then fixture_names strict_io dir
    else if strict_io then let
      fun require_file file =
        if fixture_exists dir file then () else missing_fixture file
      fun require_pair name =
        if name = "" orelse name = "." orelse name = ".." orelse OS.Path.file name <> name then
          raise Usage ("fixture name must be a basename: " ^ name)
        else (require_file (name ^ ".json"); require_file (name ^ ".hex"))
    in List.app require_pair names;
       names
    end else names

  fun run strict_io = let
    val (dir, names) =
      case CommandLine.arguments () of
        dir :: names => (dir, explicit_fixtures strict_io dir names)
      | [] => raise Usage "usage: bytecode_parity_json.exe DIR [NAME ...]"
    val () = if null names then
               raise Usage ("no <name>.json/<name>.hex pairs in " ^ dir)
             else ()
    fun full d = OS.FileSys.fullPath d handle OS.SysErr _ => d
    val () = case OS.Process.getEnv "NATIVE_PARITY_DUMP" of
               SOME out => if full out = full dir then
                 raise Usage "NATIVE_PARITY_DUMP is the fixture directory; the dump would overwrite the oracle"
                 else ()
             | NONE => ()
    val results = map (run_one strict_io dir) names
    fun count tag = length (List.filter (fn t => t = tag) results)
  in
    print (Int.toString (count "PASS") ^ " pass, " ^ Int.toString (count "FAIL") ^
           " fail, " ^ Int.toString (count "REJECT") ^ " rejected, of " ^
           Int.toString (length results) ^ "\n");
    OS.Process.exit (if count "PASS" = length results then OS.Process.success
                     else OS.Process.failure)
  end

  fun main () =
    run false handle Usage message => (print (message ^ "\n"); OS.Process.exit OS.Process.failure)
end

fun main () = compilerNativeJson.main ()
