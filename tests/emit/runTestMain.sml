(* JSON-facing adapter. CV trees are exposed only by --dump-input for replay. *)
structure RunTestMain = struct
  open RunTestML
  structure AST = JsonASTDecodeFn (JsonImportCV)
  structure Decode = JsonTraceDecodeFn (
    structure B = JsonImportCV
    structure AST = AST
    fun translate_annotated_ast ast = let
      val translated = RunTestML.translate_annotated_ast (JsonImportCV.encode ast)
      val () = case translated of
         Pair (Num 1, Pair (sources, _)) =>
           if has_rejected_expr sources then raise Fail "frontend rejected an expression"
           else ()
       | _ => ()
    in JsonImportCV.Encoded translated end
  )

  fun quote_string escape_bytes s = let
    fun escape #"\"" = "\\\""
      | escape #"\\" = "\\\\"
      | escape #"\n" = "\\n"
      | escape #"\r" = "\\r"
      | escape #"\t" = "\\t"
      | escape c =
          if Char.ord c < 32 orelse (escape_bytes andalso Char.ord c >= 128) then let
            val hex = Int.fmt StringCvt.HEX (Char.ord c)
          in "\\u00" ^ (if size hex=1 then "0" else "") ^ hex end
          else String.str c
  in "\"" ^ String.translate escape s ^ "\"" end

  val quote = quote_string false
  val quote_bytes = quote_string true

  fun cv_string cv = let
    fun go (Num n) chars =
          if n=0 then String.implode (List.rev chars)
          else raise Fail "invalid emitted string terminator"
      | go (Pair (Num n,tail)) chars =
          if n >= 0 andalso n <= 255 then go tail (Char.chr (IntInf.toInt n)::chars)
          else raise Fail "invalid emitted character"
      | go _ _ = raise Fail "invalid emitted string"
  in go cv [] end

  fun encoding cv = let
    fun go (Num n) rest = "N " :: IntInf.toString n :: rest
      | go (Pair (a,b)) rest = "P " :: go a (" " :: go b rest)
  in String.concat (go cv []) end

  fun report name status fields = let
    val fields = ["\"name\":" ^ quote name, "\"status\":" ^ quote status] @ fields
    val () = TextIO.output (TextIO.stdOut,"{" ^ String.concatWith "," fields ^ "}\n")
  in TextIO.flushOut TextIO.stdOut end

  fun execute live dump (name,traces) = let
    val input = JsonImportCV.encode (JsonImportCV.mk_list
      (traces,JsonImportCV.named_type {Thy="vyperTestRunner",Tyop="trace"}))
    val result = run_test live input
    val (passed,message) =
      case test_result_summary result of
        Pair (Num flag,text) =>
          if flag=0 orelse flag=1 then (flag=1,cv_string text)
          else raise Fail "invalid emitted result flag"
      | _ => raise Fail "invalid emitted result summary"
    val fields =
      (if passed then [] else ["\"error\":" ^ quote_bytes message]) @
      (if dump then ["\"input\":" ^ quote (encoding input),
                     "\"result\":" ^ quote (encoding result)] else [])
    val () = report name (if passed then "passed" else "failed") fields
  in passed end

  fun run_case live dump (name,decode) = let
    fun refused e =
      (report name "decode-error" ["\"error\":" ^ quote (JSONErrors.exnMessage e)];
       NONE)
    val traces = SOME (decode ())
      handle e as Fail _ => refused e
           | e as JSONErrors.JSONError _ => refused e
  in
    case traces of
      SOME traces => execute live dump (name,traces)
    | NONE => false
  end

  fun main () = let
    val (live,args) = case CommandLine.arguments () of
        "--live-storage"::rest => (true,rest)
      | args => (false,args)
    val (dump,path) =
      case args of
        ["--dump-input",path] => (true,SOME path)
      | ["--dump-input"] => (true,NONE)
      | [path] => (false,SOME path)
      | [] => (false,NONE)
      | _ => raise Fail "usage: run-test [--live-storage | --dump-input] [case.json]"
    val () = if live andalso dump
             then raise Fail "--dump-input requires raw storage comparison"
             else ()
    val json = case path of
        SOME file => jsonDocumentLib.parse_file file
      | NONE => jsonDocumentLib.parse_document (JSONParser.openStream TextIO.stdIn)
    val cases = Decode.decode_native_cases json
    val () = if null cases then raise Fail "input contains no test cases" else ()
    val passed = List.foldl (fn (item,all) => run_case live dump item andalso all) true cases
  in if passed then ()
     else OS.Process.exit OS.Process.failure end
end

val () = RunTestMain.main () handle ex =>
  (TextIO.output (TextIO.stdErr, JSONErrors.exnMessage ex ^ "\n");
   OS.Process.exit OS.Process.failure);
