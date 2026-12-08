(* Emit the equivalent native replay entry. *)
Theory vyperTestEmit
Ancestors
  vyperSmallStepCV
  vyperTestNative cv jsonToVyper vyperState vyperValueOperation
  jsonToVyperCV vfmCompute
Libs
  EmitML cv_transLib cv_repLib cv_typeLib cv_miscLib

fun holbuild_extra_deps (_ : string list) = ();
val () = holbuild_extra_deps ["emit/cvRuntime.sml"];
fun holbuild_extra_outputs (_ : string list) = ();
val () = holbuild_extra_outputs
  [".emit/RunTestML.sig", ".emit/RunTestML.sml",
   ".emit/JsonConstructors.sml", ".emit/json-libs.mlb",
   ".emit/json/JSON.sml", ".emit/json/JSONSource.sml",
   ".emit/json/JSONParser.sig", ".emit/json/JSONParser.sml",
   ".emit/json/JSONErrors.sig", ".emit/json/JSONErrors.sml",
   ".emit/json/JSONUtil.sig", ".emit/json/JSONUtil.sml",
   ".emit/json/JSONDecode.sig", ".emit/json/JSONDecode.sml"];
val () = OS.FileSys.mkDir ".emit" handle OS.SysErr _ => ();

(* Unlike cv_compute, SML evaluates function arguments eagerly. *)
Theorem cv_if_native:
  cv_if p x y = if cv$c2n p = 0 then y else x
Proof
  Cases_on `p` >| [
    rename1 `cv_if (cv$Num n) _ _` >> Cases_on `n` >>
    simp[cv_if_def, c2n_def],
    simp[cv_if_def, c2n_def]]
QED

Definition native_power_two_def:
  native_power_two n = 2 ** MIN n 4096
End

Theorem cv_exp_native_eq:
  cv_exp b e =
    if cv$c2n b = 2 /\ cv$c2n e < 4097 then cv$Num (native_power_two (cv$c2n e))
    else cv_exp b e
Proof
  Cases_on `cv$c2n e < 4096` >>
  rw[native_power_two_def, cv_exp_def, arithmeticTheory.MIN_DEF] >>
  `cv$c2n e = 4096` by decide_tac >> simp[]
QED

Definition test_result_summary_def:
  test_result_summary (res : unit + vyperState$exception) =
    case res of
      INL _ => (T, "")
    | INR ex => (F,
        case ex of
          Error (RuntimeError message) => "RuntimeError: " ++ message
        | Error (TypeError message) => "TypeError: " ++ message
        | Error (RevertData _) => "RevertData"
        | AssertException message => "AssertException: " ++ message
        | BreakException => "BreakException"
        | ContinueException => "ContinueException"
        | ReturnException _ => "ReturnException"
        | HaltException => "HaltException")
End

val () = cv_auto_trans test_result_summary_def;

Definition cv_parse_initial_code_def:
  cv_parse_initial_code code = cv_parse_code (cv$Num 0) (cv$Num 0) code
End

val entry = prim_mk_const {Thy = "vyperTestNative", Name = "cv_run_test_native"};
val frontend = prim_mk_const
  {Thy = "jsonToVyperCV", Name = "cv_translate_annotated_ast"};
val summary = prim_mk_const
  {Thy = "vyperTestEmit", Name = "cv_test_result_summary"};
val keccak = prim_mk_const {Thy = "keccak", Name = "cv_Keccak_256_w64"};
val parse_code = prim_mk_const {Thy = "vfmCompute", Name = "cv_parse_code"};
val initial_msg_params =
  prim_mk_const {Thy = "vfmCompute", Name = "cv_initial_msg_params"};
val parse_initial_code = lhs (concl (SPEC_ALL cv_parse_initial_code_def)) |> rator;
val word_ops = ["cv_word_and", "cv_word_or", "cv_word_xor"];
fun cv_prim name = prim_mk_const {Thy = "cv_prim", Name = name};
fun head_of th = fst (strip_comb (lhs (concl (SPEC_ALL th))));
fun has_head constants th = List.exists (aconv (head_of th)) constants;
val omitted = map cv_prim (word_ops @ map (fn name => name ^ "_loop") word_ops);
fun add_equation (th,acc) =
  if has_head omitted th orelse List.exists (aconv (head_of th) o head_of) acc
  then acc else th :: acc;
val equations = List.foldl add_equation []
  (cv_eqs_for entry @ cv_eqs_for frontend @ cv_eqs_for summary);
val (keccak_equations,after_keccak) =
  List.partition (has_head (map head_of (cv_eqs_for keccak))) equations;
val (parse_equations,runner_equations) =
  List.partition (has_head (map head_of (cv_eqs_for parse_code))) after_keccak;
val exponent = prim_mk_const {Thy = "cv", Name = "cv_exp"};
val () = if List.exists (has_head [exponent]) equations then ()
         else raise Fail "runner no longer emits cv_exp";
val exponent_equation =
  CONV_RULE (RAND_CONV (RAND_CONV (REWR_CONV cv_exp_eq))) cv_exp_native_eq;
val () = print ("Emitting run_test: " ^ Int.toString (length equations) ^
                " CV equations\n");

(* Stable distinct SML names also avoid punctuation in record accessor names. *)
fun register (i,th) = let
  val c = head_of th
  val name = if aconv c keccak then #Name (dest_thy_const c)
             else "cvfun" ^ Int.toString i
in
  ConstMapML.prim_insert (c, (false, "RunTest", name, type_of c))
end;
val () = List.app register (Lib.enumerate 0 equations);
val () = ConstMapML.prim_insert
  (parse_initial_code, (false,"RunTest","cv_parse_initial_code",type_of parse_initial_code));
fun number c name =
  ConstMapML.prim_insert (c, (false, "num", name, type_of c));
val () = List.app (fn (c,n) => number c n)
  [(``$+ : num -> num -> num``, "add"),
   (``$- : num -> num -> num``, "sub"),
   (``$* : num -> num -> num``, "mul"),
   (``$DIV``, "divide"), (``$MOD``, "modulo"),
   (``$< : num -> num -> bool``, "less"), (``SUC``, "suc")];
val () = number ``native_power_two`` "power_two";

val primitives =
  [cv_fst_def, cv_snd_def, cv_ispair_def, c2n_def,
   cv_add_def, cv_sub_def, cv_mul_def, cv_div_def, cv_mod_def,
   cv_eq_def, cv_lt_def];
val normalize = REWRITE_RULE [cv_if_native, GSYM arithmeticTheory.ONE];
fun cache_initial_parse th =
  if has_head [initial_msg_params] th then
    let val cached = REWRITE_RULE [GSYM cv_parse_initial_code_def] th in
      if aconv (concl th) (concl cached)
      then raise Fail "initial_msg_params no longer starts the parser with an empty map at PC zero"
      else cached
    end
  else th;
(* EmitML's DEFN path builds its nonfix declaration from HOL names, ignoring
   ConstMapML renaming. Print the private equations with its public printer
   instead, so dotted record-accessor names never enter that declaration. *)
fun register_primitive constructor c =
  ConstMapML.prim_insert
    (c, (constructor, "RunTest", #Name (dest_thy_const c), type_of c));
val () = List.app (register_primitive false o head_of)
  (List.concat (map (CONJUNCTS o SPEC_ALL) primitives));
val () = List.app (fn name => register_primitive true
  (prim_mk_const {Thy = "cv", Name = name})) ["Num","Pair"];
val () = List.app (register_primitive false o cv_prim) word_ops;
local
  open HOLPP
  fun token (PrettyString s) = s
    | token (PrettyStringWithWidth (s,_)) = s
    | token _ = ""
in
  (* Match EmitML's numeral block before it is laid out as SML text. *)
  fun typed_numerals (PrettyBlock (indent,consistent,context,parts)) =
    let
      fun descend () =
        PrettyBlock (indent,consistent,context,map typed_numerals parts)
    in
      case parts of
        [left,call,PrettyBreak (0,0),payload,right] =>
          let val s = token payload in
            if token left = "(" andalso token right = ")" andalso
               (token call = "fromString " orelse token call = "numML.fromString ") andalso
               size s > 2 andalso String.isPrefix "\"" s andalso String.isSuffix "\"" s
            then
              let val digits = String.substring (s,1,size s - 2) in
                if CharVector.all Char.isDigit digits
                then add_string ("(" ^ digits ^ " : num)")
                else descend ()
              end
            else descend ()
          end
      | _ => descend ()
    end
    | typed_numerals pretty = pretty
end;

fun print_equations equations = let
  fun native_exp th = if has_head [exponent] th then exponent_equation else th
  val chunks = ref []
  val th = !EmitML.reshape_thm_hook (LIST_CONJ (map (normalize o native_exp) equations))
  val () = PP.prettyPrint (fn s => chunks := s :: !chunks,75)
    (typed_numerals (EmitML.pp_defn_as_ML ["RunTest","num"] (concl th)))
in String.concat (List.rev (!chunks)) end;
val cv_runtime = let
  val source = TextIO.openIn "emit/cvRuntime.sml"
in TextIO.inputAll source before TextIO.closeIn source end;
val () = emitML ".emit" ("RunTest",
  [OPEN ["num"], MLSIG "type num = numML.num",
   DATATYPE `cv = Num num | Pair cv cv`] @
  map (DEFN o normalize) primitives @
  [MLSTRUCT cv_runtime,
   MLSTRUCT (print_equations keccak_equations),
   MLSTRUCT "val cv_Keccak_256_w64 = memoize_keccak cv_Keccak_256_w64",
   MLSTRUCT (print_equations parse_equations),
   MLSTRUCT ("val cv_parse_initial_code = memoize_parsed_code (" ^
             #3 (ConstMapML.apply parse_code) ^ " (Num ZERO) (Num ZERO))"),
   MLSTRUCT (print_equations (map cache_initial_parse runner_equations)),
   MLSIG "val run_test : bool -> cv -> cv",
   MLSTRUCT ("fun run_test live = with_parsed_code_cache (with_keccak_cache (" ^
             #3 (ConstMapML.apply entry) ^ " (Num (if live then 1 else 0))))"),
   MLSIG "val translate_annotated_ast : cv -> cv",
   MLSTRUCT ("val translate_annotated_ast = " ^ #3 (ConstMapML.apply frontend)),
   MLSIG "val test_result_summary : cv -> cv",
   MLSTRUCT ("val test_result_summary = " ^ #3 (ConstMapML.apply summary))]);

(* Derive constructor encoders from the actual registered CV representations.
   In particular, large records must not be encoded by guessing field order. *)
val constructors_out = TextIO.openOut ".emit/JsonConstructors.sml";
fun put s = TextIO.output (constructors_out,s);
fun quoted s = "\"" ^ String.toString s ^ "\"";
fun result_type ty =
  case total dom_rng ty of NONE => ty | SOME (_,r) => result_type r;
fun argument_types ty =
  case total dom_rng ty of NONE => [] | SOME (a,r) => a :: argument_types r;
fun key c = let val {Thy,Name,...} = dest_thy_const c
  in Thy ^ "." ^ Name end;
fun symbolic vars value = let
  val cvs = List.map (fn (i,_) => mk_var ("cvarg" ^ Int.toString i,cvSyntax.cv))
    (Lib.enumerate 0 vars)
  (* cv_rep_for translates variables trivially, before consulting its hypotheses.
     Abstract their from-functions in the resulting kernel-derived encoding. *)
  fun assumption (v,cv) =
    ASSUME (mk_eq (mk_comb (cv_typeLib.from_term_for (type_of v),v),cv))
  val assumptions = ListPair.map assumption (vars,cvs)
  val th = CONV_RULE (cv_rep_cv_tm_conv (PURE_REWRITE_CONV assumptions))
    (cv_rep_for [] value)
  val expr = cv_rep_cv_tm (concl th)
  fun tree tm =
    List.exists (aconv tm) cvs orelse
    (cvSyntax.is_cv_num tm andalso numSyntax.is_numeral (rand tm)) orelse
    (cvSyntax.is_cv_pair tm andalso
     let val (a,b) = cvSyntax.dest_cv_pair tm in tree a andalso tree b end)
  val () = if tree expr then ()
    else raise Fail ("non-constructor CV encoding: " ^ term_to_string expr)
in (cvs,expr) end;
fun encoder (vars,expr) = (
  put ("fn [" ^ String.concatWith "," (map (fst o dest_var) vars) ^ "] => ");
  PP.prettyPrint (fn s => put s,100)
    (typed_numerals (EmitML.pp_term_as_ML ["RunTest"] RIGHT expr));
  put " | _ => raise Fail \"constructor argument count\"");
val constructors = List.filter TypeBase.is_constructor
  (List.concat (map constants
    ["jsonAST","vyperTestRunner","vyperStateCheckpoint","contractABI","vyperAST"]));
val () = put "structure JsonConstructors = struct\nopen RunTestML\nval nodes = [\n";
val first_node = ref true;
fun emit_constructor c = let
  val tys = argument_types (type_of c)
  val vars = map (fn (i,ty) => mk_var ("arg" ^ Int.toString i,ty))
    (Lib.enumerate 0 tys)
  val () = ignore (cv_typeLib.from_to_thm_for (result_type (type_of c)))
  val encoded = symbolic vars (list_mk_comb (c,vars))
in
  if !first_node then first_node := false else put ",\n";
  put ("(" ^ quoted (key c) ^ ", "); encoder encoded; put ")"
end;
val () = List.app emit_constructor constructors;
val () = put "\n]\nval records = [\n";
val first_record = ref true;
fun emit_record c = let
  val ty = result_type (type_of c)
in if not (TypeBase.is_record_type ty) then () else let
  val fields = TypeBase.fields_of ty
  val vars = map (fn (i,(_,info)) =>
    mk_var ("field" ^ Int.toString i,#ty info)) (Lib.enumerate 0 fields)
  val labels = map #1 fields
  val value = TypeBase.mk_record (ty,ListPair.zip (labels,vars))
  val encoded = symbolic vars value
  val {Thy,Tyop,...} = dest_thy_type ty
in
  if !first_record then first_record := false else put ",\n";
  put ("(" ^ quoted (Thy ^ "." ^ Tyop) ^ ", [" ^
       String.concatWith "," (map quoted labels) ^ "], ");
  encoder encoded; put ")"
end end;
val () = List.app emit_record constructors;
val () = put "\n]\nend\n";
val () = TextIO.closeOut constructors_out;

(* Compile against the portable JSON implementation from the pinned HOL. *)
val () = OS.FileSys.mkDir ".emit/json" handle OS.SysErr _ => ();
val json_files =
  ["JSON.sml","JSONSource.sml","JSONParser.sig","JSONParser.sml",
   "JSONErrors.sig","JSONErrors.sml","JSONUtil.sig","JSONUtil.sml",
   "JSONDecode.sig","JSONDecode.sml"];
fun copy_json name = let
  val source = TextIO.openIn
    (OS.Path.concat (Globals.HOLDIR,"src/portableML/json/" ^ name))
  val content = TextIO.inputAll source
  val () = TextIO.closeIn source
  val dest = TextIO.openOut (".emit/json/" ^ name)
in TextIO.output (dest,content); TextIO.closeOut dest end;
val () = List.app copy_json json_files;
val json_mlb = TextIO.openOut ".emit/json-libs.mlb";
val () = TextIO.output (json_mlb,
  "$(SML_LIB)/basis/basis.mlb\n" ^
  String.concat (map (fn name => "json/" ^ name ^ "\n") json_files));
val () = TextIO.closeOut json_mlb;
