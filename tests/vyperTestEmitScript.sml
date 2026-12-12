(* Emit the equivalent native replay entry. *)
Theory vyperTestEmit
Ancestors
  vyperSmallStepCV
  vyperTestNative cv jsonToVyper vyperState vyperValueOperation
  jsonToVyperCV vfmCompute
  cv_std[qualified] bit[qualified] arithmetic
Libs
  EmitML cv_transLib cv_repLib cv_typeLib cv_miscLib cv_memLib

fun holbuild_extra_deps (_ : string list) = ();
val () = holbuild_extra_deps ["emit/cvRuntime.sml"];
fun holbuild_extra_outputs (_ : string list) = ();
val () = holbuild_extra_outputs
  [".emit/RunTestML.sig", ".emit/RunTestML.sml", ".emit/RunTestML.names.tsv",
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

Definition cv_lookup_path_def:
  cv_lookup_path path tree = cv_std$cv_lookup (cv$Num (path - 1)) tree
End

Definition cv_insert_path_def:
  cv_insert_path path value tree =
    cv_std$cv_insert (cv$Num (path - 1)) value tree
End

Theorem cv_lookup_native_eq:
  cv_std$cv_lookup k tree = cv_lookup_path (SUC (cv$c2n k)) tree
Proof
  Cases_on `k` >> simp[cv_lookup_path_def, c2n_def] >>
  CONV_TAC (BINOP_CONV (REWR_CONV cv_stdTheory.cv_lookup_def)) >>
  simp[cv_if_native, c2n_def]
QED

Theorem cv_insert_native_eq:
  cv_std$cv_insert k value tree = cv_insert_path (SUC (cv$c2n k)) value tree
Proof
  Cases_on `k` >> simp[cv_insert_path_def, c2n_def] >>
  CONV_TAC (BINOP_CONV (REWR_CONV cv_stdTheory.cv_insert_def)) >>
  simp[cv_if_native, c2n_def]
QED

Triviality cv_path_root:
  (cv$c2n (cv_lt (cv$Num 0) (cv$Num (path - 1))) = 0) <=> path < 2
Proof
  simp[c2n_def] >> decide_tac
QED

Triviality cv_path_right:
  ~(path < 2) ==>
  ((cv$c2n (cv_sub (cv$Num 1) (cv_mod (cv$Num (path - 1)) (cv$Num 2))) = 0) <=>
   ~ODD path)
Proof
  strip_tac >>
  `SUC (path - 1) = path` by decide_tac >>
  `~ODD path <=> ODD (path - 1)` by metis_tac[ODD] >>
  `(path - 1) MOD 2 < 2` by simp[MOD_LESS] >>
  simp[c2n_def, bitTheory.ODD_MOD2_LEM] >> decide_tac
QED

Triviality cv_path_descend:
  cv_div (cv_sub (cv$Num (path - 1)) (cv$Num 1)) (cv$Num 2) =
  cv$Num (DIV2 path - 1)
Proof
  Cases_on `path < 2`
  >- (`path = 0 \/ path = 1` by decide_tac >> gvs[DIV2_def]) >>
  `(1 * 2 + (path - 2)) DIV 2 = 1 + (path - 2) DIV 2`
    by simp[ADD_DIV_ADD_DIV] >>
  `1 * 2 + (path - 2) = path` by decide_tac >>
  `path - 1 - 1 = path - 2` by decide_tac >>
  gvs[DIV2_def]
QED

(* Keep the original constructor cases and rewrite only the path arithmetic. *)
fun path_equation path_def stock_def =
  SPEC_ALL path_def
  |> CONV_RULE (RAND_CONV (REWR_CONV stock_def))
  |> PURE_REWRITE_RULE [cv_if_native, cv_path_descend, GSYM path_def]
  |> SIMP_RULE (bool_ss ++ boolSimps.CONG_ss) [cv_path_root, cv_path_right];

Theorem cv_lookup_path_eq = path_equation cv_lookup_path_def cv_stdTheory.cv_lookup_def;
Theorem cv_insert_path_eq = path_equation cv_insert_path_def cv_stdTheory.cv_insert_def;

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

fun key c = let val {Thy,Name,...} = dest_thy_const c
  in Thy ^ "." ^ Name end;

fun source_pair (hol,th) = let
  val source = fst (strip_comb hol)
  val cv = fst (strip_comb (cv_rep_cv_tm (concl (UNDISCH_ALL th))))
in
  if is_const source andalso is_const cv andalso
     #Name (dest_thy_const cv) = "cv_" ^ #Name (dest_thy_const source)
  then SOME (key cv, key source)
  else NONE
end;
fun add_source ((cv,source), names) = let
  val name = case Redblackmap.peek (names, cv) of
      NONE => source
    | SOME previous => if previous = source then source else cv
in
  Redblackmap.insert (names, cv, name)
end;
val source_names = List.foldl add_source (Redblackmap.mkDict String.compare)
  (List.mapPartial source_pair (cv_memLib.cv_rep_thms ()));
fun source_name cv = Option.getOpt (Redblackmap.peek (source_names, cv), cv);

val names_out = TextIO.openOut ".emit/RunTestML.names.tsv";
val () = TextIO.output (names_out, "sml_symbol\tcv_constant\thol_constant\n");
fun register c name = let
  val cv = key c
in
  ConstMapML.prim_insert (c, (false, "RunTest", name, type_of c));
  TextIO.output (names_out, "RunTestML." ^ name ^ "\t" ^ cv ^ "\t" ^
                            source_name cv ^ "\n")
end;

(* Stable distinct SML names also avoid punctuation in record accessor names. *)
fun register_equation (i,th) = let
  val c = head_of th
  val name = if aconv c keccak then #Name (dest_thy_const c)
             else "cvfun" ^ Int.toString i
in
  register c name
end;
val path_replacements =
  [(cv_lookup_native_eq, cv_lookup_path_eq), (cv_insert_native_eq, cv_insert_path_eq)];
val () = List.app register_equation
  (Lib.enumerate 0 (equations @ List.map snd path_replacements));
val () = register parse_initial_code "cv_parse_initial_code";
val () = TextIO.closeOut names_out;
val () = List.app (fn (wrapper, _) =>
  if List.exists (has_head [head_of wrapper]) equations then ()
  else raise Fail "runner no longer emits a sparse-tree operation") path_replacements;
fun number c name =
  ConstMapML.prim_insert (c, (false, "num", name, type_of c));
val () = List.app (fn (c,n) => number c n)
  [(``$+ : num -> num -> num``, "add"),
   (``$- : num -> num -> num``, "sub"),
   (``$* : num -> num -> num``, "mul"),
   (``$DIV``, "divide"), (``$MOD``, "modulo"),
   (``$< : num -> num -> bool``, "less"), (``SUC``, "suc")];
val () = number ``native_power_two`` "power_two";
val () = number ``DIV2`` "half";
val () = number ``ODD`` "odd";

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
  fun native_equations th =
    if has_head [exponent] th then [exponent_equation]
    else
      case List.find (fn (wrapper, _) => has_head [head_of wrapper] th) path_replacements of
        NONE => [th]
      | SOME (wrapper, loop) => [wrapper, loop]
  val chunks = ref []
  val th = !EmitML.reshape_thm_hook
    (LIST_CONJ (map normalize (List.concat (map native_equations equations))))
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
