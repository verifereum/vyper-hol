(* JsonASTDecodeFn.sml - Parse JSON through a portable term backend
 *
 * This is a dead simple parser that mirrors JSON structure exactly.
 * NO semantic decisions (msg.sender recognition, loop bounds, etc.)
 * Those are handled in jsonToVyperScript.sml (Phase 3).
 *)

functor JsonASTDecodeFn (B : jsonImportTerm) : sig
  type term = B.term
  type hol_type = B.hol_type
  val annotated_ast : term JSONDecode.decoder
  val wrapped_annotated_ast : term JSONDecode.decoder
  val storage_layout : term JSONDecode.decoder
  val json_expr : term JSONDecode.decoder
  val count_expr : term JSONDecode.decoder
end = struct

open B JSONDecode
structure Bounds = JsonWildcardBoundsFn (B)

infixr 0 $
fun f $ x = f x
fun I x = x
fun fst (x, _) = x
fun snd (_, y) = y

(* The type is the option's element type, not the option type itself. *)
fun lift_option ty f NONE = mk_none ty
  | lift_option ty f (SOME x) = mk_some (f x)

(* ===== Term Helpers ===== *)

fun jastk s = constant{Thy="jsonAST",Name=s}
fun jasty s = named_type{Thy="jsonAST",Tyop=s};

(* nsid: namespaced identifier (num option # string) *)
fun mk_nsid (src_id_opt, name) =
  mk_pair(src_id_opt, fromMLstring name);

(* ===== Types ===== *)

val json_type_ty = jasty "json_type"
val json_type_annotation_ty = jasty "json_type_annotation"
val json_expr_ty = jasty "json_expr"
val json_keyword_ty = jasty "json_keyword"
val json_stmt_ty = jasty "json_stmt"
val json_target_ty = jasty "json_target"
val json_arg_ty = jasty "json_arg"
val json_interface_func_ty = jasty "json_interface_func"
val json_import_info_ty = jasty "json_import_info"
val json_toplevel_ty = jasty "json_toplevel"

(* ===== Type Constructors ===== *)

val JT_Named_tm = jastk "JT_Named"
val JT_Integer_tm = jastk "JT_Integer"
val JT_BytesM_tm = jastk "JT_BytesM"
val JT_String_tm = jastk "JT_String"
val JT_StringUnbounded_tm = jastk "JT_StringUnbounded"
val JT_BytesUnbounded_tm = jastk "JT_BytesUnbounded"
val JT_Bytes_tm = jastk "JT_Bytes"
val JT_StringInf_tm = jastk "JT_StringInf"
val JT_BytesInf_tm = jastk "JT_BytesInf"
val JT_StaticArray_tm = jastk "JT_StaticArray"
val JT_DynArray_tm = jastk "JT_DynArray"
val JT_DynArrayWildcard_tm = jastk "JT_DynArrayWildcard"
val JT_Struct_tm = jastk "JT_Struct"
val JT_Flag_tm = jastk "JT_Flag"
val JT_Interface_tm = jastk "JT_Interface"
val JT_Tuple_tm = jastk "JT_Tuple"
val JT_HashMap_tm = jastk "JT_HashMap"
val JT_None_tm = jastk "JT_None"

fun mk_JT_Named (sid_opt, s) = list_mk_comb(JT_Named_tm, [sid_opt, fromMLstring s])
fun mk_JT_Integer (bits, is_signed) =
  list_mk_comb(JT_Integer_tm, [bits, mk_bool is_signed])
fun mk_JT_BytesM m = mk_comb(JT_BytesM_tm, m)
fun mk_JT_String len = mk_comb(JT_String_tm, len)
fun mk_JT_Bytes len = mk_comb(JT_Bytes_tm, len)
fun mk_JT_StaticArray (vt, len) = list_mk_comb(JT_StaticArray_tm, [vt, len])
fun mk_JT_DynArray (vt, len) = list_mk_comb(JT_DynArray_tm, [vt, len])
fun mk_JT_Struct (sid_opt, s) = list_mk_comb(JT_Struct_tm, [sid_opt, fromMLstring s])
fun mk_JT_Flag (sid_opt, s) = list_mk_comb(JT_Flag_tm, [sid_opt, fromMLstring s])
fun mk_JT_Interface (sid_opt, s) =
  list_mk_comb(JT_Interface_tm, [sid_opt, fromMLstring s])
fun mk_JT_Tuple ts = mk_comb(JT_Tuple_tm, mk_list(ts, json_type_ty))
fun mk_JT_HashMap (kt, vt) = list_mk_comb(JT_HashMap_tm, [kt, vt])

(* ===== Type Annotation Constructors ===== *)

val JTA_Named_tm = jastk "JTA_Named"
val JTA_Integer_tm = jastk "JTA_Integer"
val JTA_BytesM_tm = jastk "JTA_BytesM"
val JTA_String_tm = jastk "JTA_String"
val JTA_Bytes_tm = jastk "JTA_Bytes"
val JTA_StringInf_tm = jastk "JTA_StringInf"
val JTA_BytesInf_tm = jastk "JTA_BytesInf"
val JTA_StaticArray_tm = jastk "JTA_StaticArray"
val JTA_DynArray_tm = jastk "JTA_DynArray"
val JTA_Qualified_tm = jastk "JTA_Qualified"
val JTA_Tuple_tm = jastk "JTA_Tuple"
val JTA_None_tm = jastk "JTA_None"

fun mk_JTA_Named s = mk_comb(JTA_Named_tm, fromMLstring s)
fun mk_JTA_Integer (bits, is_signed) =
  list_mk_comb(JTA_Integer_tm, [bits, mk_bool is_signed])
fun mk_JTA_BytesM m = mk_comb(JTA_BytesM_tm, m)
fun mk_JTA_String len = mk_comb(JTA_String_tm, len)
fun mk_JTA_Bytes len = mk_comb(JTA_Bytes_tm, len)
fun mk_JTA_StaticArray (vt, len) = list_mk_comb(JTA_StaticArray_tm, [vt, len])
fun mk_JTA_DynArray (vt, len) = list_mk_comb(JTA_DynArray_tm, [vt, len])
fun mk_JTA_Qualified (path, name) =
  list_mk_comb(JTA_Qualified_tm,
    [mk_list(List.map fromMLstring path, string_ty), fromMLstring name])
fun mk_JTA_Tuple ts =
  mk_comb(JTA_Tuple_tm, mk_list(ts, json_type_annotation_ty))

(* ===== Operator Constructors ===== *)

val JBop_Add_tm = jastk "JBop_Add"
val JBop_Sub_tm = jastk "JBop_Sub"
val JBop_Mult_tm = jastk "JBop_Mult"
val JBop_Div_tm = jastk "JBop_Div"
val JBop_FloorDiv_tm = jastk "JBop_FloorDiv"
val JBop_Mod_tm = jastk "JBop_Mod"
val JBop_Pow_tm = jastk "JBop_Pow"
val JBop_And_tm = jastk "JBop_And"
val JBop_Or_tm = jastk "JBop_Or"
val JBop_BitAnd_tm = jastk "JBop_BitAnd"
val JBop_BitOr_tm = jastk "JBop_BitOr"
val JBop_BitXor_tm = jastk "JBop_BitXor"
val JBop_LShift_tm = jastk "JBop_LShift"
val JBop_RShift_tm = jastk "JBop_RShift"
val JBop_Eq_tm = jastk "JBop_Eq"
val JBop_NotEq_tm = jastk "JBop_NotEq"
val JBop_Lt_tm = jastk "JBop_Lt"
val JBop_LtE_tm = jastk "JBop_LtE"
val JBop_Gt_tm = jastk "JBop_Gt"
val JBop_GtE_tm = jastk "JBop_GtE"
val JBop_In_tm = jastk "JBop_In"
val JBop_NotIn_tm = jastk "JBop_NotIn"

val JUop_USub_tm = jastk "JUop_USub"
val JUop_Not_tm = jastk "JUop_Not"
val JUop_Invert_tm = jastk "JUop_Invert"

val JBoolop_And_tm = jastk "JBoolop_And"
val JBoolop_Or_tm = jastk "JBoolop_Or"

(* ===== Expression Constructors ===== *)

val JE_Int_tm = jastk "JE_Int"
val JE_Decimal_tm = jastk "JE_Decimal"
val JE_Str_tm = jastk "JE_Str"
val JE_GenericStr_tm = jastk "JE_GenericStr"
val JE_Bytes_tm = jastk "JE_Bytes"
val JE_HexBytes_tm = jastk "JE_HexBytes"
val JE_Hex_tm = jastk "JE_Hex"
val JE_Bool_tm = jastk "JE_Bool"
val JE_Ellipsis_tm = jastk "JE_Ellipsis"
val JE_Name_tm = jastk "JE_Name"
val JE_Attribute_tm = jastk "JE_Attribute"
val JE_Subscript_tm = jastk "JE_Subscript"
val JE_NamedExpr_tm = jastk "JE_NamedExpr"
val JE_BinOp_tm = jastk "JE_BinOp"
val JE_Compare_tm = jastk "JE_Compare"
val JE_BoolOp_tm = jastk "JE_BoolOp"
val JE_UnaryOp_tm = jastk "JE_UnaryOp"
val JE_IfExp_tm = jastk "JE_IfExp"
val JE_Tuple_tm = jastk "JE_Tuple"
val JE_List_tm = jastk "JE_List"
val JE_Call_tm = jastk "JE_Call"
val JE_ExtCall_tm = jastk "JE_ExtCall"
val JE_StaticCall_tm = jastk "JE_StaticCall"

val JKeyword_tm = jastk "JKeyword"

fun mk_JE_Int (v, ty) = list_mk_comb(JE_Int_tm, [v, ty])
fun mk_JE_Decimal s = mk_comb(JE_Decimal_tm, fromMLstring s)
fun mk_JE_Str (len, v) = list_mk_comb(JE_Str_tm, [len, fromMLstring v])
fun mk_JE_GenericStr v = mk_comb(JE_GenericStr_tm, fromMLstring v)
fun mk_JE_Bytes (len, v) = list_mk_comb(JE_Bytes_tm, [len, fromMLstring v])
fun mk_JE_HexBytes (len, v) = list_mk_comb(JE_HexBytes_tm, [len, fromMLstring v])

(* Bytes in a hex literal's value, as translate_expr reads it:
   hex_string_to_bytes (FILTER isHexDigit (strip_0x hex)). *)
fun hex_byte_length v =
  let val digits = if String.isPrefix "0x" v then String.extract (v, 2, NONE) else v
  in List.length (List.filter Char.isHexDigit (String.explode digits)) div 2 end
fun mk_JE_Hex (s, ty) = list_mk_comb(JE_Hex_tm, [fromMLstring s, ty])
fun mk_JE_Bool b = mk_comb(JE_Bool_tm, mk_bool b)
fun mk_JE_Name (s, tc_opt, src_id_opt, ty) =
  list_mk_comb(JE_Name_tm, [fromMLstring s,
                           lift_option string_ty fromMLstring tc_opt,
                           src_id_opt, ty])
fun mk_JE_Attribute (e, attr, tc_opt, base_ty_name_opt, base_tc_opt, src_id_opt, ty) =
  list_mk_comb(JE_Attribute_tm, [e, fromMLstring attr,
                                 lift_option string_ty fromMLstring tc_opt,
                                 lift_option string_ty fromMLstring base_ty_name_opt,
                                 lift_option string_ty fromMLstring base_tc_opt,
                                 src_id_opt, ty])
fun mk_JE_Subscript (e1, e2, ty) = list_mk_comb(JE_Subscript_tm, [e1, e2, ty])
fun mk_JE_NamedExpr (e1, e2) = list_mk_comb(JE_NamedExpr_tm, [e1, e2])
fun mk_JE_BinOp (l, op_tm, r, ty) = list_mk_comb(JE_BinOp_tm, [l, op_tm, r, ty])
fun mk_JE_Compare (l, op_tm, r) =
  list_mk_comb(JE_Compare_tm, [l, op_tm, r])
fun mk_JE_BoolOp (op_tm, es) = list_mk_comb(JE_BoolOp_tm, [op_tm, mk_list(es, json_expr_ty)])
fun mk_JE_UnaryOp (op_tm, e, ty) = list_mk_comb(JE_UnaryOp_tm, [op_tm, e, ty])
fun mk_JE_IfExp (test, body, els, ty) = list_mk_comb(JE_IfExp_tm, [test, body, els, ty])
fun mk_JE_Tuple (es, ty) = list_mk_comb(JE_Tuple_tm, [mk_list(es, json_expr_ty), ty])
fun mk_JE_List (es, ty) = list_mk_comb(JE_List_tm, [mk_list(es, json_expr_ty), ty])
fun mk_JE_Call (func, args, kwargs, ty, src_id_opt_tm) =
  list_mk_comb(JE_Call_tm, [func, mk_list(args, json_expr_ty),
                            mk_list(kwargs, json_keyword_ty), ty, src_id_opt_tm])
fun mk_JE_ExtCall (func_name, func_src, arg_types, ret_ty, target, args, keywords) =
  list_mk_comb(JE_ExtCall_tm, [fromMLstring func_name, func_src,
                               mk_list(arg_types, json_type_ty),
                               ret_ty, target, mk_list(args, json_expr_ty),
                               mk_list(keywords, json_keyword_ty)])
fun mk_JE_StaticCall (func_name, func_src, arg_types, ret_ty, target, args, keywords) =
  list_mk_comb(JE_StaticCall_tm, [fromMLstring func_name, func_src,
                                  mk_list(arg_types, json_type_ty),
                                  ret_ty, target, mk_list(args, json_expr_ty),
                                  mk_list(keywords, json_keyword_ty)])
fun mk_JKeyword (arg, v) = list_mk_comb(JKeyword_tm, [fromMLstring arg, v])

(* ===== Statement Constructors ===== *)

val JS_Pass_tm = jastk "JS_Pass"
val JS_Break_tm = jastk "JS_Break"
val JS_Continue_tm = jastk "JS_Continue"
val JS_Expr_tm = jastk "JS_Expr"
val JS_Return_tm = jastk "JS_Return"
val JS_Raise_tm = jastk "JS_Raise"
val JS_Assert_tm = jastk "JS_Assert"
val JS_Log_tm = jastk "JS_Log"
val JS_If_tm = jastk "JS_If"
val JS_For_tm = jastk "JS_For"
val JS_Assign_tm = jastk "JS_Assign"
val JS_AnnAssign_tm = jastk "JS_AnnAssign"
val JS_AugAssign_tm = jastk "JS_AugAssign"
val JS_Append_tm = jastk "JS_Append"
val JS_Extend_tm = jastk "JS_Extend"

fun mk_JS_Expr e = mk_comb(JS_Expr_tm, e)
fun mk_JS_Return eopt = mk_comb(JS_Return_tm, lift_option json_expr_ty I eopt)
fun mk_JS_Raise eopt = mk_comb(JS_Raise_tm, lift_option json_expr_ty I eopt)
fun mk_JS_Assert (test, msgopt) =
  list_mk_comb(JS_Assert_tm, [test, lift_option json_expr_ty I msgopt])
fun mk_JS_Log ((alias_opt, src, name), args) =
  let
    val event_ref =
      mk_pair(lift_option string_ty fromMLstring alias_opt,
              mk_nsid(src, name))
  in
    list_mk_comb(JS_Log_tm, [event_ref, mk_list(args, json_expr_ty)])
  end
fun mk_JS_If (test, body, els) =
  list_mk_comb(JS_If_tm, [test, mk_list(body, json_stmt_ty), mk_list(els, json_stmt_ty)])
fun mk_JS_For (var, ty, ann, iter, body) =
  list_mk_comb(JS_For_tm,
    [fromMLstring var, ty, ann, iter, mk_list(body, json_stmt_ty)])
fun mk_JS_Assign (tgt, v) = list_mk_comb(JS_Assign_tm, [tgt, v])
fun mk_JS_AnnAssign (var, ty, ann, v) =
  list_mk_comb(JS_AnnAssign_tm, [fromMLstring var, ty, ann, v])
fun mk_JS_AugAssign (tgt, op_tm, v) = list_mk_comb(JS_AugAssign_tm, [tgt, op_tm, v])
fun mk_JS_Append (tgt, v) = list_mk_comb(JS_Append_tm, [tgt, v])
fun mk_JS_Extend (tgt, v) = list_mk_comb(JS_Extend_tm, [tgt, v])

(* ===== Iterator Constructors ===== *)

val JIter_Range_tm = jastk "JIter_Range"
val JIter_Array_tm = jastk "JIter_Array"

fun mk_JIter_Range (args, boundopt) =
  list_mk_comb(JIter_Range_tm,
    [args, lift_option json_expr_ty I boundopt])
fun mk_JIter_Array (e, ty) = list_mk_comb(JIter_Array_tm, [e, ty])

(* ===== Target Constructors ===== *)

val JBT_Name_tm = jastk "JBT_Name"
val JBT_TopLevelName_tm = jastk "JBT_TopLevelName"
val JBT_Subscript_tm = jastk "JBT_Subscript"
val JBT_Attribute_tm = jastk "JBT_Attribute"
val JTgt_Base_tm = jastk "JTgt_Base"
val JTgt_Tuple_tm = jastk "JTgt_Tuple"

fun mk_JBT_Name s = mk_comb(JBT_Name_tm, fromMLstring s)
fun mk_JBT_TopLevelName nsid = mk_comb(JBT_TopLevelName_tm, nsid)
fun mk_JBT_Subscript (bt, e) = list_mk_comb(JBT_Subscript_tm, [bt, e])
fun mk_JBT_Attribute (bt, attr) = list_mk_comb(JBT_Attribute_tm, [bt, fromMLstring attr])
fun mk_JTgt_Base bt = mk_comb(JTgt_Base_tm, bt)
fun mk_JTgt_Tuple ts = mk_comb(JTgt_Tuple_tm, mk_list(ts, json_target_ty))

(* ===== Top-level Constructors ===== *)

val JArg_tm = jastk "JArg"
val JFuncType_tm = jastk "JFuncType"
val JVT_Type_tm = jastk "JVT_Type"
val JVT_HashMap_tm = jastk "JVT_HashMap"
val JTL_FunctionDef_tm = jastk "JTL_FunctionDef"
val JTL_VariableDecl_tm = jastk "JTL_VariableDecl"
val JTL_HashMapDecl_tm = jastk "JTL_HashMapDecl"
val JTL_EventDef_tm = jastk "JTL_EventDef"
val JTL_ErrorDef_tm = jastk "JTL_ErrorDef"
val JTL_StructDef_tm = jastk "JTL_StructDef"
val JTL_FlagDef_tm = jastk "JTL_FlagDef"
val JInterfaceFunc_tm = jastk "JInterfaceFunc"
val JTL_InterfaceDef_tm = jastk "JTL_InterfaceDef"
val JTL_Import_tm = jastk "JTL_Import"
val JTL_ExportsDecl_tm = jastk "JTL_ExportsDecl"
val JTL_InitializesDecl_tm = jastk "JTL_InitializesDecl"
val JTL_UsesDecl_tm = jastk "JTL_UsesDecl"
val JTL_ImplementsDecl_tm = jastk "JTL_ImplementsDecl"
val JImportInfo_tm = jastk "JImportInfo"
val JModule_tm = jastk "JModule"
val JImportedModule_tm = jastk "JImportedModule"
val JAnnotatedAST_tm = jastk "JAnnotatedAST"

fun mk_JArg (name, ty, ann) =
  list_mk_comb(JArg_tm, [fromMLstring name, ty, ann])
fun mk_JFuncType (argtys, retty) =
  list_mk_comb(JFuncType_tm, [mk_list(argtys, json_type_ty), retty])
fun mk_JVT_Type ty = mk_comb(JVT_Type_tm, ty)
fun mk_JVT_HashMap (kt, vt) = list_mk_comb(JVT_HashMap_tm, [kt, vt])
fun mk_JTL_FunctionDef
    (name, decs, override_aliases, args, defaults, func_type, ret_ann, body) =
  list_mk_comb(JTL_FunctionDef_tm,
    [fromMLstring name,
     mk_list(List.map fromMLstring decs, string_ty),
     mk_list(List.map fromMLstring override_aliases, string_ty),
     mk_list(args, json_arg_ty),
     mk_list(defaults, json_expr_ty),
     func_type,
     ret_ann,
     mk_list(body, json_stmt_ty)])
fun mk_JTL_VariableDecl (name, ty, ann_ty, is_public, is_immutable, is_transient, is_reentrant, valopt, getter_base) =
  list_mk_comb(JTL_VariableDecl_tm,
    [fromMLstring name, ty, ann_ty, mk_bool is_public, mk_bool is_immutable,
     mk_bool is_transient, mk_bool is_reentrant,
     lift_option json_expr_ty I valopt, lift_option json_expr_ty I getter_base])
fun mk_JTL_HashMapDecl (name, kt, vt, is_public, is_transient, is_reentrant) =
  list_mk_comb(JTL_HashMapDecl_tm,
    [fromMLstring name, kt, vt, mk_bool is_public, mk_bool is_transient,
     mk_bool is_reentrant])
val event_arg_ty = mk_prod(json_arg_ty, bool_ty)
fun mk_JTL_EventDef (name, args) =
  list_mk_comb(JTL_EventDef_tm, [fromMLstring name, mk_list(args, event_arg_ty)])
fun mk_JTL_ErrorDef (name, args) =
  list_mk_comb(JTL_ErrorDef_tm, [fromMLstring name, mk_list(args, json_arg_ty)])
fun mk_JTL_StructDef (name, args) =
  list_mk_comb(JTL_StructDef_tm, [fromMLstring name, mk_list(args, json_arg_ty)])
fun mk_JTL_FlagDef (name, members) =
  list_mk_comb(JTL_FlagDef_tm,
    [fromMLstring name, mk_list(List.map fromMLstring members, string_ty)])
fun mk_JInterfaceFunc (name, args, ret_ty, decorators) =
  list_mk_comb(JInterfaceFunc_tm,
    [fromMLstring name,
     mk_list(args, json_arg_ty),
     ret_ty,
     mk_list(List.map fromMLstring decorators, string_ty)])
fun mk_JTL_InterfaceDef (name, funcs) =
  list_mk_comb(JTL_InterfaceDef_tm,
    [fromMLstring name, mk_list(funcs, json_interface_func_ty)])
fun mk_JImportInfo (alias, src_id, qual_name, resolved_path) =
  list_mk_comb(JImportInfo_tm,
    [fromMLstring alias, src_id, fromMLstring qual_name,
     fromMLstring resolved_path])
fun mk_JTL_Import infos =
  mk_comb(JTL_Import_tm, mk_list(infos, json_import_info_ty))
fun mk_JTL_ExportsDecl ann = mk_comb(JTL_ExportsDecl_tm, ann)
fun mk_JTL_InitializesDecl ann = mk_comb(JTL_InitializesDecl_tm, ann)
fun mk_JTL_UsesDecl ann = mk_comb(JTL_UsesDecl_tm, ann)
fun mk_JTL_ImplementsDecl ann = mk_comb(JTL_ImplementsDecl_tm, ann)
fun mk_JModule (src_id, nr_default, tls) =
  list_mk_comb(JModule_tm,
    [src_id, mk_bool nr_default, mk_list(tls, json_toplevel_ty)])
fun mk_JImportedModule (src_id_tm, path, resolved_path, nr_default, body) =
  list_mk_comb(JImportedModule_tm,
    [src_id_tm, fromMLstring path, fromMLstring resolved_path,
     mk_bool nr_default, mk_list(body, json_toplevel_ty)])
fun mk_JAnnotatedAST (main_ast, imports) =
  list_mk_comb(JAnnotatedAST_tm,
    [main_ast,
     mk_list(imports, mk_type("json_imported_module", []))])

(* ===== Decoder Helpers ===== *)

(* Helper to check a field equals a specific string *)
fun check cd pred err d =
  andThen cd (fn x => if pred x then d else fail err)

(* A restriction must not select another arm of a decoder choice. *)
exception UnsupportedFrontend of string * JSON.value
fun refuse msg = ofRaw (fn json => raise UnsupportedFrontend (msg, json))
fun restrict cd pred msg d = andThen cd (fn x => if pred x then d else refuse msg)
fun frontend_decoder d = ofRaw (fn json => decode d json
  handle UnsupportedFrontend (msg, node) => decode (fail msg) node)

fun check_field lab req =
  check (field lab string) (fn s => s = req) (lab ^ " not " ^ req)

fun check_ast_type req = check_field "ast_type" req

fun achoose err ls = orElse(choose ls, fail err)

(* Convert ML integers to natural-number terms. *)
fun mk_num_from_int n = natural (IntInf.fromInt n)
val mk_num_from_largeint = natural

val numtm : term decoder = JSONDecode.map mk_num_from_largeint intInf

(* Preserve signed, arbitrary-precision JSON integers. *)
val inttm : term decoder = JSONDecode.map integer intInf

(* Preserve whether declaration-source metadata was absent or explicitly
   supplied. Source ID interpretation belongs to jsonToVyper. *)
val JMissingSource_tm = jastk "JMissingSource"
val JExplicitSource_tm = jastk "JExplicitSource"

val source_ref_tm : term decoder =
  JSONDecode.map (fn src_id => mk_comb (JExplicitSource_tm, src_id)) inttm
(* ===== Type Decoders ===== *)

(* Decode typeclass string to constructor *)
(* Main type decoder - handles all json_type cases *)
fun d_json_type () : term decoder = let
  val nominal_name =
    tuple2 (orElse (JSONDecode.map mk_some
                    (field "type_decl_node" $ field "source_id" inttm),
                    succeed (mk_none int_ty)),
            field "name" string)
  fun array_type ctor =
    JSONDecode.map ctor $
      tuple2 (field "value_type" (delay d_json_type), field "length" numtm)
  val dynarray_type =
    andThen (field "value_type" (delay d_json_type)) (fn element =>
      field "length" $ orElse (
        JSONDecode.map (fn n => mk_JT_DynArray (element, n)) numtm,
        check string (fn s => s = "...") "not a wildcard length" $
          succeed (mk_comb (JT_DynArrayWildcard_tm, element))))
in achoose "json_type" [
  (* Integer: has typeclass "integer", bits and is_signed fields *)
  check (field "typeclass" string) (fn s => s = "integer") "not integer" $
    JSONDecode.map (fn (bits, is_signed) => mk_JT_Integer(bits, is_signed)) $
    tuple2 (field "bits" numtm, field "is_signed" bool),

  (* bytes_m: has typeclass "bytes_m" and m field *)
  check (field "typeclass" string) (fn s => s = "bytes_m") "not bytes_m" $
    JSONDecode.map mk_JT_BytesM (field "m" numtm),

  (* JSON ABI imports use "..." for an unknown dynamic bound. Preserve that
     distinction until the external call's concrete argument/result is known. *)
  check (field "name" string) (fn s => s = "String") "not String" $
    achoose "invalid String length" [
      JSONDecode.map mk_JT_String (field "length" numtm),
      check (field "length" string) (fn s => s = "...") "not unbounded String" $
        succeed JT_StringUnbounded_tm,
      check (field "length" string) (fn s => s = "INF") "not String[INF]" $
        succeed JT_StringInf_tm
    ],

  check (field "name" string) (fn s => s = "Bytes") "not Bytes" $
    achoose "invalid Bytes length" [
      JSONDecode.map mk_JT_Bytes (field "length" numtm),
      check (field "length" string) (fn s => s = "...") "not unbounded Bytes" $
        succeed JT_BytesUnbounded_tm,
      check (field "length" string) (fn s => s = "INF") "not Bytes[INF]" $
        succeed JT_BytesInf_tm
    ],

  (* Static array: typeclass = "static_array" or "$SArray" *)
  check (field "typeclass" string) (fn s => s = "static_array" orelse s = "$SArray") "not static_array" $
    array_type mk_JT_StaticArray,

  (* Dynamic array: typeclass = "dynamic_array" or name = "DynArray" *)
  check (field "typeclass" string) (fn s => s = "dynamic_array") "not dynamic_array" $
    dynarray_type,

  check (field "name" string) (fn s => s = "DynArray") "not DynArray" $
    dynarray_type,

  (* Struct: typeclass = "struct" *)
  check (field "typeclass" string) (fn s => s = "struct") "not struct" $
    JSONDecode.map mk_JT_Struct nominal_name,

  (* Flag: typeclass = "flag" *)
  check (field "typeclass" string) (fn s => s = "flag") "not flag" $
    JSONDecode.map mk_JT_Flag nominal_name,

  (* Tuple: typeclass = "tuple" *)
  check (field "typeclass" string) (fn s => s = "tuple") "not tuple" $
    JSONDecode.map mk_JT_Tuple (field "member_types" (array (delay d_json_type))),

  (* HashMap: typeclass = "hashmap" *)
  check (field "typeclass" string) (fn s => s = "hashmap") "not hashmap" $
    JSONDecode.map (fn (kt, vt) => mk_JT_HashMap(kt, vt)) $
    tuple2 (field "key_type" (delay d_json_type), field "value_type" (delay d_json_type)),

  (* Interface *)
  check (field "typeclass" string) (fn s => s = "interface") "not interface" $
    JSONDecode.map mk_JT_Interface nominal_name,

  (* A type expression (convert's and abi_decode's type argument) is
     annotated with the type it denotes. *)
  field "type_t" (delay d_json_type),

  (* A malformed dynamic bound must not fall through to a named type. *)
  check (field "name" string)
    (fn s => s <> "Bytes" andalso s <> "String") "invalid dynamic type" $
    JSONDecode.map mk_JT_Named nominal_name,

  (* Null type *)
  null JT_None_tm
] end

val json_type = delay d_json_type

fun d_qualified_type_path () : (string list * string) decoder =
  check_ast_type "Attribute" $
    JSONDecode.map (fn ((path, name), attr) => (path @ [name], attr)) $
      tuple2 (field "value" $ achoose "qualified type base" [
                check_ast_type "Name" $
                  JSONDecode.map (fn id => ([], id)) (field "id" string),
                delay d_qualified_type_path
              ],
              field "attr" string)


(* ===== Operator Decoders ===== *)

val json_binop : term decoder = achoose "binop" [
  check_ast_type "Add" $ succeed JBop_Add_tm,
  check_ast_type "Sub" $ succeed JBop_Sub_tm,
  check_ast_type "Mult" $ succeed JBop_Mult_tm,
  check_ast_type "Div" $ succeed JBop_Div_tm,
  check_ast_type "FloorDiv" $ succeed JBop_FloorDiv_tm,
  check_ast_type "Mod" $ succeed JBop_Mod_tm,
  check_ast_type "Pow" $ succeed JBop_Pow_tm,
  check_ast_type "And" $ succeed JBop_And_tm,
  check_ast_type "Or" $ succeed JBop_Or_tm,
  check_ast_type "BitAnd" $ succeed JBop_BitAnd_tm,
  check_ast_type "BitOr" $ succeed JBop_BitOr_tm,
  check_ast_type "BitXor" $ succeed JBop_BitXor_tm,
  check_ast_type "LShift" $ succeed JBop_LShift_tm,
  check_ast_type "RShift" $ succeed JBop_RShift_tm,
  check_ast_type "Eq" $ succeed JBop_Eq_tm,
  check_ast_type "NotEq" $ succeed JBop_NotEq_tm,
  check_ast_type "Lt" $ succeed JBop_Lt_tm,
  check_ast_type "LtE" $ succeed JBop_LtE_tm,
  check_ast_type "Gt" $ succeed JBop_Gt_tm,
  check_ast_type "GtE" $ succeed JBop_GtE_tm,
  check_ast_type "In" $ succeed JBop_In_tm,
  check_ast_type "NotIn" $ succeed JBop_NotIn_tm
]

val json_unaryop : term decoder = achoose "unaryop" [
  check_ast_type "USub" $ succeed JUop_USub_tm,
  check_ast_type "Not" $ succeed JUop_Not_tm,
  check_ast_type "Invert" $ succeed JUop_Invert_tm
]

val json_boolop : term decoder = achoose "boolop" [
  check_ast_type "And" $ succeed JBoolop_And_tm,
  check_ast_type "Or" $ succeed JBoolop_Or_tm
]

(* ===== Expression Decoder ===== *)

(* Vyper's JSON ABI interface signatures may leave dynamic lengths as "...".
   The result of a call still has a concrete, checked bound. Reject an
   inconsistent signature rather than inventing a bound or dropping the type. *)
fun is_unbounded_dynamic ty =
  aconv ty JT_BytesUnbounded_tm orelse aconv ty JT_StringUnbounded_tm
fun bounded_dynamic ctor ty =
  let val (head, args) = strip_comb ty
  in aconv head ctor andalso List.length args = 1 end

fun normalize_interface_return (func_src, ret_ty, result_ty) =
  if Bounds.contains_wildcard ret_ty then Bounds.specialize_bounds ret_ty [result_ty]
  else if aconv func_src JMissingSource_tm andalso
          not (aconv ret_ty result_ty) andalso
          not (aconv result_ty JT_None_tm andalso
               aconv ret_ty (mk_JT_Named (mk_none int_ty, "(void)")))
          then NONE
  else SOME ret_ty

(* An INF operand cannot supply a finite wildcard bound. Check the raw type
   here because expression decoding permits missing inferred types. *)
fun has_infinite_length (JSON.OBJECT fields) =
      List.exists (fn ("length", JSON.STRING "INF") => true
                    | (_, child) => has_infinite_length child) fields
  | has_infinite_length (JSON.ARRAY items) = List.exists has_infinite_length items
  | has_infinite_length _ = false

fun finite_wildcard_operands (sig_ty, operand) =
  not (Bounds.contains_wildcard sig_ty) orelse
  (case JSONUtil.findField operand "type" of
     SOME ty => not (has_infinite_length ty)
   | NONE => true)

fun d_json_expr allow_code () : term decoder =
let val (d_json_expr, slice_source) = (d_json_expr false, delay (d_json_expr true))
in restrict raw (not o JSONUtil.testField "type" (JSONUtil.testField "type_t" has_infinite_length))
     "unbounded type expression" $ achoose "expr" [
  (* Int literal - type may be absent for array indices/sizes *)
  check_ast_type "Int" $
    JSONDecode.map (fn (v, ty) => mk_JE_Int(v, ty)) $
    tuple2 (field "value" inttm,
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* Decimal literal *)
  check_ast_type "Decimal" $
    JSONDecode.map mk_JE_Decimal (field "value" string),

  (* Generic string literal (e.g. method_id argument) - no length in type *)
  check_ast_type "Str" $
    check (field "type" $ field "generic" string) (fn s => s = "string") "not generic string" $
    JSONDecode.map mk_JE_GenericStr (field "value" string),

  (* String literal *)
  check_ast_type "Str" $
    JSONDecode.map (fn (len, v) => mk_JE_Str(len, v)) $
    tuple2 (field "type" (field "length" numtm), field "value" string),

  (* A literal returned as String[INF] is typed at its own length, the
     buffer Vyper allocates for it. *)
  check_ast_type "Str" $
    check (field "type" $ field "length" string) (fn s => s = "INF")
      "not String[INF] literal" $
    JSONDecode.map (fn v => mk_JE_Str(mk_num_from_int (String.size v), v)) $
    field "value" string,

  (* Bytes/HexBytes literal *)
  check (field "ast_type" string)
        (fn s => s = "Bytes" orelse s = "HexBytes") "not bytes" $
    JSONDecode.map (fn (kind, len, v) =>
      if kind = "HexBytes" then mk_JE_HexBytes (len, v)
      else mk_JE_Bytes (len, v)) $
    tuple3 (field "ast_type" string,
            field "type" (check (field "name" string) (fn s => s = "Bytes") "not Bytes type" $
                          field "length" numtm),
            field "value" string),

  (* A literal returned as Bytes[INF] is typed at its own length. *)
  check (field "ast_type" string)
        (fn s => s = "Bytes" orelse s = "HexBytes") "not bytes" $
    check (field "type" $ field "length" string) (fn s => s = "INF")
      "not Bytes[INF] literal" $
    JSONDecode.map (fn (kind, v) =>
      let val len = mk_num_from_int (hex_byte_length v)
      in if kind = "HexBytes" then mk_JE_HexBytes (len, v)
         else mk_JE_Bytes (len, v) end) $
    tuple2 (field "ast_type" string, field "value" string),

  (* Hex literal: preserve the compiler type, including address. *)
  check_ast_type "Hex" $
    JSONDecode.map mk_JE_Hex $
    tuple2 (field "value" string,
            orElse (field "type" json_type, succeed JT_None_tm)),

  (* Bool literal (NameConstant) *)
  check_ast_type "NameConstant" $
    JSONDecode.map mk_JE_Bool (field "value" bool),

  (* Ellipsis - appears in .vyi interface stub function bodies *)
  check_ast_type "Ellipsis" $ succeed JE_Ellipsis_tm,

  (* Name - constant references are evaluated by jsonToVyper. *)
  check_ast_type "Name" $
    JSONDecode.map
      (fn ((id, (tc, src_id_opt)), ty) =>
        mk_JE_Name(id, tc, src_id_opt, ty)) $
    tuple2 (tuple2 (field "id" string,
            tuple2 (try (orElse (field "type" $ field "typeclass" string,
                                field "type" $ field "type_t" $ field "typeclass" string)),
                    orElse (field "type" $ field "type_decl_node" $ field "source_id" source_ref_tm,
                            orElse (field "type" $ field "type_t" $ field "type_decl_node" $ field "source_id" source_ref_tm,
                            succeed JMissingSource_tm)))),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* Attribute - extract result typeclass, base_type_name, base_typeclass, source_id, and type *)
  (* source_id comes from variable_reads[0].decl_node.source_id OR type.type_decl_node.source_id *)
  (* base_type_name comes from value.type.name - used to distinguish address.code from struct.code *)
  (* base_typeclass comes from value.type.typeclass - used to distinguish interface.address from struct.address *)
  check_ast_type "Attribute" $
    (if allow_code then (fn d => d) else
      restrict (tuple3 (try (field "attr" string), try (field "value" $ check_ast_type "Name" $ field "id" string),
                     try (field "value" $ field "type" $ field "name" string)))
        (fn (attr, name, base) => attr <> SOME "code" orelse (name <> SOME "self" andalso base <> SOME "address"))
        "address.code requires slice") $
    JSONDecode.map (fn ((((((e, attr), tc_opt), base_ty_name_opt), base_tc_opt), src_id_opt), ty) => mk_JE_Attribute(e, attr, tc_opt, base_ty_name_opt, base_tc_opt, src_id_opt, ty)) $
    tuple2 (tuple2 (tuple2 (tuple2 (tuple2 (tuple2 (field "value" (delay d_json_expr), field "attr" string),
                    try (orElse (field "type" $ field "typeclass" string,
                                field "type" $ field "type_t" $ field "typeclass" string))),
            try (field "value" $ field "type" $ field "name" string)),
            try (field "value" $ field "type" $ field "typeclass" string)),
            orElse (field "variable_reads" $ sub 0 $
                              field "decl_node" $ field "source_id" source_ref_tm,
                    orElse (field "type" $ field "type_decl_node" $ field "source_id" source_ref_tm,
                            succeed JMissingSource_tm))),
            orElse(field "type" json_type, succeed JT_None_tm)),

  check_ast_type "Subscript" $
    JSONDecode.map (fn ((e1, e2), ty) => mk_JE_Subscript(e1, e2, ty)) $
    tuple2 (tuple2 (field "value" (delay d_json_expr),
                    field "slice" (delay d_json_expr)),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* NamedExpr - dependency binding in initializes: lib[dep := dep] *)
  check_ast_type "NamedExpr" $
    JSONDecode.map (fn (e1, e2) => mk_JE_NamedExpr(e1, e2)) $
    tuple2 (field "target" (delay d_json_expr), field "value" (delay d_json_expr)),

  (* BinOp *)
  check_ast_type "BinOp" $
    JSONDecode.map (fn ((l, op_tm, r), ty) => mk_JE_BinOp(l, op_tm, r, ty)) $
    tuple2 (tuple3 (field "left" (delay d_json_expr),
            field "op" json_binop,
            field "right" (delay d_json_expr)),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* Compare *)
  check_ast_type "Compare" $
    JSONDecode.map (fn (l, op_tm, r) => mk_JE_Compare(l, op_tm, r)) $
    tuple3 (field "left" (delay d_json_expr),
            field "op" json_binop,
            field "right" (delay d_json_expr)),

  (* BoolOp *)
  check_ast_type "BoolOp" $
    JSONDecode.map (fn (op_tm, es) => mk_JE_BoolOp(op_tm, es)) $
    tuple2 (field "op" json_boolop,
            field "values" (array (delay d_json_expr))),

  (* UnaryOp *)
  check_ast_type "UnaryOp" $
    JSONDecode.map (fn ((op_tm, e), ty) => mk_JE_UnaryOp(op_tm, e, ty)) $
    tuple2 (tuple2 (field "op" json_unaryop,
            field "operand" (delay d_json_expr)),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* IfExp *)
  check_ast_type "IfExp" $
    JSONDecode.map (fn ((test, body, els), ty) => mk_JE_IfExp(test, body, els, ty)) $
    tuple2 (tuple3 (field "test" (delay d_json_expr),
            field "body" (delay d_json_expr),
            field "orelse" (delay d_json_expr)),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* Tuple *)
  check_ast_type "Tuple" $
    JSONDecode.map mk_JE_Tuple $
    tuple2 (field "elements" (array (delay d_json_expr)),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* List *)
  check_ast_type "List" $
    JSONDecode.map (fn (es, ty) => mk_JE_List(es, ty)) $
    tuple2 (field "elements" (array (delay d_json_expr)),
            orElse(field "type" json_type, succeed JT_None_tm)),

  (* Call - preserve any explicit declaration source ID from the function
     metadata; jsonToVyper interprets source IDs. *)
  check_ast_type "Call" $
    JSONDecode.map (fn ((func, args, kwargs), (ty, src_id_opt)) => mk_JE_Call(func, args, kwargs, ty, src_id_opt)) $
    tuple2 (tuple3 (field "func" (delay d_json_expr),
                    andThen (try (field "func" $ check_ast_type "Name" $
                      check (try (field "type" $ field "typeclass" string)) (fn tc => tc <> SOME "interface") "interface call" $
                      check_field "id" "slice" (succeed ()))) (fn slice => field "args" $
                        (if isSome slice then JSONDecode.map (fn [] => [] | src :: rest =>
                          decode slice_source src :: List.map (decode (delay d_json_expr)) rest) (array raw)
                        else array (delay d_json_expr))),
                    fieldD "keywords" (array (delay d_json_keyword)) []),
            tuple2 ((* type field may be missing or null.  An internal call
                       returned as Bytes[INF] or String[INF] is typed at its
                       callee's declared return type, the layout Vyper lowers
                       it at. *)
                    orElse (
                      check (field "type" $ field "length" string)
                        (fn s => s = "INF") "not an INF-typed call" $
                      check (field "func" $ field "type" $ field "typeclass" string)
                        (fn s => s = "contract_function") "not an internal call" $
                      field "func" $ field "type" $ field "return_type" json_type,
                      orElse (field "type" json_type, succeed JT_None_tm)),
                    orElse (field "func" $ field "type" $ field "type_decl_node" $ field "source_id" source_ref_tm,
                            succeed JMissingSource_tm))),

  check_ast_type "ExtCall" $ d_interface_call mk_JE_ExtCall,
  check_ast_type "StaticCall" $ d_interface_call mk_JE_StaticCall
] end
(* Preserve the target separately from arguments, with the signature from func.type. *)
and d_interface_call ctor : term decoder =
    andThen
      (tuple3 (
        tuple3 (field "value" $ field "func" $ field "attr" string,
                orElse (field "value" $ field "func" $ field "type" $
                  field "type_decl_node" $ field "source_id" source_ref_tm,
                  succeed JMissingSource_tm),
                field "value" $ field "func" $ field "type" $
                  field "argument_types" (array json_type)),
        tuple3 (field "value" $ field "func" $ field "type" $
                  field "return_type" json_type,
                field "value" $ field "func" $ field "value" (delay (d_json_expr false)),
                field "value" $ field "args" (array (delay (d_json_expr false)))),
        tuple2 (field "value" $
                  fieldD "keywords" (array (delay d_json_keyword)) [],
                orElse (field "type" json_type, succeed JT_None_tm))))
      (fn ((func_name, func_src, arg_types), (ret_ty, target, args),
           (keywords, result_ty)) =>
        case normalize_interface_return (func_src, ret_ty, result_ty) of
          SOME effective_ret => let
            val call = succeed (ctor
              (func_name, func_src, arg_types, effective_ret, target, args, keywords))
          in
            if not (List.exists Bounds.contains_wildcard arg_types) then call
            else if length args > length arg_types then
              fail "invalid legacy interface argument signature"
            else
              check (field "value" $ field "args" (array raw))
                (fn operands => ListPair.all finite_wildcard_operands (arg_types, operands))
                "wildcard interface argument has an INF bound" $ call
          end
        | NONE => fail "legacy interface return type disagrees with callsite")
and d_json_keyword () : term decoder =
  JSONDecode.map (fn (arg, v) => mk_JKeyword(arg, v)) $
  tuple2 (field "arg" string, field "value" (delay (d_json_expr false)))

val json_expr = delay (d_json_expr false)
val json_keyword = delay d_json_keyword

(* ===== Type Annotation Decoder ===== *)

(* The inferred type of an integer type name such as int256, as the compiler
   writes it. *)
fun integer_type_json name = let
  fun mk is_signed digits =
    if digits <> "" andalso List.all Char.isDigit (explode digits) then
      Option.map (fn bits =>
        JSON.OBJECT [("bits", JSON.INT (IntInf.fromInt bits)),
                     ("is_signed", JSON.BOOL is_signed),
                     ("name", JSON.STRING name),
                     ("typeclass", JSON.STRING "integer")])
        (Int.fromString digits)
    else NONE
in
  if String.isPrefix "uint" name then mk false (String.extract (name, 4, NONE))
  else if String.isPrefix "int" name then mk true (String.extract (name, 3, NONE))
  else NONE
end

(* Give each untyped max_value(T) or min_value(T) call on an integer type T
   the type T. *)
fun type_minmax_calls (JSON.OBJECT fs) = let
      val fs = List.map (fn (k, v) => (k, type_minmax_calls v)) fs
      fun get k = Option.map #2 (List.find (fn (k', _) => k' = k) fs)
      fun is_id ids (JSON.OBJECT g) =
            List.exists (fn ("id", JSON.STRING s) => List.exists (fn i => i = s) ids | _ => false) g
        | is_id _ _ = false
      val arg_type =
        case get "args" of
          SOME (JSON.ARRAY [JSON.OBJECT a]) =>
            (case List.find (fn (k, _) => k = "id") a of
               SOME (_, JSON.STRING n) => integer_type_json n
             | _ => NONE)
        | _ => NONE
    in
      case (get "func", arg_type, get "type") of
        (SOME f, SOME ty, NONE) =>
          if is_id ["max_value", "min_value"] f
          then JSON.OBJECT (("type", ty) :: fs) else JSON.OBJECT fs
      | _ => JSON.OBJECT fs
    end
  | type_minmax_calls (JSON.ARRAY vs) = JSON.ARRAY (List.map type_minmax_calls vs)
  | type_minmax_calls v = v

(* A compile-time count (an annotation's bound, a range's bound) is a source
   expression, evaluated by jsonToVyper. The compiler leaves annotations, and
   the functions of an imported module nothing calls, untyped. In such a count,
   max_value(T) and min_value(T) take the type T, and other integer arithmetic
   is done at uint256. *)
val count_expr : term decoder =
  andThen raw (fn json =>
    succeed (replace_subterm (JT_None_tm, mk_JT_Integer (natural 256, false))
               (decode json_expr (type_minmax_calls json)))
    handle e as JSONError _ => fail (exnMessage e))

(* A primitive prefix alone can also begin a user-defined type name. *)
fun sized_annotation prefix ctor : term decoder =
  check (field "id" string) (String.isPrefix prefix) "not primitive prefix" $
  andThen (field "id" string) (fn name =>
    case Int.fromString (String.extract (name, String.size prefix, NONE)) of
      SOME n => succeed (ctor (mk_num_from_int n))
    | NONE => fail "not a numeric type suffix")

(* Type from AST node (for subscript/name patterns) *)
val interface_count_expr =
  orElse (check_ast_type "Ellipsis" $ succeed JE_Ellipsis_tm, count_expr)

fun d_ast_type () : term decoder = achoose "ast_type" [
  (* Name node - check id for primitive types *)
  check_ast_type "Name" $
  achoose "Name type" [
    (* uintN *)
    sized_annotation "uint" (fn bits => mk_JTA_Integer (bits, false)),
    (* intN *)
    sized_annotation "int" (fn bits => mk_JTA_Integer (bits, true)),
    (* bytesN (fixed) *)
    sized_annotation "bytes" mk_JTA_BytesM,
    (* Named types *)
    JSONDecode.map (fn s => mk_JTA_Named s) (field "id" string)
  ],

  (* Subscript node - for String[N], Bytes[N], DynArray[T, N], etc. *)
  check_ast_type "Subscript" $
  achoose "Subscript type" [
    (* String[INF], Bytes[INF] *)
    check (field "value" (check_ast_type "Name" $ field "id" string))
          (fn s => s = "String") "not String" $
    field "slice" (check_ast_type "Name" $
      check (field "id" string) (fn s => s = "INF") "not INF" $
      succeed JTA_StringInf_tm),

    check (field "value" (check_ast_type "Name" $ field "id" string))
          (fn s => s = "Bytes") "not Bytes" $
    field "slice" (check_ast_type "Name" $
      check (field "id" string) (fn s => s = "INF") "not INF" $
      succeed JTA_BytesInf_tm),

    (* String[N] *)
    check (field "value" (check_ast_type "Name" $ field "id" string))
          (fn s => s = "String") "not String" $
    JSONDecode.map mk_JTA_String $
      field "slice" interface_count_expr,

    (* Bytes[N] *)
    check (field "value" (check_ast_type "Name" $ field "id" string))
          (fn s => s = "Bytes") "not Bytes" $
    JSONDecode.map mk_JTA_Bytes $
      field "slice" interface_count_expr,

    (* DynArray[T, N] *)
    check (field "value" (check_ast_type "Name" $ field "id" string))
          (fn s => s = "DynArray") "not DynArray" $
    JSONDecode.map (fn (vt, len) => mk_JTA_DynArray(vt, len)) $
    field "slice" $ check_ast_type "Tuple" $ field "elements" $
      tuple2 (sub 0 (delay d_ast_type),
              sub 1 interface_count_expr),

    (* Static array T[N] *)
    JSONDecode.map (fn (vt, len) => mk_JTA_StaticArray(vt, len)) $
    tuple2 (field "value" (delay d_ast_type),
            field "slice" count_expr)
  ],

  (* Tuple type *)
  check_ast_type "Tuple" $
    JSONDecode.map mk_JTA_Tuple $
    field "elements" (array (delay d_ast_type)),

  (* indexed(...) call - unwrap the inner type *)
  check_ast_type "Call" $
    check (field "func" (tuple2 (field "ast_type" string, field "id" string)))
          (fn p => p = ("Name", "indexed")) "not indexed" $
    field "args" $ sub 0 (delay d_ast_type),

  (* Attribute node - syntactic qualified type reference: library.SomeStruct, lib1.Roles *)
  JSONDecode.map (fn (path, name) => mk_JTA_Qualified(path, name)) $
    d_qualified_type_path (),

  (* null type *)
  null JTA_None_tm
]

fun is_unbounded_annotation ty = aconv ty JTA_StringInf_tm orelse aconv ty JTA_BytesInf_tm
fun has_unbounded_annotation ty =
  case strip_comb ty of
    (head, [types]) => aconv head JTA_Tuple_tm andalso
      List.exists has_unbounded_annotation (fst (dest_list types))
  | (head, [elem, _]) => (aconv head JTA_StaticArray_tm orelse aconv head JTA_DynArray_tm)
      andalso has_unbounded_annotation elem
  | _ => is_unbounded_annotation ty

fun ast_type_at_return allow_inf = andThen (delay d_ast_type) (fn ty =>
  if not (has_unbounded_annotation ty) orelse (allow_inf andalso is_unbounded_annotation ty)
  then succeed ty else refuse "unbounded type requires a function return")
val ast_type = ast_type_at_return false

(* ===== Target Decoders ===== *)

fun d_json_base_target () : term decoder = achoose "base_target" [
  (* self.x -> TopLevelName with source_id from variable_writes or variable_reads *)
  check_ast_type "Attribute" $
    check (field "value" (tuple2 (field "ast_type" string, field "id" string)))
          (fn p => p = ("Name", "self")) "not self" $
    JSONDecode.map (fn (attr, src_id_opt) => mk_JBT_TopLevelName (mk_nsid (src_id_opt, attr)))
      (tuple2 (field "attr" string,
               orElse (field "variable_writes" $ sub 0 $
                         field "decl_node" $ field "source_id" source_ref_tm,
                       orElse (field "variable_reads" $ sub 0 $
                                 field "decl_node" $ field "source_id" source_ref_tm,
                               succeed JMissingSource_tm)))),

  (* module.x (lib1.counter) -> TopLevelName with source_id from type.type_decl_node *)
  check_ast_type "Attribute" $
    check (field "value" $ field "type" $ field "typeclass" string)
          (fn tc => tc = "module") "not module" $
    JSONDecode.map (fn (attr, src_id_opt) => mk_JBT_TopLevelName (mk_nsid (src_id_opt, attr)))
      (tuple2 (field "attr" string,
               orElse (field "value" $ field "type" $
                         field "type_decl_node" $ field "source_id" source_ref_tm,
                       succeed JMissingSource_tm))),

  (* Name *)
  check_ast_type "Name" $
    JSONDecode.map mk_JBT_Name (field "id" string),

  (* Attribute (non-self, non-module) *)
  check_ast_type "Attribute" $
    JSONDecode.map (fn (bt, attr) => mk_JBT_Attribute(bt, attr)) $
    tuple2 (field "value" (delay d_json_base_target), field "attr" string),

  (* Subscript *)
  check_ast_type "Subscript" $
    JSONDecode.map (fn (bt, e) => mk_JBT_Subscript(bt, e)) $
    tuple2 (field "value" (delay d_json_base_target), field "slice" json_expr)
]

val json_base_target = delay d_json_base_target

fun d_json_target () : term decoder = achoose "target" [
  (* Tuple target *)
  check_ast_type "Tuple" $
    JSONDecode.map mk_JTgt_Tuple (field "elements" (array (delay d_json_target))),

  (* Base target *)
  JSONDecode.map mk_JTgt_Base json_base_target
]

val json_target = delay d_json_target

(* ===== Iterator Decoder ===== *)

(* A range's explicit bound= is a count, which jsonToVyper evaluates; so are
   the range arguments when it is absent. *)
val json_iter : term decoder = achoose "iter" [
  check_ast_type "Call" $
    check (field "func" (field "id" string)) (fn s => s = "range") "not range" $
    andThen (fieldD "keywords"
               (array (check (field "arg" string) (fn s => s = "bound")
                         "not bound" $ field "value" count_expr)) [])
      (fn bounds =>
         JSONDecode.map (fn args =>
           mk_JIter_Range (mk_list (args, json_expr_ty),
                           case bounds of [] => NONE | b :: _ => SOME b)) $
         field "args" (array (if List.null bounds then count_expr else json_expr))),
  JSONDecode.map mk_JIter_Array $ tuple2 (json_expr, field "type" json_type)
]

(* ===== Statement Decoder ===== *)

val array_member_name =
  check_ast_type "Call" $
    field "func" $ field "type" $
    check_field "typeclass" "member_function" $ field "name" string

fun array_member_stmt make =
  andThen
    (tuple3 (field "func" $ field "value" json_base_target,
             field "args" (array json_expr),
             fieldD "keywords" (array raw) []))
    (fn (target, [arg], []) => succeed (make (target, arg))
      | _ => fail "array member call requires one positional argument and no keywords")

fun d_json_stmt () : term decoder = achoose "stmt" [
  check_ast_type "Pass" $ succeed JS_Pass_tm,
  check_ast_type "Break" $ succeed JS_Break_tm,
  check_ast_type "Continue" $ succeed JS_Continue_tm,

  check_ast_type "Expr" $
    field "value" $
    andThen (try array_member_name)
      (fn SOME "append" => array_member_stmt mk_JS_Append
        | SOME "extend" => array_member_stmt mk_JS_Extend
        | _ => JSONDecode.map mk_JS_Expr json_expr),

  (* Return *)
  check_ast_type "Return" $
    JSONDecode.map mk_JS_Return (field "value" (nullable json_expr)),

  (* Raise *)
  check_ast_type "Raise" $
    JSONDecode.map mk_JS_Raise (field "exc" (nullable json_expr)),

  (* Assert *)
  check_ast_type "Assert" $
    JSONDecode.map (fn (test, msg) => mk_JS_Assert(test, msg)) $
    tuple2 (field "test" json_expr, field "msg" (nullable json_expr)),

  (* Log - extract source_id from event type for module events *)
  check_ast_type "Log" $
    field "value" $
    check_ast_type "Call" $
    JSONDecode.map
      (fn (event_ref, (keywords, args)) =>
        mk_JS_Log(event_ref,
                  if List.null keywords then args else keywords)) $
    tuple2 (field "func" $ achoose "log func" [
              (* Same-module event: log MyEvent(...) *)
              check_ast_type "Name" $
              JSONDecode.map (fn (name, src) => (NONE, src, name)) $
              tuple2 (field "id" string,
                      orElse (field "type" $ field "type_decl_node" $
                                field "source_id" source_ref_tm,
                              succeed JMissingSource_tm)),
              (* Cross-module event: log lib1.MyEvent(...). Preserve the alias
                 because builtin modules share Vyper's source ID -2. *)
              check_ast_type "Attribute" $
              JSONDecode.map
                (fn (alias, (name, src)) => (SOME alias, src, name)) $
              tuple2 (field "value" $ field "id" string,
                      tuple2 (field "attr" string,
                        orElse (field "value" $ field "type" $
                                  field "type_decl_node" $
                                  field "source_id" source_ref_tm,
                                succeed JMissingSource_tm)))],
            tuple2
              (field "keywords" (array (field "value" json_expr)),
               field "args" (array json_expr))),

  (* If *)
  check_ast_type "If" $
    JSONDecode.map (fn (test, body, els) => mk_JS_If(test, body, els)) $
    tuple3 (field "test" json_expr,
            field "body" (array (delay d_json_stmt)),
            field "orelse" (array (delay d_json_stmt))),

  (* For *)
  check_ast_type "For" $
    JSONDecode.map (fn ((var, (varty, ann)), iter_parsed, body) =>
      mk_JS_For(var, varty, ann, iter_parsed, body)) $
    tuple3 (field "target" $ check_ast_type "AnnAssign" $
              tuple2 (field "target" $ check_ast_type "Name" $ field "id" string,
                      tuple2 (
                        orElse (field "target" $ field "type" json_type,
                                succeed JT_None_tm),
                        fieldD "annotation" ast_type JTA_None_tm)),
            field "iter" json_iter,
            field "body" (array (delay d_json_stmt))),

  (* AugAssign *)
  check_ast_type "AugAssign" $
    JSONDecode.map (fn (tgt, op_tm, v) => mk_JS_AugAssign(tgt, op_tm, v)) $
    tuple3 (field "target" json_base_target,
            field "op" json_binop,
            field "value" json_expr),

  (* AnnAssign *)
  check_ast_type "AnnAssign" $
    JSONDecode.map (fn (var, ty, ann, v) =>
      mk_JS_AnnAssign(var, ty, ann, v)) $
    tuple4 (field "target" $ check_ast_type "Name" $ field "id" string,
            orElse (field "target" $ field "type" json_type,
                    succeed JT_None_tm),
            fieldD "annotation" ast_type JTA_None_tm,
            field "value" json_expr),

  (* Assign *)
  check_ast_type "Assign" $
    JSONDecode.map (fn (tgt, v) => mk_JS_Assign(tgt, v)) $
    tuple2 (field "target" json_target, field "value" json_expr)
]

val json_stmt = delay d_json_stmt

(* ===== Value Type Decoder (for HashMaps) ===== *)

fun d_json_value_type () : term decoder = achoose "value_type" [
  (* Nested hashmap *)
  check (field "typeclass" string) (fn s => s = "hashmap") "not hashmap" $
    JSONDecode.map (fn (kt, vt) => mk_JVT_HashMap(kt, vt)) $
    tuple2 (field "key_type" json_type, field "value_type" (delay d_json_value_type)),

  (* Regular type *)
  JSONDecode.map mk_JVT_Type json_type
]

val json_value_type = delay d_json_value_type

(* ===== Top-level Decoder ===== *)

val json_arg : term decoder = achoose "json_arg" [
  (* Function parameters use ast_type = "arg". *)
  check_ast_type "arg" $
    JSONDecode.map (fn (name, ty, ann) => mk_JArg(name, ty, ann)) $
    tuple3 (field "arg" string,
            orElse (field "type" json_type, succeed JT_None_tm),
            fieldD "annotation" ast_type JTA_None_tm),
  (* Struct, event and error fields use "AnnAssign" with a nested target. *)
  check_ast_type "AnnAssign" $
    JSONDecode.map (fn (name, ty, ann) => mk_JArg(name, ty, ann)) $
    tuple3 (field "target" $ check_ast_type "Name" $ field "id" string,
            orElse (field "target" $ field "type" json_type,
                    succeed JT_None_tm),
            fieldD "annotation" ast_type JTA_None_tm)
]

val json_func_type : term decoder =
  JSONDecode.map (fn (argtys, retty) => mk_JFuncType(argtys, retty)) $
  tuple2 (field "argument_types" (array json_type),
          field "return_type" json_type)

(* Decorator name decoder: handles both Name nodes (e.g., @external)
   and Call nodes (e.g., @override(module_name)).
   Name: {"ast_type": "Name", "id": "external"}
   Call: {"ast_type": "Call", "func": {"id": "override"}, ...} *)
val decorator_name : string decoder =
  orElse (field "id" string,
          field "func" $ field "id" string)

(* Function decorators retain the module argument of @override(module).
   Ordinary decorators have no module target. *)
val function_decorator : (string * string option) decoder = achoose "decorator" [
  check_ast_type "Name" $
    JSONDecode.map (fn name => (name, NONE)) (field "id" string),
  check_ast_type "Call" $
    check (field "func" $ field "id" string)
      (fn name => name = "override") "call decorator not override" $
    JSONDecode.map (fn alias => ("override", SOME alias)) $
      field "args" $ sub 0 $ check_ast_type "Name" $ field "id" string
]

(* Interface function signature parser
 * Parses FunctionDef nodes within InterfaceDef body.
 * Mutability comes from either decorator_list or body (as Expr > Name > id).
 *)
val json_interface_func : term decoder =
  check_ast_type "FunctionDef" $
  JSONDecode.map (fn (name, args, ret_ty, (decs, body_decs)) =>
    mk_JInterfaceFunc(name, List.map Bounds.interface_annotation args,
      Bounds.interface_annotation ret_ty, decs @ body_decs)) $
  tuple4 (
    field "name" string,
    field "args" $ check_ast_type "arguments" $
      field "args" (array json_arg),
    (* returns can be null *)
    fieldD "returns" ast_type JTA_None_tm,
    (* decorators from decorator_list and/or body *)
    tuple2 (
      orElse(field "decorator_list" (array decorator_name), succeed []),
      (* body may contain mutability as Expr > Name > id (e.g., "view", "payable") *)
      orElse(field "body" (array (
        check_ast_type "Expr" $
        field "value" $
        check_ast_type "Name" $
        field "id" string)), succeed [])
    )
  )

(* The legacy signature's unbounded argument must be backed by a concrete
   source declaration (or a concrete expression type). Otherwise translating
   it as an ABI argument would silently produce NoneT. Vyper local names cannot
   be shadowed, so a function's argument/local declarations supply the bound. *)
fun dynamic_decl_type (inferred, ann) =
  let
    val (head, xs) = strip_comb ann
    fun literal_bound () =
      case xs of
        [bound] =>
          let val (bhead, bxs) = strip_comb bound
          in
            if aconv bhead JE_Int_tm andalso List.length bxs = 2 then
              SOME (natural (dest_integer (List.hd bxs)))
            else NONE
          end
      | _ => NONE
  in
    if aconv head JTA_Bytes_tm andalso isSome (literal_bound ()) then
      SOME (mk_JT_Bytes (valOf (literal_bound ())))
    else if aconv head JTA_String_tm andalso isSome (literal_bound ()) then
      SOME (mk_JT_String (valOf (literal_bound ())))
    else if bounded_dynamic JT_Bytes_tm inferred orelse
            bounded_dynamic JT_String_tm inferred then SOME inferred
    else NONE
  end

fun collect_function_decls t =
  let
    val (head, xs) = strip_comb t
    val here =
      if (aconv head JArg_tm orelse aconv head JS_AnnAssign_tm orelse
          aconv head JS_For_tm) andalso List.length xs >= 3
      then [(List.nth (xs, 0), List.nth (xs, 1), List.nth (xs, 2))]
      else []
  in here @ List.concat (List.map collect_function_decls xs) end

fun dynamic_operand_type decls expr =
  let
    val (head, xs) = strip_comb expr
    fun at n = List.nth (xs, n)
    fun concrete ty =
      if bounded_dynamic JT_Bytes_tm ty orelse bounded_dynamic JT_String_tm ty
      then SOME ty else NONE
  in
    if aconv head JE_Name_tm andalso List.length xs = 4 then
      (case List.find (fn (name, _, _) => aconv name (at 0)) decls of
         SOME (_, inferred, ann) =>
           (case dynamic_decl_type (inferred, ann) of
              SOME bound =>
                (case concrete (at 3) of
                   SOME compiler_ty =>
                     if aconv compiler_ty bound then SOME bound else NONE
                 | NONE =>
                     if is_unbounded_dynamic (at 3) then SOME bound else NONE)
            | NONE => NONE)
       | NONE => concrete (at 3))
    else if (aconv head JE_Bytes_tm orelse aconv head JE_HexBytes_tm)
            andalso List.length xs = 2 then
      SOME (mk_JT_Bytes (at 0))
    else if aconv head JE_Str_tm andalso List.length xs = 2 then
      SOME (mk_JT_String (at 0))
    else if (aconv head JE_Call_tm orelse aconv head JE_ExtCall_tm orelse
             aconv head JE_StaticCall_tm orelse aconv head JE_BinOp_tm orelse
             aconv head JE_IfExp_tm) andalso List.length xs >= 4 then
      concrete (at 3)
    else if aconv head JE_Attribute_tm andalso List.length xs = 7 then
      concrete (at 6)
    else if aconv head JE_Subscript_tm andalso List.length xs = 3 then
      concrete (at 2)
    else NONE
  end

fun legacy_arguments_valid decls [] _ = true
  | legacy_arguments_valid decls _ [] = true
  | legacy_arguments_valid decls (ty::tys) (arg::args) =
      (if aconv ty JT_BytesUnbounded_tm then
         (case dynamic_operand_type decls arg of
            SOME actual => bounded_dynamic JT_Bytes_tm actual
          | NONE => false)
       else if aconv ty JT_StringUnbounded_tm then
         (case dynamic_operand_type decls arg of
            SOME actual => bounded_dynamic JT_String_tm actual
          | NONE => false)
       else true) andalso legacy_arguments_valid decls tys args

fun validate_legacy_calls decls t =
  if is_string_or_natural t then true
  else let
    val (head, xs) = strip_comb t
    val signature_ok =
      if (aconv head JE_ExtCall_tm orelse aconv head JE_StaticCall_tm) andalso
         List.length xs >= 6 then
        legacy_arguments_valid decls (fst (dest_list (List.nth (xs, 2))))
          (fst (dest_list (List.nth (xs, 5))))
      else true
  in signature_ok andalso List.all (validate_legacy_calls decls) xs end

(* An interface stub is a function whose body is `...` and that is not
   @abstract, as in a .vyi. Vyper never analyses one, so its defaults carry
   no types, and jsonToVyper drops it. *)
val interface_stub : bool decoder =
  JSONDecode.map (fn (decorators, ellipsis_body) =>
      ellipsis_body andalso
      not (List.exists (fn (d, _) => d = "abstract") decorators)) $
  tuple2 (field "decorator_list" (array function_decorator),
          orElse (field "body" $
                    check (array raw) (fn ss => length ss = 1) "not one stmt" $
                    sub 0 $ check_ast_type "Expr" $ field "value" $
                    check_ast_type "Ellipsis" $ succeed true,
                  succeed false))

(* Defaults of an interface stub may be untyped; they are not needed. *)
fun function_defaults stub =
  if stub then orElse (fieldD "defaults" (array json_expr) [], succeed [])
  else fieldD "defaults" (array json_expr) []

fun source_fields fields =
  List.filter (fn (key, _) => not (List.exists (fn field => field = key)
    ["type", "node_id", "src", "lineno", "col_offset", "end_lineno",
     "end_col_offset", "folded_value", "variable_reads", "variable_writes",
     "type_decl_node", "decl_node"])) fields

fun same_written_expr (JSON.OBJECT left, JSON.OBJECT right) =
    let
      fun same_fields ([], right) = List.null right
        | same_fields ((key, value) :: left, right) =
            let
              fun has_key (name, _) = name = key
              val (left_values, left_rest) = List.partition has_key left
              val (right_values, right_rest) = List.partition has_key right
            in
              ListPair.allEq same_written_expr
                (value :: List.map snd left_values, List.map snd right_values)
              andalso same_fields (left_rest, right_rest)
            end
    in
      same_fields (source_fields left, source_fields right)
    end
  | same_written_expr (JSON.ARRAY left, JSON.ARRAY right) =
      ListPair.allEq same_written_expr (left, right)
  | same_written_expr (JSON.NULL, JSON.NULL) = true
  | same_written_expr (JSON.BOOL x, JSON.BOOL y) = (x = y)
  | same_written_expr (JSON.INT x, JSON.INT y) = (x = y)
  | same_written_expr (JSON.FLOAT x, JSON.FLOAT y) = Real.== (x, y)
  | same_written_expr (JSON.STRING x, JSON.STRING y) = (x = y)
  | same_written_expr _ = false

val getter_base_field = JSONDecode.map
  (fn value => JSONUtil.findField value "getter_base") raw

fun decode_getter_base required =
  if required then
    check (tuple2 (field "value" raw, field "getter_base" raw))
      same_written_expr "getter_base differs from the written initializer" $
    JSONDecode.map SOME (field "getter_base" json_expr)
  else
    check getter_base_field (fn NONE => true | SOME _ => false)
      "getter_base on a declaration other than a public array constant" $
    succeed NONE

val event_identity = tuple2 (field "source_id" intInf, field "node_id" intInf)

val log_operands =
  tuple2 (field "type" $ field "type_decl_node" event_identity,
    field "value" $ JSONDecode.map
      (fn (keywords, args) => if List.null keywords then args else keywords) $
      tuple2 (field "keywords" (array (field "value" raw)),
              field "args" (array raw)))

fun collect_log_operands node uses =
  case JSONUtil.findField node "ast_type" of
    SOME (JSON.STRING "Log") =>
      (case decode (try log_operands) node of
         SOME use => use :: uses
       | NONE => uses)
  | _ =>
      let
        fun visit name acc =
          case JSONUtil.findField node name of
            SOME (JSON.ARRAY nodes) =>
              List.foldl (fn (child, rows) => collect_log_operands child rows) acc nodes
          | _ => acc
      in visit "orelse" (visit "body" uses) end

fun event_definition (src_id, log_uses) (name, fields) =
  if Bounds.event_has_wildcard fields then
    andThen (field "node_id" intInf) (fn node_id =>
      let
        val uses = List.map snd
          (List.filter (fn (key,_) => key = (src_id, node_id)) log_uses)
        val type_of = decode (orElse (field "type" json_type, succeed JT_None_tm))
        val actuals = List.map (List.map type_of) uses
      in
        case Bounds.specialize_event_fields fields actuals of
          SOME resolved => succeed (mk_JTL_EventDef (name, resolved))
        | NONE => fail "wildcard event requires bounded operands"
      end)
  else succeed (mk_JTL_EventDef (name, fields))

fun json_toplevel module_logs : term decoder =
  check raw (fn node =>
    not (JSONUtil.hasField "getter_base" node) orelse
    JSONUtil.testField "ast_type" (fn JSON.STRING "VariableDecl" => true | _ => false) node)
    "getter_base on a declaration other than a public array constant" $
  achoose "toplevel" [
  (* FunctionDef *)
  check_ast_type "FunctionDef" $
    andThen interface_stub (fn stub =>
    andThen (tuple3 (
      tuple2 (field "name" string,
              field "decorator_list" (array function_decorator)),
      tuple2 (tuple2 (field "args" $ check_ast_type "arguments" $
                        tuple2 (field "args" (array json_arg),
                                function_defaults stub),
                      field "func_type" json_func_type),
              fieldD "returns" (ast_type_at_return (not stub)) JTA_None_tm),
      field "body" (array json_stmt)))
    (fn ((n, decorators), (((a, df), f), ret_ann), b) =>
      let
        val decs = List.map #1 decorators
        val override_aliases = List.mapPartial #2 decorators
        val decoded =
          mk_JTL_FunctionDef(n, decs, override_aliases,
            if stub then List.map Bounds.interface_annotation a else a, df, f,
            if stub then Bounds.interface_annotation ret_ann else ret_ann, b)
        fun valid_with decls = List.all (validate_legacy_calls decls) b
      in
        if valid_with [] then succeed decoded
        else if valid_with
          (List.concat (List.map collect_function_decls (a @ b))) then
          succeed decoded
        else fail "legacy interface argument type disagrees with callsite"
      end)),

  (* VariableDecl for HashMaps *)
  check_ast_type "VariableDecl" $
    check (field "target" $ field "type" $ field "typeclass" string)
          (fn s => s = "hashmap") "not hashmap" $
    restrict (field "target" $ field "type" raw) (not o has_infinite_length) "unbounded hashmap type" $
    andThen (decode_getter_base false) (fn _ =>
    JSONDecode.map (fn (n, k, (v, p), (t, r)) =>
      mk_JTL_HashMapDecl(n, k, v, p, t, r)) $
    tuple4 (
      field "target" $ check_ast_type "Name" $ field "id" string,
      field "target" $ field "type" $ field "key_type" json_type,
      tuple2 (
        field "target" $ field "type" $ field "value_type" json_value_type,
        field "is_public" bool
      ),
      tuple2 (field "is_transient" bool,
        fieldD "is_reentrant" bool false)
    )),

  (* VariableDecl (non-hashmap) *)
  check_ast_type "VariableDecl" $
    andThen (tuple4 (
      tuple2 (field "target" $ check_ast_type "Name" $ field "id" string,
              field "target" $ field "type" json_type),
      fieldD "annotation" ast_type JTA_None_tm,
      tuple4 (field "is_public" bool, field "is_immutable" bool,
              field "is_transient" bool, fieldD "is_reentrant" bool false),
      field "is_constant" bool
    )) (fn ((name, ty), ann, (public, immutable, transient, reentrant), constant) =>
      let
        val (ty_head, _) = strip_comb ty
        val (ann_head, _) = strip_comb ann
        val array =
          if aconv ann JTA_None_tm then
            aconv ty_head JT_StaticArray_tm orelse aconv ty_head JT_DynArray_tm
          else
            aconv ann_head JTA_StaticArray_tm orelse aconv ann_head JTA_DynArray_tm
      in
        JSONDecode.map (fn (value, getter_base) =>
          mk_JTL_VariableDecl (name, ty, ann, public, immutable, transient,
                              reentrant, value, getter_base)) $
        tuple2 (if constant then JSONDecode.map SOME (field "value" json_expr)
                else succeed NONE,
                decode_getter_base (constant andalso not immutable andalso
                                    not transient andalso public andalso array))
      end),

  (* EventDef — detect indexed(type) annotations *)
  let
    (* An event arg is an AnnAssign where the annotation may be
       indexed(type), i.e. a Call node with func.id = "indexed".
       In that case, the actual type is the first arg of the Call. *)
    val json_event_arg : term decoder = achoose "json_event_arg" [
      (* New format: ast_type = "arg" *)
      check_ast_type "arg" $
        orElse(
          (* indexed: annotation is Call to "indexed" *)
          JSONDecode.map (fn (name, ty, ann) =>
            mk_pair(mk_JArg(name, ty, ann), mk_bool true)) $
          tuple3 (field "arg" string,
                  orElse (field "type" json_type, succeed JT_None_tm),
                  field "annotation" $
                    check_ast_type "Call" $
                      andThen (field "func" $ check_ast_type "Name" $
                               field "id" string)
                        (fn f => if f = "indexed"
                                 then field "args" $ sub 0 ast_type
                                 else fail "not indexed")),
          (* non-indexed: bare annotation *)
          JSONDecode.map (fn (name, ty, ann) =>
            mk_pair(mk_JArg(name, ty, ann), mk_bool false)) $
          tuple3 (field "arg" string,
                  orElse (field "type" json_type, succeed JT_None_tm),
                  field "annotation" ast_type)),
      (* Old format: ast_type = "AnnAssign" *)
      check_ast_type "AnnAssign" $
        orElse(
          (* indexed *)
          JSONDecode.map (fn (name, ty, ann) =>
            mk_pair(mk_JArg(name, ty, ann), mk_bool true)) $
          tuple3 (field "target" $ check_ast_type "Name" $ field "id" string,
                  orElse (field "target" $ field "type" json_type,
                          succeed JT_None_tm),
                  field "annotation" $
                    check_ast_type "Call" $
                      andThen (field "func" $ check_ast_type "Name" $
                               field "id" string)
                        (fn f => if f = "indexed"
                                 then field "args" $ sub 0 ast_type
                                 else fail "not indexed")),
          (* non-indexed *)
          JSONDecode.map (fn (name, ty, ann) =>
            mk_pair(mk_JArg(name, ty, ann), mk_bool false)) $
          tuple3 (field "target" $ check_ast_type "Name" $ field "id" string,
                  orElse (field "target" $ field "type" json_type,
                          succeed JT_None_tm),
                  field "annotation" ast_type))
    ]
  in
  check_ast_type "EventDef" $
    andThen (tuple2 (field "name" string,
            field "body" $ orElse(
              array json_event_arg,
              sub 0 (check_ast_type "Pass" (succeed [])))))
      (event_definition module_logs)
  end,

  (* ErrorDef has the same annotated member shape as StructDef.  Vyper emits
     one Pass node for a zero-argument declaration. *)
  check_ast_type "ErrorDef" $
    JSONDecode.map (fn (name, args) => mk_JTL_ErrorDef(name, args)) $
    tuple2 (field "name" string,
            field "body" $ orElse(
              array json_arg,
              sub 0 (check_ast_type "Pass" (succeed [])))),

  (* StructDef *)
  check_ast_type "StructDef" $
    JSONDecode.map (fn (name, args) => mk_JTL_StructDef(name, args)) $
    tuple2 (field "name" string, field "body" (array json_arg)),

  (* FlagDef *)
  check_ast_type "FlagDef" $
    JSONDecode.map (fn (name, members) => mk_JTL_FlagDef(name, members)) $
    tuple2 (field "name" string,
            field "body" $ array $
              check_ast_type "Expr" $
              field "value" $
              check_ast_type "Name" $
              field "id" string),

  (* InterfaceDef - parse name and function signatures *)
  check_ast_type "InterfaceDef" $
    JSONDecode.map (fn (name, funcs) => mk_JTL_InterfaceDef(name, funcs)) $
    tuple2 (field "name" string,
            field "body" (array json_interface_func)),

  (* Import - module import statement *)
  check_ast_type "Import" $
    JSONDecode.map mk_JTL_Import $
    field "import_infos" $ array $
      JSONDecode.map mk_JImportInfo $
      tuple4 (field "alias" string,
              field "source_id" inttm,
              field "qualified_module_name" string,
              field "resolved_path" string),

  (* ImportFrom - from X import Y statement *)
  check_ast_type "ImportFrom" $
    JSONDecode.map mk_JTL_Import $
    field "import_infos" $ array $
      JSONDecode.map mk_JImportInfo $
      tuple4 (field "alias" string,
              field "source_id" inttm,
              field "qualified_module_name" string,
              field "resolved_path" string),

  (* ExportsDecl - exports declaration *)
  check_ast_type "ExportsDecl" $
    JSONDecode.map mk_JTL_ExportsDecl $
    field "annotation" json_expr,

  (* InitializesDecl - initializes declaration *)
  check_ast_type "InitializesDecl" $
    JSONDecode.map mk_JTL_InitializesDecl $
    field "annotation" json_expr,

  (* UsesDecl - uses declaration *)
  check_ast_type "UsesDecl" $
    JSONDecode.map mk_JTL_UsesDecl $
    field "annotation" json_expr,

  (* ImplementsDecl - implements declaration *)
  check_ast_type "ImplementsDecl" $
    JSONDecode.map mk_JTL_ImplementsDecl $
    field "children" $ sub 0 json_expr
]

(* ===== Module Decoder ===== *)

val nonreentrancy_by_default : bool decoder =
  orElse (field "settings" $ field "nonreentrancy_by_default" bool,
          succeed false)

fun json_module log_uses : term decoder =
  andThen (orElse (field "source_id" intInf, succeed ~1)) (fn src_id =>
    JSONDecode.map (fn (nr, body) => mk_JModule(integer src_id, nr, body)) $
    tuple2 (nonreentrancy_by_default,
            field "body" (array (json_toplevel (src_id, log_uses)))))

(* ===== Imported Module Decoder ===== *)

fun json_imported_module log_uses : term decoder =
  andThen (field "source_id" intInf) (fn src_id =>
    JSONDecode.map (fn ((path, resolved_path, nr), body) =>
      mk_JImportedModule(integer src_id, path, resolved_path, nr, body)) $
    tuple2 (tuple3 (field "path" string, field "resolved_path" string,
                    nonreentrancy_by_default),
            field "body" (array (json_toplevel (src_id, log_uses)))))

(* Parse raw Vyper `-f annotated_ast` output. *)
(* Returns JAnnotatedAST with main module and list of imported modules. *)
val annotated_ast : term decoder =
  andThen (tuple2 (field "ast" raw, fieldD "imports" (array raw) []))
    (fn (main, imports) =>
      let val log_uses = List.foldl (fn (node, uses) => collect_log_operands node uses)
                                   [] (main :: imports)
      in JSONDecode.map mk_JAnnotatedAST $
         tuple2 (field "ast" (json_module log_uses),
                 fieldD "imports" (array (json_imported_module log_uses)) [])
      end)

(* Parse an object containing an annotated_ast field, as used by Vyper's
   exported deployment traces. *)
val annotated_ast = frontend_decoder annotated_ast
val wrapped_annotated_ast : term decoder = field "annotated_ast" annotated_ast
val json_expr = frontend_decoder json_expr
val count_expr = frontend_decoder count_expr

(* ===== Storage Layout ===== *)

val storage_slot_info_ty = jasty "storage_slot_info"
val code_slot_info_ty = jasty "code_slot_info"
val json_storage_layout_ty = jasty "json_storage_layout"

(* Record constructors supplied by the backend. *)
fun mk_storage_slot_info (slot, n_slots, type_str) =
  let
    val reccon = mk_record (storage_slot_info_ty,
      [("slot", slot), ("n_slots", n_slots), ("type_str", fromMLstring type_str)])
  in reccon end

fun mk_code_slot_info (offset, length, type_str) =
  let
    val reccon = mk_record (code_slot_info_ty,
      [("offset", offset), ("length", length), ("type_str", fromMLstring type_str)])
  in reccon end

(* Storage key is (string option # string) = (module_alias_opt, var_name) *)
fun mk_json_storage_layout (storage_list, transient_list, code_list) =
  let
    val string_option_ty = mk_option string_ty
    val storage_key_ty = mk_prod(string_option_ty, string_ty)
    val storage_pair_ty = mk_prod(storage_key_ty, storage_slot_info_ty)
    val code_pair_ty = mk_prod(storage_key_ty, code_slot_info_ty)
    val storage_tm = mk_list(storage_list, storage_pair_ty)
    val transient_tm = mk_list(transient_list, storage_pair_ty)
    val code_tm = mk_list(code_list, code_pair_ty)
    val reccon = mk_record (json_storage_layout_ty,
      [("storage", storage_tm), ("transient", transient_tm), ("code", code_tm)])
  in reccon end

(* Decoder for a single storage slot entry *)
val storage_slot_info : term decoder =
  JSONDecode.map (fn (slot, n_slots, type_str) =>
                    mk_storage_slot_info (slot, n_slots, type_str))
  (tuple3 (field "slot" numtm,
           field "n_slots" numtm,
           field "type" string))

(* Decoder for a single code (immutable) slot entry *)
val code_slot_info : term decoder =
  JSONDecode.map (fn (offset, length, type_str) =>
                    mk_code_slot_info (offset, length, type_str))
  (tuple3 (field "offset" numtm,
           field "length" numtm,
           field "type" string))

(* Decode storage layout, handling arbitrarily nested module structures.
   Flat: {"counter": {"slot": 0, ...}} -> [(NONE, "counter", info)]
   Nested: {"lib1": {"counter": {"slot": 0, ...}}} -> [(SOME "lib1", "counter", info)]
   Deep: {"lib2": {"lib1": {"counter": {...}}}} -> [(SOME "lib2.lib1", "counter", info)]

   The compiler nests a module's layout under the alias its initializing
   module gives it (`initializes:`), so a key is the dotted alias path from
   the main module.  An inner alias alone is ambiguous: it is resolved in its
   parent's namespace, not the main module's.  jsonToVyper resolves the path.

   code_layout nests immutables the same way, with an "offset" leaf.

   Returns (module_path_opt, var_name, slot_info) triples. *)
fun decode_storage_layout_nested (slot_decoder : term decoder)
    : (string option * string * term) list decoder =
  andThen rawObject (fn pairs =>
    let
      (* A slot info has a numeric "slot" (storage) or "offset" (code); a
         nested module maps its variables, including one that may be named
         "slot" or "offset", to objects. *)
      fun is_slot_info (JSON.OBJECT fields) =
            List.exists (fn (k,v) => (k = "slot" orelse k = "offset") andalso
              (case v of JSON.INT _ => true | _ => false)) fields
        | is_slot_info _ = false

      fun module_path [] = NONE
        | module_path aliases = SOME (String.concatWith "." (List.rev aliases))

      (* Recursively decode, tracking the alias path, innermost first *)
      fun decode_entry aliases (name, value) =
        if is_slot_info value
        then [(module_path aliases, name, decode slot_decoder value)]
        else
          case value of
            JSON.OBJECT nested_fields =>
              List.concat (List.map (decode_entry (name :: aliases)) nested_fields)
          | _ => []
    in
      succeed (List.concat (List.map (decode_entry []) pairs))
    end)

(* Helper to make storage key term: (module_alias_opt, var_name) *)
fun mk_storage_key (module_opt : string option, var_name : string) : term =
  let
    val alias_tm = case module_opt of
                     NONE => mk_none string_ty
                   | SOME s => mk_some (fromMLstring s)
  in
    mk_pair(alias_tm, fromMLstring var_name)
  end

(* Parse the storage_layout object from a trace *)
(* Structure: { "storage_layout": {...}, "transient_storage_layout": {...}, "code_layout": {...} } *)
(* Note: inner storage_layout field is optional - some contracts have empty {} *)
(* Storage layout keys: (module_alias_opt, var_name) *)
val storage_layout : term decoder =
  JSONDecode.map (fn ((storage_triples, transient_triples), code_triples) =>
                    mk_json_storage_layout (
                      List.map (fn (m,n,t) => mk_pair(mk_storage_key(m,n), t)) storage_triples,
                      List.map (fn (m,n,t) => mk_pair(mk_storage_key(m,n), t)) transient_triples,
                      List.map (fn (m,n,t) => mk_pair(mk_storage_key(m,n), t)) code_triples))
  (tuple2 (
     tuple2 (
       orElse (field "storage_layout" (decode_storage_layout_nested storage_slot_info), succeed []),
       orElse (field "transient_storage_layout" (decode_storage_layout_nested storage_slot_info), succeed [])),
     orElse (field "code_layout" (decode_storage_layout_nested code_slot_info), succeed [])))

end
