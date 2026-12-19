functor JsonWildcardBoundsFn (B : jsonImportTerm) : sig
  val contains_wildcard : B.term -> bool
  val specialize_bounds : B.term -> B.term list -> B.term option
  val interface_annotation : B.term -> B.term
  val event_has_wildcard : B.term list -> bool
  val specialize_event_fields : B.term list -> B.term list list -> B.term list option
end = struct

open B

fun jastk name = constant {Thy = "jsonAST", Name = name}

val JT_Bytes_tm = jastk "JT_Bytes"
val JT_String_tm = jastk "JT_String"
val JT_BytesUnbounded_tm = jastk "JT_BytesUnbounded"
val JT_StringUnbounded_tm = jastk "JT_StringUnbounded"
val JT_DynArrayWildcard_tm = jastk "JT_DynArrayWildcard"
val JT_DynArray_tm = jastk "JT_DynArray"
val JT_StaticArray_tm = jastk "JT_StaticArray"
val JT_Tuple_tm = jastk "JT_Tuple"
val JT_None_tm = jastk "JT_None"
val JTA_Bytes_tm = jastk "JTA_Bytes"
val JTA_String_tm = jastk "JTA_String"
val JTA_DynArray_tm = jastk "JTA_DynArray"
val JTA_StaticArray_tm = jastk "JTA_StaticArray"
val JTA_Tuple_tm = jastk "JTA_Tuple"
val JE_Ellipsis_tm = jastk "JE_Ellipsis"
val JE_Int_tm = jastk "JE_Int"
val JArg_tm = jastk "JArg"

fun mk_JE_Int (n, ty) = list_mk_comb (JE_Int_tm, [n, ty])
fun mk_tuple ctor type_name tys =
  mk_comb (ctor, mk_list (tys, named_type {Thy = "jsonAST", Tyop = type_name}))
val mk_JT_Tuple = mk_tuple JT_Tuple_tm "json_type"
val mk_JTA_Tuple = mk_tuple JTA_Tuple_tm "json_type_annotation"
fun fst (x, _) = x

fun contains_wildcard ty =
  let val (head, args) = strip_comb ty
  in aconv head JT_BytesUnbounded_tm orelse aconv head JT_StringUnbounded_tm orelse
     aconv head JT_DynArrayWildcard_tm orelse
     List.exists contains_wildcard args
  end

fun map_option f [] = SOME []
  | map_option f (x::xs) =
      Option.mapPartial (fn y => Option.map (fn ys => y::ys) (map_option f xs))
        (f x)

fun bounds_of ctor arity ty =
  let val (head, args) = strip_comb ty
  in if aconv head ctor andalso length args = arity then SOME args else NONE end

(* Use bounded operands only at wildcard positions. An event can use the same
   signature at several sites, so its wildcard positions cover all of them. *)
fun specialize_bounds declared actuals =
  if not (contains_wildcard declared) then SOME declared
  else
    let
      val (head, args) = strip_comb declared
      fun largest ns = natural (List.foldl IntInf.max 0 (map dest_natural ns))
      fun scalar ctor =
        Option.map (fn rows => mk_comb (ctor, largest (map hd rows)))
          (map_option (bounds_of ctor 1) actuals)
      fun array ctor element fixed =
        Option.mapPartial (fn rows =>
          Option.map (fn vt => list_mk_comb (ctor,
            [vt, case fixed of SOME bound => bound | NONE => largest (map (hd o tl) rows)]))
            (specialize_bounds element (map hd rows)))
          (map_option (bounds_of ctor 2) actuals)
      fun tuple members =
        let
          val tys = fst (dest_list members)
          fun tuple_members ty =
            Option.mapPartial (fn [xs] =>
              let val ts = fst (dest_list xs)
              in if length tys = length ts then SOME ts else NONE end
              | _ => NONE) (bounds_of JT_Tuple_tm 1 ty)
          fun columns [] _ = SOME []
            | columns (ty::rest) rows =
                Option.mapPartial (fn ty' =>
                  Option.map (fn ts => ty'::ts) (columns rest (map tl rows)))
                  (specialize_bounds ty (map hd rows))
        in
          Option.mapPartial (fn rows => Option.map mk_JT_Tuple (columns tys rows))
            (map_option tuple_members actuals)
        end
    in
      if aconv head JT_BytesUnbounded_tm then scalar JT_Bytes_tm
      else if aconv head JT_StringUnbounded_tm then scalar JT_String_tm
      else case args of
        [element] =>
          if aconv head JT_DynArrayWildcard_tm then array JT_DynArray_tm element NONE
          else if aconv head JT_Tuple_tm then tuple element
          else NONE
      | [element,bound] =>
          if aconv head JT_DynArray_tm orelse aconv head JT_StaticArray_tm
          then array head element (SOME bound)
          else NONE
      | _ => NONE
    end

(* Interface-only declarations describe ABI shapes. Use a finite
   representative there; calls carry their own specialized signature. *)
fun interface_annotation tm =
  replace_subterm (JE_Ellipsis_tm, mk_JE_Int (integer 1, JT_None_tm)) tm

fun resolve_event_annotation (ann, ty) =
  let
    val (head, args) = strip_comb ann
    val (ctor, types) = strip_comb ty
    fun bound (written, inferred) =
      if aconv written JE_Ellipsis_tm
      then mk_JE_Int (integer (dest_natural inferred), JT_None_tm)
      else written
  in
    case (args, types) of
      ([n], [m]) =>
        if (aconv head JTA_Bytes_tm andalso aconv ctor JT_Bytes_tm) orelse
           (aconv head JTA_String_tm andalso aconv ctor JT_String_tm) then
          mk_comb (head, bound (n, m))
        else if aconv head JTA_Tuple_tm andalso aconv ctor JT_Tuple_tm then
          let
            val (anns, _) = dest_list n
            val (tys, _) = dest_list m
          in if length anns = length tys then
               mk_JTA_Tuple (ListPair.mapEq resolve_event_annotation (anns, tys))
             else ann
          end
        else ann
    | ([element,n], [vt,m]) =>
        if (aconv head JTA_DynArray_tm andalso aconv ctor JT_DynArray_tm) orelse
           (aconv head JTA_StaticArray_tm andalso aconv ctor JT_StaticArray_tm) then
          list_mk_comb (head, [resolve_event_annotation (element, vt), bound (n, m)])
        else ann
    | _ => ann
  end

fun event_field field =
  let val (arg, indexed) = dest_pair field
  in case strip_comb arg of
       (_, [name, ty, ann]) => (name, ty, ann, indexed)
     | _ => raise Fail "expected event argument"
  end

val event_has_wildcard =
  List.exists (fn field => let val (_,ty,_,_) = event_field field
                           in contains_wildcard ty end)

fun specialize_event_fields fields rows =
  let
    fun resolve [] _ = SOME []
      | resolve (field::rest) rows =
          let val (name, ty, ann, indexed) = event_field field
          in
            Option.mapPartial (fn bounded =>
              let val arg = list_mk_comb (JArg_tm,
                    [name, bounded, resolve_event_annotation (ann, bounded)])
              in Option.map (fn fs => mk_pair (arg, indexed)::fs)
                   (resolve rest (map tl rows))
              end)
              (specialize_bounds ty (map hd rows))
          end
  in if List.all (fn row => length row = length fields) rows then resolve fields rows
     else NONE
  end

end
