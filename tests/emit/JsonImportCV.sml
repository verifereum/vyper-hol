(* JSON import terms retain the structure inspected by the shared decoder.
   Byte lists are built directly in CV form because the decoder treats them as opaque. *)
structure JsonImportCV = struct
  open RunTestML
  datatype hol_type = Named of string | Applied of string * hol_type list
                    | WordType of int
  datatype term = Constant of string | Apply of term * term
                | Natural of IntInf.int | Integer of IntInf.int
                | StringValue of string | BoolValue of bool
                | WordValue of int * IntInf.int
                | ListValue of term list * hol_type
                | PairValue of term * term
                | NoneValue of hol_type | SomeValue of term
                | RecordValue of hol_type * (string * term) list
                | Encoded of cv

  fun constant {Thy,Name} = Constant (Thy ^ "." ^ Name)
  fun named_type {Thy,Tyop} = Named (Thy ^ "." ^ Tyop)
  val bool_ty = Named "bool.bool"
  val string_ty = Named "string.string"
  val int_ty = Named "integer.int"
  val num_ty = Named "num.num"
  fun mk_type (name,args) = Applied (name,args)
  fun mk_prod (a,b) = Applied ("prod",[a,b])
  fun mk_option ty = Applied ("option",[ty])
  fun word_ty bits = WordType bits
  fun word_literal (bits,n) = WordValue (bits,IntInf.mod (n,IntInf.pow (2,bits)))
  fun natural n = if n < 0 then raise Fail "negative natural number" else Natural n
  fun dest_natural (Natural n) = n
    | dest_natural _ = raise Fail "expected imported natural number"
  val integer = Integer
  fun dest_integer (Integer n) = n
    | dest_integer _ = raise Fail "expected imported integer"
  val fromMLstring = StringValue
  val mk_bool = BoolValue
  val mk_comb = Apply
  fun list_mk_comb (head,args) = List.foldl (fn (a,f) => Apply (f,a)) head args
  val mk_pair = PairValue
  val mk_list = ListValue
  val mk_none = NoneValue
  val mk_some = SomeValue

  fun strip_comb tm = let
    fun go (Apply (f,a)) args = go f (a::args)
      | go head args = (head,args)
  in case tm of
       ListValue ([],_) => (constant {Thy="list",Name="NIL"},[])
     | ListValue (x::xs,ty) =>
         (constant {Thy="list",Name="CONS"},[x,ListValue (xs,ty)])
     | PairValue (a,b) => (constant {Thy="pair",Name=","},[a,b])
     | SomeValue x => (constant {Thy="option",Name="SOME"},[x])
     | NoneValue _ => (constant {Thy="option",Name="NONE"},[])
     | _ => go tm []
  end
  fun aconv a b = a = b
  fun is_string_or_natural (StringValue _) = true
    | is_string_or_natural (Natural _) = true
    | is_string_or_natural _ = false
  fun dest_list (ListValue pair) = pair
    | dest_list _ = raise Fail "expected imported list"
  val mk_record = RecordValue
  fun replace_subterm (from,to) tm = let
    fun go t =
      if aconv t from then to
      else case t of
             Apply (f,a) => Apply (go f,go a)
           | ListValue (xs,ty) => ListValue (List.map go xs,ty)
           | PairValue (a,b) => PairValue (go a,go b)
           | SomeValue x => SomeValue (go x)
           | RecordValue (ty,fs) =>
               RecordValue (ty,List.map (fn (k,v) => (k,go v)) fs)
           | _ => t
  in go tm end

  fun key_of (Named name) = name
    | key_of (Applied (name,[])) = "jsonAST." ^ name
    | key_of _ = raise Fail "expected named record type"
  fun encode tm =
    case tm of
      Encoded cv => cv
    | Natural n => Num n
    | Integer n => if n < 0 then Pair (Num (~n),Num 0) else Num n
    | StringValue s => let
        fun chars i tail =
          if i < 0 then tail
          else chars (i-1) (Pair (Num (IntInf.fromInt (Char.ord (String.sub (s,i)))),tail))
      in chars (String.size s - 1) (Num 0) end
    | BoolValue b => Num (if b then 1 else 0)
    | WordValue (_,n) => Num n
    | ListValue (xs,_) => List.foldr (fn (x,tail) => Pair (encode x,tail)) (Num 0) xs
    | PairValue (a,b) => Pair (encode a,encode b)
    | NoneValue _ => Num 0
    | SomeValue x => Pair (Num 1,encode x)
    | RecordValue (ty,fields) => let
        val name = key_of ty
      in case List.find (fn (key,_,_) => key = name) JsonConstructors.records of
           NONE => raise Fail ("unknown record: " ^ name)
         | SOME (_,labels,build) => let
             fun field name =
               case List.find (fn (key,_) => key = name) fields of
                 SOME (_,value) => encode value
               | NONE => raise Fail ("missing record field: " ^ name)
             val () = if length fields = length labels andalso
                 List.all (fn (key,_) => List.exists (fn label => label=key) labels) fields
               then () else raise Fail ("unexpected fields for " ^ name)
           in build (map field labels) end
      end
    | _ => let val (head,args) = strip_comb tm in
        case head of
          Constant name =>
            (case List.find (fn (key,_) => key=name) JsonConstructors.nodes of
               SOME (_,build) => build (map encode args)
             | NONE => raise Fail ("unknown constructor: " ^ name))
        | _ => raise Fail "expected imported constructor"
      end

  fun dest_pair (PairValue pair) = pair
    | dest_pair (Encoded (Pair (a,b))) = (Encoded a,Encoded b)
    | dest_pair _ = raise Fail "expected imported pair"
  fun is_some (SomeValue _) = true
    | is_some (Encoded (Pair (Num tag,_))) = tag=1
    | is_some _ = false
  fun dest_some (SomeValue x) = x
    | dest_some (Encoded (Pair (Num tag,x))) =
        if tag=1 then Encoded x else raise Fail "expected SOME"
    | dest_some _ = raise Fail "expected SOME"

  fun after_prefix s start stop =
    if stop - start >= 2 andalso String.sub (s,start) = #"0"
       andalso String.sub (s,start+1) = #"x"
    then start + 2 else start
  (* Match keccak$hex_to_rev_bytes, including UNHEX's total fallback. *)
  fun byte_digit c =
    if c >= #"0" andalso c <= #"9" then Char.ord c - Char.ord #"0"
    else if c >= #"a" andalso c <= #"f" then 10 + Char.ord c - Char.ord #"a"
    else if c >= #"A" andalso c <= #"F" then 10 + Char.ord c - Char.ord #"A"
    else 0
  (* Match Arbnum.fromHexString's scanner and full-consumption check; byte
     strings below deliberately retain keccak's separate permissive rules. *)
  fun hex_number text =
    if CharVector.exists (fn c => c = #"+" orelse c = #"-" orelse c = #"~") text
    then raise Fail "invalid hexadecimal word"
    else case IntInf.scan StringCvt.HEX Substring.getc (Substring.full text) of
      SOME (n,rest) =>
        if Substring.isEmpty rest then n
        else raise Fail "invalid hexadecimal word"
    | NONE => raise Fail "invalid hexadecimal word"
  fun address_from_hex s = word_literal (160,hex_number s)
  fun bytes32_from_hex s = word_literal (256,hex_number s)
  (* The trace decoder passes byte lists straight through to CV encoding. *)
  fun cons_byte byte tail = Pair (Num (IntInf.fromInt byte),tail)
  fun hex_bytes text start stop result = let
    val size = stop - start
    val tail = if size mod 2 = 0 then result else
      cons_byte (byte_digit (String.sub (text,stop-1))) result
    fun bytes i result =
      if i < start then result
      else bytes (i-2) (cons_byte
        (16*byte_digit (String.sub (text,i)) +
         byte_digit (String.sub (text,i+1))) result)
  in bytes (stop - size mod 2 - 2) tail end
  fun bytes_from_hex text = let
    val stop = String.size text
  in Encoded (hex_bytes text (after_prefix text 0 stop) stop (Num 0)) end

  (* Mirror JsonImportHol and the pinned byteStringCacheLib layers, including
     their bounded prefix removal at each layer and each chunk. Native lists
     need no cache constants, but skipping those layers changes byte values. *)
  fun flat_bytes_from_hex text = let
    val stop = String.size text
    val shared_chunk_hex = 2 * 8 * 1024
    val cache_chunked_hex = 2 * 64 * 1024
    val outer = after_prefix text 0 stop
    fun chunks start = let
      fun collect offset result =
        if offset < start then result
        else let
          val chunk_stop = Int.min (offset + shared_chunk_hex,stop)
          val chunk_start = after_prefix text offset chunk_stop
        in collect (offset - shared_chunk_hex)
             (hex_bytes text chunk_start chunk_stop result) end
    in
      if start = stop then Num 0
      else collect (start + ((stop-start-1) div shared_chunk_hex) *
                    shared_chunk_hex) (Num 0)
    end
    val bytes =
      if shared_chunk_hex < stop - outer andalso
         stop - outer <= cache_chunked_hex
      then chunks outer
      else let val cached = after_prefix text outer stop in
        if stop - cached <= cache_chunked_hex
        then hex_bytes text (after_prefix text cached stop) stop (Num 0)
        else let
          val chunked = after_prefix text cached stop
        in
          if (stop - chunked) mod 2 <> 0
          then raise Fail "cached_byte_chunks_from_hex: partial-byte chunk"
          else chunks chunked
        end
      end
  in Encoded bytes end
end
