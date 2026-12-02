fun cv_word_and (Num a) (Num b) = Num (numML.andb (a,b))
  | cv_word_and _ _ = Num 0

local
  fun bitwise f (Num a) (Num b) = Num (f (a,b))
    | bitwise _ a (Num b) = if b = 0 then a else Num b
    | bitwise _ a (Pair _) = a
in
  val cv_word_or = bitwise numML.orb
  val cv_word_xor = bitwise numML.xorb
end

local
  infix 3 :=
  infix 0 before
  val cache : (cv * cv) list option ref = ref NONE
in
  fun with_keccak_cache run input =
    (cache := SOME [];
     run input before (cache := NONE))
    handle ex => (cache := NONE; raise ex)

  fun memoize_keccak hash input =
    case !cache of
      NONE => hash input
    | SOME entries =>
        case List.find (fn (key,_) => key = input) entries of
          SOME (_,result) => result
        | NONE => let
            val result = hash input
            val () = if Int.< (List.length entries,128)
                     then cache := SOME ((input,result) :: entries)
                     else ()
          in result end
end
