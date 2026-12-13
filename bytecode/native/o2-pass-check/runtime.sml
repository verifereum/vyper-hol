structure compilerNativeRuntime =
struct
  open compilerNativeRuntime

  fun hn_OWHILE test step state =
    if test state then hn_OWHILE test step (step state) else SOME state

  fun hn_word_ls (W (_, a)) (W (_, b)) = a <= b

  fun hn_INTER a b k = a k andalso b k
  fun hn_UNION a b k = a k orelse b k

  fun hn_LOG2 (number : IntInf.int) =
    let fun log n result = if n < 2 then result else log (IntInf.~>> (n, 0w1)) (result + 1)
    in log number (0 : IntInf.int) end

  val hn_fmap_to_alist = bindings

  fun hn_FMAP_MAP2 f m =
    List.foldr (fn (kv as (k, _), out) => hn_FUPDATE out (k, f kv)) hn_FEMPTY_plain (bindings m)

  fun hn_o_f f m = hn_FMAP_MAP2 (fn (_, value) => f value) m
end
