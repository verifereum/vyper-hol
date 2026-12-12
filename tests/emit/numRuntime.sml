(* EmitML's numeral interface, backed by unbounded natural numbers. *)
structure numML = struct
  type num = IntInf.int
  val ZERO : num = 0
  val ONE : num = 1
  val TWO : num = 2
  fun add (m : num) n = m + n
  fun sub (m : num) n = IntInf.max (0, m - n)
  fun mul (m : num) n = m * n
  fun divide (m : num) n = if n = 0 then 0 else m div n
  fun modulo (m : num) n = if n = 0 then m else m mod n
  val andb = IntInf.andb
  val orb = IntInf.orb
  val xorb = IntInf.xorb
  fun less (m : num) n = m < n
  fun suc (m : num) = m + 1
  fun power_two n = IntInf.<< (1, Word.fromInt (IntInf.toInt (IntInf.min (n, 4096))))
  fun half n = IntInf.~>> (n, 0w1)
  fun odd n = IntInf.andb (n, 1) <> 0
end
