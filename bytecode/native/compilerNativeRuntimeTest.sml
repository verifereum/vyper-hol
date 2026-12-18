(*
 * Checks of compilerNativeRuntime's primitives against their HOL definitions.
 * Run from this directory:  poly --script compilerNativeRuntimeTest.sml
 * Exits non-zero if any check fails.
 *)
use "compilerNativeRuntime.sml";
open compilerNativeRuntime;

val failures = ref 0;
fun check name expected actual =
  if actual = SOME expected then ()
  else (failures := !failures + 1;
        print ("FAIL " ^ name ^ ": expected " ^ IntInf.toString expected ^
               ", got " ^ (case actual of SOME v => IntInf.toString v
                                        | NONE => "an exception") ^ "\n"));
fun run f = SOME (f ()) handle _ => NONE;

(* 2^256 - 1, the largest uint256 and so the largest exponent a program has. *)
val huge = IntInf.<< (1, 0w256) - 1;

(* EXP: 0 EXP 0 = 1, 0 EXP SUC n = 0, 1 EXP n = 1, and ordinary powers. *)
val () = check "0 EXP 0" 1 (run (fn () => hn_EXP 0 0));
val () = check "0 EXP 5" 0 (run (fn () => hn_EXP 0 5));
val () = check "0 EXP huge" 0 (run (fn () => hn_EXP 0 huge));
val () = check "1 EXP 0" 1 (run (fn () => hn_EXP 1 0));
val () = check "1 EXP huge" 1 (run (fn () => hn_EXP 1 huge));
val () = check "7 EXP 0" 1 (run (fn () => hn_EXP 7 0));
val () = check "2 EXP 255" (IntInf.<< (1, 0w255)) (run (fn () => hn_EXP 2 255));
val () = check "3 EXP 5" 243 (run (fn () => hn_EXP 3 5));
val () = check "10 EXP 18" 1000000000000000000 (run (fn () => hn_EXP 10 18));
(* 2 EXP 2^64 can't be built: it must raise Overflow, not wrap the exponent. *)
val () = if (ignore (hn_EXP 2 (IntInf.<< (1, 0w64))); false) handle Overflow => true
         then ()
         else (failures := !failures + 1;
               print "FAIL 2 EXP 2^64: expected Overflow\n");

(* int ** num, as the generator exports it:
   i ** n = if i < 0 /\ ODD n then ~&(Num i EXP n) else &(Num i EXP n). *)
fun int_exp i n =
  if hn_int_lt i (hn_int_of_num 0) andalso hn_ODD n
  then hn_int_neg (hn_int_of_num (hn_EXP (hn_Num i) n))
  else hn_int_of_num (hn_EXP (hn_Num i) n);
val () = check "~1 ** huge" (~1) (run (fn () => int_exp (~1) huge));
val () = check "~1 ** (huge - 1)" 1 (run (fn () => int_exp (~1) (huge - 1)));
val () = check "~1 ** 0" 1 (run (fn () => int_exp (~1) 0));
val () = check "0 ** huge" 0 (run (fn () => int_exp 0 huge));
val () = check "~2 ** 3" (~8) (run (fn () => int_exp (~2) 3));

fun check_map name ok =
  if ok then () else (failures := !failures + 1; print ("FAIL " ^ name ^ "\n"));

val key = ("block", 0 : IntInf.int);
val collision = ("block", IntInf.<< (1, 0w32));
val other = ("block", 1 : IntInf.int);
val a = hn_FUPDATE_LIST hn_FEMPTY_position [(key, "a"), (collision, "b")];
val b = hn_FUPDATE_LIST hn_FEMPTY_position [(collision, "old"), (key, "a"), (collision, "b")];
val reversed = hn_FUPDATE a (key, "a");
val extended = hn_FUPDATE_LIST a [(other, "c"), (collision, "b")];
val union = hn_FUNION a (hn_FUPDATE_LIST hn_FEMPTY_position
  [(other, "c"), (collision, "old")]);
val visited = ref ([] : (string * IntInf.int) list);
val () = check_map "indexed lookup resolves both colliding keys"
  (hn_FLOOKUP a key = SOME "a" andalso hn_FLOOKUP a collision = SOME "b");
val () = check_map "indexed overwrite preserves nested equality"
  ({map = a} = {map = b});
val () = check_map "direct equality ignores order and nested equality observes it"
  (hn_fmap_eq a reversed andalso {map = a} <> {map = reversed});
val () = check_map "indexed deletion and restriction preserve order"
  ({map = hn_fdomsub extended other} = {map = a} andalso
   {map = hn_DRESTRICT extended (fn k => k <> other)} = {map = a});
val () = check_map "indexed union is left biased and visits left bindings first"
  (hn_FLOOKUP union collision = SOME "b" andalso
   hn_FEVERY (fn (k, _) => (visited := k :: !visited; true)) union andalso
   List.rev (!visited) = [collision, key, other]);
val () = check_map "indexed deletion collapses the trie"
  ({map = hn_fdomsub (hn_fdomsub union collision) key} =
   {map = hn_FUPDATE hn_FEMPTY_position (other, "c")});
val empty = hn_fdomsub (hn_fdomsub a key) collision;
val () = check_map "indexed deletion restores the canonical empty map"
  ({map = empty} = {map = hn_FEMPTY_position} andalso hn_fmap_to_alist empty = []);
val even = ("block", 2 : IntInf.int);
val evens = hn_FUPDATE_LIST hn_FEMPTY_position [(key, "a"), (even, "d")];
val odd_added = hn_FUPDATE evens (other, "c");
val () = check_map "inserting above a branch preserves and restores its bindings"
  (hn_FLOOKUP odd_added key = SOME "a" andalso
   hn_FLOOKUP odd_added even = SOME "d" andalso
   hn_FLOOKUP odd_added other = SOME "c" andalso
   hn_fdomsub odd_added other = evens);

(* o_f_FEMPTY and o_f_FUPDATE map the values while keeping the keys. *)
fun check_o_f name empty_values empty_lengths =
  let
    val values = hn_FUPDATE_LIST empty_values
      [(collision, "old"), (key, "a"), (other, "ccc"), (collision, "bb")]
    val lengths = hn_FUPDATE_LIST empty_lengths [(key, 1), (other, 3), (collision, 2)]
  in
    check_map name ({map = hn_o_f String.size values} = {map = lengths})
  end;
val () = check_o_f "o_f on a plain map" hn_FEMPTY_plain hn_FEMPTY_plain;
val () = check_o_f "o_f on an indexed map" hn_FEMPTY_position hn_FEMPTY_position;

(* Lookup expectations are HOL EVAL results for these literal maps. *)
fun check_o_f_lookups name empty (updates : (string * int) list) expected =
  let
    val m = hn_FUPDATE_LIST empty updates
    val mapped = hn_o_f SOME m
    val keys = ["a", "b", "missing"]
  in
    check_map ("o_f lookup on " ^ name)
      (List.map (hn_FLOOKUP mapped) keys = expected andalso
       List.map (Option.map SOME o hn_FLOOKUP m) keys = expected)
  end;
val () = check_o_f_lookups "empty" hn_FEMPTY_string []
  [NONE, NONE, NONE];
val () = check_o_f_lookups "plain" hn_FEMPTY_plain [("a", 1), ("b", 4)]
  [SOME (SOME 1), SOME (SOME 4), NONE];
val () = check_o_f_lookups "indexed" hn_FEMPTY_string [("b", 6), ("a", 12)]
  [SOME (SOME 12), SOME (SOME 6), NONE];
val () = check_o_f_lookups "overwritten" hn_FEMPTY_string [("a", 0), ("b", 7), ("a", 5)]
  [SOME (SOME 5), SOME (SOME 7), NONE];

val () = if !failures = 0 then print "compilerNativeRuntimeTest: all checks passed\n"
         else (print ("compilerNativeRuntimeTest: " ^ Int.toString (!failures) ^
                      " checks failed\n");
               OS.Process.exit OS.Process.failure);
