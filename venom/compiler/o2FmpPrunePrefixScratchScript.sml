(* Scratch: FmpPrune keeps the canonical parameter prefix of a function.
   Statement only. *)
Theory o2FmpPrunePrefixScratch
Ancestors
  callLayoutDefs fmpPruneDefs

Theorem fmp_prune_function_canonical_prefix:
  !fn fn'.
    fmp_prune_function fn = SOME fn' /\ canonical_param_prefix fn ==>
    canonical_param_prefix fn'
Proof
  cheat (* statement only *)
QED
