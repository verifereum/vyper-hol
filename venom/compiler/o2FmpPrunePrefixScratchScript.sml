(* Scratch: FmpPrune keeps the canonical parameter prefix of a function. *)
Theory o2FmpPrunePrefixScratch
Ancestors
  callLayoutDefs fmpPruneDefs fmpPruneShape

Theorem fmp_prune_function_canonical_prefix:
  !fn fn'.
    fmp_prune_function fn = SOME fn' /\ canonical_param_prefix fn ==>
    canonical_param_prefix fn'
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fmp_prune_function_cases
  >- simp[] >>
  drule_then (assume_tac o CONJUNCT1) fmp_prune_dead_outputs >>
  `fn'.fn_blocks = (fmp_prune_delete fn param removed).fn_blocks` by simp[] >>
  drule_all fmp_prune_delete_canonical >> simp[]
QED
