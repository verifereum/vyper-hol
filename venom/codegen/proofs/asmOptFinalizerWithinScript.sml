(* Compose the optimizer's per-rule step bounds over the finalizer. *)
Theory asmOptFinalizerWithin
Ancestors
  asmRefinesWithin asmOptNonemptyCompose asmOptimizer asmOptPruneUnreachable asmOptMergeIszero
  asmOptMergeJumpdests asmOptPruneJumps asmOptInefficientJumps
  asmOptPruneUnused asmOptPeephole

Theorem asm_opt_finalizer_refines_both:
  asm_opt_finalizer policy p = SOME q ⇒ asm_refines_both p q
Proof
  match_mp_tac (Q.SPEC `asm_refines_both` asm_opt_finalizer_relation) >>
  simp[asm_refines_both_refl, prune_unreachable_code_refines_both,
       merge_iszero_refines_both, merge_jumpdests_refines_both,
       prune_inefficient_jumps_refines_both, optimize_inefficient_jumps_refines_both,
       prune_unused_jumpdests_refines_both, stack_peephole_opts_refines_both] >>
  metis_tac[asm_refines_both_trans]
QED
