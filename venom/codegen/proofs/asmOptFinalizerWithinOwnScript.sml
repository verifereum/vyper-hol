(* Compose the per-pass bounds for runs reading the installed bytes. *)
Theory asmOptFinalizerWithinOwn
Ancestors
  asmSpliceWithinOwn asmOptNonemptyCompose asmOptimizer
  asmOptWithinSplices asmOptWithinRename asmOptWithinPeephole
  asmOptWithinIszero asmOptWithinInefficient

Theorem asm_opt_finalizer_within_own:
  asm_opt_finalizer policy p = SOME q ==> asm_within_own p q
Proof
  BETA_TAC >>
  mp_tac (BETA_RULE (Q.SPEC `asm_within_own` asm_opt_finalizer_relation)) >>
  (impl_tac >-
    (rpt conj_tac >>
     MAP_FIRST MATCH_ACCEPT_TAC (map (GEN_ALL o BETA_RULE)
       [asm_within_own_refl, asm_within_own_trans, prune_unreachable_code_within_own,
        merge_iszero_within_own, merge_jumpdests_within_own,
        prune_inefficient_jumps_within_own, optimize_inefficient_jumps_within_own,
        prune_unused_jumpdests_within_own, stack_peephole_opts_within_own]))) >>
  disch_then (qspecl_then [`policy`, `p`, `q`] ACCEPT_TAC)
QED
