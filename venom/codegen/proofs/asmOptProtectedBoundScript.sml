Theory asmOptProtectedBound
Ancestors
  asmOptProtectedBoundSplices asmOptProtectedBoundRename asmOwnProtectedBoundSplice
  asmOptNonemptyCompose asmOwnProtectedWithin asmSymWithin asmSymSem asmOptimizer asmWf

Theorem asm_opt_finalizer_protected_within:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p ==>
  ?c. !H env own h k start.
    start.as_pc = 0 /\ sym_protected_within (sym_gas_ok H) p env own h k (sym_init start) ==>
    sym_protected_within (sym_gas_ok H) q env own h (c * k) (sym_init start)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPEC `gas_protected_program_rel` asm_opt_finalizer_relation)) >>
  (impl_tac >-
    (rpt conj_tac >>
     MAP_FIRST MATCH_ACCEPT_TAC (map (GEN_ALL o BETA_RULE)
       [gas_protected_program_refl, gas_protected_program_trans, prune_unreachable_gas_protected,
        merge_iszero_gas_protected, merge_jumpdests_gas_protected,
        prune_inefficient_jumps_gas_protected, optimize_inefficient_jumps_gas_protected,
        prune_unused_jumpdests_gas_protected, stack_peephole_gas_protected]))) >>
  disch_then (qspecl_then [`rp`, `p`, `q`] (mp_tac o BETA_RULE)) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `c` (fn th =>
    qexists_tac `c` >> ACCEPT_TAC (CONJUNCT2 th)) o CONJUNCT2)
QED
