Theory asmOptProtectedBound
Ancestors
  asmOptProtectedBoundSplices asmOptProtectedBoundRename asmOwnProtectedBoundSplice
  asmOptNonemptyCompose asmOwnProtectedWithin asmSymWithin asmSymSem asmOptimizer asmWf

Triviality optimize_round_gas_protected:
  !p q c. optimize_round p = SOME (q,c) ==> gas_protected_program_rel p q
Proof
  BETA_TAC >>
  mp_tac (BETA_RULE (Q.SPEC `gas_protected_program_rel` optimize_round_relation)) >>
  (impl_tac >-
    (rpt conj_tac >>
     MAP_FIRST MATCH_ACCEPT_TAC (map (GEN_ALL o BETA_RULE)
       [gas_protected_program_trans, prune_unreachable_gas_protected,
        merge_iszero_gas_protected, merge_jumpdests_gas_protected,
        prune_inefficient_jumps_gas_protected, optimize_inefficient_jumps_gas_protected,
        prune_unused_jumpdests_gas_protected, stack_peephole_gas_protected]))) >>
  disch_then ACCEPT_TAC
QED

Theorem asm_opt_finalizer_protected_within:
  asm_opt_finalizer rp p = SOME q /\ asm_static_wf p ==>
  ?c. !H env own h k start.
    start.as_pc = 0 /\ sym_protected_within (sym_gas_ok H) p env own h k (sym_init start) ==>
    sym_protected_within (sym_gas_ok H) q env own h (c * k) (sym_init start)
Proof
  strip_tac >>
  reverse (Cases_on `rp.rpol_final_assembly = FAP_Optimize`)
  >- (gvs[asm_opt_finalizer_def] >> qexists_tac `1` >> simp[]) >>
  fs[asm_opt_finalizer_def, optimize_assembly_def] >>
  mp_tac (BETA_RULE (Q.SPEC `gas_protected_program_rel` optimize_rounds_relation)) >>
  (impl_tac >- (conj_tac
    >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE gas_protected_program_trans)) >>
    MATCH_ACCEPT_TAC (BETA_RULE optimize_round_gas_protected))) >>
  disch_then (qspecl_then [`1024`, `p`, `q`] mp_tac) >> BETA_TAC >> simp[] >>
  disch_then (qx_choose_then `c` strip_assume_tac o CONJUNCT2) >>
  qexists_tac `c` >> first_assum ACCEPT_TAC
QED
