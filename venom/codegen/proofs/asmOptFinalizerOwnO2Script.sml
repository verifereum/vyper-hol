Theory asmOptFinalizerOwnO2
Ancestors
  asmOptimizer asmSymTable asmSpliceOwnO2 asmOptNonemptyCompose
  asmOptOwnPruneUnreachableO2 asmOptOwnMergeIszeroO2 asmOptOwnMergeJumpdestsO2
  asmOptOwnPruneJumpsO2 asmOptOwnInefficientJumpsO2 asmOptOwnPruneUnusedO2
  asmOptOwnPeepholeO2

Triviality optimize_round_refines_own_tbl:
  !p q c. optimize_round p = SOME (q,c) ==> asm_refines_own_tbl p q
Proof
  match_mp_tac (Q.SPEC `asm_refines_own_tbl` optimize_round_relation) >>
  conj_tac >- metis_tac[asm_refines_own_tbl_trans] >>
  simp[prune_unreachable_code_refines_own_tbl, merge_iszero_refines_own_tbl,
       merge_jumpdests_refines_own_tbl, prune_inefficient_jumps_refines_own_tbl,
       optimize_inefficient_jumps_refines_own_tbl,
       prune_unused_jumpdests_refines_own_tbl, stack_peephole_opts_refines_own_tbl]
QED

Triviality optimize_assembly_rounds_refines_own_tbl:
  !n p q. optimize_assembly_rounds n p = SOME q ==> asm_refines_own_tbl p q
Proof
  match_mp_tac (Q.SPEC `asm_refines_own_tbl` optimize_rounds_relation) >>
  conj_tac >- metis_tac[asm_refines_own_tbl_trans] >>
  ACCEPT_TAC optimize_round_refines_own_tbl
QED

Theorem asm_opt_finalizer_correct_own_tbl:
  finalizer_correct_own_tbl asm_opt_finalizer
Proof
  simp[finalizer_correct_own_tbl_def, asm_opt_finalizer_def, optimize_assembly_def] >>
  rpt gen_tac >> IF_CASES_TAC
  >- (disch_tac >> drule_then ACCEPT_TAC
        optimize_assembly_rounds_refines_own_tbl) >>
  simp[asm_refines_own_tbl_refl]
QED

Theorem finalizer_correct_own_tbl_identity:
  finalizer_correct_own_tbl (K SOME)
Proof
  simp[finalizer_correct_own_tbl_def, asm_refines_own_tbl_refl]
QED
