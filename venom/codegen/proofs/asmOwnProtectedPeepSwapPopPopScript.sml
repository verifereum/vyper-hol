(* Protected SWAP1--POP--POP peephole window. *)
Theory asmOwnProtectedPeepSwapPopPop
Ancestors
  asmOwnProtectedWindow asmOptOwnPeephole asmSymOwnStraightPc
  asmSpliceOwn asmSplice asmSymPc asmSymSem asmSem asmWf asmOptimizer
  symbolResolve arithmetic list

Theorem asm_own_protected_window_swap1_pop_pop:
  !pre post. asm_static_wf
    (pre ++ [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"] ++ post) ==>
    asm_own_protected_window pre
      [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"]
      [AsmOp "POP"; AsmOp "POP"] post
Proof
  rpt gen_tac >> strip_tac >> irule asm_own_protected_window_from_results >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
       asm_inst_size_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  qexistsl_tac [`3`, `2`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `~(EL a.sym_base.as_pc
          (pre ++ [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"] ++ post) =
         AsmOp "MLOAD" \/
         EL a.sym_base.as_pc
          (pre ++ [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"] ++ post) =
         AsmOp "MCOPY" \/
         EL a.sym_base.as_pc
          (pre ++ [AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"] ++ post) =
         AsmOp "SHA3")` suffices_by simp[] >>
      irule (BETA_RULE (Q.INST
        [`Mark` |-> `\x. x = AsmOp "MLOAD" \/ x = AsmOp "MCOPY" \/ x = AsmOp "SHA3"`]
        own_straight_prefix_unmarked)) >>
      reverse conj_tac >-
        (qexistsl_tac [`env`, `i`, `own`, `u`] >> simp[]) >>
      qx_gen_tac `k` >> Cases_on `k` >> simp[] >>
      rename1 `SUC j < 3 ==> _` >> Cases_on `j` >> simp[] >>
      Cases_on `n` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) []
    (BETA_RULE swap1_pop_pop_window_results)) >> simp[]
QED
