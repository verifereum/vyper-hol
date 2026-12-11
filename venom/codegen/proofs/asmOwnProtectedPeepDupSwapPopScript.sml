Theory asmOwnProtectedPeepDupSwapPop
Ancestors
  asmOwnProtectedWindow asmOptOwnPeephole asmSplice asmWf asmSem asmOptimizer symbolResolve arithmetic list

Theorem asm_own_protected_window_dup1_swap1_pop:
  !pre post.
    asm_static_wf (pre ++ [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] ++ post) ==>
    asm_own_protected_window pre [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] [] post
Proof
  rpt gen_tac >> strip_tac >>
  `asm_splice_ok [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] []` by
    simp[asm_splice_ok_def, is_data_inst_def, asm_inst_size_def, asm_label_refs_def] >>
  irule asm_own_protected_window_from_results >> simp[] >>
  qexistsl_tac [`3`, `0`] >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `~(EL a.sym_base.as_pc (pre ++ [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] ++ post) =
         AsmOp "MLOAD" \/
         EL a.sym_base.as_pc (pre ++ [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] ++ post) =
         AsmOp "MCOPY" \/
         EL a.sym_base.as_pc (pre ++ [AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"] ++ post) =
         AsmOp "SHA3")` suffices_by simp[] >>
      irule (BETA_RULE (Q.INST [`Mark` |-> `\x. x = AsmOp "MLOAD" \/ x = AsmOp "MCOPY" \/ x = AsmOp "SHA3"`]
        own_straight_prefix_unmarked)) >>
      reverse conj_tac >- (qexistsl_tac [`env`, `i`, `own`, `u`] >> simp[]) >>
      qx_gen_tac `k` >> Cases_on `k` >> simp[] >>
      rename1 `SUC j < 3 ==> _` >> Cases_on `j` >> simp[] >>
      rename1 `SUC (SUC j) < 3 ==> _` >> Cases_on `j` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE dup1_swap1_pop_window_results)) >>
  simp[]
QED
