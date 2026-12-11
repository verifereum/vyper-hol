Theory asmOwnProtectedPeepDupSwap2Swap1
Ancestors
  asmOwnProtectedWindow asmOptOwnPeephole asmOptPeephole
  asmSplice asmSymSem asmSem asmWf asmOptimizer symbolResolve arithmetic list

Theorem asm_own_protected_window_dup1_swap2_swap1:
  !pre post.
    asm_static_wf (pre ++ [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"] ++ post) ==>
    asm_own_protected_window pre [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]
      [AsmOp "SWAP1"; AsmOp "DUP2"] post
Proof
  rpt gen_tac >> strip_tac >>
  `asm_splice_ok [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]
                 [AsmOp "SWAP1"; AsmOp "DUP2"]` by
    simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
         symbolResolveTheory.asm_inst_size_def, asmOptPeepholeTheory.dup2_opcode,
         DISJ_IMP_THM, FORALL_AND_THM] >>
  irule asm_own_protected_window_from_results >> simp[] >>
  qexistsl_tac [`3`, `2`] >> simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `~(EL a.sym_base.as_pc
           (pre ++ [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"] ++ post) =
         AsmOp "MLOAD" \/
         EL a.sym_base.as_pc
           (pre ++ [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"] ++ post) =
         AsmOp "MCOPY" \/
         EL a.sym_base.as_pc
           (pre ++ [AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"] ++ post) =
         AsmOp "SHA3")` suffices_by simp[] >>
      irule (BETA_RULE (Q.INST [`Mark` |-> `\x. x = AsmOp "MLOAD" \/ x = AsmOp "MCOPY" \/ x = AsmOp "SHA3"`]
        own_straight_prefix_unmarked)) >>
      reverse conj_tac >- (qexistsl_tac [`env`, `i`, `own`, `u`] >> simp[]) >>
      qx_gen_tac `k` >>
      simp[] >> strip_tac >>
      `k = 0 \/ k = 1 \/ k = 2` by decide_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE dup1_swap2_swap1_window_results)) >>
  simp[]
QED
