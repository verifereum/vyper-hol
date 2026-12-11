Theory asmOwnProtectedPeepSwapComm
Ancestors
  asmOwnProtectedWindow asmOptOwnPeephole asmSplice asmWf asmOptimizer
  symbolResolve arithmetic list

Theorem asm_own_protected_window_swap1_commutative:
  !pre post y.
    asm_commutative_op y /\ asm_static_wf (pre ++ [AsmOp "SWAP1"; y] ++ post) ==>
    asm_own_protected_window pre [AsmOp "SWAP1"; y] [y] post
Proof
  rpt gen_tac >> strip_tac >>
  `?name. y = AsmOp name` by (Cases_on `y` >> fs[asm_commutative_op_def]) >>
  gvs[] >>
  rename1 `asm_own_protected_window _ [AsmOp "SWAP1"; AsmOp name] _ _` >>
  `asm_splice_ok [AsmOp "SWAP1"; AsmOp name] [AsmOp name]` by
    simp[asm_splice_ok_def, is_data_inst_def, asm_inst_size_def, asm_label_refs_def] >>
  `~asm_commutative_op (AsmOp "MLOAD") /\ ~asm_commutative_op (AsmOp "MCOPY") /\ ~asm_commutative_op (AsmOp "SHA3")`
    by EVAL_TAC >>
  `name <> "MLOAD" /\ name <> "MCOPY" /\ name <> "SHA3"` by metis_tac[] >>
  irule asm_own_protected_window_from_results >> simp[] >>
  qexistsl_tac [`2`, `1`] >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `~(EL a.sym_base.as_pc (pre ++ [AsmOp "SWAP1"; AsmOp name] ++ post) =
         AsmOp "MLOAD" \/
         EL a.sym_base.as_pc (pre ++ [AsmOp "SWAP1"; AsmOp name] ++ post) =
         AsmOp "MCOPY" \/
         EL a.sym_base.as_pc (pre ++ [AsmOp "SWAP1"; AsmOp name] ++ post) =
         AsmOp "SHA3")` suffices_by simp[] >>
      irule (BETA_RULE (Q.INST [`Mark` |-> `\x. x = AsmOp "MLOAD" \/ x = AsmOp "MCOPY" \/ x = AsmOp "SHA3"`]
        own_straight_prefix_unmarked)) >>
      reverse conj_tac >- (qexistsl_tac [`env`, `i`, `own`, `u`] >> simp[]) >>
      qx_gen_tac `k` >> Cases_on `k` >> simp[] >>
      rename1 `SUC j < 2 ==> _` >> Cases_on `j` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE swap1_commutative_window_results)) >>
  simp[]
QED
