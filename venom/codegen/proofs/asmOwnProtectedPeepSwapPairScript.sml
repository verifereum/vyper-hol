Theory asmOwnProtectedPeepSwapPair
Ancestors
  asmOwnProtectedWindow asmOptOwnPeephole asmSplice asmWf asmOptimizer string
  symbolResolve

Theorem asm_own_protected_window_swap_pair:
  !pre post name.
    isPREFIX "SWAP" name /\
    asm_static_wf (pre ++ [AsmOp name; AsmOp name] ++ post) ==>
    asm_own_protected_window pre [AsmOp name; AsmOp name] [] post
Proof
  rpt gen_tac >> strip_tac >>
  `asm_splice_ok [AsmOp name; AsmOp name] []` by
    simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def] >>
  irule asm_own_protected_window_from_results >> simp[] >>
  qexistsl_tac [`2`, `0`] >> simp[] >>
  conj_tac
  >- (`name <> "MLOAD" /\ name <> "MCOPY" /\ name <> "SHA3" /\
       name <> "JUMP" /\ name <> "JUMPI"` by
        (rpt conj_tac >> strip_tac >> gvs[] >>
         qpat_x_assum `isPREFIX "SWAP" _` mp_tac >> EVAL_TAC) >>
      rpt gen_tac >> strip_tac >>
      `~(EL a.sym_base.as_pc (pre ++ [AsmOp name; AsmOp name] ++ post) =
         AsmOp "MLOAD" \/
         EL a.sym_base.as_pc (pre ++ [AsmOp name; AsmOp name] ++ post) =
         AsmOp "MCOPY" \/
         EL a.sym_base.as_pc (pre ++ [AsmOp name; AsmOp name] ++ post) =
         AsmOp "SHA3")` suffices_by simp[] >>
      irule (BETA_RULE (Q.INST
        [`Mark` |-> `\x. x = AsmOp "MLOAD" \/ x = AsmOp "MCOPY" \/ x = AsmOp "SHA3"`]
        own_straight_prefix_unmarked)) >>
      reverse conj_tac >- (qexistsl_tac [`env`, `i`, `own`, `u`] >> simp[]) >>
      qx_gen_tac `k` >> Cases_on `k` >> simp[] >>
      rename1 `SUC j < 2 ==> _` >> Cases_on `j` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE swap_pair_window_results)) >>
  fs[]
QED
