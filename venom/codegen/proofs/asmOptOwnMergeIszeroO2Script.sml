Theory asmOptOwnMergeIszeroO2
Ancestors
  asmOptMergeIszeroWindow staticAbortOptMergeIszeroWalk asmSpliceOwnO2
  asmOwnSpliceStepO2 asmSplice asmSymPcOwn asmSymTable asmOptimizer asmIR
  asmOptMergeIszero list

Theorem iszero_pair_refines_own_tbl[local]:
  asm_returns_zero_or_one x ==>
  asm_refines_own_tbl
    (pre ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ tail)
    (pre ++ [x] ++ tail)
Proof
  strip_tac >> drule iszero_pair_splice_ok >> strip_tac >>
  mp_tac (Q.INST [`pfx` |-> `pre`, `pat` |-> `[x; AsmOp "ISZERO"; AsmOp "ISZERO"]`,
                   `repl` |-> `[x]`, `sfx` |-> `tail`]
    asm_splice_window_refines_own_tbl) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  qexistsl_tac [`3`, `1`] >> simp[] >>
  mp_tac (BETA_RULE (Q.INST
    [`pfx` |-> `pre`, `rest` |-> `tail`,
     `p` |-> `pre ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ tail`,
     `q` |-> `pre ++ [x] ++ tail`,
     `stepFn` |-> `\prog. sym_step_own_tbl prog env own`,
     `steps` |-> `\prog. sym_steps_own_tbl prog env own`]
    iszero_pair_steps)) >>
  gvs[sym_steps_own_tbl_def, sym_step_own_tbl_agrees,
      sym_step_own_eq, asm_returns_zero_or_one_def]
QED

Theorem iszero_jumpi_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pre ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++ AsmPushLabel l :: AsmOp "JUMPI" :: tail)
    (pre ++ AsmPushLabel l :: AsmOp "JUMPI" :: tail)
Proof
  mp_tac (Q.INST [`pfx` |-> `pre`, `pat` |-> `[AsmOp "ISZERO"; AsmOp "ISZERO"]`,
                   `repl` |-> `[]`, `sfx` |-> `AsmPushLabel l :: AsmOp "JUMPI" :: tail`]
    asm_splice_window_refines_own_tbl) >>
  simp[iszero_jumpi_splice_ok] >>
  disch_then irule >> rpt strip_tac >>
  qexistsl_tac [`4`, `2`] >> simp[] >>
  mp_tac (BETA_RULE (Q.INST
    [`pfx` |-> `pre`, `rest` |-> `tail`,
     `p` |-> `pre ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++ AsmPushLabel l :: AsmOp "JUMPI" :: tail`,
     `q` |-> `pre ++ AsmPushLabel l :: AsmOp "JUMPI" :: tail`,
     `stepFn` |-> `\prog. sym_step_own_tbl prog env own`,
     `steps` |-> `\prog. sym_steps_own_tbl prog env own`]
    iszero_jumpi_steps)) >>
  simp[sym_steps_own_tbl_def, sym_step_own_tbl_agrees, sym_step_own_eq]
QED

Theorem merge_iszero_refines_own_tbl:
  !p. asm_refines_own_tbl p (FST (merge_iszero p))
Proof
  gen_tac >> simp[merge_iszero_fst] >>
  irule asm_refines_own_tbl_trans >>
  qexists_tac `FST (merge_iszero_pairs p)` >>
  conj_tac
  >- (mp_tac (Q.INST [`R` |-> `asm_refines_own_tbl`] merge_iszero_pairs_walk_refines_under) >>
      impl_tac
      >- (simp[asm_refines_own_tbl_refl, iszero_pair_refines_own_tbl] >>
          metis_tac[asm_refines_own_tbl_trans]) >>
      disch_then (qspecl_then [`p`, `[]`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`R` |-> `asm_refines_own_tbl`] merge_iszero_jumpi_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_tbl_refl, iszero_jumpi_refines_own_tbl] >>
      metis_tac[asm_refines_own_tbl_trans]) >>
  disch_then (qspecl_then [`FST (merge_iszero_pairs p)`, `[]`] mp_tac) >> simp[]
QED
