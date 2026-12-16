Theory asmOptOwnInefficientJumpsO2
Ancestors
  asmOptInefficientJumpsWindow staticAbortOptConditionalJumpsWalk asmSpliceOwnO2
  asmOwnSpliceStepO2 asmSymPcOwn asmSymTable asmOptimizer asmIR

Theorem jumpi_over_jump_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pre ++ [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"] ++ AsmLabel x :: tail)
    (pre ++ [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"] ++ AsmLabel x :: tail)
Proof
  mp_tac (Q.INST
    [`pfx` |-> `pre`, `pat` |-> `[AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]`,
     `repl` |-> `[AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]`,
     `sfx` |-> `AsmLabel x :: tail`] asm_splice_window_refines_own_tbl) >>
  simp[jumpi_over_jump_splice_ok] >>
  disch_then irule >> rw[asm_static_wf_tbl_def] >>
  mp_tac (BETA_RULE (Q.INST
    [`pfx` |-> `pre`, `rest` |-> `tail`,
     `p` |-> `pre ++ [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"] ++ AsmLabel x :: tail`,
     `q` |-> `pre ++ [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"] ++ AsmLabel x :: tail`,
     `stepFn` |-> `\prog. sym_step_own_tbl prog env own`,
     `steps` |-> `\prog. sym_steps_own_tbl prog env own`]
    jumpi_over_jump_steps)) >>
  simp[sym_steps_own_tbl_def, sym_step_own_tbl_agrees, sym_step_own_eq]
QED

Theorem optimize_inefficient_jumps_refines_own_tbl:
  !p. asm_refines_own_tbl p (FST (optimize_inefficient_jumps p))
Proof
  mp_tac (Q.INST [`R` |-> `asm_refines_own_tbl`] conditional_jumps_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_tbl_refl, jumpi_over_jump_refines_own_tbl] >>
      metis_tac[asm_refines_own_tbl_trans]) >>
  disch_then (fn th => gen_tac >> mp_tac (Q.SPECL [`p`, `[]`] th)) >> simp[]
QED
