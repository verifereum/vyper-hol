(*
 * optimize_inefficient_jumps refines its input with fixed own-code bytes.
 *
 * The rule turns PUSHLABEL x JUMPI PUSHLABEL y JUMP right before LABEL x
 * into ISZERO PUSHLABEL y JUMPI. Each rewrite is a splice with LABEL x
 * kept at the head of the suffix: a nonzero condition goes to LABEL x
 * either way (by the jump, or by falling through), and a zero condition
 * goes to LABEL y either way.
 *
 * TOP-LEVEL:
 *   optimize_inefficient_jumps_refines_own — asm_refines_own p (FST (rule p))
 *)

Theory asmOptOwnInefficientJumps
Ancestors
  staticAbortOptConditionalJumpsWalk asmOptInefficientJumpsWindow
  asmSpliceOwn asmSymPcOwn finalizerContractOwn asmSymOwnCode
  asmOptInefficientJumps asmSplice asmSymPc asmSymSem asmOptimizer asmWf

Theorem jumpi_over_jump_window_refines_own:
  asm_window_refines_own pfx
    [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]
    [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]
    (AsmLabel x :: rest)
Proof
  rw[asm_window_refines_own_def, asm_static_wf_def] >>
  mp_tac (Q.INST [`p` |-> `pfx ++ [AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"] ++
                             AsmLabel x :: rest`,
                   `q` |-> `pfx ++ [AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"] ++ AsmLabel x :: rest`,
                   `stepFn` |-> `\prog. sym_step_own prog env own`,
                   `steps` |-> `\prog. sym_steps_own prog env own`] jumpi_over_jump_steps
    |> BETA_RULE) >>
  simp[sym_steps_own_def, sym_step_own_eq]
QED

Theorem optimize_inefficient_jumps_refines_own_under:
  ∀sfx pfx.
    asm_refines_own (pfx ++ sfx) (pfx ++ FST (optimize_inefficient_jumps sfx))
Proof
  mp_tac (Q.INST [`R` |-> `asm_refines_own`] conditional_jumps_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_refl] >> conj_tac
      >- metis_tac[asm_refines_own_trans] >>
      rpt gen_tac >>
      mp_tac (Q.INST [`pat` |-> `[AsmPushLabel x; AsmOp "JUMPI"; AsmPushLabel y; AsmOp "JUMP"]`,
                      `repl` |-> `[AsmOp "ISZERO"; AsmPushLabel y; AsmOp "JUMPI"]`,
                      `pfx` |-> `pre`, `sfx` |-> `AsmLabel x :: tail`]
        asm_splice_window_refines_own) >>
      simp[jumpi_over_jump_splice_ok, jumpi_over_jump_window_refines_own]) >>
  simp[]
QED

Theorem optimize_inefficient_jumps_refines_own:
  ∀p. asm_refines_own p (FST (optimize_inefficient_jumps p))
Proof
  gen_tac >>
  qspecl_then [`p`, `[]`] mp_tac optimize_inefficient_jumps_refines_own_under >>
  simp[]
QED
