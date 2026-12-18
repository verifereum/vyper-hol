Theory asmOptOwnPruneJumpsO2
Ancestors
  asmOptPruneJumpsWindow staticAbortOptPruneJumpsWalk asmSpliceOwnO2
  asmOwnSpliceStepO2 asmSplice asmSpliceSimulation asmSymPcOwn
  asmSymTable asmSymSem asmSymPc asmOptimizer asmWf asmIR list

Theorem jump_to_next_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pfx ++ [AsmPushLabel x; AsmOp "JUMP"] ++ AsmLabel x :: rest)
    (pfx ++ AsmLabel x :: rest)
Proof
  mp_tac (Q.INST [`pat` |-> `[AsmPushLabel x; AsmOp "JUMP"]`, `repl` |-> `[]`,
                   `sfx` |-> `AsmLabel x :: rest`] asm_splice_window_refines_own_tbl) >>
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
       symbolResolveTheory.asm_inst_size_def] >>
  disch_then irule >>
  rw[asm_static_wf_tbl_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >>
  mp_tac (Q.INST
    [`p` |-> `pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest`,
     `srcStep` |->
        `sym_step_own_tbl (pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest)
          env own`,
     `srcSteps` |->
        `sym_steps_own_tbl (pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest)
          env own`]
    jump_to_next_steps) >>
  impl_tac
  >- simp[sym_step_own_tbl_agrees, sym_step_own_eq, sym_steps_own_tbl_def] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >>
  qexistsl_tac [`SUC (SUC 0)`, `0`] >>
  simp[sym_steps_own_tbl_def, sym_terminal_def, splice_pc_def]
QED

Theorem prune_inefficient_jumps_refines_own_tbl:
  !p. asm_refines_own_tbl p (FST (prune_inefficient_jumps p))
Proof
  mp_tac (Q.INST [`R` |-> `asm_refines_own_tbl`] prune_jumps_walk_refines_under) >>
  impl_tac
  >- (simp[asm_refines_own_tbl_refl] >> conj_tac
      >- metis_tac[asm_refines_own_tbl_trans] >>
      rpt gen_tac >> Cases_on `a` >> Cases_on `c` >>
      gvs[asm_jump_to_next_def] >>
      qmatch_goalsub_rename_tac `AsmPushLabel x` >>
      mp_tac (Q.INST [`pfx` |-> `pre`, `rest` |-> `tail`]
        jump_to_next_refines_own_tbl) >>
      pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  disch_then (fn th => gen_tac >> mp_tac (Q.SPECL [`p`, `[]`] th)) >> simp[]
QED
