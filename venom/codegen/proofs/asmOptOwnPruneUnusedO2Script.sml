Theory asmOptOwnPruneUnusedO2
Ancestors
  asmOwnPruneWalk staticAbortOptUnusedLabelsWalk asmSpliceOwnO2
  asmOwnSpliceStepO2 asmSpliceSimulation asmSplice asmSymTable asmSymPcOwn
  asmSymSem asmSymPc asmOptimizer asmWf asmIR list

Theorem unused_label_refines_own_tbl[local]:
  ~MEM l (asm_label_refs (pfx ++ [AsmLabel l] ++ sfx)) ==>
  asm_refines_own_tbl (pfx ++ [AsmLabel l] ++ sfx) (pfx ++ sfx)
Proof
  strip_tac >>
  `asm_splice_ok [AsmLabel l] []`
    by simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def] >>
  mp_tac (Q.INST [`pat` |-> `[AsmLabel l]`, `repl` |-> `[]`]
    asm_splice_window_refines_own_tbl) >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[] >> rpt strip_tac >>
      mp_tac (Q.INST
        [`p` |-> `pfx ++ [AsmLabel l] ++ sfx`,
         `srcStep` |-> `sym_step_own_tbl (pfx ++ [AsmLabel l] ++ sfx) env own`,
         `srcSteps` |-> `sym_steps_own_tbl (pfx ++ [AsmLabel l] ++ sfx) env own`]
        unused_label_steps) >>
      impl_tac >- simp[sym_step_own_tbl_agrees, sym_step_own_eq, sym_steps_own_tbl_def] >>
      disch_then (qx_choose_then `a` strip_assume_tac) >>
      qexistsl_tac [`SUC 0`, `0`] >>
      simp[sym_steps_own_tbl_def, sym_terminal_def, splice_pc_def]) >>
  simp[]
QED

Theorem prune_unused_jumpdests_refines_own_tbl:
  ∀p. asm_refines_own_tbl p (FST (prune_unused_jumpdests p))
Proof
  gen_tac >>
  mp_tac (Q.INST [`P` |-> `asm_refines_own_tbl p`]
    unused_labels_filter_preserves_contextual) >>
  impl_tac >- metis_tac[unused_label_refines_own_tbl, asm_refines_own_tbl_trans] >>
  disch_then (qspec_then `p` mp_tac) >>
  simp[asm_refines_own_tbl_refl]
QED
