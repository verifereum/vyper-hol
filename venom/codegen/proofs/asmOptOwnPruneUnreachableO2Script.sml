Theory asmOptOwnPruneUnreachableO2
Ancestors
  asmOptPruneUnreachable staticAbortOptPruneUnreachableWalk
  asmSpliceOwnO2 asmOwnSpliceStepO2 asmTableDest
  asmSymTable asmSymSem asmSymPcOwn asmSymPc asmSplice asmSem asmOptimizer asmWf asmIR list

Theorem terminal_word_jump_splice[local]:
  ~asm_reachable_marker x /\ ~is_data_inst x /\ ss.sym_stack = Val w :: stk ==>
  (!a. sym_jump_tbl (pfx ++ [AsmOp "JUMP"; x] ++ rest) env ss = SymOK a ==>
    (a.sym_base.as_pc <= LENGTH pfx \/ LENGTH pfx + 2 <= a.sym_base.as_pc) /\
    sym_jump_tbl (pfx ++ [AsmOp "JUMP"] ++ rest) env ss =
      SymOK (sym_with_pc (splice_pc (LENGTH pfx) 2 1 a.sym_base.as_pc) a)) /\
  ~sym_terminal (sym_jump_tbl (pfx ++ [AsmOp "JUMP"; x] ++ rest) env ss)
Proof
  strip_tac >>
  `!l. x <> AsmLabel l` by (rpt strip_tac >> gvs[asm_reachable_marker_def]) >>
  qabbrev_tac `p = pfx ++ [AsmOp "JUMP"; x] ++ rest` >>
  qabbrev_tac `q = pfx ++ [AsmOp "JUMP"] ++ rest` >>
  `FILTER is_data_inst p = FILTER is_data_inst q`
    by simp[Abbr `p`, Abbr `q`, listTheory.FILTER_APPEND_DISTRIB, is_data_inst_def] >>
  mp_tac (Q.INST [`p` |-> `p`, `q` |-> `q`, `env` |-> `env`, `w` |-> `w`]
    sym_table_dest_same_slot) >>
  asm_rewrite_tac[] >> strip_tac >- simp[sym_jump_tbl_def, sym_terminal_def] >>
  rename1 `sym_table_dest p env w = INDEX_OF (AsmLabel l) p` >>
  mp_tac (Q.INST [`pat` |-> `[AsmOp "JUMP"; x]`,
                  `repl` |-> `[AsmOp "JUMP"]`, `sfx` |-> `rest`,
                  `l` |-> `l`] splice_index_of_label) >>
  simp[Abbr `p`, Abbr `q`] >> strip_tac >>
  Cases_on `INDEX_OF (AsmLabel l) (pfx ++ [AsmOp "JUMP"; x] ++ rest)` >>
  gvs[sym_jump_tbl_def, sym_terminal_def] >>
  simp[sym_with_pc_def, sym_state_component_equality,
       asm_state_component_equality] >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]
QED

Theorem terminal_step_splice_tbl[local]:
  asm_terminal_op t /\ ~asm_reachable_marker x /\ ~is_data_inst x ==>
  (!a. sym_step_own_tbl (pfx ++ [t; x] ++ rest) env own t ss = SymOK a ==>
    (a.sym_base.as_pc <= LENGTH pfx \/ LENGTH pfx + 2 <= a.sym_base.as_pc) /\
    sym_step_own_tbl (pfx ++ [t] ++ rest) env own t ss =
      SymOK (sym_with_pc (splice_pc (LENGTH pfx) 2 1 a.sym_base.as_pc) a)) /\
  (sym_terminal (sym_step_own_tbl (pfx ++ [t; x] ++ rest) env own t ss) ==>
    sym_result_rel (sym_step_own_tbl (pfx ++ [t; x] ++ rest) env own t ss)
      (sym_step_own_tbl (pfx ++ [t] ++ rest) env own t ss))
Proof
  strip_tac >>
  Cases_on `t = AsmOp "JUMP" /\ ?w stk. ss.sym_stack = Val w :: stk`
  >- (gvs[sym_step_own_tbl_def] >>
      mp_tac terminal_word_jump_splice >> asm_rewrite_tac[] >> metis_tac[]) >>
  `t <> AsmOp "CODESIZE" /\ t <> AsmOp "CODECOPY"` by fs[asm_terminal_op_def] >>
  `!p. sym_step_own_tbl p env own t ss = sym_step p env t ss`
    by metis_tac[sym_step_own_tbl_agrees, sym_step_own_eq] >>
  simp[] >>
  irule terminal_step_splice >> simp[]
QED

Theorem prune_one_refines_own_tbl[local]:
  asm_terminal_op t /\ ~asm_reachable_marker x ==>
  asm_refines_own_tbl (pfx ++ t :: x :: rest) (pfx ++ t :: rest)
Proof
  strip_tac >> Cases_on `is_data_inst x`
  >- (`~asm_static_wf_tbl (pfx ++ t :: x :: rest)`
        by (pure_rewrite_tac[asm_static_wf_tbl_def] >> strip_tac >>
            mp_tac (Q.INST [`p` |-> `pfx ++ t :: x :: rest`] terminal_data_bad_placement) >>
            asm_rewrite_tac[]) >>
      simp[asm_refines_own_tbl_def]) >>
  `!l. x <> AsmLabel l` by (rpt strip_tac >> gvs[asm_reachable_marker_def]) >>
  `!l. t <> AsmLabel l` by fs[asm_terminal_op_def] >>
  `asm_splice_ok [t; x] [t]` by metis_tac[terminal_nondata_splice_ok] >>
  mp_tac (Q.INST [`pat` |-> `[t; x]`, `repl` |-> `[t]`, `sfx` |-> `rest`]
    asm_splice_window_refines_own_tbl) >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[] >> rpt strip_tac >>
      qexistsl_tac [`SUC 0`, `SUC 0`] >>
      `!r. (case r of SymOK a => SymOK a | other => other) = r`
        by (Cases >> simp[]) >>
      simp[sym_steps_own_tbl_def, EL_APPEND_EQN, arithmeticTheory.NOT_LESS_EQUAL] >>
      irule terminal_step_splice_tbl >> simp[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> disch_then ACCEPT_TAC
QED

Theorem prune_unreachable_code_refines_own_tbl:
  ∀p. asm_refines_own_tbl p (FST (prune_unreachable_code p))
Proof
  gen_tac >>
  mp_tac (Q.INST [`P` |-> `asm_refines_own_tbl p`]
    prune_unreachable_walk_preserves_contextual) >>
  impl_tac
  >- (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
      metis_tac[prune_one_refines_own_tbl, asm_refines_own_tbl_trans]) >>
  disch_then (qspec_then `p` mp_tac) >>
  simp[asm_refines_own_tbl_refl]
QED
