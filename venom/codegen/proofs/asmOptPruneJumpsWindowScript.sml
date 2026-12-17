Theory asmOptPruneJumpsWindow
Ancestors
  asmSpliceSimulation asmSplice asmSymSem asmSymPc asmSem asmOptimizer asmWf

Theorem jump_to_next_steps:
  p = pfx ++ AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest /\
  asm_labels_unique p /\ ss.sym_base.as_pc = LENGTH pfx /\
  splice_steps_equations p srcStep srcSteps /\
  srcStep (AsmPushLabel x) ss = sym_step p env (AsmPushLabel x) ss /\
  (!s1 stk. s1.sym_stack = Lab x 0 :: stk ==>
    srcStep (AsmOp "JUMP") s1 = sym_step p env (AsmOp "JUMP") s1) ==>
  ?a. srcSteps (SUC (SUC 0)) ss = SymOK a /\
      a.sym_base.as_pc = LENGTH pfx + 2 /\
      sym_with_pc (LENGTH pfx) a = ss
Proof
  strip_tac >>
  `¬MEM (AsmLabel x) pfx`
    by (mp_tac (Q.SPECL [`pfx`, `AsmPushLabel x :: AsmOp "JUMP" :: AsmLabel x :: rest`,
          `x`] asm_labels_unique_append_not_mem) >>
        qpat_assum `p = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        simp[]) >>
  `LENGTH pfx < LENGTH p ∧ EL (LENGTH pfx) p = AsmPushLabel x ∧
   LENGTH pfx + 1 < LENGTH p ∧ EL (LENGTH pfx + 1) p = AsmOp "JUMP" ∧
   INDEX_OF (AsmLabel x) p = SOME (LENGTH pfx + 2)`
    by simp[listTheory.EL_APPEND_EQN, INDEX_OF_APPEND, INDEX_OF_CONS] >>
  qabbrev_tac `s1 = ss with <| sym_base := asm_next ss.sym_base;
                               sym_stack := Lab x 0 :: ss.sym_stack |>` >>
  `srcStep (AsmPushLabel x) ss = SymOK s1`
    by simp[Abbr `s1`, sym_step_push_label] >>
  `s1.sym_base.as_pc = LENGTH pfx + 1 ∧
   s1.sym_stack = Lab x 0 :: ss.sym_stack`
    by simp[Abbr `s1`, asm_next_def] >>
  `srcStep (AsmOp "JUMP") s1 =
   SymOK (s1 with <| sym_base := s1.sym_base with as_pc := LENGTH pfx + 2;
                     sym_stack := ss.sym_stack |>)`
    by gs[sym_step_def, sym_step_op_def, sym_jump_def, sym_jump_dest_def] >>
  qpat_x_assum `srcStep (AsmPushLabel x) ss = sym_step _ _ _ _` kall_tac >>
  qpat_x_assum `!t stk. t.sym_stack = _ ==> srcStep (AsmOp "JUMP") t = _` kall_tac >>
  qpat_x_assum `p = _` kall_tac >>
  simp[arithmeticTheory.NOT_LESS_EQUAL] >>
  simp[Abbr `s1`, sym_with_pc_def, sym_state_component_equality,
       asm_state_component_equality, asm_next_def]
QED
