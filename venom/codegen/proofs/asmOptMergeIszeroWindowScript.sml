Theory asmOptMergeIszeroWindow
Ancestors
  asmSpliceSimulation asmSplice asmSymPc asmSymSem asmSem asmOptimizer
  asmOptMergeIszero asmIR asmWf finalizerContract words

Theorem iszero_pair_steps:
  asm_returns_zero_or_one x /\ ss.sym_base.as_pc = LENGTH pfx /\ ss.sym_base.as_stack = [] /\
  p = pfx ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ rest /\
  q = pfx ++ [x] ++ rest /\
  splice_steps_equations p (stepFn p) (steps p) /\
  splice_steps_equations q (stepFn q) (steps q) /\
  (!prog t. stepFn prog x t = sym_step prog env x t) /\
  (!prog t. stepFn prog (AsmOp "ISZERO") t = sym_step prog env (AsmOp "ISZERO") t) ==>
  (!a. steps p 3 ss = SymOK a ==>
    (a.sym_base.as_pc <= LENGTH pfx \/ LENGTH pfx + 3 <= a.sym_base.as_pc) /\
    steps q 1 ss =
      SymOK (sym_with_pc (splice_pc (LENGTH pfx) 3 1 a.sym_base.as_pc) a)) /\
  (sym_terminal (steps p 3 ss) ==>
    sym_result_rel (steps p 3 ss) (steps q 1 ss))
Proof
  strip_tac >> qpat_x_assum `p = _` SUBST_ALL_TAC >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  `x ≠ AsmOp "JUMP" ∧ x ≠ AsmOp "JUMPI"`
    by gvs[asm_returns_zero_or_one_def] >>
  qabbrev_tac `p = pfx ++ [x; AsmOp "ISZERO"; AsmOp "ISZERO"] ++ rest` >>
  qabbrev_tac `q = pfx ++ [x] ++ rest` >>
  `sym_step p env x ss = sym_step q env x ss`
    by (irule sym_step_prog_cong >> simp[Abbr `p`, Abbr `q`] >>
        metis_tac[]) >>
  `LENGTH pfx < LENGTH p ∧ EL (LENGTH pfx) p = x ∧
   LENGTH pfx + 1 < LENGTH p ∧ EL (LENGTH pfx + 1) p = AsmOp "ISZERO" ∧
   LENGTH pfx + 2 < LENGTH p ∧ EL (LENGTH pfx + 2) p = AsmOp "ISZERO" ∧
   LENGTH pfx < LENGTH q ∧ EL (LENGTH pfx) q = x`
    by simp[Abbr `p`, Abbr `q`, listTheory.EL_APPEND_EQN] >>
  rewrite_tac[numLib.num_CONV ``3:num``, numLib.num_CONV ``1:num``] >>
  simp[arithmeticTheory.NOT_LESS_EQUAL] >>
  Cases_on `sym_step q env x ss` >>
  simp[sym_terminal_def, sym_result_rel_refl] >>
  rename1 `sym_step q env x ss = SymOK s1` >>
  `sym_step p env x ss = SymOK s1` by simp[] >>
  drule_all sym_step_zero_or_one >>
  disch_then (qx_choosel_then [`w`, `stk`] (CONJUNCTS_THEN assume_tac)) >>
  `s1.sym_base.as_pc = LENGTH pfx + 1`
    by (drule_at (Pos last) sym_step_pc_next >> simp[]) >>
  `s1.sym_base.as_stack = []`
    by (drule_at (Pos last) sym_step_base_stack >> simp[]) >>
  drule_then (qspecl_then [`p`, `env`] assume_tac) sym_step_iszero_val >>
  qmatch_asmsub_abbrev_tac `sym_step p env (AsmOp "ISZERO") s1 = SymOK s2` >>
  `s2.sym_stack = Val (b2w (w = 0w)) :: stk ∧
   s2.sym_base.as_pc = LENGTH pfx + 2`
    by simp[Abbr `s2`, asmSemTheory.asm_next_def] >>
  drule_then (qspecl_then [`p`, `env`] assume_tac) sym_step_iszero_val >>
  `b2w (b2w (w = 0w) = (0w:bytes32)) = w`
    by (irule b2w_b2w_zero_or_one >> first_assum ACCEPT_TAC) >>
  rewrite_tac[numLib.num_CONV ``2:num``, numLib.num_CONV ``1:num``] >>
  simp[arithmeticTheory.NOT_LESS_EQUAL, sym_terminal_def] >>
  simp[Abbr `s2`, asmSemTheory.asm_next_def,
       splice_pc_def, sym_with_pc_def, sym_state_component_equality,
       asmSemTheory.asm_state_component_equality]
QED

Theorem iszero_jumpi_steps:
  ss.sym_base.as_pc = LENGTH pfx /\ ss.sym_base.as_stack = [] /\
  p = pfx ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++ (AsmPushLabel l :: AsmOp "JUMPI" :: rest) /\
  q = pfx ++ [] ++ (AsmPushLabel l :: AsmOp "JUMPI" :: rest) /\
  splice_steps_equations p (stepFn p) (steps p) /\
  splice_steps_equations q (stepFn q) (steps q) /\
  (!prog t. stepFn prog (AsmOp "ISZERO") t = sym_step prog env (AsmOp "ISZERO") t) /\
  (!prog t. stepFn prog (AsmPushLabel l) t = sym_step prog env (AsmPushLabel l) t) /\
  (!prog t. stepFn prog (AsmOp "JUMPI") t = sym_step prog env (AsmOp "JUMPI") t) ==>
  (!a. steps p 4 ss = SymOK a ==>
    (a.sym_base.as_pc <= LENGTH pfx \/ LENGTH pfx + 2 <= a.sym_base.as_pc) /\
    steps q 2 ss =
      SymOK (sym_with_pc (splice_pc (LENGTH pfx) 2 0 a.sym_base.as_pc) a)) /\
  (sym_terminal (steps p 4 ss) ==>
    sym_result_rel (steps p 4 ss) (steps q 2 ss))
Proof
  strip_tac >> qpat_x_assum `p = _` SUBST_ALL_TAC >>
  qpat_x_assum `q = _` SUBST_ALL_TAC >>
  qabbrev_tac `p = pfx ++ [AsmOp "ISZERO"; AsmOp "ISZERO"] ++
                   AsmPushLabel l :: AsmOp "JUMPI" :: rest` >>
  qabbrev_tac `q = pfx ++ [] ++ AsmPushLabel l :: AsmOp "JUMPI" :: rest` >>
  `LENGTH pfx < LENGTH p ∧ EL (LENGTH pfx) p = AsmOp "ISZERO" ∧
   LENGTH pfx + 1 < LENGTH p ∧ EL (LENGTH pfx + 1) p = AsmOp "ISZERO" ∧
   LENGTH pfx + 2 < LENGTH p ∧ EL (LENGTH pfx + 2) p = AsmPushLabel l ∧
   LENGTH pfx + 3 < LENGTH p ∧ EL (LENGTH pfx + 3) p = AsmOp "JUMPI" ∧
   LENGTH pfx < LENGTH q ∧ EL (LENGTH pfx) q = AsmPushLabel l ∧
   LENGTH pfx + 1 < LENGTH q ∧ EL (LENGTH pfx + 1) q = AsmOp "JUMPI"`
    by simp[Abbr `p`, Abbr `q`, listTheory.EL_APPEND_EQN] >>
  `INDEX_OF (AsmLabel l) q =
     OPTION_MAP (splice_pc (LENGTH pfx) 2 0) (INDEX_OF (AsmLabel l) p) ∧
   ∀i. INDEX_OF (AsmLabel l) p = SOME i ⇒
       i < LENGTH pfx ∨ LENGTH pfx + 2 ≤ i`
    by (mp_tac (Q.INST [`pat` |-> `[AsmOp "ISZERO"; AsmOp "ISZERO"]`,
                        `repl` |-> `[]`,
                        `sfx` |-> `AsmPushLabel l :: AsmOp "JUMPI" :: rest`]
                  splice_index_of_label) >>
        simp[Abbr `p`, Abbr `q`]) >>
  qspecl_then [`ss`, `p`, `env`] strip_assume_tac
    (GEN_ALL sym_step_iszero_cases) >>
  rewrite_tac[numLib.num_CONV ``4:num``] >>
  simp[arithmeticTheory.NOT_LESS_EQUAL, sym_terminal_def] >>
  drule_then (qspecl_then [`p`, `env`] assume_tac) sym_step_iszero_val >>
  qmatch_asmsub_abbrev_tac `sym_step p env (AsmOp "ISZERO") ss = SymOK s1` >>
  `s1.sym_stack = Val (b2w (w = 0w)) :: stk ∧
   s1.sym_base.as_pc = LENGTH pfx + 1`
    by simp[Abbr `s1`, asmSemTheory.asm_next_def] >>
  drule_then (qspecl_then [`p`, `env`] assume_tac) sym_step_iszero_val >>
  qmatch_asmsub_abbrev_tac `sym_step p env (AsmOp "ISZERO") s1 = SymOK s2` >>
  `s2.sym_stack = Val (b2w (b2w (w = 0w) = (0w:bytes32))) :: stk ∧
   s2.sym_base.as_pc = LENGTH pfx + 2`
    by simp[Abbr `s2`, asmSemTheory.asm_next_def] >>
  qabbrev_tac `s3 = s2 with <| sym_base := asm_next s2.sym_base;
                               sym_stack := Lab l 0 :: s2.sym_stack |>` >>
  `sym_step p env (AsmPushLabel l) s2 = SymOK s3`
    by simp[Abbr `s3`, sym_step_push_label] >>
  `s3.sym_stack =
     Lab l 0 :: Val (b2w (b2w (w = 0w) = (0w:bytes32))) :: stk ∧
   s3.sym_base.as_pc = LENGTH pfx + 3`
    by simp[Abbr `s3`, asmSemTheory.asm_next_def] >>
  drule_then (qspecl_then [`p`, `env`] assume_tac) sym_step_jumpi_label >>
  qabbrev_tac `t1 = ss with <| sym_base := asm_next ss.sym_base;
                               sym_stack := Lab l 0 :: ss.sym_stack |>` >>
  `sym_step q env (AsmPushLabel l) ss = SymOK t1`
    by simp[Abbr `t1`, sym_step_push_label] >>
  `t1.sym_stack = Lab l 0 :: Val w :: stk ∧
   t1.sym_base.as_pc = LENGTH pfx + 1`
    by simp[Abbr `t1`, asmSemTheory.asm_next_def] >>
  drule_then (qspecl_then [`q`, `env`] assume_tac) sym_step_jumpi_label >>
  rewrite_tac[numLib.num_CONV ``4:num``, numLib.num_CONV ``3:num``,
              numLib.num_CONV ``2:num``, numLib.num_CONV ``1:num``] >>
  simp[arithmeticTheory.NOT_LESS_EQUAL, b2w_b2w_eq_zero] >>
  IF_CASES_TAC >> simp[sym_terminal_def]
  >- simp[Abbr `s1`, Abbr `s2`, Abbr `s3`, Abbr `t1`,
          asmSemTheory.asm_next_def, splice_pc_def, sym_with_pc_def,
          sym_state_component_equality,
          asmSemTheory.asm_state_component_equality] >>
  Cases_on `INDEX_OF (AsmLabel l) p` >> gvs[sym_terminal_def] >>
  simp[Abbr `s1`, Abbr `s2`, Abbr `s3`, Abbr `t1`, splice_pc_def,
       asmSemTheory.asm_next_def, sym_with_pc_def, sym_state_component_equality,
       asmSemTheory.asm_state_component_equality]
QED

Theorem iszero_pair_splice_ok:
  asm_returns_zero_or_one x ==>
  asm_splice_ok [x; AsmOp "ISZERO"; AsmOp "ISZERO"] [x] /\
  (!l. x <> AsmLabel l)
Proof
  Cases_on `x` >> gvs[asm_returns_zero_or_one_def, asm_splice_ok_def,
        is_data_inst_def, asm_label_refs_def, symbolResolveTheory.asm_inst_size_def]
QED

Theorem iszero_jumpi_splice_ok:
  asm_splice_ok [AsmOp "ISZERO"; AsmOp "ISZERO"] []
Proof
  simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
       symbolResolveTheory.asm_inst_size_def]
QED
