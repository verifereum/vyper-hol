Theory asmOptOwnPeepholeO2
Ancestors
  asmOptOwnPeephole asmOptPeephole staticAbortOptStackWalk asmSpliceOwnO2 asmOwnSpliceStepO2
  asmSymTable asmSplice asmSymSem asmOptimizer asmWf asmIR symbolResolve list

fun peephole_splice_tac pat repl j j' window =
  mp_tac (Q.INST [`pat` |-> pat, `repl` |-> repl, `sfx` |-> `rest`]
    asm_splice_window_refines_own_tbl) >>
  impl_tac
  >- (simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
           asm_inst_size_def, dup2_opcode, DISJ_IMP_THM, FORALL_AND_THM] >>
      rpt strip_tac >>
      mp_tac (BETA_RULE (Q.INST
        [`stepFn` |-> `\p. sym_step_own_tbl p env own`,
         `steps` |-> `\p. sym_steps_own_tbl p env own`,
         `sfx` |-> `rest`] window)) >>
      impl_tac >- simp[sym_steps_own_tbl_def, sym_step_own_tbl_agrees] >>
      disch_tac >> qexistsl_tac [j, j'] >> fs[]) >>
  pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> disch_then ACCEPT_TAC

Theorem dup1_swap2_swap1_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pfx ++ AsmOp "DUP1" :: AsmOp "SWAP2" :: AsmOp "SWAP1" :: rest)
    (pfx ++ AsmOp "SWAP1" :: AsmOp "DUP2" :: rest)
Proof
  peephole_splice_tac `[AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]`
    `[AsmOp "SWAP1"; AsmOp "DUP2"]` `3` `2` dup1_swap2_swap1_window_by_steps
QED

Theorem dup1_swap1_pop_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pfx ++ AsmOp "DUP1" :: AsmOp "SWAP1" :: AsmOp "POP" :: rest)
    (pfx ++ rest)
Proof
  peephole_splice_tac `[AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"]`
    `[]` `3` `0` dup1_swap1_pop_window_by_steps
QED

Theorem swap1_pop_pop_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pfx ++ AsmOp "SWAP1" :: AsmOp "POP" :: AsmOp "POP" :: rest)
    (pfx ++ AsmOp "POP" :: AsmOp "POP" :: rest)
Proof
  peephole_splice_tac `[AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"]`
    `[AsmOp "POP"; AsmOp "POP"]` `3` `2` swap1_pop_pop_window_by_steps
QED

Theorem swap_pair_refines_own_tbl[local]:
  isPREFIX "SWAP" name ==>
  asm_refines_own_tbl (pfx ++ AsmOp name :: AsmOp name :: rest) (pfx ++ rest)
Proof
  strip_tac >>
  peephole_splice_tac `[AsmOp name; AsmOp name]` `[]` `2` `0`
    swap_pair_window_by_steps
QED

Theorem swap1_commutative_refines_own_tbl[local]:
  asm_commutative_op y ==>
  asm_refines_own_tbl (pfx ++ AsmOp "SWAP1" :: y :: rest) (pfx ++ y :: rest)
Proof
  strip_tac >>
  `?name. y = AsmOp name` by (Cases_on `y` >> gvs[asm_commutative_op_def]) >>
  gvs[] >>
  peephole_splice_tac `[AsmOp "SWAP1"; AsmOp name]` `[AsmOp name]` `2` `1`
    swap1_commutative_window_by_steps
QED

Theorem dup1_swap1_refines_own_tbl[local]:
  asm_refines_own_tbl
    (pfx ++ AsmOp "DUP1" :: AsmOp "SWAP1" :: rest)
    (pfx ++ AsmOp "DUP1" :: rest)
Proof
  peephole_splice_tac `[AsmOp "DUP1"; AsmOp "SWAP1"]` `[AsmOp "DUP1"]` `2` `1`
    dup1_swap1_window_by_steps
QED

Theorem stack_peephole_opts_refines_own_tbl:
  ∀p p' c. stack_peephole_opts p = SOME (p', c) ⇒ asm_refines_own_tbl p p'
Proof
  rpt gen_tac >>
  mp_tac (Q.SPEC `asm_refines_own_tbl` peephole_walk_relation) >>
  impl_tac
  >- (simp[asm_refines_own_tbl_refl] >> rpt conj_tac
      >- metis_tac[asm_refines_own_tbl_trans]
      >- simp[dup1_swap2_swap1_refines_own_tbl]
      >- simp[dup1_swap1_pop_refines_own_tbl]
      >- simp[swap1_pop_pop_refines_own_tbl]
      >- simp[swap_pair_refines_own_tbl]
      >- simp[swap1_commutative_refines_own_tbl]
      >- simp[dup1_swap1_refines_own_tbl]) >>
  disch_then (qspecl_then [`p`, `[]`, `p'`, `c`] mp_tac) >> simp[]
QED
