Theory asmOwnTerminalCheckpointProps
Ancestors
  asmSpliceOwn asmSymOwnCode asmSymSem asmSem arithmetic list

Theorem own_terminal_checkpoint:
  !n ss. sym_terminal (sym_steps_own p env own n ss) ==>
    ?i a. i < n /\ sym_steps_own p env own i ss = SymOK a /\
      a.sym_base.as_pc < LENGTH p /\
      sym_terminal (sym_step_own p env own (EL a.sym_base.as_pc p) a)
Proof
  Induct >- simp[sym_steps_own_def, sym_terminal_def] >>
  gen_tac >> simp[sym_steps_own_def] >>
  IF_CASES_TAC >> simp[sym_terminal_def] >>
  Cases_on `sym_step_own p env own (EL ss.sym_base.as_pc p) ss` >>
  simp[sym_terminal_def]
  >- (strip_tac >> first_x_assum drule >> strip_tac >>
      qexistsl_tac [`SUC i`, `a`] >> simp[sym_steps_own_def]) >>
  qexistsl_tac [`0`, `ss`] >> simp[sym_steps_own_def, sym_terminal_def]
QED
