Theory asmOwnSpliceSimulation
Ancestors
  asmSpliceSimulation asmSplice asmSymPc asmSymOwnCode asmSymSem

Theorem sym_run_own_splice_equations:
  splice_run_equations p (sym_step_own p env own) (sym_run_own p env own)
Proof
  conj_tac >> rpt gen_tac >> simp[Once sym_run_own_def]
QED

Theorem splice_run_terminal_own_by_steps:
  asm_splice_ok pat repl /\
  (!ss. srcSteps 0 ss = SymOK ss) /\
  (!j ss. srcSteps (SUC j) ss =
    if ss.sym_base.as_pc >= LENGTH (pfx ++ pat ++ sfx)
    then SymError "pc out of bounds"
    else case sym_step_own (pfx ++ pat ++ sfx) env own
      (EL ss.sym_base.as_pc (pfx ++ pat ++ sfx)) ss of
      SymOK a => srcSteps j a | r => r) /\
  (!ss. dstSteps 0 ss = SymOK ss) /\
  (!j ss. dstSteps (SUC j) ss =
    if ss.sym_base.as_pc >= LENGTH (pfx ++ repl ++ sfx)
    then SymError "pc out of bounds"
    else case sym_step_own (pfx ++ repl ++ sfx) env own
      (EL ss.sym_base.as_pc (pfx ++ repl ++ sfx)) ss of
      SymOK a => dstSteps j a | r => r) /\
  (!ss inst a. state_inv ss /\ MEM inst (pfx ++ pat ++ sfx) /\
    sym_step_own (pfx ++ pat ++ sfx) env own inst ss = SymOK a ==>
    state_inv a) /\
  (!ss inst a. state_inv ss /\
    (ss.sym_base.as_pc < LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc) /\
    sym_step_own (pfx ++ pat ++ sfx) env own inst ss = SymOK a ==>
    (a.sym_base.as_pc <= LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= a.sym_base.as_pc) /\
    sym_step_own (pfx ++ repl ++ sfx) env own inst
      (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
        ss.sym_base.as_pc) ss) =
      SymOK (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
        a.sym_base.as_pc) a)) /\
  (!ss inst. state_inv ss /\
    sym_terminal (sym_step_own (pfx ++ pat ++ sfx) env own inst ss) ==>
    sym_result_rel (sym_step_own (pfx ++ pat ++ sfx) env own inst ss)
      (sym_step_own (pfx ++ repl ++ sfx) env own inst
        (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
          ss.sym_base.as_pc) ss))) /\
  (!ss. state_inv ss /\ ss.sym_base.as_pc = LENGTH pfx ==>
    ?j j'. 0 < j /\
      (!a. srcSteps j ss = SymOK a ==>
        (a.sym_base.as_pc <= LENGTH pfx \/
         LENGTH pfx + LENGTH pat <= a.sym_base.as_pc) /\
        dstSteps j' ss = SymOK (sym_with_pc
          (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
            a.sym_base.as_pc) a)) /\
      (sym_terminal (srcSteps j ss) ==>
        sym_result_rel (srcSteps j ss) (dstSteps j' ss))) ==>
  !fuel ss. state_inv ss /\
    (ss.sym_base.as_pc <= LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc) /\
    sym_terminal (sym_run_own (pfx ++ pat ++ sfx) env own fuel ss) ==>
    ?fuel'. sym_result_rel (sym_run_own (pfx ++ pat ++ sfx) env own fuel ss)
      (sym_run_own (pfx ++ repl ++ sfx) env own fuel'
        (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
          ss.sym_base.as_pc) ss))
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`srcStep` |-> `sym_step_own (pfx ++ pat ++ sfx) env own`,
     `dstStep` |-> `sym_step_own (pfx ++ repl ++ sfx) env own`,
     `srcRun` |-> `sym_run_own (pfx ++ pat ++ sfx) env own`,
     `dstRun` |-> `sym_run_own (pfx ++ repl ++ sfx) env own`]
    splice_run_terminal_by_steps) >>
  mp_tac (Q.INST [`p` |-> `pfx ++ pat ++ sfx`] sym_run_own_splice_equations) >>
  mp_tac (Q.INST [`p` |-> `pfx ++ repl ++ sfx`] sym_run_own_splice_equations) >>
  strip_tac >> strip_tac >> asm_rewrite_tac[]
QED
