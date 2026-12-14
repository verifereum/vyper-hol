Theory asmSpliceSimulation
Ancestors
  asmSplice asmSymPc finalizerContract asmSymSem asmIR

Overload splice_steps_equations = ``\(p:asm_inst list) stepFn steps.
  (!ss. steps 0 ss = SymOK ss) /\
  (!j ss. steps (SUC j) ss =
    if ss.sym_base.as_pc >= LENGTH p then SymError "pc out of bounds"
    else case stepFn (EL ss.sym_base.as_pc p) ss of
      SymOK a => steps j a | r => r)``

Overload splice_run_equations = ``\(p:asm_inst list) stepFn runFn.
  (!ss. runFn 0 ss = SymError "out of fuel") /\
  (!j ss. runFn (SUC j) ss =
    if ss.sym_base.as_pc >= LENGTH p then SymError "pc out of bounds"
    else case stepFn (EL ss.sym_base.as_pc p) ss of
      SymOK a => runFn j a | r => r)``

Theorem splice_run_from_steps[local]:
  splice_steps_equations p stepFn steps /\ splice_run_equations p stepFn runFn ==>
  !fuel ss. runFn fuel ss =
    case steps fuel ss of SymOK _ => SymError "out of fuel" | r => r
Proof
  strip_tac >> Induct >> simp[] >> gen_tac >>
  Cases_on `ss.sym_base.as_pc >= LENGTH p` >> simp[] >>
  Cases_on `stepFn (EL ss.sym_base.as_pc p) ss` >> simp[]
QED

Theorem splice_steps_compose[local]:
  splice_steps_equations p stepFn steps ==>
  !m n ss. steps (m + n) ss =
    case steps m ss of SymOK a => steps n a | r => r
Proof
  strip_tac >> Induct >> simp[arithmeticTheory.ADD_CLAUSES] >>
  rpt gen_tac >>
  Cases_on `ss.sym_base.as_pc >= LENGTH p` >> simp[] >>
  Cases_on `stepFn (EL ss.sym_base.as_pc p) ss` >> simp[]
QED

Theorem splice_terminal_chunk[local]:
  splice_steps_equations p stepFn steps /\ sym_terminal (steps fuel ss) ==>
  (!a. steps j ss = SymOK a ==>
    j < fuel /\ steps fuel ss = steps (fuel - j) a) /\
  ((!a. steps j ss <> SymOK a) ==> steps fuel ss = steps j ss)
Proof
  strip_tac >> mp_tac splice_steps_compose >> asm_rewrite_tac[] >> strip_tac >>
  Cases_on `fuel <= j`
  >- (first_x_assum (qspecl_then [`fuel`, `j - fuel`, `ss`] mp_tac) >>
      simp[] >>
      Cases_on `steps fuel ss` >> gvs[sym_terminal_def]) >>
  first_x_assum (qspecl_then [`j`, `fuel - j`, `ss`] mp_tac) >>
  simp[] >> Cases_on `steps j ss` >> gvs[]
QED

Theorem splice_steps_invariant[local]:
  splice_steps_equations p stepFn srcSteps /\
  (!ss inst a. state_inv ss /\ MEM inst p /\
    stepFn inst ss = SymOK a ==> state_inv a) ==>
  !j ss a. state_inv ss /\ srcSteps j ss = SymOK a ==> state_inv a
Proof
  strip_tac >> Induct >> simp[] >> rpt gen_tac >>
  simp[AllCaseEqs()] >> strip_tac >> first_x_assum irule >>
  goal_assum (drule_at Any) >>
  qpat_x_assum `!ss inst a. _` irule >>
  goal_assum (drule_at Any) >> simp[listTheory.EL_MEM]
QED

Overload splice_step_simulation = ``\pfx pat repl sfx
    srcStep srcSteps dstStep dstSteps state_inv.
  asm_splice_ok pat repl /\
  splice_steps_equations (pfx ++ pat ++ sfx) srcStep srcSteps /\
  splice_steps_equations (pfx ++ repl ++ sfx) dstStep dstSteps /\
  (!ss inst a. state_inv ss /\ MEM inst (pfx ++ pat ++ sfx) /\
    srcStep inst ss = SymOK a ==>
    state_inv a) /\
  (!ss inst a. state_inv ss /\
    (ss.sym_base.as_pc < LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc) /\
    srcStep inst ss = SymOK a ==>
    (a.sym_base.as_pc <= LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= a.sym_base.as_pc) /\
    dstStep inst
      (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
        ss.sym_base.as_pc) ss) =
      SymOK (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
        a.sym_base.as_pc) a)) /\
  (!ss inst. state_inv ss /\
    sym_terminal (srcStep inst ss) ==>
    sym_result_rel (srcStep inst ss)
      (dstStep inst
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
        sym_result_rel (srcSteps j ss) (dstSteps j' ss)))``

Theorem splice_steps_terminal[local]:
  splice_step_simulation pfx pat repl sfx srcStep srcSteps dstStep dstSteps
    state_inv ==>
  !fuel ss. state_inv ss /\
    (ss.sym_base.as_pc <= LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc) /\
    sym_terminal (srcSteps fuel ss) ==>
    ?fuel'. sym_result_rel (srcSteps fuel ss)
      (dstSteps fuel'
        (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
          ss.sym_base.as_pc) ss))
Proof
  strip_tac >>
  `!j fuel ss. sym_terminal (srcSteps fuel ss) ==>
    (!a. srcSteps j ss = SymOK a ==> j < fuel /\
      srcSteps fuel ss = srcSteps (fuel - j) a) /\
    ((!a. srcSteps j ss <> SymOK a) ==> srcSteps fuel ss = srcSteps j ss)`
    by (rpt gen_tac >> strip_tac >>
        mp_tac (Q.INST [`p` |-> `pfx ++ pat ++ sfx`, `stepFn` |-> `srcStep`,
          `steps` |-> `srcSteps`] splice_terminal_chunk) >> asm_rewrite_tac[]) >>
  `!j ss a. state_inv ss /\ srcSteps j ss = SymOK a ==> state_inv a`
    by (mp_tac (Q.INST [`p` |-> `pfx ++ pat ++ sfx`, `stepFn` |-> `srcStep`]
          splice_steps_invariant) >> asm_rewrite_tac[]) >>
  `!m n ss. dstSteps (m + n) ss =
    case dstSteps m ss of SymOK a => dstSteps n a | r => r`
    by (mp_tac (Q.INST [`p` |-> `pfx ++ repl ++ sfx`, `stepFn` |-> `dstStep`,
          `steps` |-> `dstSteps`] splice_steps_compose) >> asm_rewrite_tac[]) >>
  completeInduct_on `fuel` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `ss.sym_base.as_pc = LENGTH pfx`
  >- suspend "window" >>
  (Q.SUBGOAL_THEN `ss.sym_base.as_pc < LENGTH pfx \/
    LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc` assume_tac
    >- decide_tac) >>
  `pat <> []` by fs[asm_splice_ok_def] >>
  Cases_on `fuel`
  >- (qpat_x_assum `sym_terminal (srcSteps 0 ss)` mp_tac >>
      simp[sym_terminal_def]) >>
  rename1 `sym_terminal (srcSteps (SUC remaining) ss)` >>
  `ss.sym_base.as_pc < LENGTH (pfx ++ pat ++ sfx)`
    by (Cases_on `ss.sym_base.as_pc >= LENGTH (pfx ++ pat ++ sfx)`
        >- (qpat_x_assum `sym_terminal (srcSteps _ ss)` mp_tac >>
            simp[sym_terminal_def]) >>
        decide_tac) >>
  drule_all splice_fetch >>
  disch_then (qspec_then `repl` strip_assume_tac) >>
  qabbrev_tac `inst = EL ss.sym_base.as_pc (pfx ++ pat ++ sfx)` >>
  qabbrev_tac `dst = sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat)
    (LENGTH repl) ss.sym_base.as_pc) ss` >>
  `dst.sym_base.as_pc = splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
    ss.sym_base.as_pc` by simp[Abbr `dst`, sym_with_pc_def] >>
  `srcSteps (SUC remaining) ss =
    case srcStep inst ss of SymOK a => srcSteps remaining a | r => r`
    by gs[listTheory.LENGTH_APPEND, arithmeticTheory.NOT_LESS_EQUAL, Abbr `inst`] >>
  `!j. dstSteps (SUC j) dst =
    case dstStep inst dst of SymOK a => dstSteps j a | r => r`
    by gs[listTheory.LENGTH_APPEND, arithmeticTheory.NOT_LESS_EQUAL] >>
  qpat_x_assum `!j ss. srcSteps (SUC j) ss = _` kall_tac >>
  qpat_x_assum `!j ss. dstSteps (SUC j) ss = _` kall_tac >>
  Cases_on `?a. srcStep inst ss = SymOK a`
  >- suspend "outside_ok" >>
  suspend "outside_terminal"
QED

Resume splice_steps_terminal[window]:
  `sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
     ss.sym_base.as_pc) ss = ss`
    by (simp[splice_pc_def] >>
        qpat_x_assum `ss.sym_base.as_pc = LENGTH pfx`
          (fn th => rewrite_tac[GSYM th]) >> simp[sym_with_pc_def]) >>
  simp[] >>
  qpat_x_assum `!ss. state_inv ss /\ ss.sym_base.as_pc = LENGTH pfx ==> _`
    (qspec_then `ss` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `j` (qx_choose_then `j'` strip_assume_tac)) >>
  qpat_x_assum `!j fuel ss. sym_terminal _ ==> _`
    (qspecl_then [`j`, `fuel`, `ss`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `?a. srcSteps j ss = SymOK a`
  >- suspend "window_ok" >>
  qexists_tac `j'` >> metis_tac[]
QED

Resume splice_steps_terminal[window_ok]:
  qpat_x_assum `?a. _` (qx_choose_then `a` assume_tac) >>
  `j < fuel /\ srcSteps fuel ss = srcSteps (fuel - j) a` by metis_tac[] >>
  `dstSteps j' ss = SymOK (sym_with_pc
    (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl) a.sym_base.as_pc) a)`
    by metis_tac[] >>
  `state_inv a` by metis_tac[] >>
  qpat_x_assum `!m. m < fuel ==> _` (qspec_then `fuel - j` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qspec_then `a` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choose_then `f` assume_tac) >> qexists_tac `j' + f` >>
  simp[]
QED

Resume splice_steps_terminal[outside_ok]:
  qpat_x_assum `?a. _` (qx_choose_then `a` assume_tac) >>
  qpat_assum `!ss inst a. state_inv ss /\ (_ \/ _) /\ _ ==> _`
    (qspecl_then [`ss`, `inst`, `a`] mp_tac) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `state_inv a`
    by (qpat_x_assum `!ss inst a. state_inv ss /\ MEM inst _ /\ _ ==> _` irule >>
        goal_assum (drule_at Any) >> simp[Abbr `inst`, listTheory.EL_MEM]) >>
  qpat_x_assum `!m. m < SUC remaining ==> _` (qspec_then `remaining` mp_tac) >>
  simp[] >> disch_then (qspec_then `a` mp_tac) >>
  impl_tac
  >- (qpat_x_assum `sym_terminal (srcSteps (SUC remaining) ss)` mp_tac >>
      simp[]) >>
  disch_then (qx_choose_then `f` assume_tac) >> qexists_tac `SUC f` >>
  simp[]
QED

Resume splice_steps_terminal[outside_terminal]:
  `srcSteps (SUC remaining) ss = srcStep inst ss`
    by (Cases_on `srcStep inst ss` >> gvs[]) >>
  qpat_x_assum `!ss inst. state_inv ss /\ sym_terminal _ ==> _`
    (qspecl_then [`ss`, `inst`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `sym_result_rel (srcStep inst ss) (dstStep inst dst)`
    by simp[Abbr `dst`] >>
  `sym_terminal (dstStep inst dst)` by metis_tac[sym_result_rel_terminal] >>
  `dstSteps (SUC 0) dst = dstStep inst dst` by
    (Cases_on `dstStep inst dst` >> simp[] >>
     qpat_x_assum `sym_terminal (dstStep inst dst)` mp_tac >>
     simp[sym_terminal_def]) >>
  qexists_tac `SUC 0` >> simp[]
QED

Finalise splice_steps_terminal

Theorem splice_run_terminal_by_steps:
  splice_step_simulation pfx pat repl sfx srcStep srcSteps dstStep dstSteps
    state_inv /\
  splice_run_equations (pfx ++ pat ++ sfx) srcStep srcRun /\
  splice_run_equations (pfx ++ repl ++ sfx) dstStep dstRun ==>
  !fuel ss. state_inv ss /\
    (ss.sym_base.as_pc <= LENGTH pfx \/
     LENGTH pfx + LENGTH pat <= ss.sym_base.as_pc) /\
    sym_terminal (srcRun fuel ss) ==>
    ?fuel'. sym_result_rel (srcRun fuel ss)
      (dstRun fuel'
        (sym_with_pc (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl)
          ss.sym_base.as_pc) ss))
Proof
  strip_tac >>
  `!fuel ss. srcRun fuel ss =
    case srcSteps fuel ss of SymOK _ => SymError "out of fuel" | r => r`
    by (mp_tac (Q.INST [`p` |-> `pfx ++ pat ++ sfx`, `stepFn` |-> `srcStep`,
          `steps` |-> `srcSteps`, `runFn` |-> `srcRun`] splice_run_from_steps) >>
        asm_rewrite_tac[]) >>
  `!fuel ss. dstRun fuel ss =
    case dstSteps fuel ss of SymOK _ => SymError "out of fuel" | r => r`
    by (mp_tac (Q.INST [`p` |-> `pfx ++ repl ++ sfx`, `stepFn` |-> `dstStep`,
          `steps` |-> `dstSteps`, `runFn` |-> `dstRun`] splice_run_from_steps) >>
        asm_rewrite_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `srcRun fuel ss = srcSteps fuel ss /\ sym_terminal (srcSteps fuel ss)`
    by (qpat_x_assum `sym_terminal (srcRun fuel ss)` mp_tac >>
        Cases_on `srcSteps fuel ss` >> simp[sym_terminal_def]) >>
  qpat_x_assum `!fuel ss. srcRun fuel ss = _` kall_tac >>
  mp_tac splice_steps_terminal >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`fuel`, `ss`] mp_tac) >> simp[] >> strip_tac >>
  drule sym_result_rel_terminal >> strip_tac >>
  qabbrev_tac `dst = sym_with_pc
    (splice_pc (LENGTH pfx) (LENGTH pat) (LENGTH repl) ss.sym_base.as_pc) ss` >>
  qexists_tac `fuel'` >>
  qpat_x_assum `sym_terminal (dstSteps fuel' dst)` mp_tac >>
  Cases_on `dstSteps fuel' dst` >> simp[sym_terminal_def]
QED

Theorem asm_splice_window_refines_by_steps:
  splice_step_simulation pfx pat repl sfx srcStep srcSteps dstStep dstSteps
    state_inv /\
  splice_run_equations (pfx ++ pat ++ sfx) srcStep srcRun /\
  splice_run_equations (pfx ++ repl ++ sfx) dstStep dstRun /\
  state_inv (sym_init s) /\ sym_terminal (srcRun fuel (sym_init s)) ==>
  ?fuel'. sym_result_rel (srcRun fuel (sym_init s)) (dstRun fuel' (sym_init s))
Proof
  strip_tac >>
  mp_tac splice_run_terminal_by_steps >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`fuel`, `sym_init s`] mp_tac) >>
  simp[sym_init_def, splice_pc_def, sym_with_pc_def]
QED
