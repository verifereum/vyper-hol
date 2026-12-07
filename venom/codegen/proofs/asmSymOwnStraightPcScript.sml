Theory asmSymOwnStraightPc
Ancestors
  asmSymPcOwn asmSpliceOwn asmSymSem asmSem arithmetic list

Theorem own_straight_steps_pc:
  !n u a.
    (!i. i < n ==>
      EL (u.sym_base.as_pc + i) p <> AsmOp "JUMP" /\
      EL (u.sym_base.as_pc + i) p <> AsmOp "JUMPI") /\
    sym_steps_own p env own n u = SymOK a ==>
    a.sym_base.as_pc = u.sym_base.as_pc + n
Proof
  Induct >- simp[sym_steps_own_def] >>
  rpt gen_tac >> strip_tac >>
  `u.sym_base.as_pc < LENGTH p` by
    (Cases_on `u.sym_base.as_pc < LENGTH p` >> fs[sym_steps_own_def]) >>
  qpat_x_assum `sym_steps_own _ _ _ (SUC _) _ = _` mp_tac >>
  simp[sym_steps_own_def] >>
  Cases_on `sym_step_own p env own (EL u.sym_base.as_pc p) u` >> simp[] >>
  strip_tac >> rename1 `sym_step_own _ _ _ _ _ = SymOK v` >>
  qpat_assum `!i. i < SUC n ==> _` (qspec_then `0` mp_tac) >>
  rewrite_tac[ADD_CLAUSES, prim_recTheory.LESS_0] >> strip_tac >>
  drule_all sym_step_own_pc_next >> strip_tac >>
  `!i. i < n ==> EL (v.sym_base.as_pc + i) p <> AsmOp "JUMP" /\
                  EL (v.sym_base.as_pc + i) p <> AsmOp "JUMPI"` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!i. i < SUC n ==> _` (qspec_then `SUC i` mp_tac) >>
     `v.sym_base.as_pc + i = u.sym_base.as_pc + SUC i` by decide_tac >>
     qpat_x_assum `v.sym_base.as_pc + i = _` (fn th => pure_rewrite_tac[th]) >>
     simp[]) >>
  first_x_assum drule_all >> simp[ADD_CLAUSES]
QED
