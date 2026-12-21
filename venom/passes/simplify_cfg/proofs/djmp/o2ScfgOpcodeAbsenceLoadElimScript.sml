Theory o2ScfgOpcodeAbsenceLoadElim
Ancestors
  loadElimRoundStructure loadElimDefs venomInst list pair

Theorem scfg_opcode_absence_load_elim:
  (excluded = MEMTOP \/ excluded = DJMP) /\
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode <> excluded)
    (fn_insts (FST (load_elim_function_supplied su fn)))
Proof
  strip_tac >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >>
  ntac 5 (irule load_elim_round_opcode_absence >> simp[]) >>
  gvs[]
QED
