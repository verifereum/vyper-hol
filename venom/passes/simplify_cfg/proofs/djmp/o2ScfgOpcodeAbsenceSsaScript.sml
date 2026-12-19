Theory o2ScfgOpcodeAbsenceSsa
Ancestors
  o1MakeSsaFormats venomInst ctxLookupAgreeHelpers list

Theorem scfg_opcode_absence_make_ssa:
  (op = MEMTOP \/ op = DJMP) /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) /\
  make_ssa_current_fn s f = (g,s') ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts g)
Proof
  mp_tac (Q.INST [`fn` |-> `f`, `fn'` |-> `g`, `P` |-> `\lbl opc. opc <> op`]
    make_ssa_current_fn_opcodes) >>
  simp[fn_insts_def, fn_insts_EVERY_block] >> rw[] >> res_tac
QED
