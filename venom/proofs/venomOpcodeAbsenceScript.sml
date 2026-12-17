Theory venomOpcodeAbsence
Ancestors
  venomInst list

Theorem insts_opcode_absence_from_origin:
  ~MEM op added /\
  EVERY (\i. i.inst_opcode <> op) input /\
  (!j. MEM j output ==>
       MEM j.inst_opcode added \/
       ?i. MEM i input /\ j.inst_opcode = i.inst_opcode) ==>
  EVERY (\j. j.inst_opcode <> op) output
Proof
  simp[EVERY_MEM] >> metis_tac[]
QED
