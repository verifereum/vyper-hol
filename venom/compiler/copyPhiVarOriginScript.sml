Theory copyPhiVarOrigin
Ancestors
  unitShapeDefs venomInst list

Theorem copy_phi_var_has_writer:
  copy_phi_var origin fn v ==>
  ?inst. MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs /\
         (inst.inst_opcode = origin \/ inst.inst_opcode = ASSIGN \/
          inst.inst_opcode = PHI)
Proof
  simp[Once copy_phi_var_cases] >> metis_tac[]
QED
