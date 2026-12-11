Theory frameRelocationOpaque
Ancestors frameRelocationValues o1PassContract unitShapeDefs ptrDiscipline
  venomExecSemantics venomState venomInst list rich_list finite_map

Theorem o1_retpc_operand_use:
  o1_fn_shape C fn /\ MEM inst (fn_insts fn) /\
  retpc_var fn v /\ MEM (Var v) inst.inst_operands ==>
  retpc_use_ok inst v
Proof
  metis_tac[o1_fn_shape_def, fn_shape_ok_def, opaque_use_ok_retpc_use]
QED

Theorem disciplined_retpc_operand_use:
  o1_fn_shape C fn /\ fn_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  retpc_var fn v /\ MEM (Var v) inst.inst_operands ==>
  inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI \/
  (inst.inst_opcode = RET /\
   ?front. inst.inst_operands = front ++ [Var v] /\ ~MEM (Var v) front)
Proof
  strip_tac >> drule_all o1_retpc_operand_use >>
  simp[retpc_use_ok_def] >> strip_tac >> gvs[] >>
  `inst.inst_opcode <> SETFMP` by fs[] >>
  drule_all fn_ptr_ok_non_setfmp >> simp[]
