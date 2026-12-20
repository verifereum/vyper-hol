Theory codegenO2Vars
Ancestors
  stackPlanTypes venomInst venomState words list

(* The variables holding label l's address plus a delta, at O2: an OFFSET's
   output (z: its delta is 0w), an ADD of label l and a non-label operand in
   either order, an ADD of a zero-delta pointer and another operand, and
   ASSIGN copies.  Unlike code_end_var there is no PHI case. *)
Inductive data_ptr_var:
[~offset:]
  (!fn inst d l x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = OFFSET /\
    inst.inst_operands = [Lit d; Label l] /\ MEM x inst.inst_outputs ==>
    data_ptr_var fn l (d = 0w) x)
[~add_label:]
  (!fn inst op l x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
    (inst.inst_operands = [Label l; op] \/ inst.inst_operands = [op; Label l]) /\
    ~is_label_operand op /\ MEM x inst.inst_outputs ==>
    data_ptr_var fn l F x)
[~add_base:]
  (!fn inst op l y x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
    (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
    data_ptr_var fn l T y /\ MEM x inst.inst_outputs ==>
    data_ptr_var fn l F x)
[~assign:]
  (!fn inst l z y x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ASSIGN /\
    inst.inst_operands = [Var y] /\ MEM x inst.inst_outputs /\
    data_ptr_var fn l z y ==> data_ptr_var fn l z x)
End
