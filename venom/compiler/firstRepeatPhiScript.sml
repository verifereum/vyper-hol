Theory firstRepeatPhi
Ancestors
  firstRepeatCfg venomInst list

Definition fn_first_repeat_phis_non_degenerate_def:
  fn_first_repeat_phis_non_degenerate func <=>
    !bb inst.
      MEM bb func.fn_blocks /\ fn_first_repeat_label func bb.bb_label /\
      MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
      ?p v q w out.
        inst.inst_operands = [Label p; Var v; Label q; Var w] /\
        inst.inst_outputs = [out] /\ v <> w /\ v <> out /\ w <> out
End

Definition fn_phi_operand_defs_assign_or_phi_def:
  fn_phi_operand_defs_assign_or_phi (func : ir_function) <=>
   !phi v inst.
     MEM phi (fn_insts func) /\ phi.inst_opcode = PHI /\
     MEM (Var v) phi.inst_operands /\
     MEM inst (fn_insts func) /\ MEM v inst.inst_outputs ==>
     inst.inst_opcode = ASSIGN \/ inst.inst_opcode = PHI
End

Definition fn_nonassign_outputs_single_def_def:
  fn_nonassign_outputs_single_def fn <=>
    !bb inst v.
      MEM bb fn.fn_blocks /\
      MEM inst bb.bb_instructions /\
      inst.inst_opcode <> ASSIGN /\
      MEM v inst.inst_outputs ==>
      LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1
End
