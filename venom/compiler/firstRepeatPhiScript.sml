Theory firstRepeatPhi
Ancestors
  firstRepeatCfg venomFnInstsProofs venomInst list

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

Theorem fn_nonassign_outputs_single_def_filter:
  fn_nonassign_outputs_single_def func <=>
  !inst v. MEM inst (fn_insts func) /\ inst.inst_opcode <> ASSIGN /\
    MEM v inst.inst_outputs ==>
    FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]
Proof
  simp[fn_nonassign_outputs_single_def_def] >> eq_tac >> rpt strip_tac
  >- (`?bb. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions` by
        metis_tac[fn_insts_def, mem_fn_insts_blocks_rev] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts func)) <= 1` by
        metis_tac[] >>
      qabbrev_tac `writers = FILTER (\i. MEM v i.inst_outputs) (fn_insts func)` >>
      `MEM inst writers` by simp[Abbr `writers`, MEM_FILTER] >>
      `LENGTH writers <> 0` by (Cases_on `writers` >> fs[]) >>
      `LENGTH writers = 1` by decide_tac >>
      gvs[LENGTH_EQ_1]) >>
  `MEM inst (fn_insts func)` by
    metis_tac[MEM_fn_insts] >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst]` by metis_tac[] >>
  simp[]
QED
