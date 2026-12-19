Theory o2DallocaShape
Ancestors
  copyPhiVarOrigin icfOutputsSingle unitShapeDefs venomInst list pred_set

Theorem dalloca_output_not_opaque:
  icf_outputs_single_def {DALLOCA} fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
  MEM v inst.inst_outputs ==>
  ~gas_var fn v /\ ~retpc_var fn v
Proof
  strip_tac >>
  `inst.inst_opcode IN {DALLOCA}` by simp[] >>
  `!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = inst` by
    metis_tac[icf_outputs_single_def_writer] >>
  simp[gas_var_def, retpc_var_def] >> conj_tac >> strip_tac >>
  drule copy_phi_var_has_writer >> strip_tac >> res_tac >> fs[]
QED
