Theory o2DallocaShape
Ancestors
  copyPhiVarOrigin icfOutputsSingle unitShapeDefs venomInst list pred_set

Theorem dalloca_outputs_not_copy_phi_var[local]:
  origin <> DALLOCA /\ icf_outputs_single_def {DALLOCA} fn /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
  MEM v inst.inst_outputs ==>
  ~copy_phi_var origin fn v
Proof
  strip_tac >> strip_tac >>
  `inst.inst_opcode IN {DALLOCA}` by simp[] >>
  `!other. MEM other (fn_insts fn) /\ MEM v other.inst_outputs ==>
           other = inst` by metis_tac[icf_outputs_single_def_writer] >>
  drule copy_phi_var_has_writer >> strip_tac >> res_tac >> gvs[]
QED

Theorem dalloca_outputs_not_opaque:
  icf_outputs_single_def {DALLOCA} fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = DALLOCA /\ MEM v inst.inst_outputs ==>
  ~gas_var fn v /\ ~retpc_var fn v
Proof
  simp[gas_var_def, retpc_var_def] >> strip_tac >> conj_tac >>
  irule dalloca_outputs_not_copy_phi_var >> simp[] >> metis_tac[]
QED
