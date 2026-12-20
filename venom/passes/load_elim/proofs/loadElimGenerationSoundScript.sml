Theory loadElimGenerationSound
Ancestors
  loadElimKeyReadOperational loadElimKeyRead
  venomExecSemantics venomState venomMemProps venomMemDefs
  loadElimDefs finite_map words memLocDefs basePtrDefs vfmState

Theorem le_generating_load_state:
  MEM (inst.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata);
     (DLOAD,AddrSp_Data)] /\
  inst.inst_operands = [addr] /\ inst.inst_outputs = [out] /\
  eval_operand addr s = SOME w /\
  step_inst fuel ctx inst s = OK t ==>
  ?v. le_read_address space (w2n w) s = SOME v /\
      t = update_var out v s
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  simp[step_inst_base_opcode_eqs, exec_read1_def] >>
  strip_tac >> gvs[]
QED

Theorem le_read_address_update_var[simp]:
  le_read_address space a (update_var out value s) = le_read_address space a s
Proof
  Cases_on `space` >>
  simp[le_read_address_def, update_var_def, mload_def, sload_def, tload_def,
       read_memory_def, contract_storage_def, contract_transient_def]
QED

Theorem le_generating_store_state:
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
  inst.inst_operands = [addr;value] /\
  eval_operand addr s = SOME w /\
  step_inst fuel ctx inst s = OK t ==>
  t.vs_vars = s.vs_vars /\ t.vs_labels = s.vs_labels /\
  ?v. eval_operand value s = SOME v /\
      le_read_address space (w2n w) t = SOME v
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  simp[step_inst_base_opcode_eqs, exec_write2_def] >>
  gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  simp[mload_mstore_same, mstore_def, sstore_def, tstore_def,
       sload_def, tload_def, contract_storage_def, contract_transient_def,
       lookup_storage_def, update_storage_def, lookup_account_def,
       combinTheory.APPLY_UPDATE_THM]
QED
