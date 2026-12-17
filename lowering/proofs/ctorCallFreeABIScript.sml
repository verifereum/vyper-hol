(* Public ABI builtin opcode boundaries. *)
Theory ctorCallFreeABI
Ancestors
  list pair compileEnv venomInst loweringShapeDefs emitHelper context
  abiEncoder builtinAbi exprLowering
  ctorCallFreeRules ctorCallFreeValues
  ctorCallFreeABIEncode ctorCallFreeABIDecode

val abi_preserve_tac =
  rpt (FIRST [CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      opcode_every_emit_inst_suffix, every_state_insts_return_suffix,
    every_state_insts_fresh_id_suffix, every_state_insts_fresh_var_suffix, every_state_insts_fresh_label_suffix,
        every_state_insts_new_block_suffix, outcomes_free_alloc_buffer_suffix,
    outcomes_free_copy_memory_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix,
    irule every_state_insts_ignore_bind_suffix, conj_tac, IF_CASES_TAC]);

Theorem outcomes_free_lower_abi_encode:
  P ALLOCA /\ P ADD /\ P MSTORE /\
  (!dst st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (encode dst st)))) /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (lower_abi_encode mid sz encode s)))
Proof
  strip_tac >> Cases_on `mid` >> simp[lower_abi_encode_def] >>
  rpt (FIRST [CHANGED_TAC abi_preserve_tac, first_assum irule])
QED

Theorem outcomes_free_lower_abi_decode:
  (!opc. MEM opc [ADD; MUL; LT; GT; EQ; AND; OR; NOT; ISZERO; SHR; SHL;
     SIGNEXTEND; ASSERT; MLOAD; MSTORE; MCOPY; ALLOCA; JMP; JNZ] ==> P opc) /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (lower_abi_decode src info lo hi sz s)))
Proof
  strip_tac >> simp[lower_abi_decode_def] >>
  `P MLOAD` by fs[] >>
  rpt (FIRST [CHANGED_TAC (simp[cj 1 (UNDISCH outcomes_free_abi_decode_suffix)]),
    CHANGED_TAC abi_preserve_tac])
QED

Theorem opcode_every_lower_abi_decode:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (lower_abi_decode data_op info min_sz max_sz out_sz st)))
  )
Proof
  rpt strip_tac >> irule outcomes_free_lower_abi_decode >> simp[DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem outcomes_free_store_abi_tuple:
  !args buf off s. P ADD /\ P MSTORE /\ P MCOPY /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_store_abi_tuple ce buf off args s)))
Proof
  Induct_on `args` >> rpt strip_tac >>
  simp[compile_store_abi_tuple_def, every_state_insts_return_suffix] >>
  rename1 `compile_store_abi_tuple _ _ _ (arg::_)` >> PairCases_on `arg` >>
  simp[compile_store_abi_tuple_def] >>
  rpt (FIRST [CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      opcode_every_emit_inst_suffix, outcomes_free_copy_memory_suffix]),
    gen_tac, strip_tac, irule every_state_insts_bind_suffix, irule every_state_insts_ignore_bind_suffix,
    conj_tac, IF_CASES_TAC, first_assum irule])
QED

Theorem opcode_every_store_abi_tuple:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  !vs cenv buf off st.
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_store_abi_tuple cenv buf off vs st)))
  )
Proof
  rpt strip_tac >> irule outcomes_free_store_abi_tuple >> simp[]
QED
