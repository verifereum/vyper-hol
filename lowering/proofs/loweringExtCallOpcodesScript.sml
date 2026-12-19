Theory loweringExtCallOpcodes
Ancestors list pair exprLowering compileEnv context venomInst loweringShapeDefs
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeOps
  ctorCallFreeABIEncode ctorCallFreeABIDecode

Theorem opcode_every_extcall_store_values:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !vs ce buf off st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_extcall_store_values ce vs buf off st)))
Proof
  strip_tac >> Induct >> simp[compile_extcall_store_values_def,
    every_state_insts_return_suffix] >> rpt gen_tac >> PairCases_on `h` >>
  qid_spec_tac `st` >> simp[compile_extcall_store_values_def] >>
  rpt (FIRST [IF_CASES_TAC >> gvs[],
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[UNDISCH opcode_every_unwrap_value,
      UNDISCH opcode_every_store_bytestring, opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, every_state_insts_return_suffix])])
QED

Theorem opcode_every_extcodesize_check:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_extcodesize_check addr st)))
Proof
  strip_tac >> simp[compile_extcodesize_check_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >>
  simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix]
QED

Theorem opcode_every_return_value_decode:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_return_value_decode lo hi st)))
Proof
  strip_tac >> simp[compile_return_value_decode_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[UNDISCH opcode_every_select,
      opcode_every_emit_op_suffix, opcode_every_emit_void_suffix])])
QED

Theorem opcode_every_default_return_path:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_default_return_path ce rt dt
        buf result default_op addr skip lo hi info st)))
Proof
  strip_tac >> simp[compile_default_return_path_def] >>
  rpt (FIRST [IF_CASES_TAC >> gvs[],
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[UNDISCH opcode_every_store_memory,
      UNDISCH opcode_every_extcodesize_check,
      UNDISCH opcode_every_return_value_decode,
      UNDISCH opcode_every_abi_decode_opcode,
      opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix,
      every_state_insts_fresh_label_suffix, every_state_insts_new_block_suffix,
      every_state_insts_return_suffix])])
QED

Theorem opcode_every_abi_encode_values_to_buf:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_abi_encode_values_to_buf ce dst rows st)))
Proof
  rpt strip_tac >> irule outcomes_free_abi_encode_values_to_buf >> simp[] >>
  metis_tac[]
QED

Theorem opcode_every_external_call_kwargs:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ P RETURNDATACOPY ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_external_call_kwargs ce addr vs tys abisz mid retsz minret retmem static value gas skip
        has_default default_op rt dt dec_info st)))
Proof
  strip_tac >> simp[compile_external_call_kwargs_def] >>
  rpt (FIRST [IF_CASES_TAC >> gvs[],
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[UNDISCH opcode_every_alloc_buffer,
      UNDISCH opcode_every_abi_encode_values_to_buf,
      UNDISCH opcode_every_extcodesize_check,
      UNDISCH opcode_every_default_return_path,
      UNDISCH opcode_every_return_value_decode,
      UNDISCH opcode_every_abi_decode_opcode,
      opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix,
      every_state_insts_fresh_label_suffix, every_state_insts_new_block_suffix,
      every_state_insts_return_suffix])])
QED
