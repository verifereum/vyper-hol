Theory loweringCallArgsOpcodes
Ancestors list pair exprLowering compileEnv context venomInst loweringShapeDefs
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeCallbacks

Theorem opcode_every_stage_intcall_args:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !cfn ce es flags tys.
  (!e ty st. MEM e es ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stage_intcall_args cfn ce es flags tys st)))
Proof
  strip_tac >> ho_match_mp_tac compile_stage_intcall_args_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[compile_stage_intcall_args_def] >>
  rpt (FIRST [
    disch_then (CONJUNCTS_THEN assume_tac),
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac,
    CHANGED_TAC (simp[compile_stage_intcall_args_def,
      UNDISCH opcode_every_unwrap_value, UNDISCH opcode_every_alloc_buffer,
      UNDISCH opcode_every_store_bytestring, UNDISCH opcode_every_store_memory,
      opcode_every_emit_void_suffix, every_state_insts_return_suffix]),
    CASE_TAC >> simp[compile_stage_intcall_args_def] >> qid_spec_tac `st`,
    disch_tac])
QED

Theorem opcode_every_store_multi_results:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !ops buf off st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (store_multi_results buf ops off st)))
Proof
  strip_tac >> Induct >> simp[store_multi_results_def,
    every_state_insts_return_suffix] >> rpt gen_tac >> qid_spec_tac `st` >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix])])
QED

Theorem opcode_every_ext_call_args_with_snapshot:
  (!copy vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_snapshot_vv ce copy vv st)))) ==>
  !es tys cfn kws.
  (!e ty st. MEM e es ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ext_call_args cfn ce kws tys es st)))
Proof
  strip_tac >> Induct >> simp[compile_ext_call_args_def,
    every_state_insts_return_suffix] >> rpt gen_tac >> strip_tac >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >> Cases_on `tys` >>
  simp[compile_ext_call_args_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[every_state_insts_return_suffix])])
QED

Theorem opcode_every_ext_call_args:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !es tys cfn ce kws.
  (!e ty st. MEM e es ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ext_call_args cfn ce kws tys es st)))
Proof
  rpt strip_tac >> irule opcode_every_ext_call_args_with_snapshot >>
  simp[UNDISCH opcode_every_snapshot_vv]
QED

Theorem outcomes_free_abi_encode_args:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> CALL /\ opc <> STATICCALL /\
         opc <> DELEGATECALL /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  (!e ty st. MEM e es ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_abi_encode_args cfn ce es st)))
Proof
  simp[compile_abi_encode_args_def] >> strip_tac >>
  irule opcode_every_ext_call_args_with_snapshot >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  irule outcomes_free_snapshot >>
  simp[SRULE [DISJ_IMP_THM, FORALL_AND_THM] outcomes_free_unwrap_value,
       SRULE [DISJ_IMP_THM, FORALL_AND_THM] outcomes_free_store_memory,
       outcomes_free_alloc_buffer_suffix]
QED

Theorem opcode_every_ext_call_kwarg:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  (!ty st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ext_call_kwarg cfn ce rt k e st)))
Proof
  strip_tac >> simp[compile_ext_call_kwarg_def] >> IF_CASES_TAC >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_lower_value >> conj_tac,
    gen_tac, CHANGED_TAC (simp[UNDISCH opcode_every_materialize_vv,
      UNDISCH opcode_every_unwrap_value, every_state_insts_return_suffix])])
QED

Theorem opcode_every_ext_call_kwargs:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !es ks cfn ce rt.
  (!e ty st. MEM e es ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_ext_call_kwargs cfn ce rt ks es st)))
Proof
  strip_tac >> Induct >> simp[compile_ext_call_kwargs_def,
    every_state_insts_return_suffix] >> rpt gen_tac >> strip_tac >>
  fs[DISJ_IMP_THM, FORALL_AND_THM] >> Cases_on `ks` >>
  simp[compile_ext_call_kwargs_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[UNDISCH opcode_every_ext_call_kwarg,
      every_state_insts_return_suffix]),
    pairarg_tac >> gvs[] >> qid_spec_tac `st`]) >>
  rpt strip_tac >> irule opcode_every_ext_call_kwarg >>
  rpt conj_tac >> TRY (qexists_tac `allow_params`) >>
  first_assum ACCEPT_TAC
QED
