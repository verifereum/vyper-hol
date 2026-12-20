Theory loweringCreateOpcodes
Ancestors
  symbolicSourceCompilerCreateFrame symbolicSourceCompilerFrame builtinCreate exprLowering compileEnv
  context venomInst ctorCallFreeRules ctorCallFreeValues ctorCallFreeStmtStorage
  ctorCallFreeABIEncode

Theorem opcode_frame[local]:
  symbolic_frame
    (\(_ : unit) s t. s = t /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix n s)) m <=>
  !s. EVERY (\i. P i.inst_opcode) (state_inst_suffix n s) ==>
      EVERY (\i. P i.inst_opcode) (state_inst_suffix n (SND (m s)))
Proof
  simp[symbolic_frame_def] >> metis_tac[]
QED

local
  val base4 = ``!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
     opc <> CREATE /\ opc <> CREATE2 /\
     (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM)
     ==> (P : opcode -> bool) opc``;
  val emit_rules = [opcode_every_emit_op_suffix, opcode_every_emit_inst_suffix,
    opcode_every_emit_void_suffix, every_state_insts_fresh_label_suffix,
    every_state_insts_new_block_suffix, every_state_insts_return_suffix,
    compile_alloc_dynamic_def,
    UNDISCH opcode_every_alloc_buffer, UNDISCH opcode_every_copy_memory_dynamic];
  fun emit_tac ths =
    simp[opcode_frame] >>
    rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
      ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
      gen_tac, CHANGED_TAC (simp (ASSUME base4 :: emit_rules @ ths))]);

in

Theorem opcode_frame_check_create_result[local]:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
    (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  P RETURNDATACOPY ==>
  symbolic_frame
    (\(_ : unit) s t. s = t /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix n s))
    (compile_check_create_result v rof)
Proof
  strip_tac >> Cases_on `rof` >> simp[compile_check_create_result_def] >> emit_tac []
QED

val check_create_result = SRULE [opcode_frame]
  (MP opcode_frame_check_create_result (CONJ (ASSUME base4) (ASSUME ``(P : opcode -> bool) RETURNDATACOPY``)));

Theorem opcode_every_create_proxy_buf:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
    (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix n st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix n (SND (compile_create_proxy_buf v st)))
Proof
  strip_tac >> simp[compile_create_proxy_buf_def] >> emit_tac []
QED

Theorem opcode_every_create_snapshot:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
    (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_create_snapshot cenv vv ty st)))
Proof
  strip_tac >> rewrite_tac[GSYM opcode_frame] >>
  irule symbolic_frame_create_snapshot_memory_ops >>
  simp[opcode_frame, opcode_every_emit_op_suffix, UNDISCH opcode_every_alloc_buffer,
    UNDISCH opcode_every_imm_copy_to_memory, UNDISCH opcode_every_copy_memory_dynamic,
    outcomes_free_slot_to_memory, DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem opcode_frame_create_builtins[local]:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
    (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  P CREATE /\ P CREATE2 /\ P RETURNDATACOPY /\
  R = (\(_ : unit) s t. s = t /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix n s)) ==>
  symbolic_frame R (compile_create_dispatch p len v salt rof) /\
  symbolic_frame R (compile_create_proxy_buf v) /\
  symbolic_frame R (compile_create_copy p v salt rof) /\
  symbolic_frame R (compile_create_blueprint_check lit p off) /\
  symbolic_frame R (compile_create_blueprint_append p v salt off len dst args_len rof)
Proof
  strip_tac >>
  rpt conj_tac >-
    (Cases_on `salt` >> simp[compile_create_dispatch_def] >>
     emit_tac [check_create_result]) >-
    (simp[opcode_frame, UNDISCH opcode_every_create_proxy_buf]) >-
    (Cases_on `salt` >> simp[compile_create_copy_def] >>
     emit_tac [check_create_result]) >-
    (Cases_on `lit` >> simp[compile_create_blueprint_check_def] >> emit_tac []) >>
  Cases_on `salt` >> Cases_on `args_len = Lit 0w` >>
  simp[compile_create_blueprint_append_def] >>
  emit_tac [check_create_result]
QED

val create_builtins = MP (Q.INST [`R` |-> `\(_ : unit) s t.
    s = t /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix n s)`]
    opcode_frame_create_builtins)
  (LIST_CONJ [ASSUME base4, ASSUME ``(P : opcode -> bool) CREATE``,
    ASSUME ``(P : opcode -> bool) CREATE2``, ASSUME ``(P : opcode -> bool) RETURNDATACOPY``,
    REFL (Term `\(_ : unit) s t.
      s = t /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix n s)`)]);

Theorem opcode_every_create_call:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2 /\
    (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  P CREATE /\ P CREATE2 /\ P RETURNDATACOPY /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix n st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix n (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix n st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix n (SND (compile_create_call cfn ce ck salted rof args st)))
Proof
  strip_tac >>
  rewrite_tac[GSYM opcode_frame] >>
  irule symbolic_frame_create_call >>
  map_every (assume_tac o GEN_ALL) (CONJUNCTS create_builtins) >>
  `!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
      opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\ opc <> RETURNDATACOPY /\
      (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==>
      P opc` by (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  rpt conj_tac >>
  TRY (rpt gen_tac >> first_assum MATCH_ACCEPT_TAC) >>
  all_tac >~ [`compile_create_blueprint_args _ _ _ _ _`] >-
    (rpt strip_tac >> irule symbolic_frame_create_blueprint_args_memory_ops >>
     simp[opcode_frame, opcode_every_emit_op_suffix, opcode_every_emit_inst_suffix,
       UNDISCH opcode_every_snapshot_vv, UNDISCH opcode_every_alloc_buffer,
       UNDISCH opcode_every_unwrap_value, UNDISCH outcomes_free_abi_encode_values_to_buf] >>
     metis_tac[]) >>
  all_tac >~ [`compile_raw_create _ _ _ _ _ _ _`] >-
    (rpt strip_tac >> irule symbolic_frame_raw_create_memory_ops >>
     rpt conj_tac >>
     all_tac >~ [`compile_create_snapshot _ _ _`] >-
       (simp[opcode_frame, UNDISCH opcode_every_create_snapshot]) >>
     all_tac >~ [`compile_create_ctor_args _ _ _`] >-
       (irule symbolic_frame_create_ctor_args >>
        fs[opcode_frame, UNDISCH opcode_every_snapshot_vv]) >>
     all_tac >~ [`compile_create_salt _ _ _`] >-
       (irule symbolic_frame_create_salt >>
        fs[opcode_frame, UNDISCH opcode_every_unwrap_value]) >>
     all_tac >~ [`lower_value _ _ _ _`] >-
       (irule symbolic_frame_lower_value >>
        fs[opcode_frame, UNDISCH opcode_every_unwrap_value]) >>
     fs[opcode_frame, opcode_every_emit_op_suffix, UNDISCH opcode_every_alloc_buffer,
          UNDISCH opcode_every_unwrap_value, UNDISCH opcode_every_copy_memory_dynamic,
          UNDISCH outcomes_free_abi_encode_values_to_buf] >> metis_tac[]) >>
  simp[opcode_frame, opcode_every_emit_inst_suffix, UNDISCH opcode_every_unwrap_value]
QED

end
