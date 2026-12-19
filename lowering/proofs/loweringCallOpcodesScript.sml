Theory loweringCallOpcodes
Ancestors list pair vyperAST exprLowering compileEnv context venomInst
  loweringShapeDefs loweringShapeProps exprCallbackContracts supportedExprTraverse
  exprValueWrapperStateProps
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeCallbacks
  loweringCallArgsOpcodes loweringExtCallOpcodes loweringCreateOpcodes builtinSystem ctorCallFreeOps

Theorem opcode_every_intcall:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ P INVOKE /\
  (!e ty st. MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH args)) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn (cenv_without_defaults ce (nsid_to_string id)) ty e st)))) /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty (IntCall abstract id) args d st)))
Proof
  strip_tac >>
  qabbrev_tac `info = ce.ce_func_info (nsid_to_string id)` >>
  PairCases_on `info` >>
  qpat_x_assum `Abbrev _`
    (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!ops n st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (emit_multi_op INVOKE ops n st)))` by
    simp[every_state_insts_emit_multi_op_suffix, mk_inst_def] >>
  simp[compile_call_def] >> rpt strip_tac >>
  rpt (FIRST [pairarg_tac >> gvs[], IF_CASES_TAC >> gvs[], CASE_TAC >> gvs[]]) >>
  metis_tac[UNDISCH opcode_every_alloc_buffer,
    UNDISCH opcode_every_stage_intcall_args,
    UNDISCH opcode_every_store_multi_results,
    opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, SND]
QED

Theorem opcode_every_extcall:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ P RETURNDATACOPY /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty
        (ExtCall static skip (name,tys,ret) kws) args d st)))
Proof
  strip_tac >> Cases_on `args`
  >- (simp[compile_call_def] >> rpt strip_tac >> pairarg_tac >> gvs[] >>
      `P INVALID` by simp[] >> metis_tac[opcode_every_emit_inst_suffix, SND]) >>
  rename1 `h::t` >>
  `!e ety. MEM e (h::t) ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (lower_value cfn ce ety e st)))` by
    (rpt gen_tac >> strip_tac >> ho_match_mp_tac every_state_insts_lower_value >>
     simp[UNDISCH opcode_every_unwrap_value]) >>
  `!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND
      (compile_ext_call_args cfn ce (DROP (LENGTH tys) t)
        (MAP (lowered_value_type ce) (TAKE (LENGTH tys) t))
        (TAKE (LENGTH tys) t) st)))` by
    (ho_match_mp_tac (Q.SPECL [`TAKE (LENGTH tys) t`,
       `MAP (lowered_value_type ce) (TAKE (LENGTH tys) t)`, `cfn`, `ce`,
       `DROP (LENGTH tys) t`] (UNDISCH opcode_every_ext_call_args)) >>
     rpt strip_tac >>
     first_x_assum irule >> metis_tac[rich_listTheory.MEM_TAKE, MEM]) >>
  `!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND
      (compile_ext_call_kwargs cfn ce ret kws (DROP (LENGTH tys) t) st)))` by
    (ho_match_mp_tac (Q.SPECL [`DROP (LENGTH tys) t`, `kws`, `cfn`, `ce`, `ret`]
       (UNDISCH opcode_every_ext_call_kwargs)) >> rpt strip_tac >>
     first_x_assum irule >> metis_tac[rich_listTheory.MEM_DROP_IMP, MEM]) >>
  simp[compile_call_def] >> rpt strip_tac >>
  Cases_on `lower_value cfn ce (BaseT AddressT) h st` >>
  rename1 `_ = (addr,st1)` >> simp[] >>
  Cases_on `compile_ext_call_args cfn ce (DROP (LENGTH tys) t)
    (MAP (lowered_value_type ce) (TAKE (LENGTH tys) t)) (TAKE (LENGTH tys) t) st1` >>
  rename1 `_ = (vals,st2)` >> simp[] >>
  qabbrev_tac `parsed = compile_ext_call_kwargs cfn ce ret kws (DROP (LENGTH tys) t) st2` >>
  PairCases_on `parsed` >>
  qpat_x_assum `Abbrev _`
    (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  gvs[] >>
  rename1 `compile_ext_call_kwargs _ _ _ _ _ st2 =
    ((value_opt,gas_opt,default_opt),st3)` >>
  `EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st1)` by
    (qpat_assum `!e ety. _ ==> !st. _ ==> EVERY _ (state_inst_suffix _ (SND (lower_value _ _ _ _ _)))`
       (qspecl_then [`h`,`BaseT AddressT`]
          (qspec_then `st` mp_tac o SIMP_RULE bool_ss [])) >>
     asm_rewrite_tac[SND]) >>
  `EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st2)` by
    (qpat_assum `compile_ext_call_args _ _ _ _ _ st1 = (vals,st2)` (fn eq =>
       qpat_assum `!st. EVERY _ _ ==> EVERY _ (state_inst_suffix _ (SND (compile_ext_call_args _ _ _ _ _ _)))`
         (qspec_then `st1` (mp_tac o PURE_REWRITE_RULE [eq,SND]))) >>
     asm_rewrite_tac[]) >>
  `EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st3)` by
    (qpat_assum `compile_ext_call_kwargs _ _ _ _ _ st2 = ((_,_,_),st3)` (fn eq =>
       qpat_assum `!st. EVERY _ _ ==> EVERY _ (state_inst_suffix _ (SND (compile_ext_call_kwargs _ _ _ _ _ _)))`
         (qspec_then `st2` (mp_tac o PURE_REWRITE_RULE [eq,SND]))) >>
     asm_rewrite_tac[]) >>
  `P GAS` by simp[] >>
  Cases_on `gas_opt` >> Cases_on `default_opt` >> simp[] >>
  rpt (FIRST [pairarg_tac >> gvs[], IF_CASES_TAC >> gvs[], CASE_TAC >> gvs[]]) >>
  qpat_assum `compile_external_call_kwargs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (SUBST1_TAC o SYM o REWRITE_RULE [SND] o Q.AP_TERM `SND`) >>
  irule opcode_every_external_call_kwargs >>
  rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
    qexists_tac `allow_params` >> first_assum ACCEPT_TAC,
    qpat_assum `emit_op GAS [] st3 = _` (fn eq =>
      mp_tac (PURE_REWRITE_RULE [eq,SND] (Q.INST [`P` |-> `P`,
        `prefix_len` |-> `prefix_len`, `opc` |-> `GAS`, `ops` |-> `[]`, `st` |-> `st3`]
        opcode_every_emit_op_suffix)) >> simp[])]
QED

Theorem opcode_every_send:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty (Send gas) args d st)))
Proof
  strip_tac >>
  `!e ety. MEM e (args) ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (lower_value cfn ce ety e st)))` by
    (rpt gen_tac >> strip_tac >> ho_match_mp_tac every_state_insts_lower_value >>
     simp[UNDISCH opcode_every_unwrap_value]) >>
  `!addr value gas st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_send addr value gas st)))` by
    (rpt gen_tac >> simp[compile_send_def, comp_bind_def] >> strip_tac >>
     rpt (pairarg_tac >> gvs[]) >>
     `P CALL /\ P ASSERT` by simp[] >>
     metis_tac[UNDISCH opcode_every_alloc_buffer, opcode_every_emit_op_suffix,
               opcode_every_emit_void_suffix, SND]) >>
  simp[compile_call_def] >> rpt strip_tac >>
  rpt (FIRST [pairarg_tac >> gvs[], IF_CASES_TAC >> gvs[],
    BasicProvers.FULL_CASE_TAC >> gvs[]]) >>
  `P INVALID` by simp[] >>
  metis_tac[opcode_every_emit_inst_suffix, SND]
QED

Theorem opcode_every_raw_revert_data[local]:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_raw_revert data st)))
Proof
  strip_tac >> simp[compile_raw_revert_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_inst_suffix])])
QED

Theorem opcode_every_raw_revert:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty RawRevert args d st)))
Proof
  strip_tac >>
  `!e ety. MEM e (args) ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (lower_value cfn ce ety e st)))` by
    (rpt gen_tac >> strip_tac >> ho_match_mp_tac every_state_insts_lower_value >>
     simp[UNDISCH opcode_every_unwrap_value]) >>
  simp[compile_call_def] >> rpt strip_tac >>
  rpt (FIRST [pairarg_tac >> gvs[], BasicProvers.FULL_CASE_TAC >> gvs[]]) >>
  `P INVALID` by simp[] >>
  metis_tac[UNDISCH opcode_every_raw_revert_data, opcode_every_emit_inst_suffix, SND]

QED

Theorem opcode_every_raw_log:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  (!e ty st. MEM e (args ++ FLAT (MAP raw_log_topic_exprs args)) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty RawLog args d st)))
Proof
  strip_tac >>
  `!e ety. MEM e (args ++ FLAT (MAP raw_log_topic_exprs args)) ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (lower_value cfn ce ety e st)))` by
    (rpt gen_tac >> strip_tac >> ho_match_mp_tac every_state_insts_lower_value >>
     simp[UNDISCH opcode_every_unwrap_value]) >>
  `!topic_expr. MEM topic_expr args ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND
      (compile_multi_exprs cfn ce (raw_log_topic_exprs topic_expr) st)))` by
    (rpt gen_tac >> strip_tac >>
     ho_match_mp_tac (Q.SPECL [`raw_log_topic_exprs topic_expr`, `cfn`, `ce`]
       (MATCH_MP (UNDISCH opcode_every_multi_exprs)
         (Q.GENL [`ce`, `vv`, `st`] (UNDISCH opcode_every_unwrap_value)))) >>
     rpt strip_tac >> first_x_assum irule >>
     simp[MEM_APPEND, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  simp[compile_call_def] >> rpt strip_tac >>
  rpt (FIRST [pairarg_tac >> gvs[], IF_CASES_TAC >> gvs[],
    BasicProvers.FULL_CASE_TAC >> gvs[]]) >>
  `P INVALID /\ P MLOAD /\ P ADD /\ P MSTORE /\ P LOG` by simp[] >>
  metis_tac[UNDISCH opcode_every_alloc_buffer,
    opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix, SND]

QED

Theorem opcode_every_raw_call_outbuf:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_raw_call_outbuf n st)))
Proof
  strip_tac >> simp[compile_raw_call_outbuf_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    IF_CASES_TAC, gen_tac,
    CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
                      UNDISCH opcode_every_alloc_buffer])])
QED

Theorem opcode_every_raw_call_finish:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ P RETURNDATACOPY ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_raw_call_finish to data len gas value ct
                           n rof out out_ptr st)))
Proof
  strip_tac >> Cases_on `ct` >> Cases_on `rof` >>
  Cases_on `n > 0` >> simp[compile_raw_call_finish_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac, gen_tac,
    CHANGED_TAC (simp[every_state_insts_return_suffix, every_state_insts_fresh_label_suffix,
      every_state_insts_new_block_suffix, opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      opcode_every_emit_inst_suffix, UNDISCH opcode_every_alloc_buffer,
      outcomes_free_compile_select_suffix])])
QED

Theorem opcode_every_msg_data_to_memory:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_msg_data_to_memory st)))
Proof
  strip_tac >> simp[compile_msg_data_to_memory_def, compile_alloc_dynamic_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac, gen_tac,
    CHANGED_TAC (simp[every_state_insts_return_suffix, opcode_every_emit_op_suffix,
                      opcode_every_emit_void_suffix])])
QED

Theorem snd_same_state[local]:
  SND (if b then (x,s) else (y,s)) = s
Proof
  Cases_on `b` >> simp[]
QED

Theorem opcode_every_default_gas:
  P GAS /\ EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (case gas of NONE => emit_op GAS [] st | SOME g => (g,st))))
Proof
  Cases_on `gas` >> simp[opcode_every_emit_op_suffix]
QED

Theorem opcode_every_raw_call[local]:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ P RETURNDATACOPY /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty
        (if with_calldata then RawCallCalldataTarget flags else RawCallTarget flags)
        args d st)))
Proof
  strip_tac >>
  `!e ety. MEM e args ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (lower_value cfn ce ety e st)))` by
    (rpt gen_tac >> strip_tac >> ho_match_mp_tac every_state_insts_lower_value >>
     simp[UNDISCH opcode_every_unwrap_value]) >>
  `!kw st. (!e. MEM e kw ==> MEM e args) ==>
      EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
      EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND
        (compile_ext_call_kwargs cfn ce NoneT flags.rcf_kws kw st)))` by
    (rpt gen_tac >> strip_tac >>
     qspecl_then [`kw`, `flags.rcf_kws`, `cfn`, `ce`, `NoneT`]
       mp_tac (UNDISCH opcode_every_ext_call_kwargs) >>
     (impl_tac >- metis_tac[]) >> simp[]) >>
  Cases_on `with_calldata` >> Cases_on `args` >> TRY (Cases_on `t`) >>
  simp[compile_call_def, snd_same_state] >> rpt strip_tac >>
  rpt (pairarg_tac >> gvs[snd_same_state]) >>
  `P INVALID /\ P GAS /\ P MLOAD /\ P ADD` by simp[] >>
  rpt (qpat_x_assum `_ = (_,_)`
    (SUBST1_TAC o SYM o PURE_REWRITE_RULE [pairTheory.SND] o Q.AP_TERM `SND`)) >>
  qpat_assum `!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
      opc <> CREATE /\ opc <> CREATE2 /\
      (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc`
    (fn base => rpt (FIRST
      [irule (MP (CONV_RULE (REWR_CONV (GSYM AND_IMP_INTRO)) opcode_every_raw_call_finish) base),
       irule (MP opcode_every_raw_call_outbuf base),
       irule (MP opcode_every_msg_data_to_memory base),
              irule opcode_every_default_gas,
              irule opcode_every_emit_inst_suffix, irule opcode_every_emit_op_suffix,
              qpat_assum `!kw st'. _ ==> _ ==> EVERY _
                (state_inst_suffix prefix_len (SND (compile_ext_call_kwargs _ _ _ _ kw st')))` irule,
              qpat_assum `!e ety. _ ==> !st'. _ ==> EVERY _
                (state_inst_suffix prefix_len (SND (lower_value _ _ ety e st')))` irule] >> simp[]))
QED

Theorem opcode_every_selfdestruct[local]:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  (!e ty st. MEM e args ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty SelfDestructTarget args d st)))
Proof
  strip_tac >>
  `!e ety. MEM e args ==> !st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (lower_value cfn ce ety e st)))` by
    (rpt gen_tac >> strip_tac >> ho_match_mp_tac every_state_insts_lower_value >>
     simp[UNDISCH opcode_every_unwrap_value]) >>
  simp[compile_call_def, compile_selfdestruct_def] >> rpt strip_tac >>
  rpt (FIRST [pairarg_tac >> gvs[], BasicProvers.FULL_CASE_TAC >> gvs[]]) >>
  `P INVALID /\ P SELFDESTRUCT` by simp[] >>
  metis_tac[SND, opcode_every_emit_inst_suffix, opcode_every_emit_void_suffix, MEM]
QED

Theorem opcode_every_call:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  P INVOKE /\ P RETURNDATACOPY /\
  (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\
  (!id abstract. target = IntCall abstract id ==>
    !e ty st. MEM e (omitted_defaults ce (nsid_to_string id) (LENGTH args)) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn (cenv_without_defaults ce (nsid_to_string id)) ty e st)))) /\
  (!e ty st. MEM e (call_callback_children args d) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_call cfn ce rt ty target args d st)))
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  Cases_on `target` >> gvs[expr_create_root_def] >>
  all_tac >~ [`compile_call _ _ _ _ (CreateTarget _ _ _ _) _ _ _`] >-
    (simp[compile_call_def, dalloca_windows_state_wrappers] >>
     rpt strip_tac >> irule opcode_every_create_call >>
     simp[] >> conj_tac
     >- (fs[call_callback_children_def] >> metis_tac[MEM_APPEND]) >>
     qexists_tac `allow_params` >> first_assum ACCEPT_TAC) >>
  all_tac >~ [`compile_call _ _ _ _ (ExtCall _ _ signature _) _ _ _`] >-
    (PairCases_on `signature` >> ho_match_mp_tac opcode_every_extcall >> simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     fs[call_callback_children_def] >> metis_tac[MEM_APPEND]) >>
  all_tac >~ [`compile_call _ _ _ _ (RawCallTarget _) _ _ _`] >-
    (ho_match_mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`with_calldata` |-> `F`] opcode_every_raw_call)) >> simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     gvs[call_callback_children_def] >> metis_tac[MEM_APPEND]) >>
  all_tac >~ [`compile_call _ _ _ _ (RawCallCalldataTarget _) _ _ _`] >-
    (ho_match_mp_tac (SIMP_RULE (srw_ss()) []
        (Q.INST [`with_calldata` |-> `T`] opcode_every_raw_call)) >> simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     gvs[call_callback_children_def] >> metis_tac[MEM_APPEND]) >>
  FIRST [ho_match_mp_tac opcode_every_intcall, ho_match_mp_tac opcode_every_extcall,
    ho_match_mp_tac opcode_every_send, ho_match_mp_tac opcode_every_raw_log,
    ho_match_mp_tac opcode_every_raw_revert, ho_match_mp_tac opcode_every_selfdestruct] >>
  simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`e`, `ety`, `s`] >> strip_tac >>
  qpat_assum `!e ty st. MEM e (call_callback_children args d) ==> _`
    (qspecl_then [`e`, `ety`, `s`] match_mp_tac) >>
  simp[call_callback_children_def, MEM_APPEND]
QED
