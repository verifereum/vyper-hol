(* Mutual expression recursion join for constructor opcode exclusion. *)
Theory ctorCallFreeExpr
Ancestors
  list pair vyperAST venomInst loweringShapeDefs loweringShapeProps exprLowering
  exprCallBounds supportedExprTraverse supportedTraverseFalse exprCallbackSupport e2eDeployDefs
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeMemory ctorCallFreeABI
  ctorCallFreeABIEncode ctorCallFreeOps ctorCallFreeCallbacks ctorCallFreeBodies ctorCallFreeMembership
  loweringExtCallOpcodes loweringCallArgsOpcodes loweringCallOpcodes ctorCallFreeExprBody ctorCallFreeBuiltinBody ctorCallFreeTypeBuiltinBody

(* Discharge a precise lemma's opcode facts from the complement-of-seven premise. *)
val base7_tm = ``!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
  opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
  opc <> RETURNDATACOPY /\
  (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> (P:opcode -> bool) opc``;
fun b7 th = SIMP_RULE (srw_ss()) [ASSUME base7_tm, DISJ_IMP_THM, FORALL_AND_THM] th;

Definition expr_short_builtin_root_def:
  expr_short_builtin_root e <=>
    (?ty bi es. e = Builtin ty bi es /\ LENGTH es < builtin_arity bi) \/
    (?ty tb target es. e = TypeBuiltin ty tb target es /\
                       LENGTH es < type_builtin_arity tb)
End

Theorem expr_short_builtin_root_shape[local]:
  expr_short_builtin_root e ==> expr_shape_root e
Proof
  simp[expr_short_builtin_root_def, expr_shape_root_def]
QED

Theorem no_short_builtin_of_shape[local]:
  (~supported_expr_exists expr_shape_root e ==>
   ~supported_expr_exists expr_short_builtin_root e) /\
  (~supported_target_exists expr_shape_root t ==>
   ~supported_target_exists expr_short_builtin_root t) /\
  (~supported_exprs_exists expr_shape_root es ==>
   ~supported_exprs_exists expr_short_builtin_root es) /\
  (~supported_fields_exists expr_shape_root fs ==>
   ~supported_fields_exists expr_short_builtin_root fs)
Proof
  metis_tac[supported_expr_exists_mono, expr_short_builtin_root_shape]
QED

Theorem opcode_defaults_without[local]:
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) ==>
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd))
      (cenv_without_defaults ce name).ce_func_defaults)
Proof
  simp[cenv_without_defaults_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Theorem opcode_omitted_default_supported[local]:
  EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
               ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults /\
  MEM e (omitted_defaults ce name n) ==>
  ~supported_expr_exists R e /\ ~supported_expr_exists Q e
Proof
  rw[omitted_defaults_def] >>
  Cases_on `ALOOKUP ce.ce_func_defaults name` >> gvs[] >>
  drule alistTheory.ALOOKUP_MEM >> strip_tac >>
  gvs[EVERY_MEM, supported_exprs_exists_every, EXISTS_MEM] >>
  metis_tac[rich_listTheory.MEM_DROP_IMP, SND]
QED

Theorem outcomes_free_expr_child[local]:
  P INVALID ==>
  (
  (!e ce ty st. expr_size e + cenv_defaults_size ce < bound ==>
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\ ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  !e ce ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\ ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (expr_child_callback bound cfn ce ty e st)))
  )
Proof
  strip_tac >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  simp[expr_child_callback_def] >> IF_CASES_TAC >- (first_x_assum irule >> simp[] >> metis_tac[]) >>
  simp[invalid_expr_call_def] >> pairarg_tac >> gvs[] >>
  metis_tac[SRULE [] (Q.INST [`opc` |-> `INVALID`] opcode_every_emit_inst_suffix), SND]
QED

Theorem outcomes_free_builtin_join_arity[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!e ce ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
  (precompile_builtin bi ==> P STATICCALL) /\
  builtin_arity bi <= LENGTH args /\
  ~supported_exprs_exists R args /\
  ~supported_exprs_exists Q args /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_builtin_dispatch_body cfn ce rt ty bi args st)))
  )
Proof
  strip_tac >>
  ntac 2 strip_tac >>
  irule (Q.INST [`root2` |-> `Q`] outcomes_free_builtin_dispatch_body) >>
  simp[(b7 outcomes_free_binop), (b7 outcomes_free_compile_builtin_calldatasize),
    (b7 outcomes_free_compile_env_var_suffix), (b7 outcomes_free_alloc_buffer_suffix), (b7 outcomes_free_compile_slice_out_buf),
    (b7 outcomes_free_compile_blobhash), (b7 outcomes_free_compile_blockhash), (b7 outcomes_free_compile_builtin_abs_suffix),
    (b7 outcomes_free_compile_invert_suffix), (b7 outcomes_free_compile_neg_suffix), (b7 outcomes_free_compile_floor_suffix), (b7 outcomes_free_compile_ceil_suffix), (b7 outcomes_free_compile_addmod_suffix), (b7 outcomes_free_compile_mulmod_suffix), (b7 outcomes_free_compile_pow_mod256_suffix),
    (b7 outcomes_free_compile_as_wei_value_int_suffix), (b7 outcomes_free_compile_as_wei_value_decimal_suffix), (b7 outcomes_free_compile_builtin_len_suffix), (b7 outcomes_free_compile_keccak256_word_suffix), (b7 outcomes_free_compile_keccak256_bytesm_suffix), (b7 outcomes_free_compile_keccak256_bytes_suffix), (b7 outcomes_free_compile_bytestring_hash_suffix),
    (b7 outcomes_free_compile_bytestring_src), (b7 outcomes_free_compile_slice_data), (b7 outcomes_free_compile_slice_calldata), (b7 outcomes_free_compile_slice_code), (b7 outcomes_free_compile_slice_extcode),
    (b7 outcomes_free_compile_uint2str_suffix), (b7 outcomes_free_unwrap_value), (b7 outcomes_free_compile_method_id_runtime_suffix),
    (b7 outcomes_free_compare), (b7 outcomes_free_ptr_load_suffix), (b7 outcomes_free_ensure_memory),
    (b7 outcomes_free_compile_list_membership_in_suffix), (b7 outcomes_free_compile_list_membership_notin_suffix),
    (b7 outcomes_free_compile_var_array_membership_suffix), (b7 outcomes_free_literal_vv_suffix), expr_call_root_def] >>
  conj_tac >- (rpt gen_tac >> strip_tac >> strip_tac >>
    irule (b7 outcomes_free_acc) >> simp[] >>
    ho_match_mp_tac every_state_insts_lower_value >> simp[(b7 outcomes_free_unwrap_value)] >>
    rpt strip_tac >> first_assum irule >>
    metis_tac[supported_exprs_exists_every, EXISTS_MEM]) >>
  conj_tac >- (rpt strip_tac >> irule (b7 outcomes_free_make_tuple) >>
    simp[(b7 outcomes_free_store_memory), (b7 outcomes_free_unwrap_value)] >>
    rpt strip_tac >> first_assum irule >>
    metis_tac[supported_exprs_exists_every, EXISTS_MEM]) >>
  conj_tac >- (rpt strip_tac >> irule (b7 outcomes_free_concat) >>
    simp[(b7 outcomes_free_unwrap_value)] >> rpt strip_tac >> first_assum irule >>
    metis_tac[supported_exprs_exists_every, EXISTS_MEM]) >>
  conj_tac >- (rpt strip_tac >> irule (b7 outcomes_free_make_array) >>
    simp[(b7 outcomes_free_store_memory), (b7 outcomes_free_unwrap_value)] >>
    rpt strip_tac >> first_assum irule >>
    metis_tac[supported_exprs_exists_every, EXISTS_MEM]) >>
  conj_tac >- (rpt strip_tac >>
    irule (b7 outcomes_free_multi_exprs) >>
    simp[] >> rpt strip_tac >> first_assum irule >>
    `~supported_expr_exists R (Builtin ann (MakeArray ety bnd) es) /\
     ~supported_expr_exists Q (Builtin ann (MakeArray ety bnd) es)` by
      metis_tac[supported_exprs_exists_every, EXISTS_MEM] >>
    gvs[supported_expr_exists_def, supported_exprs_exists_every, EXISTS_MEM] >>
    metis_tac[]) >>
  qexists_tac `R` >> simp[] >> metis_tac[]

QED

Theorem outcomes_free_abi_encode_builtin[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (lower_abi_encode mid n (compile_abi_encode_payload ce single vs tys) st)))
Proof
  strip_tac >> irule outcomes_free_lower_abi_encode >> simp[] >>
  Cases_on `single` >> simp[compile_abi_encode_payload_def]
  >- (gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >>
      simp[b7 outcomes_free_unwrap_value] >>
      gen_tac >> IF_CASES_TAC >> simp[b7 (cj 2 outcomes_free_abi_encode)] >>
      ho_match_mp_tac every_state_insts_ignore_bind_suffix >>
      simp[opcode_every_emit_void_suffix, every_state_insts_return_suffix]) >>
  qpat_assum `^base7_tm`
    (fn base => MATCH_ACCEPT_TAC (MP outcomes_free_abi_encode_values_to_buf base))
QED

Theorem outcomes_free_type_join_arity[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!e ce ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
  type_builtin_arity tb <= LENGTH args /\
  ~supported_exprs_exists R args /\
  ~supported_exprs_exists Q args /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args st)))
  )
Proof
  strip_tac >>
  ntac 2 strip_tac >>
  `!e ty st. MEM e args ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty e st)))` by
    (rpt strip_tac >> first_x_assum irule >>
     metis_tac[supported_exprs_exists_every, EXISTS_MEM]) >>
  `P MSTORE` by simp[] >>
  `!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\
      opc <> CREATE2 /\ opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
      (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc` by
    (rpt gen_tac >> disch_tac >> qpat_assum `^base7_tm` irule >> fs[]) >>
  irule (Q.INST [`root2` |-> `Q`]
    (UNDISCH outcomes_free_type_builtin_dispatch_body)) >>
  simp[(b7 outcomes_free_unwrap_value), (b7 outcomes_free_alloc_buffer_suffix), (b7 outcomes_free_type_convert),
    (b7 outcomes_free_bytestring_widen_copy), (b7 outcomes_free_builtin_empty_complex_suffix), (b7 outcomes_free_compile_bytestring_src),
    (b7 outcomes_free_extract32_load), (b7 outcomes_free_clamp_basetype), outcomes_free_abi_encode_builtin,
    (b7 outcomes_free_lower_abi_decode), (b7 outcomes_free_materialize_vv), (b7 outcomes_free_store_memory),
    outcomes_free_abi_encode_args, b7 outcomes_free_abi_encode_builtin] >>
  rpt conj_tac
  >- (gen_tac >> strip_tac >> irule outcomes_free_abi_encode_args >>
      simp[] >> qexists_tac `allow_params` >> first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >> irule outcomes_free_abi_encode_builtin >>
      simp[] >> qexists_tac `allow_params` >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`Q`, `R`] >> simp[] >> metis_tac[]
QED

Theorem builtin_dispatch_short_args[local]:
  LENGTH args < builtin_arity bi ==>
  ?padded. builtin_arity bi <= LENGTH padded /\
    compile_builtin_dispatch_body cfn ce rt ty bi args = compile_builtin_dispatch_body cfn ce rt ty bi padded
Proof
  strip_tac >>
  qexists_tac `case bi of Bop _ => [HD args; HD (TL args)] | _ => [HD args; EL 1 args; EL 2 args; EL 3 args]` >>
  Cases_on `bi` >> fs[FUN_EQ_THM, builtin_arity_def, compile_builtin_dispatch_body_def, listTheory.EL]
QED

Theorem outcomes_free_builtin_join[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!e ce ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
  (precompile_builtin bi ==> P STATICCALL) /\
  ((R = (\e. F) /\ Q = (\e. F)) \/ builtin_arity bi <= LENGTH args) /\
  ~supported_exprs_exists R args /\
  ~supported_exprs_exists Q args /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_builtin_dispatch_body cfn ce rt ty bi args st)))
  )
Proof
  strip_tac >> disch_tac >>
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  Cases_on `builtin_arity bi <= LENGTH args`
  >- (irule (UNDISCH outcomes_free_builtin_join_arity) >>
      simp[] >> qexistsl_tac [`Q`, `R`] >> simp[] >> metis_tac[]) >>
  `LENGTH args < builtin_arity bi` by simp[] >>
  mp_tac (Q.INST [`ty` |-> `ty`, `rt` |-> `rt`, `cfn` |-> `cfn`, `ce` |-> `ce`, `bi` |-> `bi`, `args` |-> `args`]
    builtin_dispatch_short_args) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `compile_builtin_dispatch_body _ _ _ _ _ _ = _` (fn th => once_rewrite_tac [th]) >>
  gvs[] >>
  irule (UNDISCH outcomes_free_builtin_join_arity) >>
  simp[] >> qexistsl_tac [`(\e. F) : expr -> bool`, `(\e. F) : expr -> bool`] >>
  simp[supported_exists_false] >> metis_tac[supported_exists_false]
QED

Theorem type_dispatch_short_args[local]:
  LENGTH args < type_builtin_arity tb ==>
  ?padded. type_builtin_arity tb <= LENGTH padded /\
    compile_type_builtin_dispatch_body cfn ce vt ty tb rt args = compile_type_builtin_dispatch_body cfn ce vt ty tb rt padded
Proof
  strip_tac >>
  qexists_tac `[HD args; EL 1 args]` >>
  Cases_on `tb` >> fs[FUN_EQ_THM, type_builtin_arity_def, compile_type_builtin_dispatch_body_def, listTheory.EL]
QED

Theorem outcomes_free_type_join[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!e ce ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn ce ty e st)))) ==>
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
  ((R = (\e. F) /\ Q = (\e. F)) \/ type_builtin_arity tb <= LENGTH args) /\
  ~supported_exprs_exists R args /\
  ~supported_exprs_exists Q args /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args st)))
  )
Proof
  strip_tac >> disch_tac >>
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  Cases_on `type_builtin_arity tb <= LENGTH args`
  >- (irule (UNDISCH outcomes_free_type_join_arity) >>
      simp[] >> qexistsl_tac [`Q`, `R`] >> simp[] >> metis_tac[]) >>
  `LENGTH args < type_builtin_arity tb` by simp[] >>
  mp_tac (Q.INST [`vt` |-> `vt`, `ty` |-> `ty`, `rt` |-> `rt`, `cfn` |-> `cfn`, `ce` |-> `ce`, `tb` |-> `tb`, `args` |-> `args`]
    type_dispatch_short_args) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `compile_type_builtin_dispatch_body _ _ _ _ _ _ _ = _` (fn th => once_rewrite_tac [th]) >>
  gvs[] >>
  irule (UNDISCH outcomes_free_type_join_arity) >>
  simp[] >> qexistsl_tac [`(\e. F) : expr -> bool`, `(\e. F) : expr -> bool`] >>
  simp[supported_exists_false] >> metis_tac[supported_exists_false]
QED

val snapshot7 = SIMP_RULE (srw_ss())
  [b7 outcomes_free_unwrap_value, b7 outcomes_free_alloc_buffer_suffix,
   b7 outcomes_free_store_memory] outcomes_free_snapshot;

Theorem outcomes_free_expr_join[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY) ==>
  Q = expr_short_builtin_root \/ (R = (\e. F) /\ Q = (\e. F)) ==>
  (
  (!child ce ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R child /\
    ~supported_expr_exists Q child /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (cfn ce ty child st)))) /\
  (!ann bi args st. e = Builtin ann bi args ==>
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ((R = (\e. F) /\ Q = (\e. F)) \/ builtin_arity bi <= LENGTH args) /\ ~R (Builtin ann bi args) /\
    ~supported_exprs_exists R args /\ ~supported_exprs_exists Q args /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (bfn ce ann ty bi args st)))) /\
  (!ann tb rty args st. e = TypeBuiltin ann tb rty args ==>
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ((R = (\e. F) /\ Q = (\e. F)) \/ type_builtin_arity tb <= LENGTH args) /\
    ~supported_exprs_exists R args /\ ~supported_exprs_exists Q args /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (tfn ce ann ty tb rty args st)))) ==>
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
  ~supported_expr_exists R e /\ ~supported_expr_exists Q e /\
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_expr_body cfn bfn tfn ce ty e st)))
  )
Proof
  ntac 2 strip_tac >> disch_tac >>
  `!ann bi args. ~Q (Builtin ann bi args) ==>
      (R = (\e. F) /\ Q = (\e. F)) \/ builtin_arity bi <= LENGTH args` by
    (qpat_x_assum `Q = _ \/ _` strip_assume_tac >> gvs[expr_short_builtin_root_def]) >>
  `!ann tb rty args. ~Q (TypeBuiltin ann tb rty args) ==>
      (R = (\e. F) /\ Q = (\e. F)) \/ type_builtin_arity tb <= LENGTH args` by
    (qpat_x_assum `Q = _ \/ _` strip_assume_tac >> gvs[expr_short_builtin_root_def]) >>
  qpat_x_assum `Q = _ \/ _` kall_tac >>
  ntac 2 strip_tac >>
  `!child ty st. ~supported_expr_exists R child /\
    ~supported_expr_exists Q child /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (cfn ce ty child st)))` by
    metis_tac[] >>
  irule (Q.INST [`root2` |-> `Q`] outcomes_free_expr_body) >>
  simp[(b7 outcomes_free_literal_vv_suffix), (b7 outcomes_free_name_vv), (b7 outcomes_free_unwrap_value),
    (b7 outcomes_free_alloc_buffer_suffix), (b7 outcomes_free_ifexp_arm), (b7 outcomes_free_dynarray_pop),
    every_state_insts_addmod_names, every_state_insts_mulmod_names,
    every_state_insts_powmod256_names, (b7 outcomes_free_compile_addmod_suffix), (b7 outcomes_free_compile_mulmod_suffix), (b7 outcomes_free_compile_pow_mod256_suffix)] >>
  rpt conj_tac >>
  all_tac >~ [`compile_get_target_ptr _ _ _ _ (* sg *)`] >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >> strip_tac >>
    irule (Q.INST [`R` |-> `R`, `root2` |-> `Q`]
      every_state_insts_get_target_ptr) >>
    gvs[supported_expr_exists_def, (b7 outcomes_free_keccak256_key_suffix),
      (b7 outcomes_free_mapping_subscript_suffix), (b7 outcomes_free_alloc_buffer_suffix), opcode_every_emit_op_suffix,
      (b7 outcomes_free_array_subscript_suffix), (b7 outcomes_free_ptr_load_suffix)] >>
    qexistsl_tac [`Q`, `R`] >> simp[] >>
    rpt gen_tac >> strip_tac >>
    simp[every_state_insts_lower_value, (b7 outcomes_free_unwrap_value)]) >>
  all_tac >~ [`Builtin _ _ _ (* sg *)`] >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >>
    fs[supported_expr_exists_def] >> rpt strip_tac >>
    first_assum irule >> simp[] >>
    metis_tac[]) >>
  all_tac >~ [`compile_subscript _ _ _ _ _ _ _ (* sg *)`] >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >> strip_tac >>
    irule every_state_insts_subscript_suffix >>
    gvs[supported_expr_exists_def, (b7 outcomes_free_keccak256_key_suffix), snapshot7, (b7 outcomes_free_store_memory),
      (b7 outcomes_free_mapping_subscript_suffix), (b7 outcomes_free_alloc_buffer_suffix),
      (b7 outcomes_free_tuple_subscript_suffix), (b7 outcomes_free_array_subscript_suffix), (b7 outcomes_free_ptr_load_suffix)] >>
    simp[every_state_insts_lower_value, (b7 outcomes_free_unwrap_value)]) >>
  all_tac >~ [`compile_attribute _ _ _ _ _ _ _ (* sg *)`] >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >> strip_tac >>
    irule (b7 outcomes_free_attribute_suffix) >> gvs[supported_expr_exists_def]) >>
  all_tac >~ [`compile_struct_lit _ _ _ _ _ _ _ (* sg *)`] >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >> strip_tac >>
    irule (b7 outcomes_free_struct_lit) >> simp[(b7 outcomes_free_store_memory), (b7 outcomes_free_unwrap_value)] >>
    rpt strip_tac >> gvs[supported_expr_exists_def,
      supported_fields_exists_every, EXISTS_MEM] >>
    first_assum irule >> metis_tac[SND]) >>
  all_tac >~ [`TypeBuiltin _ _ _ _ (* sg *)`] >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >>
    fs[supported_expr_exists_def] >>
    rpt strip_tac >> first_assum irule >> simp[] >>
    metis_tac[]) >>
  all_tac >~ [`compile_call _ _ _ _ _ _ _ _ (* sg *)`] >- (map_every qx_gen_tac [`ann`, `target`, `args`, `d`, `call_st`] >>
    disch_then SUBST_ALL_TAC >> qid_spec_tac `call_st` >>
    `(expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\
     P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY` by
      metis_tac[supported_expr_exists_root] >>
    `!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
           opc <> CREATE /\ opc <> CREATE2 /\
           (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc` by
      (rpt strip_tac >> Cases_on `opc = CALL` >> gvs[] >>
       Cases_on `opc = STATICCALL` >> gvs[] >> Cases_on `opc = DELEGATECALL` >> gvs[]) >>
    ho_match_mp_tac opcode_every_call >> simp[] >> rpt conj_tac >>
    TRY (first_assum ACCEPT_TAC) >>
    all_tac >~ [`omitted_defaults _ _ _`] >-
      (rpt gen_tac >> disch_then SUBST_ALL_TAC >> rpt strip_tac >>
       qpat_assum `!child ce ty st. _ ==> EVERY _ _` irule >>
       metis_tac[opcode_defaults_without, opcode_omitted_default_supported,
         supported_expr_exists_root]) >>
    rpt strip_tac >>
    qpat_assum `!child ty st. _ ==> EVERY _ _` irule >>
    metis_tac[call_callback_child_supported]) >>
  qexistsl_tac [`Q`, `R`] >> simp[] >> metis_tac[]
QED

Theorem outcomes_free_compile_expr_mutual[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (!ann bi args. ~R (Builtin ann bi args) /\ precompile_builtin bi ==>
    P STATICCALL) ==>
  Q = expr_short_builtin_root \/ (R = (\e. F) /\ Q = (\e. F)) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) /\
  (!ce rt ty bi args st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ((R = (\e. F) /\ Q = (\e. F)) \/ builtin_arity bi <= LENGTH args) /\
    ~R (Builtin rt bi args) /\
    ~supported_exprs_exists R args /\
    ~supported_exprs_exists Q args /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_builtin_dispatch ce rt ty bi args st)))) /\
  (!ce vt ty tb rt args st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd)) ce.ce_func_defaults) /\
    ((R = (\e. F) /\ Q = (\e. F)) \/ type_builtin_arity tb <= LENGTH args) /\
    ~supported_exprs_exists R args /\
    ~supported_exprs_exists Q args /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_type_builtin_dispatch ce vt ty tb rt args st))))
  )
Proof
  ntac 3 strip_tac >> disch_tac >>
  `P INVALID` by simp[] >>
  ho_match_mp_tac compile_expr_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (strip_tac >> drule (UNDISCH outcomes_free_expr_child) >> strip_tac >>
      simp[Once compile_expr_raw_def] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      irule (UNDISCH (UNDISCH (UNDISCH outcomes_free_expr_join))) >>
      fs[Excl "expr_child_callback_def"] >>
      conj_tac >- metis_tac[] >>
      conj_tac >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >> strip_tac >>
        first_assum irule >> simp[expr_size_def, supported_exists_false] >> metis_tac[supported_exists_false]) >>
      conj_tac >- metis_tac[] >>
      rpt gen_tac >> disch_then SUBST_ALL_TAC >> strip_tac >>
      first_assum irule >> simp[expr_size_def, supported_exists_false] >> metis_tac[supported_exists_false])
  >- (disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
   drule (UNDISCH outcomes_free_expr_child) >> strip_tac >>
   simp[Once compile_expr_raw_def] >>
   CONV_TAC (DEPTH_CONV ETA_CONV) >>
   irule (UNDISCH outcomes_free_builtin_join) >>
   fs[Excl "expr_child_callback_def", supported_exists_false] >>
   TRY (qexistsl_tac [`Q`, `R`]) >> gvs[supported_exists_false] >> metis_tac[])
  >> rule_assum_tac (REWRITE_RULE []) >>
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  drule (UNDISCH outcomes_free_expr_child) >> strip_tac >>
  simp[Once compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule (UNDISCH outcomes_free_type_join) >>
  fs[Excl "expr_child_callback_def", supported_exists_false] >>
   TRY (qexistsl_tac [`Q`, `R`]) >> gvs[supported_exists_false] >> metis_tac[]
QED

Theorem outcomes_free_compile_expr_with_roots[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (!ann bi args. ~R (Builtin ann bi args) /\ precompile_builtin bi ==>
    P STATICCALL) ==>
  Q = expr_short_builtin_root \/ (R = (\e. F) /\ Q = (\e. F)) ==>
  (
  !e cenv ret_ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists Q (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists Q e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr cenv ret_ty e st)))
  )
Proof
  ntac 3 strip_tac >> disch_tac >>
  metis_tac[(UNDISCH_ALL outcomes_free_compile_expr_mutual)]
QED

Theorem outcomes_free_compile_expr:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (!ann bi args. ~R (Builtin ann bi args) /\ precompile_builtin bi ==>
    P STATICCALL) ==>
  (
  !e cenv ret_ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists expr_short_builtin_root (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists expr_short_builtin_root e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr cenv ret_ty e st)))
  )
Proof
  mp_tac (Q.INST [`Q` |-> `expr_short_builtin_root`]
    outcomes_free_compile_expr_with_roots) >>
  simp[]
QED

Theorem compile_expr_no_param_suffix:
  EVERY (\i. ~is_param_opcode i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. ~is_param_opcode i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))
Proof
  mp_tac (Q.INST [`R` |-> `(\e. F) : expr -> bool`,
                  `Q` |-> `(\e. F) : expr -> bool`,
                  `allow_params` |-> `F`, `P` |-> `\opc. ~is_param_opcode opc`]
    outcomes_free_compile_expr_with_roots) >>
  simp[supported_exists_false, is_param_opcode_iff]
QED

Theorem outcomes_free_compile_get_target_ptr:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (!ann bi args. ~R (Builtin ann bi args) /\ precompile_builtin bi ==>
    P STATICCALL) ==>
  (
  !target cenv st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists expr_short_builtin_root (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_target_exists R target /\
    ~supported_target_exists expr_short_builtin_root target /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_get_target_ptr compile_expr cenv target st)))
  )
Proof
  ntac 3 strip_tac >>
  rpt gen_tac >> strip_tac >>
  irule (Q.INST [`R` |-> `R`, `root2` |-> `expr_short_builtin_root`]
    every_state_insts_get_target_ptr) >>
  simp[(b7 outcomes_free_keccak256_key_suffix), (b7 outcomes_free_mapping_subscript_suffix), (b7 outcomes_free_alloc_buffer_suffix),
    opcode_every_emit_op_suffix, (b7 outcomes_free_array_subscript_suffix), (b7 outcomes_free_ptr_load_suffix)] >>
  qexists_tac `R` >> simp[] >>
  map_every qx_gen_tac [`child`, `child_ty`, `child_st`] >> strip_tac >>
  qid_spec_tac `child_st` >> ho_match_mp_tac every_state_insts_lower_value >>
  simp[b7 outcomes_free_unwrap_value] >> rpt strip_tac >>
  irule (UNDISCH (UNDISCH (UNDISCH outcomes_free_compile_expr))) >> metis_tac[]
QED

Theorem compile_expr_opcode_every_suffix:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (
  !e cenv ret_ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists expr_short_builtin_root (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists expr_short_builtin_root e /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr cenv ret_ty e st)))
  )
Proof
  ntac 2 strip_tac >>
  `!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[]) >>
  `!ann bi args. ~R (Builtin ann bi args) /\ precompile_builtin bi ==>
    P STATICCALL` by simp[] >>
  `!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc` by
    (gen_tac >> disch_tac >>
     qpat_assum `!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
       opc <> CREATE /\ opc <> CREATE2 /\
       (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc` irule >>
     fs[]) >>
  rpt strip_tac >> irule (UNDISCH (UNDISCH (UNDISCH outcomes_free_compile_expr))) >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem compile_expr_opcode_every =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] compile_expr_opcode_every_suffix)


Theorem compile_expr_call_free_suffix:
  !e cenv ret_ty st.
    ~supported_expr_exists expr_call_root e /\
    ~supported_expr_exists expr_shape_root e /\
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_expr cenv ret_ty e st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`] compile_expr_opcode_every_suffix) >> simp[expr_call_root_def] >>
  fs[EVERY_MEM] >> metis_tac[no_short_builtin_of_shape]
QED

Theorem compile_expr_call_free =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] compile_expr_call_free_suffix)


Theorem compile_get_target_ptr_opcode_every:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (
  !target cenv st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists expr_short_builtin_root (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_target_exists R target /\
    ~supported_target_exists expr_short_builtin_root target /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_get_target_ptr compile_expr cenv target st)))
  )
Proof
  ntac 2 strip_tac >>
  `!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P CALL /\ P STATICCALL /\ P DELEGATECALL /\ P INVOKE /\ P RETURNDATACOPY` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[]) >>
  `!ann bi args. ~R (Builtin ann bi args) /\ precompile_builtin bi ==>
    P STATICCALL` by simp[] >>
  `!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc` by
    (gen_tac >> disch_tac >>
     qpat_assum `!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
       opc <> CREATE /\ opc <> CREATE2 /\
       (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc` irule >>
     fs[]) >>
  rpt strip_tac >> irule (UNDISCH (UNDISCH (UNDISCH outcomes_free_compile_get_target_ptr))) >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem compile_get_target_ptr_call_free:
  !target cenv st.
    ~supported_target_exists expr_call_root target /\
    ~supported_target_exists expr_shape_root target /\
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_get_target_ptr compile_expr cenv target st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`] compile_get_target_ptr_opcode_every) >> simp[expr_call_root_def] >>
  fs[EVERY_MEM] >> metis_tac[no_short_builtin_of_shape]
QED

Theorem compile_multi_exprs_opcode_every:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (
  !es cenv st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists expr_short_builtin_root (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_exprs_exists R es /\
    ~supported_exprs_exists expr_short_builtin_root es /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_multi_exprs compile_expr cenv es st)))
  )
Proof
  strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  irule (Q.SPECL [`es`, `compile_expr`, `cenv`]
    (MATCH_MP (UNDISCH opcode_every_multi_exprs)
      (Q.GENL [`ce`, `vv`, `st`] (UNDISCH opcode_every_unwrap_value)))) >>
  simp[(UNDISCH opcode_every_unwrap_value)] >> rpt strip_tac >> irule (UNDISCH (UNDISCH compile_expr_opcode_every_suffix)) >>
  metis_tac[supported_exprs_exists_every, EXISTS_MEM]
QED

Theorem compile_multi_exprs_call_free:
  !es cenv st.
    ~supported_exprs_exists expr_call_root es /\
    ~supported_exprs_exists expr_shape_root es /\
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_multi_exprs compile_expr cenv es st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`] compile_multi_exprs_opcode_every) >> simp[expr_call_root_def] >>
  fs[EVERY_MEM] >> metis_tac[no_short_builtin_of_shape]
QED

Theorem compile_struct_lit_opcode_every:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ann target args d. ~R (Call ann target args d) ==>
    (expr_create_root (Call ann target args d) ==> P CREATE /\ P CREATE2) /\ P INVOKE /\ P RETURNDATACOPY) ==>
  (
  !fields cenv ty buf off st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists expr_short_builtin_root (SND nd))
        cenv.ce_func_defaults) /\
    ~supported_fields_exists R fields /\
    ~supported_fields_exists expr_short_builtin_root fields /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_struct_lit compile_expr cenv ty fields buf off st)))
  )
Proof
  strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> irule (UNDISCH opcode_every_struct_lit) >>
  simp[(UNDISCH opcode_every_store_memory), (UNDISCH opcode_every_unwrap_value)] >>
  rpt strip_tac >> irule (UNDISCH (UNDISCH compile_expr_opcode_every_suffix)) >>
  gvs[supported_fields_exists_every, EXISTS_MEM] >> metis_tac[SND]
QED

Theorem compile_struct_lit_call_free:
  !fields cenv ty buf off st.
    ~supported_fields_exists expr_call_root fields /\
    ~supported_fields_exists expr_shape_root fields /\
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_struct_lit compile_expr cenv ty fields buf off st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`] compile_struct_lit_opcode_every) >> simp[expr_call_root_def] >>
  fs[EVERY_MEM] >> metis_tac[no_short_builtin_of_shape]
QED
