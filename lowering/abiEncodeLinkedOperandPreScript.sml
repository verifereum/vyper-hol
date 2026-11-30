Theory abiEncodeLinkedOperandPre
Ancestors
  exprSimHypsDefs exprSimSource exprBodyPreProps vyperTypeSystem
  vyperTypeCallGraph supportedExprTraverse allocLimits list
  exprSimHyps bodyCopyArgReadTypesMods bodyCopyReadPhysicalTypeMods
  exprSimAbiEncodeRuntimeInputs exprSimAbiEncodeArgsPhysicalCapacity
  abiEncodeEndpointMetadata exprSimAbiDecodeEntryTyping typedMemoryCopy
  vyperTypeInvariants vyperTypeExprSoundness valueEncodingProps vyperTypeArgFits
  abiEncodeArgsCase bodyEvalExprsTypingMods

Theorem abi_args_body_pre_arg_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  MEM e args /\ expr_sim_inv_mods mods ce cx env ee ==>
  expr_body_pre_mods mods ce cx env e ee
Proof
  strip_tac >>
  gvs[expr_body_pre_mods_def, well_typed_expr_def, int_calls_expr_def,
      byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
      supported_exprs_exists_every, EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem]
QED

Theorem abi_encode_pre_gas_obs_mods:
  expr_body_pre_mods mods ce cx env e (es with gas_obs := gs) <=>
  expr_body_pre_mods mods ce cx env e es
Proof
  simp[expr_body_pre_mods_def]
QED

Theorem abi_encode_endpoint_output_size_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es ==>
  32 + 32 * word_size
    (abi_size_bound ce.ce_struct_fields
      (if LENGTH args = 1 /\ ~ensure then lowered_value_type ce (HD args)
       else TupleT (MAP (lowered_value_type ce) args)) +
     (case mid of NONE => 0 | SOME _ => 4)) < 2 ** 64
Proof
  rw[expr_body_pre_mods_def] >> drule alloc_limits_abi_encode_output >> simp[]
QED

Theorem abi_encode_operand_context_mods:
  expr_sim_inv_mods mods ce cx env es ==>
  env.type_defs = get_tenv cx /\
  sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
           type_memory_bytes ce ty = type_memory_size tv)
Proof
  strip_tac >> drule_then assume_tac abi_decode_inv_type_env >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  simp[] >> rpt strip_tac >> irule typed_copy_memory_size >>
  qexists_tac `get_tenv cx` >> simp[] >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

Theorem abi_encode_body_arg_pre_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  MEM e args ==> expr_body_pre_mods mods ce cx env e es
Proof
  metis_tac[abi_args_body_pre_arg_mods, expr_body_pre_mods_inv]
QED

Theorem abi_encode_operand_fits_mods:
  expr_body_pre_mods mods ce cx env e es ==>
  arg_type_fits (lowered_value_type ce e) (expr_type e)
Proof
  strip_tac >> drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  irule copy_lowered_fits_mods >> goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`cx`,`es`,`mods`] >> simp[]
QED

Theorem abi_encode_body_arg_types_fit_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es ==>
  arg_types_fit (MAP (lowered_value_type ce) args) (MAP expr_type args)
Proof
  strip_tac >>
  `EVERY (\e. arg_type_fits (lowered_value_type ce e) (expr_type e)) args` by
    (simp[EVERY_MEM] >> metis_tac[abi_encode_body_arg_pre_mods, abi_encode_operand_fits_mods]) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
  Induct_on `args` >> simp[arg_type_fits_def]
QED

Theorem abi_encode_args_eval_declared_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  eval_exprs cx args es = (INL vs,es') ==>
  LENGTH args = LENGTH vs /\ !i. i < LENGTH args ==> ?tv.
    evaluate_type (get_tenv cx) (expr_type (EL i args)) = SOME tv /\ value_has_type tv (EL i vs)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac abi_decode_inv_type_env >>
  `exprs_runtime_typed env args vs` by
    (irule abi_encode_eval_exprs_runtime_typed >>
     conj_tac >- fs[expr_body_pre_mods_def, Once well_typed_expr_def] >>
     qexistsl_tac [`cx`,`es`,`es'`] >>
     fs[expr_body_pre_mods_def, expr_sim_inv_mods_def, runtime_consistent_def, int_calls_expr_def]) >>
  fs[exprs_runtime_typed_def, LIST_REL_EL_EQN] >> metis_tac[]
QED

Theorem abi_encode_args_eval_physical_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  eval_exprs cx args es = (INL vs,es') ==>
  LENGTH args = LENGTH vs /\ !i. i < LENGTH args ==> ?tv.
    evaluate_type (get_tenv cx) (lowered_value_type ce (EL i args)) = SOME tv /\ value_has_type tv (EL i vs)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac abi_decode_inv_type_env >>
  `EVERY (\e. well_typed_expr env e /\ alloc_limits_expr ce e /\
              call_evaluation_safe cx (int_calls_expr e)) args` by
    (simp[EVERY_MEM] >> rpt strip_tac >> drule_all abi_encode_body_arg_pre_mods >>
     simp[expr_body_pre_mods_def]) >>
  `LIST_REL (\e v. value_runtime_typed env (lowered_value_type ce e) v) args vs` by
    (irule copy_arg_read_types_from_members_mods >>
     qexistsl_tac [`cx`,`es'`,`mods`,`es`] >> simp[] >> rpt strip_tac >>
     irule copy_read_lowered_type_mods >>
     `well_typed_expr env e /\ alloc_limits_expr ce e /\ call_evaluation_safe cx (int_calls_expr e)`
       by (fs[EVERY_MEM] >> first_x_assum drule >> simp[]) >>
     simp[] >> qexistsl_tac [`cx`,`t`,`s`,`mods`] >> simp[]) >>
  fs[LIST_REL_EL_EQN, value_runtime_typed_def] >> metis_tac[]
QED

Theorem abi_encode_arg_physical_copy_bound_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  eval_exprs cx args es = (INL vs,es') /\ k < LENGTH args /\
  ~is_word_type (expr_type (EL k args)) ==>
  ?tv. evaluate_type (get_tenv cx) (lowered_value_type ce (EL k args)) = SOME tv /\
    value_has_type tv (EL k vs) /\
    type_memory_bytes ce (lowered_value_type ce (EL k args)) = type_memory_size tv /\
    type_memory_size tv < 2 ** 64
Proof
  strip_tac >> drule_all abi_encode_args_eval_physical_mods >>
  disch_then (qspec_then `k` (drule_then strip_assume_tac) o CONJUNCT2) >>
  `expr_body_pre_mods mods ce cx env (EL k args) es` by
    (irule abi_encode_body_arg_pre_mods >> goal_assum (drule_at Any) >> simp[EL_MEM]) >>
  drule_then assume_tac abi_encode_operand_fits_mods >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then strip_assume_tac abi_encode_operand_context_mods >>
  drule_then (qspec_then `ce` assume_tac) (cj 1 abi_args_fits_memory_bytes) >>
  `type_memory_bytes ce (expr_type (EL k args)) < 2 ** 64` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (EL k args) _` mp_tac >>
     simp_tac bool_ss [expr_body_pre_mods_def] >> strip_tac >>
     drule alloc_limits_expr_type_alloc_ok >> simp[type_alloc_ok_def]) >>
  `type_memory_bytes ce (lowered_value_type ce (EL k args)) = type_memory_size tv` by simp[] >>
  qexists_tac `tv` >> gvs[] >> decide_tac
QED

Theorem abi_encode_args_physical_conversion_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  eval_exprs cx args es = (INL vs,es') ==>
  !k. k < LENGTH args ==>
    vyper_to_abi_type (get_tenv cx) (lowered_value_type ce (EL k args)) =
      vyper_to_abi_type (get_tenv cx) (expr_type (EL k args)) /\
    !v. vyper_to_abi (get_tenv cx) (lowered_value_type ce (EL k args)) v =
        vyper_to_abi (get_tenv cx) (expr_type (EL k args)) v
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `expr_body_pre_mods mods ce cx env (EL k args) es` by
    (irule abi_encode_body_arg_pre_mods >> goal_assum (drule_at Any) >> simp[EL_MEM]) >>
  drule_then assume_tac abi_encode_operand_fits_mods >>
  drule_all abi_encode_args_eval_declared_mods >>
  disch_then (qspec_then `k` (drule_then strip_assume_tac) o CONJUNCT2) >>
  drule_all abi_encode_args_eval_physical_mods >>
  disch_then (qspec_then `k` (drule_then strip_assume_tac) o CONJUNCT2) >>
  metis_tac[cj 1 abi_args_fits_abi_type, cj 1 abi_args_fits_conversion]
QED

Theorem abi_encode_eval_args_inv_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode ensure mid) ty args) es /\
  eval_exprs cx args es = (INL vs,ee) ==>
  expr_sim_inv_mods mods ce cx env ee
Proof
  strip_tac >>
  `well_typed_exprs env args /\ call_evaluation_safe cx (int_calls_exprs args) /\
   expr_sim_inv_mods mods ce cx env es` by
    fs[expr_body_pre_mods_def, Once well_typed_expr_def, int_calls_expr_def] >>
  drule_all eval_exprs_typed_mods >> simp[]
QED

Theorem abi_encode_body_evaluated_metadata_mods:
  expr_body_pre_mods mods ce cx env e es /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  type_memory_bytes ce ty = type_memory_size tv /\
  type_memory_bytes ce ty MOD 32 = 0 /\
  is_abi_dynamic ce.ce_struct_fields ty = vyper_is_dynamic (get_tenv cx) ty /\
  abi_size_bound ce.ce_struct_fields ty = vyper_abi_size_bound (get_tenv cx) ty
Proof
  strip_tac >> drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then strip_assume_tac abi_encode_operand_context_mods >>
  `type_memory_bytes ce ty = type_memory_size tv` by simp[] >>
  drule_all abi_encode_evaluated_metadata >> simp[exprSimAggregateLayoutTheory.type_memory_size_aligned]
QED
