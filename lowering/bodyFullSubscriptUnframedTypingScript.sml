(* Source typing at the gas-marked base and index cuts. *)
Theory bodyFullSubscriptUnframedTyping
Ancestors
  bodyFullSubscriptSlotSource bodyFullSubscriptCutTyping exprBodyPreProps
  exprBodyPreTypingProps exprSimAbiDecodeCompose
  bodySimStmtFacts exprSimSubscriptMap exprSimHypsDefs typedMemoryCopy
  vyperTypeExprSoundness vyperTypeConstantFold vyperTypeEvalCaseProofs
  vyperTypeInvariants vyperTypeValues

Theorem unframed_array_marked_base_typed:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs) = (INL raw,mid) ==>
  eval_result_typed (env,cx,mid) raw (Type (expr_type obj)) /\
  expr_sim_inv_mods mods ce cx env mid
Proof
  strip_tac >> drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  conj_tac
  >- (drule_all marked_eval_source_typing >> simp[]) >>
  irule expr_sim_inv_mods_eval_result >>
  goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >> simp[]
QED

Theorem unframed_array_marked_index_typed:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs) = (INL raw,mid) /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := ic) = (INL key,fin) ==>
  is_int_type (expr_type idx) /\
  ?tv. evaluate_type (get_tenv cx) (expr_type idx) = SOME tv /\
       value_has_type tv key
Proof
  strip_tac >> drule_all_then strip_assume_tac unframed_array_marked_base_typed >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  conj_tac >- metis_tac[typed_array_subscript_index] >>
  `expr_body_pre_mods mods ce cx env idx mid` by
    (irule expr_subscript_pre_index_mods >> simp[] >>
     qexistsl [`ann`,`es`,`obj`] >> simp[]) >>
  `expr_body_pre_mods mods ce cx env idx (mid with gas_obs := ic)` by
    simp[abi_decode_pre_mods_gas_obs] >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env,env_consistent_type_defs_get_tenv] >>
  metis_tac[expr_body_pre_eval_mods,value_runtime_typed_def]
QED

Theorem unframed_array_marked_value_type:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs) = (INL (Value v),mid) ==>
  ?etv. evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
        evaluate_type (get_tenv cx) et = SOME etv /\
        value_has_type (ArrayTV etv bd) v
Proof
  strip_tac >> drule_all_then strip_assume_tac unframed_array_marked_base_typed >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env,env_consistent_type_defs_get_tenv] >>
  fs[eval_result_typed_def] >> gvs[] >>
  drule_then strip_assume_tac evaluate_type_ArrayT_cases >> metis_tac[]
QED

Theorem unframed_array_linked_element_size:
  expr_body_pre_mods mods ce cx env e es /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  type_memory_bytes ce ty = type_memory_size tv
Proof
  strip_tac >> drule_then assume_tac expr_body_pre_mods_inv >>
  irule typed_copy_memory_size >>
  qexists `get_tenv cx` >> fs[expr_sim_inv_mods_def] >>
  rpt strip_tac >> first_x_assum drule >> simp[]
QED
