(* Source preconditions at the separate base and index cuts of a code array. *)
Theory bodyCodeArraySource
Ancestors
  bodyFullSubscriptSlotSource bodyFullSubscriptCutTyping
  bodyFullSubscriptUnframedTyping bodyFullBopOperandEntry
  exprSimTopLevelProps exprSimAbiDecodeCompose exprSimSubscriptArraySource
  exprBodyPreProps exprBodyPreTypingProps exprBodyPreCallSafetyProps
  exprSimHypsDefs exprSimDefs vyperTypeInvariants
  supportedExprTraverse allocLimits vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperTypeExprSoundness vyperTypeSystem vyperInterpreter vyperAST vyperState
  bodySimStmtFacts vyperTypeEvalCaseProofs vyperPlaceTyping vyperArray
  vyperValueOperation loweringPosts gasContext list

Theorem code_array_base_pre_mods:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  vv_location (FST (compile_expr ce ty obj st)) = SOME LocCode ==>
  expr_body_pre_mods mods ce cx env obj es
Proof
  strip_tac >> drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  `~array_slot_base ce obj` by metis_tac[array_slot_base_compile_location] >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ (Subscript _ _ _) _` mp_tac >>
  simp[expr_body_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
       int_calls_expr_def, expr_has_evm_run_thm, supported_expr_exists_def, EVERY_APPEND]
QED

Theorem code_array_base_vv_admissible:
  expr_body_pre_mods mods ce cx env e es ==>
  gas_admissible (eval_expr cx e) expr_vv_res_ok es
Proof
  strip_tac >> rw[gas_admissible_def] >> Cases_on `res`
  >- (drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
      drule_then assume_tac expr_body_pre_mods_call_evaluation_safe >>
      drule_all_then strip_assume_tac marked_eval_source_typing >>
      Cases_on `x` >> gvs[eval_result_typed_def, expr_vv_res_ok_def]) >>
  rename1 `eval_expr cx e (es with gas_obs := _) = (INR exc,ee)` >>
  drule_then (mp_tac o REWRITE_RULE [gas_admissible_def])
    expr_body_pre_mods_value_admissible >>
  disch_then (qspecl_then [`gs`,`INR exc`,`ee`] mp_tac) >>
  simp[bind_def, expr_vv_res_ok_def, expr_res_ok_def]
QED

Theorem code_array_index_runtime_type:
  expr_body_pre_mods mods ce cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) ==>
  ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v
Proof
  strip_tac >> drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_then assume_tac env_consistent_type_defs_get_tenv >>
  drule_all_then strip_assume_tac (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >>
  fs[value_runtime_typed_def] >>
  qexists_tac `tv` >>
  qpat_assum `env.type_defs = get_tenv cx` (SUBST1_TAC o SYM) >> simp[]
QED

Theorem code_array_typed_immutable_place:
  eval_result_typed (env,cx,mid) r (Type (ArrayT et bd)) /\
  env.type_defs = get_tenv cx /\
  evaluate_type (get_tenv cx) (ArrayT et bd) = SOME (ArrayTV etv bd) /\
  vv_place_ptr ce cx fin s r (LocatedValue (ArrayT et bd) p) /\
  p.ptr_location = LocCode /\ (!v. r <> Value v) /\
  fin.immutables = mid.immutables ==>
  ?src id path. r = PlaceR (ImmutablePlace src id path) /\
    runtime_place_typed cx fin (ImmutablePlace src id path) (ArrayTV etv bd)
Proof
  strip_tac >> Cases_on `r` >> gvs[vv_place_ptr_def, slot_loc_def, eval_result_typed_def] >>
  rename1 `runtime_place_typed cx mid pl _` >> Cases_on `pl` >>
  gvs[slot_loc_def,AllCaseEqs()] >>
  qpat_x_assum `runtime_place_typed cx mid _ _` mp_tac >>
  Cases_on `ALOOKUP mid.immutables cx.txn.target` >>
  simp[runtime_place_typed_immutable,get_immutables_def,get_address_immutables_def,
       lift_option_type_def,bind_def,return_def,raise_def]
QED

Theorem code_array_select_in_bounds:
  r = PlaceR (ImmutablePlace src id path) /\
  runtime_place_typed cx fin (ImmutablePlace src id path) (ArrayTV etv bd) /\
  read_result cx r fin = (INL (ArrayV av),fin) /\
  array_index (ArrayTV etv bd) av i = SOME v ==>
  ?child. select_result cx ty r (ValueSubscript (IntV i)) fin = (INL child,fin) /\
    read_result cx child fin = (INL v,fin) /\ (!x. child <> Value x)
Proof
  strip_tac >> gvs[] >>
  `evaluate_subscripts (ArrayTV etv bd) (ArrayV av) [ValueSubscript (IntV i)] = INL v` by
    simp[evaluate_array_subscript_result] >>
  drule_all_then strip_assume_tac select_typed_immutable_read >> simp[]
QED

Theorem code_array_select_out_of_bounds:
  r = PlaceR (ImmutablePlace src id path) /\
  runtime_place_typed cx fin (ImmutablePlace src id path) (ArrayTV etv bd) /\
  read_result cx r fin = (INL (ArrayV av),fin) /\
  (!al. av = SArrayV al ==> ?n. bd = Fixed n) /\ ~valid_index (ArrayTV etv bd) av i ==>
  select_result cx ty r (ValueSubscript (IntV i)) fin =
    (INR (Error (RuntimeError "evaluate_subscripts array_index")),fin)
Proof
  strip_tac >> drule_all_then assume_tac evaluate_array_subscript_oob >> gvs[] >>
  irule select_nonstorage_place_error >> simp[] >>
  goal_assum (drule_at Any) >> simp[]
QED
