(* Linked source readiness and reached typing for a framed memory-array read. *)
Theory bodyFullSubscriptFramedMemorySource
Ancestors
  bodyFullSubscriptUnframedTyping bodyFullSubscriptSlotSource
  exprSimSubscriptArraySource exprSimTopLevelProps exprBodyPreProps
  exprSimHypsDefs exprLoweringProps exprLowering vyperAST
  vyperInterpreter vyperState context compileEnv
  allocLimits supportedExprTraverse vyperTypeCallGraph vyperExprEffects list

Theorem framed_memory_base_pre_mods:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  ~array_slot_base cenv obj ==>
  expr_body_pre_mods mods cenv cx env obj es
Proof
  strip_tac >>
  drule_all_then strip_assume_tac linked_array_subscript_base_typed >>
  qpat_x_assum `expr_body_pre_mods _ _ _ _ (Subscript _ _ _) _` mp_tac >>
  simp[expr_body_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
       int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
       supported_expr_exists_def] >>
  metis_tac[]
QED

Theorem framed_memory_marked_read_type:
  expr_body_pre_mods mods cenv cx env obj es /\
  expr_type obj = ArrayT et (Fixed n) /\
  eval_expr cx obj (es with gas_obs := gs) = (INL r,mid) /\
  read_result cx r mid = (INL av,mid) ==>
  ?etv kvs. evaluate_type (get_tenv cx) (ArrayT et (Fixed n)) =
                SOME (ArrayTV etv (Fixed n)) /\
            evaluate_type (get_tenv cx) et = SOME etv /\
            av = ArrayV (SArrayV kvs) /\
            value_has_type (ArrayTV etv (Fixed n)) av
Proof
  strip_tac >>
  `expr_body_pre_mods mods cenv cx env obj (es with gas_obs := gs)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `bind (eval_expr cx obj) (read_result cx) (es with gas_obs := gs) = (INL av,mid)` by
    simp[bind_def] >>
  qpat_x_assum `expr_body_pre_mods mods cenv cx env obj es` kall_tac >>
  `expr_sim_inv_mods mods cenv cx env mid /\
   value_runtime_typed env (expr_type obj) av` by
    metis_tac[bodySimStmtFactsTheory.expr_body_pre_eval_mods,ETA_AX] >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env,vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
  qpat_x_assum `evaluate_type _ (expr_type obj) = _` mp_tac >> simp[] >> strip_tac >>
  drule_then strip_assume_tac vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> gvs[] >>
  Cases_on `av` >> fs[vyperTypingTheory.value_has_type_inv] >>
  rename1 `value_has_type (ArrayTV _ _) (ArrayV a)` >>
  Cases_on `a` >> gvs[vyperTypingTheory.value_has_type_inv]
QED

Theorem framed_memory_raw_layout:
  expr_sim_inv_mods mods ce cx env mid /\
  eval_result_typed (env,cx,mid) r (Type ty) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  vv_place_ptr ce cx mid u r (LocatedValue ty p) /\ p.ptr_location = LocMemory /\
  read_result cx r mid = (INL v,mid) /\ eval_operand p.ptr_operand u = SOME a /\
  (!tr slot stv. r <> PlaceR (StoragePlace tr slot stv)) ==>
  (r = Value v \/ ?id path. r = PlaceR (MemoryPlace id path) /\
     runtime_place_typed cx mid (MemoryPlace id path) tv /\ popped_keys_indexed mid.scopes) /\
  (!id path. r = PlaceR (MemoryPlace id path) ==>
     place_ptr_rel ce cx u r a (SOME LocMemory) (Type ty))
Proof
  strip_tac >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env,vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  Cases_on `r` >> fs[vyperTypeInvariantsTheory.eval_result_typed_def,read_result_def,return_def] >>
  rename1 `PlaceR pl` >> Cases_on `pl` >>
  fs[loweringPostsTheory.vv_place_ptr_def] >>
  rename1 `runtime_place_typed cx mid (MemoryPlace id path) tv` >>
  `popped_keys_indexed mid.scopes` by fs[expr_sim_inv_mods_def] >>
  simp[loweringPostsTheory.place_ptr_rel_def] >>
  qpat_x_assum `runtime_place_typed _ _ _ _` mp_tac >>
  simp[vyperPlaceTypingTheory.runtime_place_typed_memory] >> strip_tac >>
  `evaluate_type (get_tenv cx) t0 = SOME entry.type` by
    (fs[expr_sim_inv_mods_def,vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_scopes_consistent_def] >>
     `?lt. FLOOKUP env.var_types id = SOME lt` by
       (qpat_x_assum `!x e. lookup_scopes x mid.scopes = SOME e ==> IS_SOME _`
          (mp_tac o Q.SPECL [`id`,`entry`]) >>
        simp[] >> REWRITE_TAC [optionTheory.IS_SOME_EXISTS]) >>
     `lt = t0` by
       (qpat_x_assum `!x ty. FLOOKUP env.var_types x = SOME ty ==> ce.ce_var_type x = _`
          (mp_tac o Q.SPECL [`id`,`lt`]) >> simp[]) >>
     qpat_assum `!x ty en. FLOOKUP env.var_types x = SOME ty /\ _ ==> _`
       (mp_tac o Q.SPECL [`id`,`lt`,`entry`]) >> simp[]) >>
  drule_then strip_assume_tac exprSimPropsTheory.mem_path_offset_sound >>
  gvs[] >> metis_tac[]
QED

Theorem framed_memory_place_vars:
  place_ptr_rel ce cx u (PlaceR (MemoryPlace id path)) a (SOME LocMemory) (Type ty) /\
  wb_frame ce mid fin sm u q /\ local_ptrs_reserved ce sm ==>
  place_ptr_rel ce cx q (PlaceR (MemoryPlace id path)) a (SOME LocMemory) (Type ty)
Proof
  simp[loweringPostsTheory.place_ptr_rel_def,loweringPostsTheory.wb_frame_def,
       loweringStateRelDefsTheory.local_ptrs_reserved_def] >> metis_tac[]
QED
