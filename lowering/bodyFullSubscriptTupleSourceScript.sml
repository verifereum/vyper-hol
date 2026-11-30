Theory bodyFullSubscriptTupleSource
Ancestors
  exprSimTuple bodyPtrAttributeSource exprSimHypsDefs loweringPosts
  vyperInterpreter vyperValue vyperAST vyperState vyperTypeSystem
  bodyFullSubscriptLinkedPre bodyFullAssignAttrStorageSource
  exprSimSubscriptArraySource bodySimStmtFacts exprBodyPreProps
  exprBodyPreCallSafetyProps vyperTypeExprSoundness vyperTypeInvariants
  vyperPlaceTyping vyperTypeABI rich_list exprSimAbiDecodeCompose
  vyperTypeEvalCaseProofs vyperContext list

(* Select the source child at the marked base endpoint, before the ADD. *)
Theorem tuple_selected_marked_source:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) (es with gas_obs := gs) /\
  expr_type obj = TupleT tys /\ post_value_type cenv obj = TupleT tys /\
  eval_expr cx obj (es with gas_obs := gs) = (INL btv,ee) /\
  vv_post H ctx func cenv cx obj es sa sb s0 ee btv bvv q ==>
  ?ity k tvs vs tv'.
    idx = Literal ity (IntL (&k)) /\ ann = EL k tys /\ k < LENGTH tys /\
    evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
    OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
    LENGTH tvs = LENGTH tys /\ LENGTH vs = LENGTH tvs /\ values_have_types tvs vs /\
    read_result cx btv ee = (INL (ArrayV (TupleV vs)),ee) /\
    select_result cx (TupleT tys) btv (ValueSubscript (IntV (&k))) ee = (INL tv',ee) /\
    read_result cx tv' ee = (INL (EL k vs),ee)
Proof
  strip_tac >>
  drule_all_then assume_tac tuple_subscript_base_pre_mods >>
  `subscript_type_ok (TupleT tys) idx ann` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (Subscript _ _ _) _`
       (mp_tac o MATCH_MP expr_body_pre_mods_well_typed) >>
     simp[Once well_typed_expr_def] >> strip_tac >> gvs[] >>
     drule type_place_expr_vtype_annotation >>
     Cases_on `vt` >> gvs[subscript_vtype_def, vtype_annotation_ok_def] >>
     disch_then (SUBST_ALL_TAC o SYM) >>
     qpat_x_assum `subscript_vtype _ _ = _` mp_tac >>
     simp[subscript_vtype_def]) >>
  `?ity k. idx = Literal ity (IntL (&k)) /\ k < LENGTH tys /\ EL k tys = ann` by
    (gvs[subscript_type_ok_def] >>
     Cases_on `idx` >> gvs[] >> rename1 `Literal _ l` >> Cases_on `l` >> gvs[] >>
     rename1 `IntL n` >> qexists_tac `Num n` >> simp[integerTheory.INT_OF_NUM]) >>
  `?rty. evaluate_type (get_tenv cx) (TupleT tys) = SOME rty /\
         eval_result_typed (env,cx,ee) btv (Type (TupleT tys)) /\
         (!v. read_result cx btv ee = (INL v,ee) ==> value_has_type rty v)` by
    (qpat_assum `eval_expr _ obj _ = _`
       (mp_then (Pat `eval_expr _ _ _ = _`) mp_tac assign_attr_rhs_typed_mods) >>
     fs[abi_decode_pre_mods_gas_obs] >> disch_then drule >> simp[]) >>
  `?tvs. rty = TupleTV tvs /\ OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs` by
    (fs[vyperValueTheory.evaluate_type_def, evaluate_types_OPT_MMAP, AllCaseEqs()]) >>
  gvs[Excl "expr_body_pre_gas_obs"] >>
  `LENGTH tvs = LENGTH tys` by (drule OPT_MMAP_LENGTH >> simp[]) >>
  `vv_holds cenv cx (TupleT tys) btv bvv ee q` by
    (qhdtm_assum `vv_post` (mp_tac o REWRITE_RULE [vv_post_def]) >> simp[]) >>
  drule attribute_vv_holds_read_operand >> strip_tac >>
  drule_all_then (qx_choose_then `vs` strip_assume_tac) tuple_base_read >>
  `expr_sim_inv_mods mods cenv cx env ee` by
    (irule expr_sim_inv_mods_eval_result >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >>
     metis_tac[expr_body_pre_mods_inv, expr_body_pre_mods_call_evaluation_safe,
               expr_body_pre_mods_well_typed]) >>
  `~popped_at_elem btv k ee` by
    (`env.type_defs = get_tenv cx` by
       metis_tac[expr_sim_inv_mods_env, env_consistent_type_defs_get_tenv] >>
     `popped_keys_indexed ee.scopes` by fs[expr_sim_inv_mods_def] >>
     Cases_on `btv` >> gvs[popped_at_elem_def] >>
     rename1 `PlaceR place` >> Cases_on `place` >> gvs[popped_at_elem_def] >>
     gvs[eval_result_typed_def, runtime_place_typed_memory] >> rpt strip_tac >> gvs[] >>
     rename1 `subscripts_type entry.type path = SOME (TupleTV tvs)` >>
     drule_all lookup_scopes_popped_keys_indexed >>
     disch_then (qspec_then `path ++ [ValueSubscript (IntV (&k))]` mp_tac o
                 REWRITE_RULE [EVERY_MEM, MEM_MAP]) >>
     impl_tac >- (qexists `(path ++ [ValueSubscript (IntV (&k))],v')` >> simp[]) >>
     strip_tac >> gvs[APPEND_11_LENGTH]) >>
  Cases_on `select_result cx (TupleT tys) btv (ValueSubscript (IntV (&k))) ee` >>
  rename1 `select_result _ _ _ _ _ = (res,ef)` >>
  `eval_expr cx (Subscript (EL k tys) obj (Literal ity (IntL (&k))))
      (es with gas_obs := gs) = (res,ef)` by simp[tuple_source, bind_def] >>
  `!m. res <> INR (Error (TypeError m))` by
    (qpat_assum `eval_expr _ (Subscript _ _ _) _ = _`
       (mp_then (Pat `eval_expr _ _ _ = _`) mp_tac assign_attr_rhs_typed_mods) >>
     fs[abi_decode_pre_mods_gas_obs, no_type_error_result_def] >>
     disch_then drule >> simp[]) >>
  `k < LENGTH vs` by simp[] >>
  drule_all select_tuple_read >> strip_tac >> gvs[] >> metis_tac[]
QED
