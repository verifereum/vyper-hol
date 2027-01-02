Theory bodyAttributeCountedSelection
Ancestors
  bodyFieldMemoryProps[qualified] exprSimAttributeProps valueEncodingDefs
  bodyAttributeTypedSelectionMods exprSimAbiDecodeCompose
  bodyFullAssignAttrStorageSource internalReturnMemoryMem exprBodyPreProps
  bodySimStmtFacts exprSimHypsDefs exprSimAttributeFields
  bodyPtrAttributeSource loweringPosts exprSimAttribute
  vyperTyping vyperTypeSystem vyperValue vyperInterpreter vyperState
  valueEncodingTyping vyperTypeEvalCaseProofs vyperTypeExprSoundness exprSimFieldLayout

Theorem attribute_counted_selection:
  expr_body_pre_mods mods ce cx env (Attribute ann obj fld) es /\
  eval_expr cx obj (es with gas_obs := gs) = (INL raw,ee) /\
  vv_post H ctx func ce cx obj es sa sm s0 ee raw bvv s ==>
  ?sid fs ftv vals fv tv' w.
    expr_type obj = StructT sid /\ post_value_type ce obj = StructT sid /\
    evaluate_type (get_tenv cx) (StructT sid) = SOME (StructTV fs) /\
    evaluate_type (get_tenv cx) ann = SOME ftv /\
    fields_layout (get_struct_fields ce.ce_struct_fields (nsid_to_string sid)) fs /\
    struct_has_type fs vals /\ ALOOKUP fs fld = SOME ftv /\
    ALOOKUP vals fld = SOME fv /\ (vv_loc bvv = LocMemory ==> val_wf ftv fv) /\
    read_result cx raw ee = (INL (StructV vals),ee) /\
    read_result cx tv' ee = (INL fv,ee) /\
    select_result cx (StructT sid) raw (AttrSubscript fld) ee = (INL tv',ee) /\
    eval_operand (vv_operand bvv) s = SOME w /\
    eval_result_typed (env,cx,ee) raw (Type (StructT sid)) /\
    expr_sim_inv_mods mods ce cx env ee /\ type_memory_bytes ce ann = type_memory_size ftv
Proof
  strip_tac >> drule_then assume_tac attribute_body_pre_child_mods >>
  drule_all assign_attr_rhs_typed_mods >> simp[] >> strip_tac >>
  `well_typed_expr env (Attribute ann obj fld)` by
    (irule expr_body_pre_mods_well_typed >> goal_assum (drule_at Any)) >>
  `?sid. expr_type obj = StructT sid` by
    (fs[Once well_typed_expr_def, attribute_type_ok_def] >>
     Cases_on `expr_type obj` >> gvs[attribute_type_def] >>
     rename1 `attribute_type _ (BaseT bt) _ = SOME _` >>
     Cases_on `bt` >> gvs[attribute_type_def]) >>
  `?fs. rty = StructTV fs` by gvs[AllCaseEqs(), vyperValueTheory.evaluate_type_def] >>
  `?v w. read_result cx raw ee = (INL v,ee) /\ eval_operand (vv_operand bvv) s = SOME w` by
    (irule attribute_vv_holds_read_operand >> fs[vv_post_def] >> goal_assum (drule_at Any)) >>
  `value_has_type (StructTV fs) v` by gvs[] >>
  drule_then strip_assume_tac struct_value_shape >> gvs[] >>
  `expr_sim_inv_mods mods ce cx env ee` by
    (irule expr_sim_inv_mods_eval_result >>
     qexistsl_tac [`obj`,`es with gas_obs := gs`,`INL raw`] >>
     fs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `select_result cx (StructT sid) raw (AttrSubscript fld) ee` >>
  rename1 `_ = (res,es1)` >>
  `eval_expr cx (Attribute ann obj fld) (es with gas_obs := gs) = (res,es1)` by
    simp[eval_expr_attribute, bind_def] >>
  `!m. res <> INR (Error (TypeError m))` by
    (drule_all (Q.INST [`e` |-> `Attribute ann obj fld`] (SPEC_ALL assign_attr_rhs_typed_mods)) >>
     Cases_on `res` >> simp[no_type_error_result_def]) >>
  drule_all_then strip_assume_tac select_attr_read >> gvs[] >>
  `expr_body_pre_mods mods ce cx env (Attribute ann obj fld) (es with gas_obs := gs)` by
    simp[abi_decode_pre_mods_gas_obs] >>
  `select_result cx (expr_type obj) raw (AttrSubscript fld) ee = (INL tv',ee)` by simp[] >>
  drule_all_then strip_assume_tac attribute_typed_selection_mods >> gvs[] >>
  `vv_loc bvv = LocMemory ==> val_wf ftv fv` by
    (strip_tac >>
     `vv_at ce cx (StructT sid) sa sm ee raw bvv s` by fs[vv_post_def] >>
     drule_all_then assume_tac (cj 1 bodyFieldMemoryPropsTheory.body_base_memory_at_struct) >>
     fs[valueEncodingDefsTheory.val_wf_def] >> drule_all_then ACCEPT_TAC fields_val_wf_field) >>
  `type_memory_bytes ce ann = type_memory_size ftv` by
    (drule expr_sim_inv_mods_memory_layout >> simp[]) >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[]
QED
