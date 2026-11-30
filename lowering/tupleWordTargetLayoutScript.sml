(* Layout facts for exact tuple writes to locals and linked storage words. *)
Theory tupleWordTargetLayout
Ancestors
  tupleTargetStoreProps targetPlaceSim exprSimHypsDefs exprBodyPreProps
  exprSimTopLevelProps exprSimFieldLayout exprSimAttributeFields
  stmtSimAssignAttr stmtSimDeclStore internalReturnMemoryMem
  vyperTypeEnv vyperTypeEvalCaseProofs vyperPlaceResultTyping
  vyperTypeInvariants vyperTypeSystem vyperValue finite_map

Theorem tuple_local_exact_layout_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  FLOOKUP env.var_types id = SOME ty /\ 0 < type_memory_bytes cenv ty /\
  well_typed_atarget env (BaseTarget (NameTarget id)) ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v ==>
  tuple_target_aligned cenv cx (BaseTarget (NameTarget id)) ty tv /\
  tuple_target_layout es.scopes (BaseTarget (NameTarget id)) ty tv v
Proof
  strip_tac >>
  drule_all_then strip_assume_tac expr_sim_inv_local_mods >>
  `cenv.ce_var_type id = SOME ty` by fs[expr_sim_inv_mods_def] >>
  `type_memory_bytes cenv ty = type_memory_size tv` by
    (drule expr_sim_inv_mods_memory_layout >>
     disch_then (drule_then ACCEPT_TAC o cj 3)) >>
  conj_tac >- (simp[tuple_target_aligned_local] >> metis_tac[]) >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  `entry.assignable` by
    (fs[tuple_target_base_type, type_place_target_NameTarget,
        env_consistent_def, env_scopes_consistent_def] >>
     qpat_assum `!id. FLOOKUP env.var_assignable id = SOME T ==> ?entry. _`
       (qspec_then `id` (drule_then strip_assume_tac)) >>
     gvs[optionTheory.SOME_11]) >>
  `entry.type = tv` by metis_tac[optionTheory.SOME_11] >>
  simp[tuple_target_layout_local] >> metis_tac[store_lays_out_typed]
QED

Theorem tuple_linked_storage_word_layout:
  expr_sim_inv_mods mods cenv cx env es /\
  storage_vars_rel cenv cx /\ transient_vars_rel cenv cx /\
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr ty,id) /\
  lookup_var_slot_from_layout cx tr src id = SOME slot /\
  is_word_type ty /\ evaluate_type (get_tenv cx) ty = SOME tv ==>
  tuple_target_aligned cenv cx (BaseTarget (TopLevelNameTarget (src,id))) ty tv /\
  tuple_target_layout es.scopes (BaseTarget (TopLevelNameTarget (src,id))) ty tv v
Proof
  strip_tac >>
  drule_all_then assume_tac toplevel_storage_ce_vars >>
  `cenv.ce_hashmap_info (src,id) = NONE /\ cenv.ce_module_var_type (src,id) = SOME ty` by
    (fs[expr_sim_inv_mods_def] >> first_x_assum (drule_all_then ACCEPT_TAC)) >>
  simp[tuple_target_aligned_toplevel, tuple_target_layout_def] >>
  goal_assum (drule_at Any) >> simp[] >> qexists_tac `slot` >> simp[]
QED

Theorem tuple_linked_storage_field_layout:
  expr_sim_inv_mods mods cenv cx env es /\
  storage_vars_rel cenv cx /\ transient_vars_rel cenv cx /\
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr (StructT sid),id) /\
  lookup_var_slot_from_layout cx tr src id = SOME slot /\
  FLOOKUP env.bare_global_assignable (src,id) = NONE /\
  type_place_target env (AttributeTarget (TopLevelNameTarget (src,id)) fld) = SOME (Type ty) /\
  is_word_type ty /\ evaluate_type (get_tenv cx) ty = SOME tv ==>
  tuple_target_aligned cenv cx
    (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) ty tv /\
  tuple_target_layout es.scopes
    (BaseTarget (AttributeTarget (TopLevelNameTarget (src,id)) fld)) ty tv v
Proof
  strip_tac >>
  drule_all_then assume_tac toplevel_storage_ce_vars >>
  `cenv.ce_hashmap_info (src,id) = NONE /\
   cenv.ce_module_var_type (src,id) = SOME (StructT sid)` by
    (fs[expr_sim_inv_mods_def] >> first_x_assum (drule_all_then ACCEPT_TAC)) >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_then assume_tac env_consistent_type_defs_get_tenv >>
  gvs[type_place_target_AttributeTarget, type_place_target_TopLevelNameTarget] >>
  drule_all_then strip_assume_tac env_consistent_toplevel_storage_static >>
  gvs[] >>
  qpat_x_assum `IS_SOME (evaluate_type _ (StructT sid))`
    (qx_choose_then `stv` assume_tac o SRULE [optionTheory.IS_SOME_EXISTS]) >>
  drule_then (map_every assume_tac o CONJUNCTS) expr_sim_inv_mods_memory_layout >>
  drule_all_then strip_assume_tac attribute_type_struct_field_consistent >>
  `?fs. evaluate_type (get_tenv cx) (StructT sid) = SOME (StructTV fs) /\
        fields_layout (get_struct_fields cenv.ce_struct_fields (nsid_to_string sid)) fs` by
    (drule struct_fields_layout_consistent >>
     disch_then (qspecl_then [`sid`, `stv`] mp_tac) >> simp[] >>
     disch_then irule >> rpt strip_tac >>
     first_x_assum (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  drule_all_then strip_assume_tac struct_field_type_consistent >>
  gvs[] >> drule_then strip_assume_tac struct_field_slot_exists >>
  drule_all_then assume_tac struct_field_offset_slots_eq >>
  simp[tuple_target_aligned_field, tuple_target_layout_def] >> metis_tac[]
QED
