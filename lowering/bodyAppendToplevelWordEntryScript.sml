(* Source and compiler metadata at a qualified top-level array target. *)
Theory bodyAppendToplevelWordEntry
Ancestors
  bodyAppendLocalCopySource bodyAppendStorageFacts bodyInvCodeProps
  targetPlaceSim vyperTypeEnv supportedNameRoot linkedStorageMetadataProps
  exprSimHypsDefs exprBodyPreProps bodyStorageMetadata vyperTypeInvariants
  vyperTypeSystem option bodyInvSplit vyperValue finite_map words
  list bodySim

Theorem append_toplevel_word_layout_mods:
  contract_inv mods exps ctx cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_place_target env (TopLevelNameTarget (src,id)) =
    SOME (Type (ArrayT elem (Dynamic cap))) /\
  type_stmt env ret_ty (Append (TopLevelNameTarget (src,id)) e) = SOME env' /\
  is_word_type elem ==>
  ?ts tr rslot tv.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr (ArrayT elem (Dynamic cap)),id) /\
    lookup_var_slot_from_layout cx tr src id = SOME rslot /\
    cenv.ce_module_var_type (src,id) = SOME (ArrayT elem (Dynamic cap)) /\
    cenv.ce_hashmap_info (src,id) = NONE /\
    cenv.ce_module_dynarray_capacity (src,id) = cap /\
    evaluate_type (get_tenv cx) elem = SOME tv /\
    type_slot_size (ArrayTV tv (Dynamic cap)) < dimword (:256) /\
    (!st. eval_target_place cx (TopLevelNameTarget (src,id)) st =
      (INL (StoragePlace tr (n2w rslot) (ArrayTV tv (Dynamic cap))),
       st with storage_trace := st.storage_trace ++ [StorageRoot tr rslot (ArrayTV tv (Dynamic cap))]))
Proof
  strip_tac >>
  `FLOOKUP env.bare_globals (src,id) = NONE` by
    gvs[Once type_stmt_def, target_mutable_def] >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  `FLOOKUP env.bare_global_assignable (src,id) = NONE` by
    (Cases_on `FLOOKUP env.bare_global_assignable (src,id)` >>
     gvs[env_consistent_def, env_context_consistent_def] >> metis_tac[SOME_11, NOT_SOME_NONE]) >>
  `FLOOKUP env.toplevel_vtypes (src,id) = SOME (Type (ArrayT elem (Dynamic cap)))` by
    fs[type_place_target_TopLevelNameTarget] >>
  drule_all_then strip_assume_tac env_consistent_toplevel_storage_static >> gvs[] >>
  drule_then strip_assume_tac find_var_decl_storage_mem >> gvs[] >>
  `ALOOKUP mods src = SOME ts` by metis_tac[contract_inv_module_codes] >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) ts))` by
    fs[contract_inv_def] >>
  drule_all_then assume_tac supported_variable_decl_distinct_mem >>
  drule_all_then strip_assume_tac body_append_root_metadata_mods >>
  gvs[IS_SOME_EXISTS] >>
  qpat_x_assum `evaluate_type _ (ArrayT _ _) = SOME _` mp_tac >>
  simp[Once evaluate_type_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  gen_tac >> irule append_storage_target_eval >>
  goal_assum (drule_at Any) >> simp[Once evaluate_type_def]
QED
