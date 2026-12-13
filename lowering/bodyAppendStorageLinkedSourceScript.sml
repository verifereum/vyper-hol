(* Source evidence for a top-level Append in a linked unit. *)
Theory bodyAppendStorageLinkedSource
Ancestors
  bodyAppendStorageFacts bodyInvCodeProps exprBodyPreProps exprSimHypsDefs
  linkedStorageMetadataProps allocLimits vyperSubscriptOverlap bodyStorageMetadata
  bodySim typedMemoryCopy vyperTypeEnv vyperTypeInvariants vyperStorageWritePreservation
  moduleVariableKeyProps bodyInvMetadataProps list alist finite_map

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> drule_then assume_tac expr_sim_inv_mods_env >>
  fs[type_place_target_TopLevelNameTarget]
  >- (
    `IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by
      (first_x_assum irule >> simp[accesses_stmt_def, accesses_expr_def]) >>
    `FLOOKUP env.bare_globals (src,id) = SOME (ArrayT elem (Dynamic cap))` by
      (qpat_assum `env_consistent env cx es`
         (strip_assume_tac o REWRITE_RULE [env_consistent_def, env_context_consistent_def]) >>
       qpat_assum `!src id ty. FLOOKUP env.bare_global_assignable _ = SOME _ ==> _`
         (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
    `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` by
      (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
       qpat_assum `!src id ty. FLOOKUP env.bare_globals _ = SOME _ /\ _ ==> _`
         (qspecl_then [`src`,`id`,`ArrayT elem (Dynamic cap)`] mp_tac) >>
       (impl_tac >- simp[]) >> disch_then (mp_tac o CONJUNCT2) >>
       (impl_tac >- first_assum ACCEPT_TAC) >>
       POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
    fs[stmt_exprs_ok_def, alloc_limits_stmt_def, target_in_immutables_def]) >>
  drule_all_then strip_assume_tac env_consistent_toplevel_storage_static >>
  gvs[optionTheory.IS_SOME_EXISTS] >>
  drule_then strip_assume_tac find_var_decl_storage_mem >>
  gvs[] >> drule_then strip_assume_tac vyperTypeValuesTheory.evaluate_type_ArrayT_cases >>
  simp[] >> metis_tac[]
QED
*)
Theorem append_linked_storage_target:
  expr_sim_inv_mods mods cenv cx env es /\
  type_place_target env (TopLevelNameTarget (src,id)) =
    SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append (TopLevelNameTarget (src,id)) e) /\
  type_stmt env ret_ty (Append (TopLevelNameTarget (src,id)) e) = SOME env' /\
  (!key. MEM (WriteAcc (StateRef key))
            (accesses_stmt (Append (TopLevelNameTarget (src,id)) e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) ==>
  ?ts tr slot tv.
    get_module_code cx src = SOME ts /\
    find_var_decl_by_name id ts = SOME (StorageVarDecl tr (ArrayT elem (Dynamic cap)),id) /\
    lookup_var_slot_from_layout cx tr src id = SOME slot /\
    evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME (ArrayTV tv (Dynamic cap))
Proof
  strip_tac >>
  `FLOOKUP env.bare_globals (src,id) = NONE` by
    (qpat_assum `type_stmt _ _ _ = SOME _`
       (mp_tac o ONCE_REWRITE_RULE [vyperTypeSystemTheory.type_stmt_def]) >>
     asm_rewrite_tac[vyperTypeSystemTheory.target_mutable_def] >> simp[]) >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  `FLOOKUP env.bare_global_assignable (src,id) = NONE` by
    (Cases_on `FLOOKUP env.bare_global_assignable (src,id)` >> simp[] >>
     fs[env_consistent_def, env_context_consistent_def] >>
     qpat_x_assum `!src id ty. FLOOKUP env.bare_global_assignable _ = _ ==> _`
       (qspecl_then [`src`,`id`,`x`] mp_tac) >> simp[]) >>
  fs[type_place_target_TopLevelNameTarget] >>
  drule_all_then strip_assume_tac env_consistent_toplevel_storage_static >>
  gvs[optionTheory.IS_SOME_EXISTS] >>
  drule_then strip_assume_tac find_var_decl_storage_mem >>
  gvs[] >> drule_then strip_assume_tac vyperTypeValuesTheory.evaluate_type_ArrayT_cases >>
  simp[] >> metis_tac[]
QED

Theorem append_linked_storage_geometry:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env es /\
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (StorageVarDecl tr (ArrayT elem (Dynamic cap)),id) /\
  evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME (ArrayTV tv (Dynamic cap)) ==>
  cenv.ce_module_var_type (src,id) = SOME (ArrayT elem (Dynamic cap)) /\
  cenv.ce_hashmap_info (src,id) = NONE /\ cenv.ce_module_dynarray_capacity (src,id) = cap /\
  evaluate_type (get_tenv cx) elem = SOME tv /\ 0 < type_slot_size tv /\
  cap < dimword (:256) /\ type_memory_bytes cenv elem = type_memory_size tv
Proof
  strip_tac >>
  `ALOOKUP mods src = SOME ts` by metis_tac[contract_inv_module_codes] >>
  drule_all_then strip_assume_tac body_inv_storage_var_types_mods >>
  drule_then strip_assume_tac find_var_decl_storage_mem >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) ts))` by
    metis_tac[contract_inv_unqualified_variable_keys] >>
  drule_all_then assume_tac supportedNameRootTheory.supported_variable_decl_distinct_mem >>
  drule_all_then assume_tac body_append_capacity_lookup_mods >>
  drule_then strip_assume_tac evaluate_type_ArrayTV_inv >> fs[] >>
  `cap <= cap * type_slot_size tv` by
    (Cases_on `type_slot_size tv` >> simp[arithmeticTheory.MULT_CLAUSES]) >>
  `cap < dimword (:256)` by
    (qpat_assum `type_slot_size (ArrayTV tv (Dynamic cap)) < _` mp_tac >>
     qpat_assum `cap <= cap * _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [vyperValueTheory.type_slot_size_def, vyperASTTheory.bound_length_def] >>
     decide_tac) >>
  simp[] >>
  irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
  fs[expr_sim_inv_mods_def] >> rpt strip_tac >>
  qpat_assum `!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==> _`
    (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC
QED
