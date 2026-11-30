(* Source evidence for a top-level Append in a linked unit. *)
Theory bodyAppendStorageLinkedSource
Ancestors
  bodyAppendStorageFacts bodyActiveStmtCallsMods bodyInvCodeProps
  exprBodyPreProps exprSimHypsDefs immutableRegionTypingProps linkedStorageMetadataProps
  vyperSubscriptOverlap allocLimits allocLimitsProps bodyExprPreFacts
  supportedStmtTraverse supportedExprTraverse supportedExprs supportedStmts
  bodySim typedMemoryCopy vyperTypeEnv vyperTypeInvariants vyperStorageWritePreservation
  moduleVariableKeyProps vyperTypeContractStaticMaps bodyStorageMetadata
  vyperTypeCallStackSoundness vyperTypeCallGraph bodyInvMetadataProps list alist finite_map

Theorem append_linked_storage_target:
  expr_sim_inv_mods mods cenv cx env es /\
  type_place_target env (TopLevelNameTarget (src,id)) =
    SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append (TopLevelNameTarget (src,id)) e) /\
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

Theorem append_linked_rhs_pre:
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods src tops cenv cx /\
  supported_stmt tops bindings (Append (TopLevelNameTarget nid) e) /\
  body_const_cells_agree mods cx env es /\ expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Append (TopLevelNameTarget nid) e) = SOME env' /\
  type_place_target env (TopLevelNameTarget nid) = SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append (TopLevelNameTarget nid) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (TopLevelNameTarget nid) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (Append (TopLevelNameTarget nid) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append (TopLevelNameTarget nid) e)) ==>
  expr_body_pre_mods mods cenv cx env e es /\
  type_widens_to env.type_defs (expr_type e) elem
Proof
  strip_tac >> drule_then strip_assume_tac append_typing_target >> gvs[] >>
  `supported_expr tops e` by fs[Once supported_stmt_def, supported_expr_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_all_then (assume_tac o cj 1) active_stmt_calls_resolve_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (qpat_assum `!bindings s ret env'. _` drule_all >>
     simp[int_calls_stmt_def, listTheory.EVERY_APPEND]) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def,
     alloc_limits_stmt_def, int_calls_stmt_def] >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  simp[contract_inv_type_env, DE_MORGAN_THM, LEFT_AND_OVER_OR, supported_expr_exists_disj] >>
  reverse conj_tac
  >- (qexists `[]` >> metis_tac[call_evaluation_safe_append_right, APPEND_NIL]) >>
  metis_tac[contract_inv_type_env]
QED
