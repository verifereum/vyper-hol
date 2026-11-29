(* Source and compiler metadata for an allocated immutable AugAssign root. *)
Theory augAssignLinkedImmutableEntry
Ancestors
  bodyFullTargetRoots bodyImmutableAugAssignFacts immutableRegionTypingProps
  moduleVariableKeyProps supportedDecls supportedProgram supportedTypes
  supportedNameRoot bodyCallSupport targetPlaceSim
  stmtSimAugAssignPlace vyperTypeInvariants vyperTypeEnv vyperSubscriptOverlap
  vyperTypeSystem bodyInvSplit bodyInvCodeProps exprBodyPreProps exprSimHypsDefs
  finite_map list alist vyperState

Theorem augassign_linked_immutable_root:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\
  immutable_root cx (TopLevelNameTarget (src,id)) /\
  type_stmt env ret_ty (AugAssign ty (TopLevelNameTarget (src,id)) bop e) = SOME env' /\
  (IS_SOME (FLOOKUP env.bare_global_assignable (src,id)) ==>
   IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))) ==>
  cx.in_deploy /\ cenv.ce_is_ctor /\ ~cx_const_name_mods mods (src,id) /\
  FLOOKUP env.bare_globals (src,id) = SOME ty /\
  ?ts off. ALOOKUP mods src = SOME ts /\
    supported_immutable_type ts (NONE,id) = SOME ty /\
    FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
    cenv.ce_module_var_type (src,id) = SOME ty
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac (cj 1 aug_place_typing) >>
  `IS_SOME (type_place_target env (TopLevelNameTarget (src,id)))` by simp[] >>
  drule_all_then strip_assume_tac typed_immutable_target_root >>
  gvs[target_root_def] >>
  `root_ty = ty` by gvs[type_place_target_TopLevelNameTarget] >>
  qpat_x_assum `root_ty = ty` SUBST_ALL_TAC >>
  `IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by simp[] >>
  `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
     qpat_assum `!src id ty. _ /\ (~cx_const_name_mods _ _ \/ _) ==> _`
       (qspecl_then [`src`,`id`,`ty`] mp_tac) >> simp[] >> metis_tac[]) >>
  drule_then assume_tac contract_inv_immutable_section_layout >>
  `?bytes. immutable_region_mods mods src id off bytes` by
    (qpat_assum `immutable_section_layout_mods _ _`
       (qspecl_then [`src`,`id`,`off`] mp_tac o cj 1 o
        REWRITE_RULE [immutable_section_layout_mods_def]) >> simp[]) >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  qpat_assum `immutable_region_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [immutable_region_mods_def]) >>
  gvs[] >>
  rename1 `supported_immutable_type (pre ++ [VariableDecl vis Immutable id declared slot] ++ post) _ = _` >>
  qabbrev_tac `owner_tops = pre ++ [VariableDecl vis Immutable id declared slot] ++ post` >>
  `ALOOKUP mods src = SOME owner_tops` by (qunabbrev_tac `owner_tops` >> simp[]) >>
  `MEM (VariableDecl vis Immutable id declared slot) owner_tops` by simp[Abbr `owner_tops`] >>
  `declared = ty` by (drule_all immutable_decl_bare_global_mods >> simp[]) >>
  qpat_x_assum `declared = ty` SUBST_ALL_TAC >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) owner_tops))` by
    (drule_then (qspecl_then [`src`,`owner_tops`] mp_tac) contract_inv_unqualified_variable_keys >> simp[]) >>
  `supported_variable_decl owner_tops (NONE,id) = SOME (vis,Immutable,ty,slot)` by
    metis_tac[supported_variable_decl_distinct_mem] >>
  `supported_module_headers owner_tops` by
    (qpat_assum `contract_inv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [contract_inv_def]) >>
     qpat_assum `!src tops. ALOOKUP mods src = SOME tops ==> supported_module_headers tops /\ _`
       (qspecl_then [`src`,`owner_tops`] mp_tac) >> simp[]) >>
  `supported_value_type owner_tops ty` by
    (qpat_assum `supported_module_headers owner_tops`
       (strip_assume_tac o REWRITE_RULE [supported_module_headers_def, EVERY_MEM]) >>
     qpat_assum `!x. MEM x owner_tops ==> supported_module_declaration_header owner_tops x`
       (qspec_then `VariableDecl vis Immutable id ty slot` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp[NoAsms, supported_module_declaration_header_def, supported_declaration_header_def]) >>
  simp[supported_immutable_type_def]
QED

Theorem augassign_linked_immutable_value:
  expr_sim_inv_mods mods cenv cx env es /\ FLOOKUP env.bare_globals (src,id) = SOME ty ==>
  ?ts imms tv v.
    get_module_code cx src = SOME ts /\ find_var_decl_by_name id ts = NONE /\
    ALOOKUP es.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables src imms) id = SOME (tv,v) /\
    evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v
Proof
  strip_tac >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_all_then strip_assume_tac env_consistent_bare_global_find_NONE >>
  drule_all_then strip_assume_tac env_consistent_bare_global_ready_src >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >> gvs[get_source_immutables_def] >>
  Cases_on `FLOOKUP (get_source_immutables src x) id` >> gvs[get_source_immutables_def] >>
  rename1 `_ = SOME entry` >> PairCases_on `entry` >>
  qexistsl_tac [`entry0`,`entry1`] >> simp[] >>
  conj_tac
  >- (fs[env_consistent_def, env_immutables_consistent_def,
         get_source_immutables_def] >> metis_tac[]) >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all state_well_typed_immutables_ALOOKUP >>
  strip_tac >> drule imms_well_typed_get_source_immutables >>
  simp[get_source_immutables_def] >> metis_tac[]
QED
