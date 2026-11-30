(* Resolve the owner of an allocated immutable at an exact-layout tuple head. *)
Theory tupleExactImmutableRoot
Ancestors
  bodyFullTargetRoots bodyInvSplit bodyInvCodeProps tupleImmutableHeadSource
  immutableRegionTypingProps moduleVariableKeyProps bodyStorageMetadata
  supportedDecls supportedProgram supportedTypes supportedNameRoot bodyCallSupport
  vyperTypeEnv vyperTypeSystem
  targetPlaceSim exprSimHypsDefs finite_map list alist

Theorem tuple_exact_immutable_root:
  contract_inv mods exps ctx ce cx /\ module_body_inv mods ce.ce_module tops ce cx /\
  expr_sim_inv_mods mods ce cx env st /\
  immutable_root cx (TopLevelNameTarget (src,id)) /\
  well_typed_atarget env (BaseTarget (TopLevelNameTarget (src,id))) ty /\
  (IS_SOME (FLOOKUP env.bare_global_assignable (src,id)) ==>
   IS_SOME (FLOOKUP ce.ce_module_vars (src,id))) ==>
  cx.in_deploy /\ ce.ce_is_ctor /\ ~cx_const_name_mods mods (src,id) /\
  FLOOKUP env.bare_globals (src,id) = SOME ty /\
  IS_SOME (FLOOKUP ce.ce_module_vars (src,id)) /\
  ce.ce_module_var_type (src,id) = SOME ty /\
  ?ts off. ALOOKUP mods src = SOME ts /\
     supported_immutable_type ts (NONE,id) = SOME ty /\
     FLOOKUP ce.ce_module_vars (src,id) = SOME (ImmutableLoc off)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `type_place_target env (TopLevelNameTarget (src,id)) = SOME (Type ty)` by
    fs[well_typed_atarget_def,well_typed_target_def] >>
  `IS_SOME (type_place_target env (TopLevelNameTarget (src,id)))` by simp[] >>
  drule_all_then strip_assume_tac typed_immutable_target_root >>
  gvs[target_root_def] >>
  `root_ty = ty` by fs[type_place_target_TopLevelNameTarget] >>
  qpat_x_assum `root_ty = ty` SUBST_ALL_TAC >>
  `IS_SOME (FLOOKUP ce.ce_module_vars (src,id))` by simp[] >>
  drule_all_then strip_assume_tac tuple_immutable_head_layout >>
  `?bytes. immutable_region_mods mods src id off bytes` by
    (drule_then (mp_tac o CONJUNCT1 o REWRITE_RULE [immutable_section_layout_mods_def])
       contract_inv_immutable_section_layout >>
     disch_then (qspecl_then [`src`,`id`,`off`] mp_tac) >> simp[]) >>
  qpat_assum `immutable_region_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [immutable_region_mods_def]) >>
  rename1 `ALOOKUP mods src = SOME ts` >>
  rename1 `ts = pre ++ VariableDecl vis Immutable id dty slot :: post` >>
  `MEM (VariableDecl vis Immutable id dty slot) ts` by simp[] >>
  `dty = ty` by (drule_all immutable_decl_bare_global_mods >> simp[]) >>
  qpat_x_assum `dty = ty` SUBST_ALL_TAC >>
  drule_all_then assume_tac contract_inv_unqualified_variable_keys >>
  `supported_variable_decl ts (NONE,id) = SOME (vis,Immutable,ty,slot)` by
    metis_tac[supported_variable_decl_distinct_mem] >>
  `supported_module_headers ts` by
    (qpat_assum `contract_inv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[contract_inv_def]) >>
     qpat_assum `!src tops. ALOOKUP mods src = SOME tops ==> supported_module_headers tops /\ _`
       (qspecl_then [`src`,`ts`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `supported_value_type ts ty` by
    (qpat_assum `supported_module_headers ts`
       (strip_assume_tac o REWRITE_RULE[supported_module_headers_def, EVERY_MEM]) >>
     qpat_assum `!x. MEM x ts ==> supported_module_declaration_header ts x`
       (qspec_then `VariableDecl vis Immutable id ty slot` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp[NoAsms,supported_module_declaration_header_def,supported_declaration_header_def]) >>
  qpat_x_assum `ts = _` kall_tac >> simp[supported_immutable_type_def]
QED
