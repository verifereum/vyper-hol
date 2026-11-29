(* Frames for a root immutable write in a linked constructor. *)
Theory immutableRootStoreLinked
Ancestors vyperTypeEnv[qualified,ignore_grammar] vyperTypeGlobalLookupSoundness[qualified,ignore_grammar] vyperTypeStatePreservation[qualified,ignore_grammar] immutableDeployAssignSourceFrame[qualified,ignore_grammar] vyperTypeSystem[qualified,ignore_grammar] vyperContext[qualified,ignore_grammar]
  immutableDeployAssignMemoryFrame immutableDeployAssignStateFrame
  immutableRegionTypingProps bodyInvSplit bodyInvCodeProps exprBodyPreProps
  exprLoweringProps loweringStateRelDefs compileEnv stateRelProj
  vyperState vyperPlaceFrames vyperTypeInvariants vyperTypeInitialState
  venomState valueEncodingProps valueMemoryTransport loweringSlice finite_map alist list

Theorem immutable_root_store_source[local]:
  env_consistent env cx es /\
  FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  write_place cx (ImmutablePlace owner id []) v es = (INL (),es') ==>
  ?imms old.
    ALOOKUP es.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables owner imms) id = SOME (tv,old) /\
    es' = es with immutables :=
      (cx.txn.target,update_immutable owner id tv v imms)::
      ADELKEY cx.txn.target es.immutables
Proof
  strip_tac >>
  `env_immutables_consistent env cx es` by fs[env_consistent_def] >>
  qpat_x_assum `env_immutables_consistent _ _ _`
    (strip_assume_tac o REWRITE_RULE [env_immutables_consistent_def]) >>
  Cases_on `ALOOKUP es.immutables cx.txn.target`
  >- gvs[write_place_def, get_immutables_def, get_address_immutables_def,
         bind_def, lift_option_type_def, raise_def, return_def] >>
  fs[] >>
  Cases_on `FLOOKUP (get_source_immutables owner x) id`
  >- gvs[write_place_def, get_immutables_def, get_address_immutables_def,
         bind_def, lift_option_type_def, raise_def, return_def] >>
  rename1 `_ = SOME p` >> PairCases_on `p` >>
  `evaluate_type (get_tenv cx) ty = SOME p0` by
    (qpat_assum `!src id ty tv v. _ ==> evaluate_type _ _ = _`
       (drule_all_then ACCEPT_TAC)) >>
  `p0 = tv` by metis_tac[optionTheory.SOME_11] >>
  gvs[] >> drule_all immutable_path_write_source >> simp[assign_subscripts_def]
QED

Theorem immutable_root_store_other_region[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc at) /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables src imms) name = SOME (ot,ov) /\
  immutable_region_mods mods owner id off (type_memory_size tv) /\
  (src,name) <> (owner,id) ==>
  regions_disjoint at (type_memory_size ot) off (type_memory_size tv)
Proof
  strip_tac >> drule_then assume_tac expr_sim_inv_mods_env >>
  drule_then (strip_assume_tac o REWRITE_RULE [immutable_section_layout_mods_def])
    contract_inv_immutable_section_layout >>
  `?n. immutable_region_mods mods src name at n` by metis_tac[] >>
  drule_all_then strip_assume_tac
    (Q.INST [`src` |-> `src`, `id` |-> `name`, `off` |-> `at`, `bytes` |-> `n`]
       immutable_region_mods_type) >>
  `env_immutables_consistent env cx es` by fs[env_consistent_def] >>
  qpat_x_assum `env_immutables_consistent _ _ _`
    (strip_assume_tac o REWRITE_RULE [env_immutables_consistent_def]) >>
  fs[] >>
  `tv' = ot` by
    (qpat_assum `!s nm t rt v. _ ==> evaluate_type _ _ = _`
       (qspecl_then [`src`,`name`,`ty`,`ot`,`ov`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem immutable_root_store_linked_rel[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  immutables_rel ce cx.txn.target src T es s /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  immutable_region_mods mods owner id off (type_memory_size tv) /\
  immutable_value_admissible tv v /\ val_in_memory tv v off q.vs_memory /\
  immutable_value_bytes_rel tv v (mem_bytes_at off (type_memory_size tv) q.vs_memory) /\
  (!a k. regions_disjoint a k off (type_memory_size tv) ==>
         mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory) ==>
  immutables_rel ce cx.txn.target src T
    (es with immutables := (cx.txn.target,update_immutable owner id tv v imms)::
                           ADELKEY cx.txn.target es.immutables) q
Proof
  strip_tac >>
  qpat_x_assum `immutables_rel _ _ _ _ _ _` mp_tac >>
  simp[immutables_rel_def] >> strip_tac >> rpt gen_tac >>
  Cases_on `src = owner` >> Cases_on `name = id` >>
  simp[update_immutable_def, get_source_immutables_set_same,
       get_source_immutables_set_other, FLOOKUP_UPDATE] >>
  strip_tac >> gvs[] >>
  `regions_disjoint byte_offset (type_memory_size tv') off (type_memory_size tv)` by
    (irule immutable_root_store_other_region >>
     rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]) >>
  qpat_assum `!a k. regions_disjoint _ _ _ _ ==> _` (drule_then assume_tac) >>
  qpat_assum `!name tv v byte_offset. _ ==> _` (drule_all_then strip_assume_tac) >>
  asm_rewrite_tac[] >> irule val_in_memory_transport >>
  simp[immutable_admissible_val_wf] >>
  qexistsl_tac [`s.vs_memory`,`byte_offset`] >> simp[]
QED

Theorem immutable_root_store_linked_sep[local]:
  immutable_alloca_sep func (ce with ce_module := src) cx es s /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (tv,old) /\
  local_ptrs_reserved ce sa /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) /\
  q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next ==>
  immutable_alloca_sep func (ce with ce_module := src) cx
    (es with immutables := (cx.txn.target,update_immutable owner id tv v imms)::
                           ADELKEY cx.txn.target es.immutables) q
Proof
  strip_tac >>
  `!name at sz. local_region (ce with ce_module := src) es.scopes q name at sz <=>
                local_region (ce with ce_module := src) es.scopes s name at sz` by
    (rpt gen_tac >> irule local_region_lookup_cong >>
     simp[local_ptrs_reserved_def] >> metis_tac[local_ptrs_reserved_def]) >>
  fs[immutable_alloca_sep_def, immutable_decl_sep_alt] >>
  rpt strip_tac >>
  Cases_on `src = owner` >> Cases_on `name = id` >>
  gvs[update_immutable_def,get_source_immutables_set_same,
      get_source_immutables_set_other,FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem immutable_root_store_stmt_state_rel:
  stmt_state_rel H ctx func ce cx es s /\
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  local_ptrs_reserved ce sa /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (ce.ce_module,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (ce.ce_module,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (ce.ce_module,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  immutable_region_mods mods ce.ce_module id off (type_memory_size tv) /\
  write_place cx (ImmutablePlace ce.ce_module id []) v es = (INL (),es') /\
  immutable_value_admissible tv v /\ val_in_memory tv v off q.vs_memory /\
  immutable_value_bytes_rel tv v (mem_bytes_at off (type_memory_size tv) q.vs_memory) /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH q.vs_memory /\
  (!a k. regions_disjoint a k off (type_memory_size tv) ==>
    mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory) ==>
  stmt_state_rel H ctx func ce cx es' q
Proof
  strip_tac >>
  qpat_x_assum `q with <|vs_vars := _; vs_memory := _; vs_immutables := _;
                          vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|> = s`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality]) >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_all_then strip_assume_tac immutable_root_store_source >>
  `local_ptrs_rel func ce es.scopes q` by
    (irule immutable_store_local_ptrs_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`cx`,`id`,`off`,`s`,`sa`,`tv`,`ty`] >>
     fs[stmt_state_rel_def, state_rel_def, immutable_alloca_sep_def]) >>
  `immutable_base_zero ce q` by
    (irule immutable_base_zero_frame >> qexists_tac `s` >>
     fs[local_ptrs_reserved_def] >> metis_tac[stmt_state_rel_immutable_base_zero]) >>
  `!src. src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src) ==>
       immutables_rel ce cx.txn.target src T es' q` by
    (gen_tac >> disch_tac >>
     `immutables_rel ce cx.txn.target src T es s` by
       (fs[stmt_state_rel_def,state_rel_def,optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
     qpat_assum `es' = _` (fn th => rewrite_tac [th]) >>
     irule immutable_root_store_linked_rel >>
     asm_rewrite_tac[] >> qexistsl_tac [`ctx`,`env`,`exps`,`mods`,`off`,`s`] >>
     gvs[]) >>
  `!src. src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src) ==>
       immutable_alloca_sep func (ce with ce_module := src) cx es' q` by
    (gen_tac >> disch_tac >>
     `immutable_alloca_sep func (ce with ce_module := src) cx es s` by
       (fs[stmt_state_rel_def,compile_env_component_equality,optionTheory.IS_SOME_EXISTS] >>
        metis_tac[]) >>
     qpat_assum `es' = _` (fn th => rewrite_tac [th]) >>
     irule immutable_root_store_linked_sep >> asm_rewrite_tac[] >>
     conj_tac >- (qexists_tac `old` >> REFL_TAC) >>
     qexistsl_tac [`s`,`sa`] >> gvs[]) >>
  `state_rel H func ce cx es' q` by
    (fs[stmt_state_rel_def,state_rel_def,storage_rel_def,transient_rel_def,
        accounts_rel_def,logs_rel_def,contract_storage_def,contract_transient_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  `immutable_alloca_sep func ce cx es' q` by
    (`immutable_alloca_sep func ce cx es s` by fs[stmt_state_rel_def] >>
     irule immutable_store_alloca_sep_frame >>
     asm_rewrite_tac[] >>
     rpt (CHANGED_TAC (first_assum (irule_at Any))) >> gvs[] >>
     qexists_tac `v` >> first_assum ACCEPT_TAC) >>
  irule stmt_state_rel_allocas_frame >> simp[] >>
  qexistsl_tac [`es`,`s`] >> simp[]
QED
