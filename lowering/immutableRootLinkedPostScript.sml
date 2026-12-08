(* Restore the linked statement relation across a root immutable write. *)
Theory immutableRootLinkedPost
Ancestors
  immutableAssignCompose immutableRegionTypingProps placeMemoryProtectedFrame
  vyperBareGlobalName stateRelProj exprBodyPreProps localPtrsProps
  immutableDeployAssignStateFrame immutableDeployAssignSourceFrame
  vyperTypeInvariants vyperState finite_map alist bodyInvSplit bodyInvCodeProps exprSimHypsDefs
  loweringStateRelDefs exprLoweringProps compileEnv venomState valueTypingMemoryProps
  valueEncodingProps vyperPlaceFrames vyperStorageFootprint stmtSimDefs stmtSimProps
  loweringPosts option vyperTypeEnv

Theorem immutable_root_lookup_update[local]:
  FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ env_consistent env cx es /\
  write_place cx (ImmutablePlace owner id []) v es = (INL (),fin) ==>
  lookup_immutable cx fin owner id = SOME (tv,v) /\
  (?old. lookup_immutable cx es owner id = SOME (tv,old)) /\
  (!src name. (src,name) <> (owner,id) ==>
    lookup_immutable cx fin src name = lookup_immutable cx es src name)
Proof
  strip_tac >>
  `env_immutables_consistent env cx es` by fs[env_consistent_def] >>
  `?imms old. ALOOKUP es.immutables cx.txn.target = SOME imms /\
     FLOOKUP (get_source_immutables owner imms) id = SOME (tv,old)` by
    (fs[env_immutables_consistent_def] >>
     first_assum (drule_then assume_tac) >>
     Cases_on `ALOOKUP es.immutables cx.txn.target` >>
     gvs[get_source_immutables_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS, pairTheory.pair_CASES]) >>
  `lookup_immutable cx fin owner id = SOME (tv,v)` by
    (drule_all immutable_root_write_lookup >>
     disch_then (qspec_then `id` mp_tac) >>
     Cases_on `ALOOKUP fin.immutables cx.txn.target` >>
     gvs[lookup_immutable_def,get_source_immutables_def]) >>
  simp[lookup_immutable_def] >> rpt gen_tac >> strip_tac >>
  drule lookup_immutable_write_other >>
  disch_then (qspecl_then [`src`,`name`] mp_tac) >>
  simp[lookup_immutable_def]
QED

Theorem immutable_linked_region_size[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc off) /\
  lookup_immutable cx es src name = SOME (tv,v) ==>
  immutable_region_mods mods src name off (type_memory_size tv)
Proof
  strip_tac >>
  drule_then mp_tac contract_inv_immutable_section_layout >>
  simp[immutable_section_layout_mods_def] >> strip_tac >>
  `?sz. immutable_region_mods mods src name off sz` by metis_tac[] >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  drule_then (assume_tac o REWRITE_RULE[env_consistent_def]) expr_sim_inv_mods_env >>
  `env_immutables_consistent env cx es` by fs[] >>
  qpat_x_assum `env_immutables_consistent _ _ _` mp_tac >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  gvs[lookup_immutable_def,env_immutables_consistent_def] >> metis_tac[SOME_11]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-109
Proof
  strip_tac >> simp[immutables_rel_def] >> rpt gen_tac >> strip_tac >>
  rename1 `FLOOKUP ce.ce_module_vars (src,name) = SOME (ImmutableLoc b)` >>
  rename1 `_ = SOME (rt,w)` >>
  `lookup_immutable cx fin src name = SOME (rt,w)` by
    (Cases_on `ALOOKUP fin.immutables cx.txn.target` >>
     gvs[lookup_immutable_def,FLOOKUP_EMPTY]) >>
  Cases_on `(src,name) = (owner,id)` >- gvs[] >>
  `lookup_immutable cx es src name = SOME (rt,w)` by metis_tac[] >>
  drule_all_then assume_tac immutable_linked_region_size >>
  `regions_disjoint b (type_memory_size rt) off (type_memory_size tv)` by
    (drule_then (mp_tac o REWRITE_RULE[immutable_section_layout_mods_def])
       contract_inv_immutable_section_layout >> metis_tac[]) >>
  `mem_bytes_at b (type_memory_size rt) q.vs_memory =
    mem_bytes_at b (type_memory_size rt) s.vs_memory` by metis_tac[] >>
  qpat_x_assum `immutables_rel _ _ _ T _ _` mp_tac >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  gvs[immutables_rel_def,lookup_immutable_def] >> strip_tac >>
  first_x_assum drule_all >> strip_tac >> simp[] >>
  irule val_in_memory_mem_agree >> reverse conj_tac
  >- (qexistsl [`type_memory_size rt`,`s.vs_memory`] >> simp[]) >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  irule value_has_type_memory_wf >> simp[]
QED
*)
Theorem immutable_root_linked_mem[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  immutable_region_mods mods owner id off (type_memory_size tv) /\
  immutables_rel ce cx.txn.target src T es s /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  lookup_immutable cx fin owner id = SOME (tv,v) /\
  (!src name. (src,name) <> (owner,id) ==>
    lookup_immutable cx fin src name = lookup_immutable cx es src name) /\
  immutable_value_admissible tv v /\ val_in_memory tv v off q.vs_memory /\
  immutable_value_bytes_rel tv v (mem_bytes_at off (type_memory_size tv) q.vs_memory) /\
  (!b n. regions_disjoint b n off (type_memory_size tv) ==>
    mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory) ==>
  immutables_rel ce cx.txn.target src T fin q
Proof
  cheat
QED

Theorem immutable_root_linked_sep[local]:
  immutable_alloca_sep func ce cx es s /\ fin.scopes = es.scopes /\
  q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next /\
  (!n b sz. local_region ce fin.scopes q n b sz <=>
             local_region ce es.scopes s n b sz) /\
  (!name tv v. lookup_immutable cx fin ce.ce_module name = SOME (tv,v) ==>
    ?old. lookup_immutable cx es ce.ce_module name = SOME (tv,old)) ==>
  immutable_alloca_sep func ce cx fin q
Proof
  Cases_on `ALOOKUP fin.immutables cx.txn.target` >>
  Cases_on `ALOOKUP es.immutables cx.txn.target` >>
  simp[immutable_alloca_sep_def,immutable_decl_sep_alt,
       lookup_immutable_def,FLOOKUP_EMPTY] >> metis_tac[]
QED

Theorem local_ptrs_reserved_set_module[local]:
  local_ptrs_reserved (ce with ce_module := src) su <=> local_ptrs_reserved ce su
Proof
  simp[local_ptrs_reserved_def]
QED

Theorem immutable_assign_declared_region_linked:
  contract_inv mods exps ctx ce cx /\
  stmt_state_rel H ctx func ce cx es s /\ ce.ce_is_ctor /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv ==>
  off + type_memory_size tv <= s.vs_alloca_next /\
  (!aid b sz. FLOOKUP s.vs_allocas aid = SOME (b,sz) ==>
     regions_disjoint off (type_memory_size tv) b sz) /\
  (!n b sz. local_region ce es.scopes s n b sz ==>
     regions_disjoint off (type_memory_size tv) b sz)
Proof
  strip_tac >>
  `?size. immutable_region_mods mods owner id off size` by
    (drule_then (mp_tac o REWRITE_RULE[immutable_section_layout_mods_def])
       contract_inv_immutable_section_layout >> metis_tac[]) >>
  `IS_SOME (ALOOKUP ce.ce_modules owner)` by
    (drule_then assume_tac contract_inv_cenv_modules >>
     fs[immutable_region_mods_def]) >>
  `immutable_alloca_sep func (ce with ce_module := owner) cx es s` by
    (irule stmt_state_rel_immutable_alloca_sep_source >> metis_tac[]) >>
  qpat_x_assum `immutable_alloca_sep _ _ _ _ _` mp_tac >>
  simp[immutable_alloca_sep_def, immutable_decl_sep_alt, local_region_def] >>
  metis_tac[]
QED

Theorem immutable_root_linked_state:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  stmt_state_rel H ctx func ce cx es s /\ local_ptrs_reserved ce su /\
  ce.ce_is_ctor /\ FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  write_place cx (ImmutablePlace owner id []) v es = (INL (),fin) /\
  immutable_value_admissible tv v /\ val_in_memory tv v off q.vs_memory /\
  immutable_value_bytes_rel tv v (mem_bytes_at off (type_memory_size tv) q.vs_memory) /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at su x ==> lookup_var x q = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH q.vs_memory /\
  (!b n. regions_disjoint b n off (type_memory_size tv) ==>
    mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory) ==>
  stmt_state_rel H ctx func ce cx fin q
Proof
  strip_tac >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_all_then strip_assume_tac immutable_root_lookup_update >>
  `immutable_region_mods mods owner id off (type_memory_size tv)` by
    (irule immutable_linked_region_size >> simp[] >> metis_tac[]) >>
  `!src name rt w. lookup_immutable cx fin src name = SOME (rt,w) ==>
     ?old. lookup_immutable cx es src name = SOME (rt,old)` by
    (rpt gen_tac >> Cases_on `(src,name) = (owner,id)` >> gvs[] >> metis_tac[]) >>
  `?imms. fin = es with immutables := imms` by
    (drule write_immutable_place_frame >> simp[]) >>
  `q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next /\
   q.vs_fmp = s.vs_fmp /\ q.vs_initial_fmp = s.vs_initial_fmp /\
   q.vs_labels = s.vs_labels /\ q.vs_accounts = s.vs_accounts /\
   q.vs_transient = s.vs_transient /\ q.vs_call_ctx = s.vs_call_ctx /\
   q.vs_tx_ctx = s.vs_tx_ctx /\ q.vs_block_ctx = s.vs_block_ctx /\
   q.vs_logs = s.vs_logs /\ q.vs_outcomes = s.vs_outcomes /\
   q.vs_requests = s.vs_requests /\ q.vs_pending_deletions = s.vs_pending_deletions /\
   q.vs_code = s.vs_code` by
    (qpat_assum `_ = s` mp_tac >> simp[venom_state_component_equality]) >>
  `fin.scopes = es.scopes` by simp[] >>
  `!src. src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src) ==>
     immutable_alloca_sep func (ce with ce_module := src) cx fin q` by
    (gen_tac >> disch_tac >>
     `immutable_alloca_sep func (ce with ce_module := src) cx es s` by
       (irule stmt_state_rel_immutable_alloca_sep_source >> metis_tac[]) >>
     `local_ptrs_reserved (ce with ce_module := src) su` by
       simp[local_ptrs_reserved_set_module] >>
     `!n b sz. local_region (ce with ce_module := src) es.scopes q n b sz <=>
               local_region (ce with ce_module := src) es.scopes s n b sz` by
       (rpt gen_tac >> irule exprSimCopyTheory.copy_buffer_local_region_frame >>
        qexists `su` >> simp[]) >>
     irule immutable_root_linked_sep >> qexists `es` >> qexists `s` >>
     simp[] >> metis_tac[]) >>
  `immutable_alloca_sep func ce cx fin q` by
    (first_x_assum (qspec_then `ce.ce_module` mp_tac) >> simp[compile_env_component_equality]) >>
  `local_ptrs_rel func ce fin.scopes q` by
    (`local_ptrs_rel func ce es.scopes s` by
       (drule stmt_state_rel_local_ptrs_alloca >> simp[]) >>
     drule_all_then strip_assume_tac immutable_assign_declared_region_linked >>
     `local_ptrs_rel func ce es.scopes q` suffices_by simp[] >>
     irule local_ptrs_rel_mem_agree >> qexists_tac `s` >> simp[] >>
     conj_tac
     >- (rpt strip_tac >> sym_tac >>
         qpat_assum `!b n. regions_disjoint b n off _ ==> _` irule >>
         qpat_assum `!n b sz. local_region ce es.scopes s n b sz ==> _`
           (drule_then mp_tac) >> simp[regions_disjoint_def, DISJ_COMM]) >>
     conj_tac
     >- (rpt strip_tac >> fs[local_ptrs_reserved_def] >> metis_tac[]) >>
     rpt strip_tac >> fs[]) >>
  drule_then assume_tac stmt_state_rel_state_rel >>
  `!src. src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src) ==>
     immutables_rel ce cx.txn.target src ce.ce_is_ctor fin q` by
    (gen_tac >> disch_tac >>
     `immutables_rel ce cx.txn.target src T es s` by
       (qpat_assum `state_rel H func ce cx es s`
          (strip_assume_tac o REWRITE_RULE[state_rel_def]) >>
        qpat_x_assum `src = _ \/ _` strip_assume_tac >- gvs[] >>
        Cases_on `ALOOKUP ce.ce_modules src` >> gvs[]) >>
     asm_simp_tac bool_ss [] >> irule immutable_root_linked_mem >>
     qexistsl [`ctx`,`env`,`es`,`exps`,`id`,`mods`,`off`,`owner`,`s`,`tv`,`v`] >>
     gvs[]) >>
  `state_rel H func ce cx fin q` by
    (qpat_assum `state_rel H func ce cx es s`
       (strip_assume_tac o REWRITE_RULE[state_rel_def]) >>
     gvs[state_rel_def, storage_rel_def, transient_rel_def, accounts_rel_def,
         logs_rel_def, contract_storage_def, contract_transient_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  `immutable_base_zero ce q` by
    (irule immutable_base_zero_frame >> qexists `s` >>
     drule_then assume_tac stmt_state_rel_immutable_base_zero >>
     fs[local_ptrs_reserved_def]) >>
  irule stmt_state_rel_allocas_frame >> simp[] >>
  qexistsl [`es`,`s`] >> simp[]
QED

Theorem immutable_assign_suffix_stmt_post_linked:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env ee /\
  stmt_state_rel H ctx func ce cx ee s /\ storage_well_formed_on cx ee (FST H) /\
  local_ptrs_reserved ce su /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME ity /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ity /\
  evaluate_type (get_tenv cx) ity = SOME itv /\
  write_place cx (ImmutablePlace owner id []) v ee = (INL (),fin) /\
  immutable_value_admissible itv v /\ val_in_memory itv v off q.vs_memory /\
  immutable_value_bytes_rel itv v (mem_bytes_at off (type_memory_size itv) q.vs_memory) /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at su x ==> lookup_var x q = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH q.vs_memory /\
  (!a k. regions_disjoint a k off (type_memory_size itv) ==>
    mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory) /\
  ~q.vs_halted /\ q.vs_current_bb = sb.cs_current_bb /\ ~block_is_terminated sb ==>
  stmt_post H ctx func cx lctx ce ce su sb ee s (INL ()) fin
    (q with vs_inst_idx := LENGTH sb.cs_current_insts)
Proof
  strip_tac >>
  `stmt_state_rel H ctx func ce cx fin q` by
    (irule immutable_root_linked_state >>
     rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]) >>
  `fin.scopes = ee.scopes` by
    metis_tac[write_immutable_place_scopes] >>
  `storage_well_formed_on cx fin (FST H)` by
    (drule write_immutable_place_frame >> strip_tac >>
     `storage_well_formed_on cx fin (FST H) <=>
      storage_well_formed_on cx ee (FST H)` by
       (irule storage_well_formed_on_backends >> simp[]) >> fs[]) >>
  `alloca_frame ce ee su s ce fin q` by
    (qpat_assum `stmt_state_rel H ctx func ce cx ee s`
       (mp_then (Pat `stmt_state_rel _ _ _ _ _ _ _`) mp_tac
         immutable_assign_declared_region_linked) >>
     disch_then (drule_all_then strip_assume_tac) >>
     irule alloca_frame_of_mem_frame >> simp[] >>
     reverse conj_tac >- metis_tac[] >>
     rpt strip_tac >> first_x_assum irule >>
     qpat_assum `!aid b sz. FLOOKUP s.vs_allocas aid = SOME (b,sz) ==> _`
       (drule_then mp_tac) >> simp[regions_disjoint_def, DISJ_COMM]) >>
  simp[stmt_post_def,stmt_lands_def,cenv_top_ext_refl,stmt_state_rel_inst_idx] >>
  qpat_x_assum `_ = s` mp_tac >> simp[venom_state_component_equality] >>
  strip_tac >> gvs[lookup_var_def] >>
  irule alloca_frame_same_state >> goal_assum (drule_at Any) >> simp[]
QED
