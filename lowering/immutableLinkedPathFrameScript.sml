(* Lift a path write to a linked root write, with matching memory bytes. *)
Theory immutableLinkedPathFrame
Ancestors
  valueInfMemory[qualified]
  immutableRootLinkedPost
  immutableDeployAssignMemoryFrame immutableRegionDeadProps
  immutableRegionTypingProps exprBodyPreProps bodyInvCodeProps
  stateRelProj loweringStateRelDefs bodyInvSplit bodyPtrDefs
  vyperTypeInvariants vyperTypeEnv exprSimHypsDefs option vyperState vyperPlaceFrames vyperInterpreter venomState
  valueEncodingProps valueEncodingProofs finite_map alist list arithmetic exprSimProps
  ctorDeployDeadSection valueMemoryTransport robustCopyTransportPtr valueTypingMemoryProps
  immSectionDead abiCanonicalHeadSize immutablePrefixDead bodyPtrBytestringBuiltinsWindowGhost
  gasContext ptrDiscipline freshWrites valueEncodingDefs exprLoweringProps

Theorem immutable_linked_path_entry:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  stmt_state_rel H ctx func ce cx es s /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  evaluate_type (get_tenv cx) ty = SOME itv /\
  write_place cx (ImmutablePlace owner id path) v es = (INL (),fin) ==>
  immutable_region_mods mods owner id off (type_memory_size itv) /\
  well_formed_type_value itv /\
  ?old new. value_has_type itv old /\ val_in_memory itv old off s.vs_memory /\
    assign_subscripts itv old path (Replace v) = INL new /\
    write_place cx (ImmutablePlace owner id []) new es = (INL (),fin)
Proof
  strip_tac >>
  drule_then (mp_tac o REWRITE_RULE[immutable_section_layout_mods_def])
    contract_inv_immutable_section_layout >> strip_tac >>
  `?sz. immutable_region_mods mods owner id off sz` by metis_tac[] >>
  drule_all_then strip_assume_tac immutable_region_mods_type >>
  `ty' = ty` by metis_tac[SOME_11] >>
  `tv = itv` by metis_tac[SOME_11] >>
  qpat_x_assum `!src name off. FLOOKUP ce.ce_module_vars _ = _ <=> _` kall_tac >>
  gvs[] >>
  conj_tac >- metis_tac[vyperTypeValuesTheory.evaluate_type_well_formed_type_value] >>
  `env_immutables_consistent env cx es` by
    (drule_then (mp_tac o REWRITE_RULE[env_consistent_def]) expr_sim_inv_mods_env >> simp[]) >>
  `?imms old. ALOOKUP es.immutables cx.txn.target = SOME imms /\
      FLOOKUP (get_source_immutables owner imms) id = SOME (itv,old)` by
    (fs[env_immutables_consistent_def] >> first_assum (drule_then assume_tac) >>
     Cases_on `ALOOKUP es.immutables cx.txn.target` >>
     gvs[get_source_immutables_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS, pairTheory.pair_CASES]) >>
  drule_all_then strip_assume_tac immutable_path_write_source >>
  qexistsl [`old`,`new`] >> simp[] >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all_then strip_assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then strip_assume_tac imms_well_typed_get_source_immutables >>
  `immutables_rel ce cx.txn.target owner T es s` by
    (drule_then (mp_tac o REWRITE_RULE[state_rel_def]) stmt_state_rel_state_rel >>
     drule_then assume_tac contract_inv_cenv_modules >> simp[] >>
     strip_tac >> first_assum (drule_then ACCEPT_TAC)) >>
  `val_in_memory itv old off s.vs_memory` by
    (qpat_x_assum `immutables_rel _ _ _ _ _ _` mp_tac >>
     simp[immutables_rel_def] >>
     disch_then (qspecl_then [`id`,`itv`,`old`,`off`] mp_tac) >> simp[]) >>
  simp[write_place_def, get_immutables_def, get_address_immutables_def,
       bind_def, return_def, lift_option_type_def, lift_sum_def,
       assign_subscripts_def, set_immutable_def, set_address_immutables_def,
       update_immutable_def, evaluation_state_component_equality]
QED

Theorem immutable_linked_path_root_memory:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env ee /\
  stmt_state_rel H ctx func ce cx ee s /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME ity /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  evaluate_type (get_tenv cx) ity = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\
  write_place cx (ImmutablePlace owner id path) v ee = (INL (),fin) /\
  value_has_type ptv v /\ val_in_memory ptv v (off+k) q.vs_memory /\
  (!a n. regions_disjoint a n (off+k) (type_memory_size ptv) ==>
    mem_bytes_at a n q.vs_memory = mem_bytes_at a n s.vs_memory) ==>
  (!a n. regions_disjoint a n off (type_memory_size itv) ==>
    mem_bytes_at a n q.vs_memory = mem_bytes_at a n s.vs_memory) /\
  ?new. write_place cx (ImmutablePlace owner id []) new ee = (INL (),fin) /\
    immutable_value_admissible itv new /\ val_in_memory itv new off q.vs_memory /\
    immutable_value_bytes_rel itv new (mem_bytes_at off (type_memory_size itv) q.vs_memory)
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_linked_path_entry >>
  `!b n. off <= b /\ b+n <= off+type_memory_size itv /\
    (b+n <= off+k \/ off+k+type_memory_size ptv <= b) ==>
    mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory` by
    (rpt strip_tac >> first_x_assum irule >> fs[regions_disjoint_def]) >>
  drule_all_then strip_assume_tac immutable_path_result_typed >>
  `value_no_inf itv new` by metis_tac[valueInfMemoryTheory.evaluated_typed_memory_no_inf] >>
  drule_all_then strip_assume_tac immutable_value_bytes_rel_replace_path >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  `!a n. regions_disjoint a n off (type_memory_size itv) ==>
    mem_bytes_at a n q.vs_memory = mem_bytes_at a n s.vs_memory` by
    (rpt strip_tac >> qpat_assum `!a n. regions_disjoint _ _ _ _ ==> _` irule >>
     fs[regions_disjoint_def] >> decide_tac) >>
  simp[] >> qexists `new` >> simp[]
QED

Theorem immutable_linked_path_stmt_post:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env ee /\
  stmt_state_rel H ctx func ce cx ee s /\ storage_well_formed_on cx ee (FST H) /\
  local_ptrs_reserved ce su /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME ity /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ity /\
  evaluate_type (get_tenv cx) ity = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\
  write_place cx (ImmutablePlace owner id path) v ee = (INL (),fin) /\
  value_has_type ptv v /\ val_in_memory ptv v (off+k) q.vs_memory /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at su x ==> lookup_var x q = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH q.vs_memory /\
  (!a n. regions_disjoint a n (off+k) (type_memory_size ptv) ==>
    mem_bytes_at a n q.vs_memory = mem_bytes_at a n s.vs_memory) /\
  ~q.vs_halted /\ q.vs_current_bb = sb.cs_current_bb /\
  q.vs_inst_idx = LENGTH sb.cs_current_insts /\ ~block_is_terminated sb ==>
  stmt_post H ctx func cx lctx ce ce su sb ee s (INL ()) fin q
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_linked_path_root_memory >>
  `stmt_post H ctx func cx lctx ce ce su sb ee s (INL ()) fin
     (q with vs_inst_idx := LENGTH sb.cs_current_insts)` suffices_by
    (`(q with vs_inst_idx := LENGTH sb.cs_current_insts) = q` by
       simp[venom_state_component_equality] >> simp[]) >>
  irule immutable_assign_suffix_stmt_post_linked >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]
QED

(* The global mask selects a qualified region. Inside the changed region
   a dead-byte certificate must therefore describe that region itself. *)
Theorem immutable_linked_dead_inside[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  immutable_region_mods mods owner id off (type_memory_size itv) /\
  FLOOKUP env.bare_globals (owner,id) = SOME ity /\
  evaluate_type (get_tenv cx) ity = SOME itv /\
  off <= j /\ j < off + type_memory_size itv /\ imm_section_dead_mods ce sec j ==>
  mem_dead_bytes sec off itv j
Proof
  strip_tac >>
  drule_all_then (fn th => qpat_x_assum `imm_section_dead_mods _ _ _`
    (strip_assume_tac o REWRITE_RULE[th])) imm_section_dead_mods_regions >>
  drule_then (mp_tac o REWRITE_RULE[immutable_section_layout_mods_def])
    contract_inv_immutable_section_layout >> strip_tac >>
  rename1 `immutable_region_mods mods src name b (type_memory_size tv)` >>
  Cases_on `(src,name) = (owner,id)`
  >- (`b = off` by metis_tac[SOME_11,compileEnvTheory.var_location_11] >>
      fs[] >> metis_tac[SOME_11]) >>
  `regions_disjoint b (type_memory_size tv) off (type_memory_size itv)` by metis_tac[] >>
  drule (cj 1 mem_dead_bytes_range) >> strip_tac >>
  fs[regions_disjoint_def] >> decide_tac
QED

Theorem immutable_linked_dead_outside[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  immutable_region_mods mods owner id off (type_memory_size itv) /\
  FLOOKUP env.bare_globals (owner,id) = SOME ity /\
  evaluate_type (get_tenv cx) ity = SOME itv /\
  LENGTH sec' = LENGTH sec /\
  (!i. i < LENGTH sec /\ ~(off <= i /\ i < off+type_memory_size itv) ==>
       EL i sec' = EL i sec) /\
  ~(off <= j /\ j < off+type_memory_size itv) /\ imm_section_dead_mods ce sec j ==>
  imm_section_dead_mods ce sec' j
Proof
  strip_tac >> drule_all_then (fn th => fs[th]) imm_section_dead_mods_regions >>
  drule_then (mp_tac o REWRITE_RULE[immutable_section_layout_mods_def])
    contract_inv_immutable_section_layout >> strip_tac >>
  rename1 `immutable_region_mods mods src name b (type_memory_size tv)` >>
  `regions_disjoint b (type_memory_size tv) off (type_memory_size itv)` by
    (Cases_on `(src,name) = (owner,id)`
     >- (`b = off` by metis_tac[SOME_11,compileEnvTheory.var_location_11] >>
         `tv = itv` by (fs[] >> metis_tac[SOME_11]) >>
         drule (cj 1 mem_dead_bytes_range) >> gvs[]) >>
     metis_tac[]) >>
  `mem_dead_bytes sec' b tv = mem_dead_bytes sec b tv` by
    (irule mem_dead_bytes_frame >> simp[] >> rpt strip_tac >>
     first_x_assum irule >> fs[regions_disjoint_def] >> decide_tac) >>
  metis_tac[]
QED

Theorem immutable_linked_path_section_dead:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env ee /\
  stmt_state_rel (H : (bool # 256 word # type_value) list # num list) ctx func ce cx ee s /\
  ghost_inv_at D lo d ce cx ee G tn s /\
  dead_lo_ok H D lo ce cx /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME ity /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  evaluate_type (get_tenv cx) ity = SOME itv /\ mem_path_offset itv path = SOME (k,ptv) /\
  write_place cx (ImmutablePlace owner id path) v ee = (INL (),fin) /\
  value_has_type ptv v /\
  (!m. mem_agree_outside tf.t_mem q.vs_memory m ==> val_in_memory ptv v (off+k) m) /\
  (!b n. regions_disjoint b n (off+k) (type_memory_size ptv) ==>
      mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory) /\
  (!i. ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\ i IN tf.t_mem ==>
       i IN tn.t_mem) ==>
  off + type_memory_size itv <= lo /\
  !i. i < lo /\ i IN tf.t_mem ==> imm_section_dead_mods ce (mem_bytes_at 0 lo q.vs_memory) i
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_linked_path_entry >>
  `off + type_memory_size itv <= lo` by
    (drule_then assume_tac contract_inv_cenv_modules >>
     drule_then (mp_tac o REWRITE_RULE[immutable_section_layout_mods_def])
       contract_inv_immutable_section_layout >> simp[] >> strip_tac >>
     qpat_assum `dead_lo_ok _ _ _ _ _` (mp_tac o REWRITE_RULE[dead_lo_ok_def]) >>
     simp[] >> strip_tac >> first_assum (drule_then ACCEPT_TAC)) >>
  simp[] >> drule_then strip_assume_tac mem_path_offset_sound >>
  qabbrev_tac `sec = mem_bytes_at 0 lo s.vs_memory` >>
  qabbrev_tac `sec' = mem_bytes_at 0 lo q.vs_memory` >>
  `LENGTH sec = lo /\ LENGTH sec' = lo` by
    simp[Abbr `sec`,Abbr `sec'`,LENGTH_mem_bytes_at_proof] >>
  `!j. j < lo /\ ~(off+k <= j /\ j < off+k+type_memory_size ptv) ==>
         EL j sec' = EL j sec` by
    (rpt strip_tac >>
     `mem_bytes_at j 1 q.vs_memory = mem_bytes_at j 1 s.vs_memory` by
       (first_x_assum irule >> simp[NoAsms,regions_disjoint_def] >> decide_tac) >>
     pop_assum (mp_tac o Q.AP_TERM `EL 0`) >>
     simp[Abbr `sec`,Abbr `sec'`,EL_mem_bytes_at]) >>
  `!j. j < lo /\ j IN tn.t_mem ==> imm_section_dead_mods ce sec j` by
    fs[Abbr `sec`,ghost_inv_at_def] >>
  `val_wf itv old` by drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >>
  `val_wf ptv v` by
    (irule (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >> simp[] >>
     qexistsl_tac [`q.vs_memory`, `off+k`] >>
     first_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
  `val_in_memory itv old off sec` by
    (irule val_in_memory_transport >> conj_tac
     >- first_assum ACCEPT_TAC >>
     qexistsl [`s.vs_memory`,`off`] >> simp[Abbr `sec`,immutable_section_byte_window]) >>
  `immutable_value_admissible itv old` by
    metis_tac[immutableDeployAssignAdmissibleTheory.evaluated_immutable_admissible,
              valueInfMemoryTheory.evaluated_typed_memory_no_inf] >>
  `off+k+type_memory_size ptv <= lo` by decide_tac >>
  `!m. mem_agree_outside tf.t_mem sec' m ==> val_in_memory ptv v (off+k) m` by
    (rpt strip_tac >> irule robust_val_in_memory_window_transport >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`tf.t_mem`,`tf.t_mem`,`type_memory_size ptv`,`q.vs_memory`,`sec'`] >>
     simp[val_footprint_le,Abbr `sec'`,immutable_section_byte_window]) >>
  `!j. off <= j /\ j < off + type_memory_size itv /\
        (j < off+k \/ off+k+type_memory_size ptv <= j) ==>
        EL j sec' = EL j sec /\ (j IN tf.t_mem ==> mem_dead_bytes sec off itv j)` by
    (gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `j < lo /\ ~(off+k <= j /\ j < off+k+type_memory_size ptv)` by decide_tac >>
     conj_tac >- simp[] >> strip_tac >>
     `j IN tn.t_mem` by (qpat_assum `!i. _ ==> i IN tn.t_mem` irule >> simp[]) >>
     `imm_section_dead_mods ce sec j` by simp[] >>
     irule immutable_linked_dead_inside >>
     rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]) >>
  `off + type_memory_size itv <= LENGTH sec /\ LENGTH sec' = LENGTH sec` by simp[] >>
  rpt strip_tac >> Cases_on `off <= i /\ i < off + type_memory_size itv`
  >- (`mem_dead_bytes sec' off itv i` by
        (`off <= i /\ i < off + type_memory_size itv /\ i IN tf.t_mem` by simp[] >>
         irule immutable_replace_path_dirty_dead >>
         rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC >>
         qexistsl [`tf.t_mem`,`k`,`new`,`old`,`path`,`ptv`,`sec`,`v`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      drule_all_then (fn th => simp[th]) imm_section_dead_mods_regions >> metis_tac[]) >>
  `i IN tn.t_mem` by (first_x_assum irule >> simp[] >> decide_tac) >>
  `imm_section_dead_mods ce sec i` by simp[] >>
  irule immutable_linked_dead_outside >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> decide_tac
QED

(* Apply local ghost transport without the low-memory mask, then put
   back the independently established section and constructor base clauses. *)
Theorem immutable_linked_ghost_transport:
  ghost_inv_at D lo d ce cx es G tn s /\
  (!im. D.d_imm im = UNIV) /\
  local_ptrs_rel func ce es.scopes s /\ local_ptrs_reserved ce sa /\
  (!x cap. ce.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. ce.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  (!name b n. local_region ce es.scopes s name b n ==>
     mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory /\
     (!i. b <= i /\ i < b+n /\ i IN tf.t_mem ==> i IN tn.t_mem)) /\
  fin.scopes = es.scopes /\
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_accounts = s.vs_accounts /\
  t.vs_transient = s.vs_transient /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
  allocas_from lo t /\ s.vs_alloca_next <= t.vs_alloca_next /\
  (!i. i < lo /\ i IN tf.t_mem ==>
       imm_section_dead_mods ce (mem_bytes_at 0 lo t.vs_memory) i) ==>
  ghost_inv_at D lo d ce cx fin Gf tf t
Proof
  strip_tac >>
  qpat_assum `ghost_inv_at D lo d ce cx es G tn s`
    (strip_assume_tac o REWRITE_RULE[ghost_inv_at_def]) >>
  `stor_taint_ok_at D tf t` by
    fs[stor_taint_ok_at_def] >>
  `ghost_inv_at D 0 d ce cx es G tn s` by
    (simp[ghost_inv_at_def,allocas_from_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `mem_bytes_at 0 0 t.vs_memory = mem_bytes_at 0 0 s.vs_memory` by simp[mem_bytes_at_def] >>
  `ghost_inv_at D 0 d ce cx fin Gf tf t` by
    (irule ghost_inv_at_local_window_transport >>
     simp[allocas_from_def] >>
     qexistsl [`G`,`es`,`func`,`s`,`sa`,`tn`] >> simp[] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  qpat_assum `fin.scopes = es.scopes` (fn eq =>
    qpat_x_assum `ghost_inv_at D 0 d ce cx fin Gf tf t`
      (strip_assume_tac o REWRITE_RULE[ghost_inv_at_def,eq])) >>
  `!x. lo <> 0 /\ ce.ce_imm_alloca = SOME (Var x) ==>
       FLOOKUP Gf x = NONE /\ op_taint tf (Var x) = {}` by
    (rpt strip_tac >>
     `not_fresh_at sa x` by drule_all_then ACCEPT_TAC local_ptrs_reserved_imm_base >>
     simp[]) >>
  `lo <= t.vs_alloca_next` by decide_tac >>
  simp[ghost_inv_at_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Transport the local ghost facts independently of the low-memory mask. *)
Theorem immutable_linked_path_ghost_transport:
  contract_inv mods exps ctx ce cx /\
  stmt_state_rel (H : (bool # 256 word # type_value) list # num list) ctx func ce cx ee s /\
  ghost_inv_at D lo d ce cx ee G tn s /\ dead_lo_ok H D lo ce cx /\
  ce.ce_is_ctor /\ local_ptrs_reserved ce su /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\ evaluate_type (get_tenv cx) ty = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\ fin.scopes = ee.scopes /\
  (!b n. regions_disjoint b n (off+k) (type_memory_size ptv) ==>
     mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory) /\
  (!i. ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\ i IN tf.t_mem ==>
       i IN tn.t_mem) /\
  (!i. i < lo /\ i IN tf.t_mem ==> imm_section_dead_mods ce (mem_bytes_at 0 lo q.vs_memory) i) /\
  (!x cap. ce.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at su x) /\
  (!x cap. ce.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at su x) /\
  (!x. not_fresh_at su x ==> lookup_var x q = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  q.vs_call_ctx = s.vs_call_ctx /\ q.vs_accounts = s.vs_accounts /\
  q.vs_transient = s.vs_transient /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
  allocas_from lo q /\ s.vs_alloca_next <= q.vs_alloca_next ==>
  ghost_inv_at D lo d ce cx fin Gf tf q
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_assign_declared_region_linked >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `!n b len. local_region ce ee.scopes s n b len ==>
    mem_bytes_at b len q.vs_memory = mem_bytes_at b len s.vs_memory /\
    (!i. b <= i /\ i < b+len /\ i IN tf.t_mem ==> i IN tn.t_mem)` by
    (rpt gen_tac >> strip_tac >>
     `regions_disjoint b len (off+k) (type_memory_size ptv)` by
       (qpat_assum `!nm a n. local_region ce ee.scopes s nm a n ==> _`
          (drule_then (mp_tac o REWRITE_RULE [regions_disjoint_def])) >>
        simp[regions_disjoint_def] >> decide_tac) >>
     conj_tac >- simp[] >> rpt strip_tac >>
     qpat_assum `!i. _ ==> i IN tn.t_mem` irule >>
     fs[regions_disjoint_def] >> decide_tac) >>
  `!im. D.d_imm im = UNIV` by fs[dead_lo_ok_def] >>
  irule immutable_linked_ghost_transport >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[] >>
  first_assum ACCEPT_TAC
QED
