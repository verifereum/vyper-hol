Theory bodyFullExtendImmutablePost
Ancestors
  valueInfMemory[qualified]
  immutableLinkedPathFrame immutableRootLinkedPost
  immutableRegionTypingProps bodyInvCodeProps exprSimHypsDefs exprLoweringProps
  exprSimConvertFromBytes stateRelProj loweringStateRelDefs stmtSimDefs
  bodyPtrSubscriptMemoryRebuild bodyPtrBytestringBuiltinsWindowGhost
  allocationPtr ptrDiscipline localPtrsProps bodyPtrDefs gasContext
  valueEncodingDefs valueEncodingProps valueEncodingProofs valueTypingMemoryProps
  vyperPlaceFrames vyperInterpreter vyperState vyperTypeEnv
  compileEnv venomState finite_map list arithmetic pred_set
  loweringSlice placeMemoryProtectedFrame exprSimProps option
  immutableDeployAssignMemoryFrame

(* Patch back the old padded bytes above the restored frontier. The
   witness need not have the same physical length as the old memory. *)
Theorem extend_frontier_memory[local]:
  LENGTH old <= LENGTH actual /\
  (!b n. b+n <= limit /\ regions_disjoint b n cut width ==>
     mem_bytes_at b n actual = mem_bytes_at b n old) ==>
  ?m. LENGTH m = LENGTH actual /\
      (!b n. b+n <= limit ==> mem_bytes_at b n m = mem_bytes_at b n actual) /\
      (!b n. regions_disjoint b n cut width ==>
         mem_bytes_at b n m = mem_bytes_at b n old)
Proof
  strip_tac >>
  qexists `GENLIST (\i. if i < limit then EL i actual
                        else if i < LENGTH old then EL i old else 0w)
                   (LENGTH actual)` >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> irule mem_bytes_at_pointwise >> rpt strip_tac >>
      `addr < limit` by decide_tac >> simp[EL_GENLIST]) >>
  rpt strip_tac >> irule mem_bytes_at_pointwise >> rpt strip_tac >>
  simp[EL_GENLIST] >> Cases_on `addr < LENGTH actual`
  >- (simp[EL_GENLIST] >> Cases_on `addr < limit` >> simp[] >>
      `mem_bytes_at addr 1 actual = mem_bytes_at addr 1 old` by
        (first_x_assum irule >> fs[loweringStateRelDefsTheory.regions_disjoint_def] >>
         decide_tac) >>
      pop_assum (mp_tac o Q.AP_TERM `EL 0`) >> simp[EL_mem_bytes_at]) >>
  `~(addr < LENGTH old)` by decide_tac >> simp[]
QED

Theorem extend_immutables_memory_update[local]:
  stmt_state_rel H ctx func ce cx es s /\
  (src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src)) /\
  LENGTH s.vs_memory <= LENGTH m /\
  (!b n. b+n <= s.vs_alloca_next ==>
         mem_bytes_at b n m = mem_bytes_at b n s.vs_memory) ==>
  immutables_rel ce cx.txn.target src ce.ce_is_ctor es (s with vs_memory := m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac stmt_state_rel_immutable_alloca_sep_source >>
  `immutables_rel ce cx.txn.target src ce.ce_is_ctor es s` by
    (drule_then (strip_assume_tac o REWRITE_RULE[state_rel_def])
       stmt_state_rel_state_rel >>
     qpat_x_assum `src = _ \/ _` strip_assume_tac
     >- gvs[]
     >- (Cases_on `ALOOKUP ce.ce_modules src` >> gvs[])) >>
  irule immutables_rel_mem_agree >> qexists `s` >> simp[] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >>
  qpat_x_assum `immutable_alloca_sep _ _ _ _ _` mp_tac >>
  simp[immutable_alloca_sep_def] >> metis_tac[]
QED

Theorem extend_immutable_sep_memory_update[local]:
  immutable_alloca_sep func ce cx es s ==>
  immutable_alloca_sep func ce cx es (s with vs_memory := m)
Proof
  strip_tac >> irule immutable_alloca_sep_fields >> qexistsl [`s`,`es`] >>
  simp[local_region_def,lookup_var_def] >> metis_tac[]
QED

Theorem extend_stmt_memory_update:
  stmt_state_rel H ctx func ce cx es s /\
  LENGTH s.vs_memory <= LENGTH m /\
  (!b n. b+n <= s.vs_alloca_next ==>
         mem_bytes_at b n m = mem_bytes_at b n s.vs_memory) ==>
  stmt_state_rel H ctx func ce cx es (s with vs_memory := m)
Proof
  strip_tac >> drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `local_ptrs_rel func ce es.scopes (s with vs_memory := m)` by
    (irule local_ptrs_rel_mem_agree >> qexists `s` >> simp[lookup_var_def] >>
     rpt strip_tac >> gvs[] >> sym_tac >> first_x_assum irule >>
     drule_all_then ACCEPT_TAC dynamic_local_region_bound) >>
  `state_rel H func ce cx es (s with vs_memory := m)` by
    (drule_then assume_tac stmt_state_rel_state_rel >>
     irule state_rel_frame >> simp[] >> qexistsl [`es`,`s`] >>
     simp[evaluation_state_component_equality] >>
     gen_tac >> disch_tac >> irule extend_immutables_memory_update >> metis_tac[]) >>
  `!src. src = ce.ce_module \/ IS_SOME (ALOOKUP ce.ce_modules src) ==>
    immutable_alloca_sep func (ce with ce_module := src) cx es
      (s with vs_memory := m)` by
    (gen_tac >> disch_tac >> irule extend_immutable_sep_memory_update >>
     irule stmt_state_rel_immutable_alloca_sep_source >> metis_tac[]) >>
  `immutable_alloca_sep func ce cx es (s with vs_memory := m)` by
    (first_x_assum (qspec_then `ce.ce_module` mp_tac) >>
     simp[compile_env_component_equality]) >>
  `immutable_base_zero ce (s with vs_memory := m)` by
    (irule immutable_base_zero_frame >> qexists `s` >> simp[lookup_var_def] >>
     drule_then ACCEPT_TAC stmt_state_rel_immutable_base_zero) >>
  irule stmt_state_rel_allocas_frame >>
  qpat_assum `stmt_state_rel _ _ _ _ _ _ s` (irule_at Any) >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

(* Lift the modified subwindow to the linked root representation. *)
Theorem extend_linked_path_state[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  stmt_state_rel H ctx func ce cx es s /\ local_ptrs_reserved ce sa /\
  ce.ce_is_ctor /\ FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\
  write_place cx (ImmutablePlace owner id path) v es = (INL (),fin) /\
  value_has_type ptv v /\ val_in_memory ptv v (off+k) q.vs_memory /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH q.vs_memory /\
  (!b n. regions_disjoint b n (off+k) (type_memory_size ptv) ==>
         mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory) ==>
  stmt_state_rel H ctx func ce cx fin q
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_linked_path_root_memory >>
  irule immutable_root_linked_state >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]
QED

(* Global off-cut agreement is needed only for these two linked-write
   lemmas, so give them the patched memory and the restricted taint. *)
Theorem extend_frontier_linked_post[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  stmt_state_rel (H : (bool # 256 word # type_value) list # num list) ctx func ce cx es s /\
  ghost_inv_at D lo d ce cx es G tn s /\ dead_lo_ok H D lo ce cx /\
  ce.ce_is_ctor /\ local_ptrs_reserved ce sa /\
  FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\ evaluate_type (get_tenv cx) ty = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\ value_has_type ptv v /\
  write_place cx (ImmutablePlace owner id path) v es = (INL (),fin) /\
  (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
  LENGTH s.vs_memory <= LENGTH t.vs_memory /\ off+k+type_memory_size ptv <= s.vs_alloca_next /\
  (!b n. b+n <= s.vs_alloca_next /\ regions_disjoint b n (off+k) (type_memory_size ptv) ==>
         mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory) /\
  (!m. mem_agree_outside tf.t_mem t.vs_memory m ==> val_in_memory ptv v (off+k) m) /\
  (!i. i < s.vs_alloca_next /\ ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\
       i IN tf.t_mem ==> i IN tn.t_mem) ==>
  stmt_state_rel H ctx func ce cx fin t /\
  (!i. i < lo /\ i IN tf.t_mem ==>
       imm_section_dead_mods ce (mem_bytes_at 0 lo t.vs_memory) i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (qx_choose_then `mem` strip_assume_tac) extend_frontier_memory >>
  qabbrev_tac `q = t with vs_memory := mem` >>
  qabbrev_tac `tm = tf with t_mem := tf.t_mem INTER {i | i < s.vs_alloca_next}` >>
  `!b n. regions_disjoint b n (off+k) (type_memory_size ptv) ==>
         mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory` by simp[Abbr `q`] >>
  `!i. ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\ i IN tm.t_mem ==>
       i IN tn.t_mem` by (simp[Abbr `tm`] >> metis_tac[]) >>
  `val_wf ptv v` by
    (irule (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >> simp[] >>
     qexistsl_tac [`t.vs_memory`, `off+k`] >>
     first_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
  `!m. mem_agree_outside tm.t_mem q.vs_memory m ==> val_in_memory ptv v (off+k) m` by
    (rpt strip_tac >> irule robust_val_in_memory_window_transport >>
     qpat_assum `mem_agree_outside _ _ m` (irule_at Any) >>
     qexistsl [`t.vs_memory`,`type_memory_size ptv`,`tf.t_mem`] >>
     simp[Abbr `q`,Abbr `tm`,val_footprint_le]) >>
  conj_tac
  >- (`val_in_memory ptv v (off+k) q.vs_memory` by
        (first_x_assum irule >> simp[mem_agree_outside_def]) >>
      `stmt_state_rel H ctx func ce cx fin q` by
        (irule extend_linked_path_state >>
         rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
         fs[Abbr `q`,lookup_var_def,venom_state_component_equality]) >>
      `(q with vs_memory := t.vs_memory) = t` by
        simp[Abbr `q`,venom_state_component_equality] >>
      `stmt_state_rel H ctx func ce cx fin (q with vs_memory := t.vs_memory)`
        suffices_by simp[] >>
      irule extend_stmt_memory_update >> fs[Abbr `q`,venom_state_component_equality]) >>
  `lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `off + type_memory_size itv <= lo /\
   (!i. i < lo /\ i IN tm.t_mem ==>
        imm_section_dead_mods ce (mem_bytes_at 0 lo q.vs_memory) i)` by
    (irule immutable_linked_path_section_dead >>
     rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[]) >>
  `mem_bytes_at 0 lo q.vs_memory = mem_bytes_at 0 lo t.vs_memory` by simp[Abbr `q`] >>
  rpt strip_tac >>
  `i IN tm.t_mem` by (simp[Abbr `tm`] >> decide_tac) >> metis_tac[]
QED

(* A restored constructor cursor permits scratch bytes and taints above the
   allocation frontier. The post preserves the existing allocations below it. *)
Theorem body_extend_immutable_place_store_post:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env ee /\
  stmt_state_rel (H : (bool # 256 word # type_value) list # num list) ctx func cenv cx ee s /\
  ghost_inv_at D lo d cenv cx ee G tn s /\ dead_lo_ok H D lo cenv cx /\
  cenv.ce_is_ctor /\ local_ptrs_reserved cenv sa /\
  FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  cenv.ce_module_var_type (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\ value_has_type ptv v /\
  write_place cx (ImmutablePlace owner id path) v ee = (INL (),ff) /\
  (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
            vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
            vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  LENGTH s.vs_memory <= LENGTH t.vs_memory /\
  (!b n. b+n <= s.vs_alloca_next /\ regions_disjoint b n (off+k) (type_memory_size ptv) ==>
         mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory) /\
  (!m. mem_agree_outside tf.t_mem t.vs_memory m ==> val_in_memory ptv v (off+k) m) /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
  (!i. i < s.vs_alloca_next /\ ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\
       i IN tf.t_mem ==> i IN tn.t_mem) ==>
  stmt_state_rel H ctx func cenv cx ff t /\
  ghost_inv_at D lo d cenv cx ff Gf tf t /\
  alloca_frame cenv ee sa s cenv ff t /\
  (!aid b n i. FLOOKUP s.vs_allocas aid = SOME (b,n) /\ aid < sa.cs_next_id /\
       b <= i /\ i < b+n /\ i IN tf.t_mem ==> i IN tn.t_mem)
Proof
  strip_tac >>
  drule_all_then strip_assume_tac immutable_assign_declared_region_linked >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `off+k+type_memory_size ptv <= s.vs_alloca_next` by decide_tac >>
  `!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s` by simp[] >>
  drule_all_then strip_assume_tac extend_frontier_linked_post >>
  `ff.scopes = ee.scopes` by drule_then ACCEPT_TAC write_immutable_place_scopes >>
  `t.vs_call_ctx = s.vs_call_ctx /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_allocas = s.vs_allocas /\
   t.vs_alloca_next = s.vs_alloca_next` by
    (qpat_assum `_ = s` mp_tac >> simp[venom_state_component_equality]) >>
  `!b n. b+n <= s.vs_alloca_next /\ regions_disjoint off (type_memory_size itv) b n ==>
     mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory /\
     (!i. b <= i /\ i < b+n /\ i IN tf.t_mem ==> i IN tn.t_mem)` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (first_x_assum irule >> fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
     rpt strip_tac >> first_x_assum irule >>
     fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  `!name b n. local_region cenv ee.scopes s name b n ==>
     mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory /\
     (!i. b <= i /\ i < b+n /\ i IN tf.t_mem ==> i IN tn.t_mem)` by
    (rpt gen_tac >> strip_tac >>
     drule_all_then assume_tac dynamic_local_region_bound >>
     first_x_assum irule >>
     qpat_assum `!nm b n. local_region _ _ _ nm b n ==> _` (drule_then assume_tac) >>
     simp[]) >>
  `!aid b n. FLOOKUP s.vs_allocas aid = SOME (b,n) ==>
     mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory /\
     (!i. b <= i /\ i < b+n /\ i IN tf.t_mem ==> i IN tn.t_mem)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!b n. _ /\ regions_disjoint off _ b n ==> _` irule >>
     qpat_assum `!aid b n. FLOOKUP s.vs_allocas aid = SOME (b,n) ==> _`
       (drule_then assume_tac) >>
     fs[venomMemDefsTheory.alloca_inv_def,venomMemDefsTheory.alloca_next_valid_def] >>
     first_x_assum (drule_then ACCEPT_TAC)) >>
  simp[] >> conj_tac
  >- (`!im. D.d_imm im = UNIV` by fs[dead_lo_ok_def] >>
      `allocas_from lo t` by
        (`allocas_from lo s` by fs[ghost_inv_at_def] >>
         qpat_x_assum `allocas_from lo s` mp_tac >>
         PURE_REWRITE_TAC[allocas_from_def] >>
         qpat_assum `t.vs_allocas = s.vs_allocas` SUBST1_TAC >> simp[]) >>
      irule immutable_linked_ghost_transport >>
      rpt (CHANGED_TAC (first_assum (irule_at Any))) >> simp[] >>
      first_assum ACCEPT_TAC) >>
  conj_tac
  >- (irule (Q.INST_TYPE [`:'a` |-> `:256`] alloca_frame_of_mem_frame) >>
      simp[] >> rpt conj_tac
      >- (rpt strip_tac >>
          qpat_assum `!aid b n. FLOOKUP s.vs_allocas aid = SOME (b,n) ==> _ /\ _`
            (drule_then strip_assume_tac) >> simp[]) >>
      qexistsl [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!aid b n. FLOOKUP s.vs_allocas aid = SOME (b,n) ==> _ /\ _`
    (drule_then strip_assume_tac) >> simp[]
QED
