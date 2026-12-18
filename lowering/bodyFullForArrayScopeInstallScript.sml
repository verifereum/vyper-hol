(* Install the loop item at a completed copy, independently of its source. *)
Theory bodyFullForArrayScopeInstall
Ancestors
  bodyFullMemoryFrames typedMemoryCopy stmtSimDeclCopyFrame
  stmtSimForArrayLoop immutableSectionScopeFrame stateRelProj
  exprSimStorageCopy stmtFragPtr stmtSimProps vyperFiniteStoragePreservation
  vyperStorageFootprint vyperState loweringPosts bodyPtrDefs
  exprLoweringProps loweringStateRelDefs localPtrsProps compileEnv
  venomState venomMemDefs ptrDiscipline finite_map words arithmetic pred_set
  bodyFullForArrayItemReserved[qualified] exprSimBufferStore[qualified]
  bodyPtrMakeArrayCopyStateFrame[qualified]

Theorem array_copy_scope_imm_base[local]:
  cenv_top_ext c bc scopes ==> bc.ce_imm_alloca = c.ce_imm_alloca
Proof
  simp[cenv_top_ext_def] >> strip_tac >>
  qpat_x_assum `_ = c` (SUBST1_TAC o SYM) >> simp[]
QED

Theorem array_copy_install_state[local]:
  stmt_state_rel H ctx func c cx es s /\
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  fn_inst_ids_distinct func /\ lookup_scopes id es.scopes = NONE /\
  local_ptrs_reserved bc sa /\ not_local_ptr bc (FEMPTY :: es.scopes) xd /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) cap) /\
  not_fresh_at sa xd /\ lookup_var xd s = SOME dw /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
  inst.inst_outputs = [xd] /\ FLOOKUP s.vs_allocas inst.inst_id = SOME (w2n dw,cap) /\
  cap = type_memory_size dtv /\ typed_copy_state_frame sa (w2n dw) cap s t /\
  val_in_memory dtv v (w2n dw) t.vs_memory /\ val_wf dtv v /\ value_has_type dtv v ==>
  stmt_state_rel H ctx func bc cx
    (es with scopes :=
      (FEMPTY |+ (id,<|assignable := F; type := dtv; value := v|>)) :: es.scopes) t
Proof
  strip_tac >>
  qabbrev_tac `empty = es with scopes := FEMPTY :: es.scopes` >>
  `stmt_state_rel H ctx func bc cx empty s` by
    (simp[Abbr `empty`] >> irule array_empty_scope_rel_transport >>
     qexists_tac `c` >> simp[]) >>
  `copy_static t = copy_static s` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[copy_static_def,venom_state_component_equality]) >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  `!(sc:(string |-> scope_entry) list). es with scopes := sc = empty with scopes := sc` by
    simp[Abbr `empty`] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  irule stmt_state_rel_declare_copy_frame >>
  simp[Abbr `empty`,lookup_scopes_def] >>
  qexistsl [`inst`,`s`,`sa`,`dw`] >> simp[] >>
  qpat_assum `!a n. _ ==> mem_bytes_at a n _ = _` mp_tac >>
  simp[ADD_COMM]
QED

(* Allocation at the item site cannot overlap any live, older binding. *)
Theorem array_copy_preserves_live_footprint[local]:
  stmt_state_rel H ctx func c cx es s /\ fn_inst_ids_distinct func /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (off,cap) /\
  not_local_ptr c es.scopes xd /\ lookup_scopes name es.scopes = SOME entry /\
  FLOOKUP c.ce_vars name = SOME (PtrVar (Var p) sz) /\ lookup_var p s = SOME w ==>
  val_wf entry.type entry.value /\
  (!i. w2n w <= i /\ i < w2n w + val_footprint entry.type entry.value ==>
       ~(off <= i /\ i < off + cap))
Proof
  strip_tac >> drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `local_region c es.scopes s name (w2n w) sz` by
    (simp[local_region_def] >> qexistsl [`entry`,`p`,`w`] >> simp[]) >>
  drule_all local_ptrs_rel_alloca_disjoint >>
  simp[loweringStateRelDefsTheory.regions_disjoint_def] >> strip_tac >>
  qpat_x_assum `local_ptrs_rel _ _ _ _`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [local_ptrs_rel_def]) >>
  disch_then (qspecl_then [`name`,`entry`,`p`,`sz`] mp_tac) >> simp[] >>
  strip_tac >> simp[] >>
  `val_footprint entry.type entry.value <= type_memory_size entry.type` by
    (irule exprSimPropsTheory.val_footprint_le >> simp[]) >>
  decide_tac
QED

Theorem for_array_copy_preserves_old_ghost:
  stmt_state_rel (H:(bool # bytes32 # type_value) list # num list) ctx func c cx es s /\
  ghost_inv_at D lo d c cx es G tn s /\
  return_buf_frame d c sa s /\ local_ptrs_reserved c sa /\
  (!x n. c.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  fn_inst_ids_distinct func /\ not_local_ptr c es.scopes xd /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (off,cap) /\
  typed_copy_state_frame sa off cap s t /\
  (!i. ~(off <= i /\ i < off + cap) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
  tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
  (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)) ==>
  ghost_inv_at D lo d c cx es Gf tf t
Proof
  strip_tac >>
  `!x cap. c.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x` by
    (Cases_on `d` >> fs[return_buf_frame_def] >>
     rename1 `return_buf_frame (SOME rb) _ _ _` >> PairCases_on `rb` >>
     fs[return_buf_frame_def] >> metis_tac[]) >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `lo <= off` by (fs[allocas_from_def] >> metis_tac[]) >>
  qpat_x_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [typed_copy_state_frame_def,typed_copy_frame_def,venom_state_component_equality]) >>
  `allocas_from lo t` by
    (pure_rewrite_tac[allocas_from_def] >>
     qpat_assum `t.vs_allocas = s.vs_allocas` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  irule body_full_memory_ghost_frame >> simp[] >>
  qexistsl [`G`,`s`,`sa`,`tn`,`{i | off <= i /\ i < off + cap}`] >>
  simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all array_copy_preserves_live_footprint >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      `i + 1 <= off \/ off + cap <= i` by decide_tac >> simp[])
  >- (rpt gen_tac >> strip_tac >>
      `~(off <= i)` by decide_tac >>
      qpat_assum `!j. _ ==> (j IN tf.t_mem <=> _)` (qspec_then `i` mp_tac) >> simp[])
  >> qpat_assum `!a n. _ ==> mem_bytes_at a n _ = _`
       (qspecl_then [`0`,`lo`] mp_tac) >> simp[]
QED

(* A staging write targets an allocation with no source-language binding. *)
Theorem for_array_copy_to_scratch_state:
  stmt_state_rel H ctx func c cx es s /\ local_ptrs_reserved c sa /\
  fn_inst_ids_distinct func /\ not_local_ptr c es.scopes x /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\ inst.inst_outputs = [x] /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (off,cap) /\
  typed_copy_state_frame sa off cap s t ==>
  stmt_state_rel H ctx func c cx es t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `q = t with <|vs_prev_bb := s.vs_prev_bb;
                            vs_current_bb := s.vs_current_bb;
                            vs_inst_idx := s.vs_inst_idx|>` >>
  `stmt_state_rel H ctx func c cx es q` suffices_by
    (simp[Abbr `q`,bodyPtrMakeArrayCopyStateFrameTheory.literal_stmt_state_rel_cursor]) >>
  irule exprSimBufferStoreTheory.buffer_store_state_frame >>
  qexistsl [`off`,`cap`,`s`,`sa`] >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  simp[Abbr `q`] >> rpt conj_tac
  >- (rpt strip_tac >>
      drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
      drule_all local_ptrs_rel_alloca_disjoint >>
      simp[loweringStateRelDefsTheory.regions_disjoint_def,DISJ_COMM])
  >- (rpt strip_tac >> fs[lookup_var_def])
  >- (rpt strip_tac >>
      qpat_assum `!a n. _ ==> mem_bytes_at a n t.vs_memory = _` irule >>
      simp[]) >>
  disch_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `immutable_alloca_sep func (c with ce_module := src) cx es s` by
    (Cases_on `src = c.ce_module` >>
     fs[stmt_state_rel_def, state_rel_def, optionTheory.IS_SOME_EXISTS,
        compileEnvTheory.compile_env_component_equality] >> metis_tac[]) >>
  rename1 `regions_disjoint imm_off (type_memory_size tv) off cap` >>
  qpat_x_assum `immutable_alloca_sep _ _ _ _ _`
    (mp_tac o SIMP_RULE (srw_ss()) [immutable_alloca_sep_def]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!name tv v off. _ ==> _ /\ _ /\ _`
    (qspecl_then [`name`,`tv`,`v`,`imm_off`] mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!inst b sz. MEM inst _ /\ _ ==> _`
    (drule_all_then ACCEPT_TAC)
QED

Theorem array_copy_extend_ghost[local]:
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) cap) /\
  ghost_inv_at D lo d c cx es Gf tf t /\
  lookup_var xd t = SOME dw /\ ptr_covers Gf tf xd t cap /\
  (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
    val_in_memory dtv v (w2n dw) mem) ==>
  ghost_inv_at D lo d bc cx
    (es with scopes :=
      (FEMPTY |+ (id,<|assignable := F; type := dtv; value := v|>)) :: es.scopes)
    Gf tf t
Proof
  strip_tac >>
  drule_then assume_tac array_copy_scope_imm_base >>
  drule_then assume_tac cenv_top_ext_return_pc >>
  drule_then assume_tac cenv_top_ext_return_buf >>
  qpat_assum `cenv_top_ext _ _ _`
    (fn th => assume_tac (GEN_ALL (MATCH_MP imm_section_dead_mods_top_ext th))) >>
  fs[ghost_inv_at_def] >> simp[] >>
  conj_tac
  >- (map_every qx_gen_tac [`name`,`entry`,`p`,`sz`] >> Cases_on `name = id` >>
      fs[lookup_scopes_def,FLOOKUP_UPDATE] >> strip_tac >> gvs[] >>
      first_x_assum drule_all >> simp[]) >>
  Cases_on `d` >> simp[return_buf_ptr_def] >>
  rename1 `return_buf_ptr (SOME rb) _ _ _ _` >> PairCases_on `rb` >>
  fs[return_buf_ptr_def]
QED

Theorem for_nonslot_array_install_copy_scope:
  EL k vs = Value v /\ value_has_type dtv v /\ val_wf dtv v /\
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  local_ptrs_reserved c sa /\ local_ptrs_reserved bc sb /\
  return_buf_frame d c sa s /\
  (!x sz. c.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  not_fresh_at sa xd /\ FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  lookup_scopes id es.scopes = NONE /\ capacity = type_memory_size dtv /\
  fn_inst_ids_distinct func /\
  FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  (?inst. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
     inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
  lookup_var xd s = SOME dw /\ lookup_var xd t = SOME dw /\
  ptr_covers Gf tnf xd t capacity /\
  val_in_memory dtv v (w2n dw) t.vs_memory /\
  (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
    val_in_memory dtv v (w2n dw) mem) /\
  typed_copy_state_frame sa (w2n dw) capacity s t /\
  (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==> (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
  tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
  (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
    op_taint tnf (Var x) = op_taint tn (Var x)) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func c cx es s /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d c cx es G tn s) ==>
  ?ee. read_result cx (EL k vs) es = (INL v,es) /\
    push_scope_with_var id dtv v es = (INL (),ee) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func bc cx ee t /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d bc cx ee Gf tnf t)
Proof
  strip_tac >>
  drule_all_then assume_tac bodyFullForArrayItemReservedTheory.array_item_reserved_at_entry >>
  drule_all_then strip_assume_tac bodyFullForArrayItemReservedTheory.array_item_not_local >>
  qexists_tac `es with scopes :=
    (FEMPTY |+ (id,<|assignable := F; type := dtv; value := v|>)) :: es.scopes` >>
  conj_tac >- simp[read_result_def,return_def] >>
  conj_tac >- simp[push_scope_with_var_def,return_def,evaluation_state_component_equality] >>
  rpt gen_tac >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> _` (drule_then strip_assume_tac) >>
  simp[vyperFiniteStoragePreservationTheory.storage_well_formed_on_scopes] >>
  conj_tac
  >- (irule array_copy_install_state >> simp[] >>
      qexistsl [`c`,`dw`,`inst`,`s`,`sa`] >> gvs[]) >>
  `ghost_inv_at (DF H) lo d c cx es Gf tnf t` by
    (irule for_array_copy_preserves_old_ghost >>
     goal_assum (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)) >>
     goal_assum (drule_at (Pat `ghost_inv_at _ _ _ _ _ _ _ _ _`)) >>
     goal_assum (drule_at (Pat `typed_copy_state_frame _ _ _ _ _`)) >>
     qexistsl [`inst`,`xd`] >> simp[]) >>
  irule array_copy_extend_ghost >> gvs[] >> qexists_tac `c` >> simp[]
QED
