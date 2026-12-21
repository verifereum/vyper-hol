(* Preserve the fragment's older allocations when the iterator item is copied
   and its source-language scope is installed. *)
Theory bodyFullForArrayOuterFrame
Ancestors
  bodyFullPathHistory bodyMemoryDefs stmtFragPtr stmtSimDeclCompose stmtSimDefs
  stateRelProj typedMemoryCopy typedCopyOriginPtrBase fragGasOriginPtrLoop
  loweringPosts loweringStateRelDefs ptrDiscipline venomMemDefs venomState
  compileEnv vyperState list finite_map words
  bodyFullForArrayItemReserved[qualified]

Theorem array_copy_older_region[local]:
  allocas_non_overlapping s /\
  FLOOKUP s.vs_allocas aidItem = SOME (dst,capacity) /\ cutoff <= aidItem ==>
  !aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < cutoff ==>
    off + sz <= dst \/ dst + capacity <= off
Proof
  rw[allocas_non_overlapping_def] >>
  `aid <> aidItem` by decide_tac >>
  first_x_assum (qspecl_then [`aid`,`aidItem`,`off`,`sz`,`dst`,`capacity`] mp_tac) >>
  simp[]
QED

Theorem for_array_staged_copy_old_bytes:
  allocas_non_overlapping s /\
  FLOOKUP s.vs_allocas aidStage = SOME (stage,stageSize) /\ cutoff <= aidStage /\
  FLOOKUP s.vs_allocas aidItem = SOME (item,itemSize) /\ cutoff <= aidItem /\
  typed_copy_frame stage stageSize s.vs_memory m.vs_memory /\
  typed_copy_frame item itemSize m.vs_memory t.vs_memory /\
  (!i. ~(stage <= i /\ i < stage + stageSize) ==> (i IN tm.t_mem <=> i IN ts.t_mem)) /\
  (!i. ~(item <= i /\ i < item + itemSize) ==> (i IN tt.t_mem <=> i IN tm.t_mem)) ==>
  !aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < cutoff ==>
    mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory /\
    (!i. off <= i /\ i < off + sz ==> (i IN tt.t_mem <=> i IN ts.t_mem))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `off + sz <= stage \/ stage + stageSize <= off` ASSUME_TAC
  >- (irule (Q.INST [`dst` |-> `stage`, `capacity` |-> `stageSize`] array_copy_older_region) >>
      metis_tac[]) >>
  Q.SUBGOAL_THEN `off + sz <= item \/ item + itemSize <= off` ASSUME_TAC
  >- (irule (Q.INST [`dst` |-> `item`, `capacity` |-> `itemSize`] array_copy_older_region) >>
      metis_tac[]) >>
  conj_tac >-
    (irule EQ_TRANS >> qexists_tac `mem_bytes_at off sz m.vs_memory` >>
     conj_tac >- fs[typed_copy_frame_def] >> fs[typed_copy_frame_def]) >>
  qx_gen_tac `i` >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `~(stage <= i /\ i < stage + stageSize)` by decide_tac >>
  `~(item <= i /\ i < item + itemSize)` by decide_tac >>
  simp[]
QED

Theorem array_copy_install_alloca_frame[local]:
  alloca_frame c es0 sa0 s0 bc (es with scopes updated_by CONS FEMPTY) s /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP s.vs_allocas aid = SOME b) /\
  allocas_non_overlapping s /\
  FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\ sa0.cs_next_id <= aidItem /\
  lookup_var xd s = SOME dw /\ FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  push_scope_with_var id dtv v es = (INL (),ee) /\
  (!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
    mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory) /\
  local_ptrs_reserved bc sa /\ (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) ==>
  alloca_frame c es0 sa0 s0 bc ee t
Proof
  strip_tac >>
  qabbrev_tac `empty = es with scopes updated_by CONS FEMPTY` >>
  irule alloca_frame_trans >> qexistsl [`bc`,`empty`,`s`,`sa0`] >> simp[] >>
  irule alloca_frame_declare_store >>
  qexistsl [`aidItem`,`<|assignable := F; type := dtv; value := v|>`,
    `empty`,`id`,`xd`,`es.scopes`,`s`,`sa0`,`sa`,`FEMPTY`,`dw`,`capacity`] >>
  gvs[Abbr `empty`,alloca_frame_same,push_scope_with_var_def,return_def] >>
  first_assum ACCEPT_TAC
QED

Theorem for_nonslot_array_copy_outer_frames_from_old_rows:
  stmt_state_rel H ctx func c cx es s /\
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  local_ptrs_reserved c sa /\ local_ptrs_reserved bc sbCopy /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  not_fresh_at sa xd /\ lookup_var xd s = SOME dw /\
  sa0.cs_next_id <= aidItem /\ FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  push_scope_with_var id dtv v es = (INL (),ee) /\
  sa.cs_next_var <= sbCopy.cs_next_var /\ return_buf_frame d c sa s /\
  fn_inst_ids_distinct func /\ alloca_history func s /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
  typed_copy_state_frame sa frame_base span s t /\
  (!x. not_fresh_at sa x ==>
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
  (!i. ~(frame_base <= i /\ i < frame_base + span) ==>
    (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
  (!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
    mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory /\
    (!i. off <= i /\ i < off + sz ==> (i IN tnf.t_mem <=> i IN tn.t_mem))) /\
  alloca_frame c es0 sa0 s0 bc (es with scopes updated_by CONS FEMPTY) s /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP s.vs_allocas aid = SOME b) /\
  (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x s = SOME w) /\
  (!x. not_fresh_at sa0 x ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa0 x ==>
    FLOOKUP G x = FLOOKUP G0 x /\ op_taint tn (Var x) = op_taint tn0 (Var x)) /\
  (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < sa0.cs_next_id /\
    (!name b len. local_region c es0.scopes s0 name b len ==>
      off + sz <= b \/ b + len <= off) /\
    off <= i /\ i < off + sz /\ i IN tn.t_mem ==> i IN tn0.t_mem) ==>
  return_buf_frame d bc sbCopy t /\
  alloca_history func t /\ allocas_from lo t /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  s0.vs_alloca_next <= t.vs_alloca_next /\
  alloca_frame c es0 sa0 s0 bc ee t /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
  typed_copy_frame frame_base span s.vs_memory t.vs_memory /\
  (!i. ~(frame_base <= i /\ i < frame_base + span) ==>
    (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
  t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP t.vs_allocas aid = SOME b) /\
  (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x t = SOME w) /\
  (!x. not_fresh_at sa0 x ==>
    FLOOKUP Gf x = FLOOKUP G0 x /\ op_taint tnf (Var x) = op_taint tn0 (Var x)) /\
  (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < sa0.cs_next_id /\
    (!name b len. local_region c es0.scopes s0 name b len ==>
      off + sz <= b \/ b + len <= off) /\
    off <= i /\ i < off + sz /\ i IN tnf.t_mem ==> i IN tn0.t_mem)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all bodyFullForArrayItemReservedTheory.array_item_reserved_at_entry >> strip_tac >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `allocas_non_overlapping s` by fs[alloca_inv_def] >>
  qpat_assum `!D. gas_origin_ptr_path F _ _ _ _` (qspec_then `ARB:dead` assume_tac) >>
  `alloca_history func t` by
    (irule body_full_path_alloca_history >>
     qpat_assum `gas_origin_ptr_path F _ (s,G,tn) [] (OK t,Gf,tnf)` (irule_at Any) >> simp[]) >>
  drule_then assume_tac typed_copy_state_frame_allocas_below_fmp >>
  qpat_x_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
  qpat_x_assum `(t with <|vs_vars := _; vs_memory := _; vs_prev_bb := _;
      vs_current_bb := _; vs_inst_idx := _|>) = s`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality]) >>
  `return_buf_frame d bc sbCopy t` by
    (irule return_buf_frame_frame >> qexistsl [`c`,`s`,`sa`] >>
     drule cenv_top_ext_return_buf >> simp[]) >>
  `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
      mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
       mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory /\ _`
       (qspecl_then [`aid`,`off`,`sz`] mp_tac) >> simp[]) >>
  drule_all_then assume_tac array_copy_install_alloca_frame >>
  `allocas_from lo t` by
    (pure_rewrite_tac[allocas_from_def] >>
     qpat_assum `t.vs_allocas = s.vs_allocas` SUBST1_TAC >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `FLOOKUP s.vs_allocas aid = SOME (off,sz)` by simp[] >>
  `i IN tn.t_mem` by
    (qpat_assum `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
       mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory /\ _`
       (qspecl_then [`aid`,`off`,`sz`] mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `i` mp_tac o cj 2) >>
     simp[]) >>
  qpat_assum `!a b len j. FLOOKUP s0.vs_allocas a = _ /\ _ ==> j IN tn0.t_mem`
    (qspecl_then [`aid`,`off`,`sz`,`i`] MATCH_MP_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_nonslot_array_copy_outer_frames:
  stmt_state_rel H ctx func c cx es s /\
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  local_ptrs_reserved c sa /\ local_ptrs_reserved bc sbCopy /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  not_fresh_at sa xd /\ lookup_var xd s = SOME dw /\
  sa0.cs_next_id <= aidItem /\ FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  push_scope_with_var id dtv v es = (INL (),ee) /\
  sa.cs_next_var <= sbCopy.cs_next_var /\ return_buf_frame d c sa s /\
  fn_inst_ids_distinct func /\ alloca_history func s /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
  typed_copy_state_frame sa (w2n dw) capacity s t /\
  (!x. not_fresh_at sa x ==>
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
  (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
    (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
  alloca_frame c es0 sa0 s0 bc (es with scopes updated_by CONS FEMPTY) s /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP s.vs_allocas aid = SOME b) /\
  (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x s = SOME w) /\
  (!x. not_fresh_at sa0 x ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa0 x ==>
    FLOOKUP G x = FLOOKUP G0 x /\ op_taint tn (Var x) = op_taint tn0 (Var x)) /\
  (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < sa0.cs_next_id /\
    (!name b len. local_region c es0.scopes s0 name b len ==>
      off + sz <= b \/ b + len <= off) /\
    off <= i /\ i < off + sz /\ i IN tn.t_mem ==> i IN tn0.t_mem) ==>
  return_buf_frame d bc sbCopy t /\
  alloca_history func t /\ allocas_from lo t /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  s0.vs_alloca_next <= t.vs_alloca_next /\
  alloca_frame c es0 sa0 s0 bc ee t /\
  (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
  typed_copy_frame (w2n dw) capacity s.vs_memory t.vs_memory /\
  (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
    (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
  t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP t.vs_allocas aid = SOME b) /\
  (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x t = SOME w) /\
  (!x. not_fresh_at sa0 x ==>
    FLOOKUP Gf x = FLOOKUP G0 x /\ op_taint tnf (Var x) = op_taint tn0 (Var x)) /\
  (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < sa0.cs_next_id /\
    (!name b len. local_region c es0.scopes s0 name b len ==>
      off + sz <= b \/ b + len <= off) /\
    off <= i /\ i < off + sz /\ i IN tnf.t_mem ==> i IN tn0.t_mem)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `allocas_non_overlapping s` by
    (drule_then (mp_tac o cj 2) stmt_state_rel_local_ptrs_alloca >>
     simp[alloca_inv_def]) >>
  `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
      off + sz <= w2n dw \/ w2n dw + capacity <= off` by
    (match_mp_tac array_copy_older_region >> simp[]) >>
  `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
      mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory /\
      (!i. off <= i /\ i < off + sz ==> (i IN tnf.t_mem <=> i IN tn.t_mem))` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id ==>
       off + sz <= w2n dw \/ w2n dw + capacity <= off`
       (qspecl_then [`aid`,`off`,`sz`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
     conj_tac >-
       (qpat_assum `typed_copy_state_frame sa (w2n dw) capacity s t`
          (irule o cj 1 o REWRITE_RULE [typed_copy_frame_def] o cj 3 o
             REWRITE_RULE [typed_copy_state_frame_def]) >>
        first_assum ACCEPT_TAC) >>
     qx_gen_tac `i` >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     `~(w2n dw <= i /\ i < w2n dw + capacity)` by decide_tac >>
     qpat_assum `!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==> _`
       (drule_then ACCEPT_TAC)) >>
  drule_all_then ACCEPT_TAC for_nonslot_array_copy_outer_frames_from_old_rows
QED
