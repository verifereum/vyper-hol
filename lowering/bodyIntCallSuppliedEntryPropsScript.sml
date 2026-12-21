(* Execution and frame facts for the supplied-argument entry cut. *)
Theory bodyIntCallSuppliedEntryProps
Ancestors
  bodyFullAllocaFresh bodyMemoryDefs bodyFullHashKeccakFixed[qualified]
  bodyFullIfExpReach[qualified] wordArgsPtr exprSimWordArgs[qualified]
  exprSimConvertFromBytes[qualified] exprSimProps[qualified] stateRelProj
  vyperStorageFootprint[qualified] loweringPosts
  loweringHalt venomMemDefs ptrDiscipline bodyPtrDefs loweringStateRelDefs

Theorem supplied_entry_buffer[local]:
  compile_alloc_buffer n sa = (rb,sb) /\ fn_has_code sa sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved ce sa /\
  n < dimword (:256) /\ stmt_state_rel H ctx func ce cx es s /\
  alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ return_buf_frame d ce sa s /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!H'. valid_horizon cx st0 H' es.storage_trace ==>
     stmt_state_rel H' ctx func ce cx es s /\ storage_well_formed_on cx es (FST H') /\
     ghost_inv_at (DF H') lo d ce cx es G tn s) ==>
  ?q (w:bytes32) t Ga tna.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Ga,tna)) /\
    rb.buf_operand = Var q /\ rb.buf_size = n /\
    FLOOKUP Ga q = SOME (w2n w,n) /\ op_taint tna (Var q) = {} /\
    lookup_var q t = SOME (n2w (w2n w)) /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,n) /\
    sa.cs_next_id < sb.cs_next_id /\ lo <= w2n w /\ w2n w + n <= t.vs_alloca_next /\
    not_fresh_at sb q /\
    (!x b sz. local_region ce es.scopes t x b sz ==> w2n w + n <= b \/ b + sz <= w2n w) /\
    wb_frame ce es es sa s t /\ ghost_kept_at lo ce es sa G tn s Ga tna /\
    ctor_immutable_kept lo [] ce cx s tn t tna /\
    alloca_history func t /\ sa.cs_next_var <= sb.cs_next_var /\ s.vs_alloca_next <= t.vs_alloca_next /\
    (!x b sz. local_region ce es.scopes s x b sz <=> local_region ce es.scopes t x b sz) /\
    return_buf_frame d ce sb t /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (!H'. valid_horizon cx st0 H' es.storage_trace ==>
      stmt_state_rel H' ctx func ce cx es t /\ storage_well_formed_on cx es (FST H') /\
      ghost_inv_at (DF H') lo d ce cx es Ga tna t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (INST_TYPE [``:'b`` |-> ``:256``] (REWRITE_RULE []
      (Q.INST [`retaint` |-> `F`] alloc_buffer_origin_ptr_path_exact))) >>
  disch_then (qspecl_then [`tn`,`explicit`,`PG`,`G`]
    (qx_choose_then `q` (qx_choose_then `w` (qx_choose_then `t`
       (qx_choose_then `Ga` (qx_choose_then `tna` strip_assume_tac)))))) >>
  `rb.buf_size = n /\ sb.cs_next_id = sa.cs_next_id + 1 /\ sb.cs_next_var = sa.cs_next_var + 1` by
    (drule compile_alloc_buffer_parts >> simp[]) >>
  `t.vs_memory = s.vs_memory /\ ~t.vs_halted` by
    (qpat_assum `t with <| vs_vars := _; vs_allocas := _; vs_alloca_next := _; vs_inst_idx := _ |> = s`
      (fn th => mp_tac (Q.AP_TERM `\u. u.vs_halted` th) >>
                mp_tac (Q.AP_TERM `\u. u.vs_memory` th)) >> simp[]) >>
  `!x v. not_fresh_at sa x /\ lookup_var x s = SOME v ==> lookup_var x t = SOME v` by
    (rpt strip_tac >> qpat_assum `!x. not_fresh_at sa x ==> _ /\ _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `wb_frame ce es es sa s t` by
    (simp[wb_frame_def, exprSimPropsTheory.locals_kept_mem] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `return_buf_frame d ce sb t` by
    (irule return_buf_frame_frame >> rpt (first_assum (irule_at Any)) >> simp[]) >>
  `!x b sz. local_region ce es.scopes s x b sz <=> local_region ce es.scopes t x b sz` by
    (irule wb_frame_local_regions >> rpt (first_assum (irule_at Any)) >> simp[]) >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `!aid off sz. FLOOKUP s.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id ==>
       off + sz <= s.vs_alloca_next` by
    (rpt strip_tac >>
     qpat_assum `alloca_inv s`
       (irule o REWRITE_RULE [alloca_next_valid_def] o CONJUNCT2 o REWRITE_RULE [alloca_inv_def]) >>
     goal_assum (drule_at Any)) >>
  `!x b sz. local_region ce es.scopes s x b sz ==> b + sz <= s.vs_alloca_next` by
    (rpt strip_tac >> drule_all exprSimConvertFromBytesTheory.dynamic_local_region_bound >> simp[]) >>
  `!x. not_fresh_at sa x ==> FLOOKUP Ga x = FLOOKUP G x /\ op_taint tna (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> qpat_assum `!x. not_fresh_at sa x ==> _ /\ _ /\ _`
        (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `ghost_kept_at lo ce es sa G tn s G tn` by MATCH_ACCEPT_TAC ghost_kept_at_refl >>
  drule_all_then assume_tac alloc_buffer_ghost_kept_at >>
  `lo <= w2n w` by
    (qpat_assum `allocas_from lo t`
       (qspecl_then [`sa.cs_next_id`,`w2n w`,`n`] mp_tac o REWRITE_RULE [allocas_from_def]) >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `op_taint tna (Var q) = {}` by fs[ptr_covers_def] >>
  `ctor_immutable_kept lo [] ce cx s tn t tna` by
    (rw[ctor_immutable_kept_def] >>
     qpat_assum `!i. i IN tna.t_mem <=> _` (qspec_then `i` mp_tac) >>
     strip_tac >> fs[] >> decide_tac) >>
  qexistsl_tac [`q`,`w`,`t`,`Ga`,`tna`] >>
  simp[wordsTheory.n2w_w2n] >>
  conj_tac
  >- (rpt strip_tac >> qpat_assum `!x b sz. local_region ce es.scopes t x b sz ==> _`
         (drule_then mp_tac) >> simp[regions_disjoint_def]) >>
  gen_tac >> disch_tac >>
  qpat_assum `!H'. valid_horizon cx st0 H' es.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  drule_all_then ACCEPT_TAC alloc_buffer_ghost_inv_at_locals
QED

Theorem supplied_entry_cut:
  (0 < nr \/ 0 < rbs ==> ?rb. compile_alloc_buffer n sa = (rb,sb)) /\
  (nr = 0 /\ rbs = 0 ==> sb = sa) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ local_ptrs_reserved ce sa /\
  n < dimword (:256) /\ alloca_history func s /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ return_buf_frame d ce sa s /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  storage_trace_domain cx st0 es.storage_trace /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s /\ storage_well_formed_on cx es (FST H) /\
     ghost_inv_at (DF H) lo d ce cx es G tn s) ==>
  ?t Ga tna pin.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Ga,tna)) /\
    (0 < nr \/ 0 < rbs ==> ?rb q (w:bytes32). compile_alloc_buffer n sa = (rb,sb) /\
       rb.buf_operand = Var q /\ rb.buf_size = n /\ pin = SOME (q,w2n w,n)) /\
    (nr = 0 /\ rbs = 0 ==> pin = NONE) /\
    (case pin of NONE => T | SOME (q,b,k) =>
       FLOOKUP Ga q = SOME (b,k) /\ op_taint tna (Var q) = {} /\
       lookup_var q t = SOME (n2w b) /\ FLOOKUP t.vs_allocas sa.cs_next_id = SOME (b,k) /\
       sa.cs_next_id < sb.cs_next_id /\ lo <= b /\ b+k <= t.vs_alloca_next /\
       not_fresh_at sb q /\
       (!x lb sz. local_region ce es.scopes t x lb sz ==> b+k <= lb \/ lb+sz <= b)) /\
    wb_frame ce es es sa s t /\ ghost_kept_at lo ce es sa G tn s Ga tna /\
    ctor_immutable_kept lo [] ce cx s tn t tna /\
    alloca_history func t /\ sa.cs_next_id <= sb.cs_next_id /\ sa.cs_next_var <= sb.cs_next_var /\
    s.vs_alloca_next <= t.vs_alloca_next /\
    (!x b sz. local_region ce es.scopes s x b sz <=> local_region ce es.scopes t x b sz) /\
    return_buf_frame d ce sb t /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func ce cx es t /\ storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d ce cx es Ga tna t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  reverse (Cases_on `0 < nr \/ 0 < rbs`)
  >- (`nr = 0 /\ rbs = 0` by decide_tac >>
      `sb = sa` by simp[] >>
      qexistsl_tac [`s`,`G`,`tn`,`NONE`] >>
      simp[exprSimWordArgsTheory.wb_frame_refl, ghost_kept_at_refl,
           ctor_immutable_kept_def,
           cj 1 fragGasOriginPtrTheory.gas_origin_ptr_path_rules]) >>
  `?rb. compile_alloc_buffer n sa = (rb,sb)` by
    (qpat_assum `0 < nr \/ 0 < rbs ==> _` (drule_then ACCEPT_TAC)) >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  drule_all supplied_entry_buffer >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choose_then `q` (qx_choose_then `w` (qx_choose_then `t`
      (qx_choose_then `Ga` (qx_choose_then `tna` strip_assume_tac)))))) >>
  qexistsl_tac [`t`,`Ga`,`tna`,`SOME (q,w2n w,n)`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (disch_tac >> qexistsl_tac [`rb`,`q`,`w`] >> simp[]) >>
  simp[] >> rpt strip_tac >>
  qpat_assum `!x b sz. local_region ce es.scopes t x b sz ==> _`
    (drule_then mp_tac) >> decide_tac
QED
