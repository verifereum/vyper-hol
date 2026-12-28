(* The return buffer's allocation cut and its two ghost frames, in either
   taint mode. With `retaint` a reused allocation site is tainted again. *)
Theory bodyFullAllocSiteScratch
Ancestors
  exprSimExtCallCase bodyFullAllocaFresh stateRelProj
  abiCallerAllocation abiCallerLocalScratch exprSimWordArgs exprSimProps
  fragGasOriginPtr bodyPtrDefs loweringPosts loweringStateRelDefs
  codegenRel compileEnv context venomState venomMemDefs finite_map words
  exprSafeOperand ptrDiscipline exprSimHash
  bodyFullHashKeccakFixed[qualified,ignore_grammar]

Theorem alloc_site_ghost_inv_at_locals:
  ghost_inv_at D lo d cenv cx es G tn s /\
  local_ptrs_rel func cenv es.scopes s /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
          not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==>
       lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
       op_taint tn' (Var x) = op_taint tn (Var x)) /\
  t with <| vs_vars := s.vs_vars; vs_allocas := s.vs_allocas;
            vs_alloca_next := s.vs_alloca_next;
            vs_inst_idx := s.vs_inst_idx |> = s /\
  allocas_from lo t /\ s.vs_alloca_next <= t.vs_alloca_next /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
  tn'.t_imm = tn.t_imm /\
  (!i. i IN tn'.t_mem <=>
       i IN tn.t_mem \/ (s.vs_alloca_next <= i /\ i < e) \/
       (retaint /\ b0 <= i /\ i < b0 + n)) /\
  (retaint ==> FLOOKUP t.vs_allocas aid = SOME (b0,n)) /\
  (retaint ==> !name b len. local_region cenv es.scopes t name b len ==>
                            regions_disjoint b0 n b len) ==>
  ghost_inv_at D lo d cenv cx es G' tn' t
Proof
  cheat
QED

Theorem alloc_site_ghost_kept_at:
  ghost_kept_at lo cenv es0 sk G0 tn0 s0 G tn /\
  (!x. not_fresh_at sk x ==>
       FLOOKUP G' x = FLOOKUP G x /\
       op_taint tn' (Var x) = op_taint tn (Var x)) /\
  (!i. i IN tn'.t_mem <=>
       i IN tn.t_mem \/ (s.vs_alloca_next <= i /\ i < e) \/
       (retaint /\ b0 <= i /\ i < b0 + n)) /\
  lo <= s.vs_alloca_next /\
  (!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
                aid < sk.cs_next_id ==> off + sz <= s.vs_alloca_next) /\
  (!name b sz. local_region cenv es0.scopes s0 name b sz ==>
               b + sz <= s.vs_alloca_next) /\
  (retaint ==> !aid b len. aid < sa.cs_next_id /\
                           FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
                           regions_disjoint b0 n b len) /\
  (retaint ==> !name b len. local_region cenv es.scopes t name b len ==>
                            regions_disjoint b0 n b len) /\
  (retaint ==> !x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
  (retaint ==> wb_frame cenv es0 es sk s0 s) /\
  (retaint ==> MAP FDOM es0.scopes = MAP FDOM es.scopes) /\
  (retaint ==> sk.cs_next_var <= sa.cs_next_var) /\
  (retaint ==> sk.cs_next_id <= sa.cs_next_id) /\
  (retaint ==> local_ptrs_reserved cenv sk) ==>
  ghost_kept_at lo cenv es0 sk G0 tn0 s0 G' tn'
Proof
  cheat
QED

Theorem extcall_return_alloc_cut:
  extcall_returned st0 ctx func cenv cx rt es sa s0 sr addr src cap target
    has_default dop dt dopt bs ee t /\
  compile_alloc_buffer n sr = (buf,ar) /\ fn_has_code sr ar func /\
  fn_inst_ids_distinct func /\ n < dimword (:256) /\
  alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    ghost_inv_at (DF H) lo d cenv cx ee G tn t) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (?H. valid_horizon cx st0 H ee.storage_trace) ==>
  ?q w a J tm.
    buf.buf_operand = Var q /\ not_fresh_at ar q /\
    (!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (t,G,tn) [] (OK a,J,tm)) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee a /\
      storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee J tm a) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 J tm /\ wb_frame cenv es ee sa s0 a /\
    ~a.vs_halted /\ a.vs_current_bb = ar.cs_current_bb /\
    a.vs_inst_idx = LENGTH ar.cs_current_insts /\ a.vs_returndata = bs /\
    alloca_history func a /\ allocas_from lo a /\ t.vs_alloca_next <= a.vs_alloca_next /\
    a.vs_memory = t.vs_memory /\ a.vs_accounts = t.vs_accounts /\
    lookup_var q a = SOME w /\ ptr_covers J tm q a n /\
    FLOOKUP a.vs_allocas sr.cs_next_id = SOME (w2n w,n) /\
    FLOOKUP J q = SOME (w2n w,n) /\
    w2n w + n < dimword (:256) /\ w2n w + n <= a.vs_alloca_next /\
    (!aid e. FLOOKUP t.vs_allocas aid = SOME e ==> FLOOKUP a.vs_allocas aid = SOME e) /\
    (!aid b len. aid < sr.cs_next_id /\ FLOOKUP t.vs_allocas aid = SOME (b,len) ==>
      regions_disjoint (w2n w) n b len) /\
    (!name b len. local_region cenv ee.scopes a name b len ==>
      regions_disjoint (w2n w) n b len) /\
    (!x. not_fresh_at sr x ==>
      lookup_var x a = lookup_var x t /\ FLOOKUP J x = FLOOKUP G x /\
      op_taint tm (Var x) = op_taint tn (Var x)) /\
    tm.t_stor = tn.t_stor /\ tm.t_trans = tn.t_trans /\ tm.t_imm = tn.t_imm /\
    (!i. i IN tm.t_mem <=> i IN tn.t_mem \/
         (t.vs_alloca_next <= i /\ i < w2n w + n) \/
         (retaint /\ w2n w <= i /\ i < w2n w + n))
Proof
  cheat
QED
