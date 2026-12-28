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
  strip_tac >>
  `t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
   t.vs_immutables = s.vs_immutables` by
    (qpat_assum `t with <| vs_vars := _; vs_allocas := _;
                           vs_alloca_next := _; vs_inst_idx := _ |> = s`
       (SUBST1_TAC o SYM) >> simp[]) >>
  `!i. i IN tn'.t_mem /\ i < s.vs_alloca_next /\
        ~(retaint /\ b0 <= i /\ i < b0 + n) ==> i IN tn.t_mem` by
    (qpat_x_assum `!i. i IN tn'.t_mem <=> _` (fn th => rewrite_tac[th]) >>
     rpt strip_tac >> gvs[]) >>
  `!p sz. not_fresh_at sa p /\ ptr_covers G tn p s sz ==>
          ptr_covers G' tn' p t sz` by
    (rw[ptr_covers_def] >> metis_tac[]) >>
  qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[ghost_inv_at_def] >> strip_tac >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `not_fresh_at sa p` by (fs[local_ptrs_reserved_def] >> metis_tac[]) >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      conj_tac >- metis_tac[] >>
      rpt strip_tac >>
      `lookup_var p s = SOME w` by metis_tac[] >>
      `local_region cenv es.scopes t name (w2n w) sz` by
        (simp[local_region_def] >> metis_tac[]) >>
      `retaint ==> regions_disjoint b0 n (w2n w) sz` by
        (strip_tac >> first_x_assum irule >> simp[] >> qexists_tac `name` >> simp[]) >>
      `val_wf entry.type entry.value /\
       w2n w + sz <= s.vs_alloca_next /\
       val_footprint entry.type entry.value <= sz` by
        (qpat_x_assum `local_ptrs_rel _ _ _ _` mp_tac >>
         simp[local_ptrs_rel_def] >> strip_tac >>
         first_x_assum (qspecl_then [`name`, `entry`, `p`, `sz`] mp_tac) >>
         simp[] >> strip_tac >> gvs[] >>
         drule_then assume_tac exprSimPropsTheory.val_footprint_le >> decide_tac) >>
      qspecl_then [`entry.type`, `entry.value`, `w2n w`, `w2n w`, `sz`,
                   `tn.t_mem`, `tn'.t_mem`, `s.vs_memory`, `t.vs_memory`]
        mp_tac robustCopyTransportPtrTheory.robust_val_in_memory_decreasing_taint_transport >>
      impl_tac
      >- (simp[] >> rpt strip_tac >>
          qpat_x_assum `!i. i IN tn'.t_mem /\ _ ==> _` irule >>
          Cases_on `retaint` >> gvs[venomMemDefsTheory.regions_disjoint_def,
                                    loweringStateRelDefsTheory.regions_disjoint_def] >>
          decide_tac) >>
      disch_then irule >> simp[])
  >- (Cases_on `d` >> gvs[return_buf_ptr_def] >>
      rename1 `return_buf_ptr (SOME rb)` >> PairCases_on `rb` >>
      gvs[return_buf_ptr_def] >> metis_tac[])
  >- metis_tac[]
  >- fs[stor_taint_ok_at_def]
  >- (rpt strip_tac >>
      `retaint ==> lo <= b0` by metis_tac[allocas_from_def] >>
      `i IN tn.t_mem` by (first_x_assum irule >> Cases_on `retaint` >> fs[] >> decide_tac) >>
      metis_tac[])
  >- (fs[local_ptrs_reserved_def] >> metis_tac[])
  >- simp[] >>
  decide_tac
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
  strip_tac >>
  `!i b len. i IN tn'.t_mem /\ b <= i /\ i < b + len /\
      b + len <= s.vs_alloca_next /\
      (retaint ==> regions_disjoint b0 n b len) ==> i IN tn.t_mem` by
    (qpat_x_assum `!i. i IN tn'.t_mem <=> _` (fn th => rewrite_tac[th]) >>
     Cases_on `retaint` >> simp[venomMemDefsTheory.regions_disjoint_def,
                                loweringStateRelDefsTheory.regions_disjoint_def] >>
     rpt strip_tac >> gvs[] >> decide_tac) >>
  qpat_x_assum `ghost_kept_at _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[ghost_kept_at_def] >> strip_tac >> rpt conj_tac
  >- metis_tac[]
  >- (rpt strip_tac >>
      `off + sz <= s.vs_alloca_next` by metis_tac[] >>
      `retaint ==> regions_disjoint b0 n off sz` by
        (strip_tac >>
         `aid < sa.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (off,sz)` by
           (fs[wb_frame_def] >> res_tac >> decide_tac) >>
         metis_tac[]) >>
      `i IN tn.t_mem` by (first_x_assum irule >> conj_tac >- (qexistsl_tac [`off`, `sz`] >> simp[]) >> simp[]) >>
      metis_tac[]) >>
  rpt strip_tac >> rename1 `local_region cenv es0.scopes s0 name b sz` >>
  `b + sz <= s.vs_alloca_next` by metis_tac[] >>
  `retaint ==> regions_disjoint b0 n b sz` by
    (strip_tac >>
     `local_region cenv es.scopes t name b sz` by
       (irule exprSimPropsTheory.local_region_frame_fwd >>
        qexistsl_tac [`s0`, `sk`, `es0.scopes`] >>
        fs[wb_frame_def] >> rpt strip_tac >>
        `not_fresh_at sa x` by
          (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sk` >> simp[]) >>
        res_tac >> simp[]) >>
     metis_tac[]) >>
  `i IN tn.t_mem` by (first_x_assum irule >> conj_tac >- (qexistsl_tac [`b`, `sz`] >> simp[]) >> simp[]) >>
  metis_tac[]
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
  simp[extcall_returned_def] >> strip_tac >>
  rename1 `valid_horizon cx st0 H0 ee.storage_trace` >>
  `ghost_inv_at (DF H0) lo d cenv cx ee G tn t` by metis_tac[] >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (qpat_assum `stmt_state_rel _ ctx func cenv cx ee t`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  drule_all (INST_TYPE [``:'b`` |-> ``:256``]
    (SPEC_ALL alloc_buffer_origin_ptr_path_exact)) >>
  disch_then (qspecl_then [`tn`, `retaint`, `explicit`, `PG`, `G`]
    (qx_choose_then `q` (qx_choose_then `w` (qx_choose_then `a`
      (qx_choose_then `J` (qx_choose_then `tm` strip_assume_tac)))))) >>
  `a.vs_halted = t.vs_halted /\ a.vs_memory = t.vs_memory /\
   a.vs_accounts = t.vs_accounts /\ a.vs_returndata = t.vs_returndata` by
    (qpat_assum `a with <| vs_vars := _; vs_allocas := _;
                           vs_alloca_next := _; vs_inst_idx := _ |> = t`
       (SUBST1_TAC o SYM) >> simp[]) >>
  `wb_frame cenv es ee sa s0 a` by
    (irule exprSimWordArgsTheory.wb_frame_readonly_tail >>
     goal_assum (drule_at Any) >> qexists_tac `sr` >> simp[] >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sr x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  qexistsl_tac [`q`, `w`, `a`, `J`, `tm`] >> simp[] >>
  conj_tac
  >- (qx_gen_tac `h` >> strip_tac >>
      `local_ptrs_rel func cenv ee.scopes t` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
      irule alloc_site_ghost_inv_at_locals >>
      simp[] >>
      qexistsl_tac [`G`, `sr.cs_next_id`, `w2n w`, `w2n w + n`, `func`, `n`,
                    `retaint`, `t`, `sr`, `tn`] >> simp[] >>
      rpt conj_tac >> rpt strip_tac >> res_tac >> gvs[]) >>
  `local_ptrs_rel func cenv ee.scopes t /\ alloca_inv t` by
    metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `!aid b len. FLOOKUP s0.vs_allocas aid = SOME (b,len) ==>
     b + len <= t.vs_alloca_next` by
    (rpt strip_tac >> irule abi_caller_allocation_end >> simp[] >>
     qexistsl_tac [`len`, `aid`, `b`] >> fs[wb_frame_def]) >>
  `!name b len. local_region cenv es.scopes s0 name b len ==>
     b + len <= t.vs_alloca_next` by
    (rpt strip_tac >>
     `local_region cenv ee.scopes t name b len` by
       (irule exprSimPropsTheory.local_region_frame_fwd >>
        qexistsl_tac [`s0`, `sa`, `es.scopes`] >> fs[wb_frame_def]) >>
     drule_all abi_caller_local_end >> simp[]) >>
  conj_tac
  >- (irule alloc_site_ghost_kept_at >>
      simp[] >>
      qexistsl_tac [`G`, `w2n w`, `w2n w + n`, `ee`, `n`, `retaint`, `t`, `sr`, `a`, `tn`] >>
      simp[] >> rpt conj_tac >> rpt strip_tac >> res_tac >> simp[]) >>
  asm_rewrite_tac[]
QED
