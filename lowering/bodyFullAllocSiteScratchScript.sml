(* Ghost frames for the return buffer's allocation in either taint mode. *)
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
