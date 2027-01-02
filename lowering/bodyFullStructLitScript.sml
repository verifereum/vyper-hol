(* Struct literals over the joint finite-horizon body judgments.
   Allocation and each field's compilation share one source-GAS witness,
   target endpoint and pointer ghosts across the valid horizons.
   bodyFullAttribute is the existing joint case; bodyPtrStructLit and
   exprSimStructLitBodyCounted supply the corresponding loop machinery.
   The old pointer judgment alone does not imply this joint result. *)
Theory bodyFullStructLit
Ancestors
  valueInfMemory[qualified]
  valueCopyBytes[qualified]
  memoryValueTyping[qualified]
  bodyGhostSiteFragment[qualified] bodyFullMakeArrayStore[qualified]
  exprOperandRefs[qualified]
  bodyFullShadowBodyInv
  bodyFullIfExpReach[qualified,ignore_grammar]
  bodyFullOfVV bodyFullPreds bodyFullSimProjection bodySimFull
  gasOutcomeFullCompose gasContext exprSimDefs
  gasShadowCompile bodyFullStructLitAdd bodyFullStructLitInputs
  bodyFullStructLitBytes bodyFullStructLitZeroStore
  bodyFullStructLitFrames bodyPtrDefs bodyPtrMakeArrayEmission
  bodyFullAllocaFresh bodyFullAllocGeneric bodyMemoryDefs bodyFullPathHistory
  exprSimAggregateLayout exprSimAggregateSource exprSimHyps exprSimHypsDefs
  exprLoweringProps exprSimUnwrap loweringHalt fragExec allocLimits
  loweringPosts compileEnv vyperTypeSystem
  vyperTyping vyperInterpreter vyperState vyperAST list
  vyperStorageTrace vyperStorageFootprint venomExecProps
  bodyInvCodeProps exprBodyPreProps exprSimFullBundleProps
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified]
  bodyFullAssignImmutableFrontier[qualified] bodyCopyReadPhysicalTypeMods[qualified]
  bodySimFullMainWidenedFacts[ignore_grammar,qualified] structFieldsProps[ignore_grammar,qualified] bodyFullStructLitRead[ignore_grammar,qualified] gasOutcomeFullMapMods[qualified] bodyStructFieldsCompileMods bodyStructFieldsLayoutMods bodyStructFieldPreMods gasOutcomeInitialDomainMods gasOutcomeFullZeroPrefixMods bodyStructOutcomeMapMods gasOutcomeFullBindMods

val _ = Parse.hide "body";

Theorem structlit_operand_frame[local]:
  t.vs_labels = s.vs_labels /\
  (!p. op = Var p ==> lookup_var p t = lookup_var p s) ==>
  eval_operand op t = eval_operand op s
Proof
  Cases_on `op` >> simp[venomStateTheory.eval_operand_def]
QED

Theorem structlit_ghost_kept_trans[local]:
  stmt_state_rel H ctx func ce cx ees sf /\ local_ptrs_reserved ce fr /\
  MAP FDOM ees.scopes = MAP FDOM es.scopes /\
  wb_frame ce ees es fr sf s0 /\
  fr.cs_next_var <= si.cs_next_var /\ fr.cs_next_id <= si.cs_next_id /\
  ghost_kept_at lo ce ees fr Gf tnf sf G0 tn0 /\
  ghost_kept_at lo ce es si G0 tn0 s0 G tn ==>
  ghost_kept_at lo ce ees fr Gf tnf sf G tn
Proof
  strip_tac >>
  `ghost_kept ce ees fr Gf tnf sf G0 tn0 /\
   ghost_kept ce es si G0 tn0 s0 G tn` by
    (fs[ghost_kept_at_def, ghost_kept_def] >> metis_tac[]) >>
  `ghost_kept ce ees fr Gf tnf sf G tn` by
    (irule wordArgsPtrTheory.ghost_kept_wb_trans >> metis_tac[]) >>
  fs[ghost_kept_def, ghost_kept_at_def] >> metis_tac[]
QED

Theorem structlit_prefix_child_frame[local]:
  wb_frame ce es ee si s z /\ ghost_kept_at lo ce es si G0 tn0 s G tn /\
  FLOOKUP s.vs_allocas aid = SOME (addr,capacity) /\ aid < si.cs_next_id /\
  (!name p k. local_region ce es.scopes s name p k ==>
     addr+capacity <= p \/ p+k <= addr) /\
  EVERY (\(tv,v,p,k). addr <= p /\ p+k <= addr+capacity) cells /\
  literal_prefix_ok cells tn0 s ==>
  literal_prefix_ok cells tn z
Proof
  strip_tac >>
  `mem_bytes_at addr capacity z.vs_memory = mem_bytes_at addr capacity s.vs_memory /\
   (!i. addr <= i /\ i < addr+capacity /\ i IN tn.t_mem ==> i IN tn0.t_mem)` by
    (fs[wb_frame_def, ghost_kept_at_def] >>
     conj_tac
     >- (qpat_x_assum `!aid off sz. _` irule >>
         conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
         qexists_tac `aid` >> simp[]) >>
     rpt strip_tac >> qpat_x_assum `!aid off sz i. FLOOKUP _ _ = _ /\ _ ==> _` irule >>
     simp[] >> qexistsl_tac [`aid`, `addr`, `capacity`] >> simp[] >>
     metis_tac[arithmeticTheory.ADD_COMM]) >>
  irule bodyPtrMakeArrayMemoryFrameTheory.literal_prefix_transport >>
  qexistsl_tac [`s`, `tn0`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `val_wf tv v /\ val_footprint tv v <= k` by
    metis_tac[bodyPtrMakeArrayMemoryFrameTheory.literal_prefix_lookup] >>
  `addr <= p /\ p+k <= addr+capacity` by
    (fs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  gen_tac >> strip_tac >>
  irule bodyPtrMakeArrayMemoryFrameTheory.robust_val_in_memory_shrinking_frame >>
  simp[] >> qexistsl_tac [`tn0.t_mem`, `tn.t_mem`, `s.vs_memory`, `z.vs_memory`, `k`] >> simp[] >>
  irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
  rpt strip_tac >> irule representationCleanPtrTheory.mem_bytes_at_eq_byte >>
  qexistsl_tac [`addr`, `capacity`] >> simp[] >> decide_tac
QED

Theorem structlit_list_admissible:
  gas_admissible (eval_expr cx (StructLit ann nsid fs)) expr_vv_res_ok es ==>
  gas_admissible (eval_exprs cx (MAP SND fs))
    (\rr. case rr of INL vs => T | INR exc => expr_res_ok (INR exc)) es
Proof
  rewrite_tac[gas_admissible_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `res` >- simp[] >>
  drule aggregate_eval_struct >> disch_then (qspecl_then [`nsid`, `ann`] assume_tac) >>
  first_x_assum drule >> simp[expr_vv_res_ok_def, expr_res_ok_def]
QED

Theorem structlit_tail_admissible:
  gas_admissible (eval_exprs cx (e::args))
    (\rr. case rr of INL vs => T | INR exc => expr_res_ok (INR exc)) es /\
  (!tail. bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := marks ++ tail) = (INL v, mid with gas_obs := tail)) ==>
  gas_admissible (eval_exprs cx args)
    (\rr. case rr of INL vs => T | INR exc => expr_res_ok (INR exc))
    (mid with gas_obs := [])
Proof
  rewrite_tac[gas_admissible_gas_obs, gas_admissible_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `res` >- simp[] >>
  qpat_x_assum `!gs res ee. _` (qspec_then `marks ++ gs` mp_tac) >>
  simp[exprSimWordArgsTheory.eval_exprs_cons_action, bind_def] >> metis_tac[]
QED

Theorem structlit_alloc_init_full_kept[local]:
  compile_alloc_buffer n sa = (ba,sm) /\ fn_has_code sa sm func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  n < dimword(:256) /\
  storage_trace_domain cx st0 es.storage_trace /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?q w t G tn.
    ba.buf_operand = Var q /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s0,G0,tn0) [] (OK t,G,tn)) /\
    (ghost_sites_placed ctx G0 s0 ==> ghost_sites_placed ctx G t) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es t /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G tn t) /\
    wb_frame cenv es es sa s0 t /\ pure_frame cenv func es sa s0 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
    ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts /\
    alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    not_fresh_at sm q /\ lookup_var q t = SOME w /\
    ptr_covers G tn q t n /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,n) /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)] [q]) (fn_insts func) /\
    lo <= w2n w /\ w2n w+n < dimword(:256) /\
    sa.cs_next_id < sm.cs_next_id /\ sa.cs_next_var <= sm.cs_next_var /\
    (!name p k. local_region cenv es.scopes t name p k ==>
      w2n w+n <= p \/ p+k <= w2n w) /\
    (!name p k. local_region cenv es.scopes s0 name p k ==>
      w2n w+n <= p \/ p+k <= w2n w) /\
    (!old p k. FLOOKUP s0.vs_allocas old = SOME (p,k) /\ old < sa.cs_next_id ==>
      w2n w+n <= p \/ p+k <= w2n w) /\
    t.vs_memory = s0.vs_memory /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s0 /\
      FLOOKUP G x = FLOOKUP G0 x /\ op_taint tn (Var x) = op_taint tn0 (Var x)) /\
    ctor_immutable_kept lo [] cenv cx s0 tn0 t tn
Proof
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  `stmt_state_rel (storage_trace_horizon es.storage_trace) ctx func cenv cx es s0 /\
   allocas_from lo s0 /\ lo <= s0.vs_alloca_next` by
    (qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     simp[bodyPtrDefsTheory.ghost_inv_at_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s0` by
    (qpat_assum `stmt_state_rel _ ctx func cenv cx es s0`
       (mp_tac o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
     simp[]) >>
  drule_all (INST_TYPE [``:'b`` |-> ``:256``] alloc_buffer_origin_ptr_path_exact) >>
  disch_then (qspecl_then [`tn0`, `F`, `explicit`, `PG`, `G0`] strip_assume_tac) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es t /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G' tn' t` by
    (rpt gen_tac >> strip_tac >>
     `stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0` by metis_tac[] >>
     conj_tac >- (qpat_x_assum `!hh. _ ==> stmt_state_rel hh _ _ _ _ _ t`
       (qspec_then `H` mp_tac) >> simp[]) >> conj_tac >- simp[] >>
     irule (INST_TYPE [``:'a`` |-> ``:256``] alloc_buffer_ghost_inv_at) >>
     rpt (first_assum (irule_at Any)) >> gvs[] >>
     qexists_tac `w2n w + n` >> simp[]) >>
  `t.vs_memory = s0.vs_memory /\ ~t.vs_halted` by
    (qpat_x_assum `t with <| vs_vars := _; vs_allocas := _;
       vs_alloca_next := _; vs_inst_idx := _ |> = s0`
       mp_tac >> simp[venomStateTheory.venom_state_component_equality] >> metis_tac[]) >>
  `wb_frame cenv es es sa s0 t` by
    (simp[wb_frame_def, locals_kept_def,
          vyperEvalScopesProgressTheory.scopes_progress_refl] >> metis_tac[]) >>
  `pure_frame cenv func es sa s0 t` by simp[] >>
  `!aid b sz. FLOOKUP s0.vs_allocas aid = SOME (b,sz) ==>
     b + sz <= s0.vs_alloca_next` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ _ s0` mp_tac >>
     pure_rewrite_tac [stmt_state_rel_def, venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.alloca_next_valid_def] >> metis_tac[]) >>
  `!name b sz. local_region cenv es.scopes s0 name b sz ==>
     b + sz <= s0.vs_alloca_next` by
    (rpt strip_tac >> drule_all body_local_region_frontier >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn'` by
    (irule (Q.INST [`G` |-> `G0`, `tn` |-> `tn0`, `s` |-> `s0`,
       `e` |-> `w2n (w:256 word) + n`] alloc_buffer_ghost_kept_at) >>
     simp[bodyPtrDefsTheory.ghost_kept_at_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (rpt strip_tac >>
       qpat_x_assum `!aid b sz. FLOOKUP s0.vs_allocas aid = _ ==> _` drule >> simp[]) >>
     qexistsl_tac [`n`, `w`] >> simp[]) >>
  `sa.cs_next_id < sm.cs_next_id /\ sa.cs_next_var <= sm.cs_next_var /\
   MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)] [q]) (fn_insts func)` by
    (drule_all exprSimAllocTheory.buffer_alloc_code >>
     drule compile_alloc_buffer_parts >> simp[] >> strip_tac >> gvs[]) >>
  `lo <= w2n w` by
    (qpat_x_assum `allocas_from lo t` mp_tac >>
     simp[ptrDisciplineTheory.allocas_from_def] >> disch_then drule >> simp[]) >>
  `!old p k. FLOOKUP s0.vs_allocas old = SOME (p,k) /\ old < sa.cs_next_id ==>
     w2n w+n <= p \/ p+k <= w2n w` by
    (rpt strip_tac >>
     qpat_x_assum `!aid b len. _ /\ _ ==> regions_disjoint _ _ _ _`
       drule_all >> simp[loweringStateRelDefsTheory.regions_disjoint_def]) >>
  `!name p k. local_region cenv es.scopes t name p k ==>
     w2n w+n <= p \/ p+k <= w2n w` by
    (rpt strip_tac >>
     qpat_x_assum `!name b len. _ ==> regions_disjoint _ _ _ _`
       drule >> simp[loweringStateRelDefsTheory.regions_disjoint_def]) >>
  `!name p k. local_region cenv es.scopes s0 name p k ==>
     w2n w+n <= p \/ p+k <= w2n w` by
    (rpt strip_tac >>
     `local_region cenv es.scopes t name p k` by
       (irule exprSimPropsTheory.local_region_frame_fwd >>
        qexistsl_tac [`s0`, `sa`, `es.scopes`] >> simp[] >> metis_tac[]) >>
     qpat_x_assum `!name p k. local_region _ _ t _ _ _ ==> _` drule >> simp[]) >>
  `ctor_immutable_kept lo [] cenv cx s0 tn0 t tn'` by
    (simp[NoAsms,ctor_immutable_kept_def] >> rpt gen_tac >> strip_tac >>
     conj_tac >- asm_rewrite_tac[] >> rpt strip_tac >>
     `~(s0.vs_alloca_next <= i)` by decide_tac >>
     qpat_assum `!i. i IN tn'.t_mem <=> _` (qspec_then `i` (fn membership =>
       qpat_assum `~(s0.vs_alloca_next <= i)` (fn below =>
         qpat_assum `i IN tn'.t_mem`
           (ACCEPT_TAC o EQ_MP (SIMP_RULE bool_ss [below] membership)))))) >>
  qexistsl_tac [`q`, `w`, `t`, `G'`, `tn'`] >> simp[] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem structlit_alloc_init_full:
  compile_alloc_buffer n sa = (ba,sm) /\ fn_has_code sa sm func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  n < dimword(:256) /\
  storage_trace_domain cx st0 es.storage_trace /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?q w t G tn.
    ba.buf_operand = Var q /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s0,G0,tn0) [] (OK t,G,tn)) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es t /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G tn t) /\
    wb_frame cenv es es sa s0 t /\ pure_frame cenv func es sa s0 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
    (ghost_sites_placed ctx G0 s0 ==> ghost_sites_placed ctx G t) /\
    ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts /\
    alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    not_fresh_at sm q /\ lookup_var q t = SOME w /\
    ptr_covers G tn q t n /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,n) /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)] [q]) (fn_insts func) /\
    lo <= w2n w /\ w2n w+n < dimword(:256) /\
    sa.cs_next_id < sm.cs_next_id /\ sa.cs_next_var <= sm.cs_next_var /\
    (!name p k. local_region cenv es.scopes t name p k ==>
      w2n w+n <= p \/ p+k <= w2n w) /\
    (!name p k. local_region cenv es.scopes s0 name p k ==>
      w2n w+n <= p \/ p+k <= w2n w) /\
    (!old p k. FLOOKUP s0.vs_allocas old = SOME (p,k) /\ old < sa.cs_next_id ==>
      w2n w+n <= p \/ p+k <= w2n w) /\
    t.vs_memory = s0.vs_memory /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s0 /\
      FLOOKUP G x = FLOOKUP G0 x /\ op_taint tn (Var x) = op_taint tn0 (Var x))
Proof
  strip_tac >> drule_all structlit_alloc_init_full_kept >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  qexistsl_tac [`q`,`w`,`t`,`G`,`tn`] >> asm_rewrite_tac[]
QED

Theorem structlit_store_inv_step[local]:
  !inv'. inv' = (\H ee cs G tn s cells off.
    stmt_state_rel H ctx func ce cx ee s /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d ce cx ee G tn s /\
    wb_frame ce ees ee fr sf s /\ ghost_kept_at lo ce ees fr Gf tnf sf G tn /\
    MAP FDOM ees.scopes = MAP FDOM ee.scopes /\
    ~s.vs_halted /\ s.vs_current_bb = cs.cs_current_bb /\
    s.vs_inst_idx = LENGTH cs.cs_current_insts /\
    alloca_history func s /\ sf.vs_alloca_next <= s.vs_alloca_next /\
    not_fresh_at cs root /\ lookup_var root s = SOME (n2w addr) /\
    ptr_covers G tn root s capacity /\
    FLOOKUP s.vs_allocas aid = SOME (addr,capacity) /\
    MEM (mk_inst aid ALLOCA [Lit(n2w capacity)] [root]) (fn_insts func) /\
    lo <= addr /\ addr+capacity < dimword(:256) /\
    fr.cs_next_id <= aid /\ aid < cs.cs_next_id /\
    fr.cs_next_var <= cs.cs_next_var /\ off <= capacity /\
    (!name p k. local_region ce ee.scopes s name p k ==>
      addr+capacity <= p \/ p+k <= addr) /\
    (!name p k. local_region ce ees.scopes sf name p k ==>
      addr+capacity <= p \/ p+k <= addr) /\
    (!old p k. FLOOKUP sf.vs_allocas old = SOME(p,k) /\ old < fr.cs_next_id ==>
      addr+capacity <= p \/ p+k <= addr) /\
    EVERY (\(tv,v,p,k). addr <= p /\ p+k <= addr+off) cells /\
    literal_prefix_ok cells tn s /\
    (pure ==> pure_frame ce func ees fr sf s)) ==>
  inv' H ee su G tn z cells off /\ n = type_memory_size ftv /\
  val_wf ftv v /\ off+n <= capacity /\ ci_mono su ss /\
  local_ptrs_reserved ce su /\
  typed_copy_state_frame su (addr+off) n z u /\
  ~u.vs_halted /\ u.vs_current_bb = ss.cs_current_bb /\
  u.vs_inst_idx = LENGTH ss.cs_current_insts /\ alloca_history func u /\
  (!p. not_fresh_at su p ==> FLOOKUP G2 p = FLOOKUP G p /\
    op_taint tn2 (Var p) = op_taint tn (Var p)) /\
  tn2.t_imm = tn.t_imm /\ tn2.t_stor = tn.t_stor /\ tn2.t_trans = tn.t_trans /\
  (!i. ~(addr+off <= i /\ i < addr+off+n) ==>
    (i IN tn2.t_mem <=> i IN tn.t_mem)) /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at su x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at su x) /\
  (!x. lo <> 0 /\ ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at su x) /\
  (!m. mem_agree_outside tn2.t_mem u.vs_memory m ==>
    val_in_memory ftv v (addr+off) m) ==>
  inv' H ee ss G2 tn2 u (cells ++ [(ftv,v,addr+off,n)]) (off+n)
Proof
  gen_tac >> disch_then SUBST1_TAC >> BETA_TAC >> strip_tac >>
  `u.vs_allocas = z.vs_allocas /\ u.vs_alloca_next = z.vs_alloca_next` by
    gvs[typedMemoryCopyTheory.typed_copy_state_frame_def,
        venomStateTheory.venom_state_component_equality] >>
  `!p. not_fresh_at su p ==> lookup_var p u = lookup_var p z` by
    gvs[typedMemoryCopyTheory.typed_copy_state_frame_def] >>
  `!p k. k+p <= addr+off \/ addr+off+n <= p ==>
    mem_bytes_at p k u.vs_memory = mem_bytes_at p k z.vs_memory` by
    (gvs[typedMemoryCopyTheory.typed_copy_state_frame_def,
        typedMemoryCopyTheory.typed_copy_frame_def] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  `stmt_state_rel H ctx func ce cx ee u /\ literal_prefix_ok cells tn2 u` by
    (irule structlit_store_state_prefix_frame >>
     qexistsl_tac [`addr`, `aid`, `capacity`, `n`, `off`, `root`, `z`, `su`, `tn`] >>
     simp[] >> conj_tac >- metis_tac[loweringStateRelDefsTheory.regions_disjoint_def] >>
     gvs[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
  `!name entry p sz w. lookup_scopes name ee.scopes = SOME entry /\
    FLOOKUP ce.ce_vars name = SOME (PtrVar (Var p) sz) /\ lookup_var p z = SOME w ==>
    val_wf entry.type entry.value /\
    (w2n w + val_footprint entry.type entry.value <= addr+off \/
     addr+off+n <= w2n w)` by
    (rpt gen_tac >> strip_tac >>
     `local_ptrs_rel func ce ee.scopes z` by fs[stmt_state_rel_def, loweringStateRelDefsTheory.state_rel_def] >>
     `val_wf entry.type entry.value /\ type_memory_size entry.type <= sz` by
       (fs[loweringStateRelDefsTheory.local_ptrs_rel_def] >> metis_tac[optionTheory.SOME_11]) >>
     `local_region ce ee.scopes z name (w2n w) sz` by
       (simp[loweringStateRelDefsTheory.local_region_def] >> metis_tac[]) >>
     `addr+capacity <= w2n w \/ w2n w+sz <= addr` by metis_tac[] >>
     drule exprSimPropsTheory.val_footprint_le >> strip_tac >> simp[] >> decide_tac) >>
  `ghost_inv_at (DF H) lo d ce cx ee G2 tn2 u /\
   ghost_kept_at lo ce ees fr Gf tnf sf G2 tn2` by
    (irule structlit_store_ghost_frame >>
     qexistsl_tac [`addr+off`, `G`, `n`, `su`, `z`, `tn`] >>
     simp[] >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         qpat_x_assum `!name p k. local_region ce ees.scopes sf name p k ==> _`
           drule >> decide_tac) >>
     conj_tac
     >- (rpt gen_tac >> strip_tac >>
         qpat_x_assum `!name entry p sz w. _ ==> val_wf _ _ /\ _`
           drule_all >> strip_tac >> simp[] >> decide_tac) >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!old p k. FLOOKUP sf.vs_allocas old = _ /\ _ ==> addr+capacity <= p \/ p+k <= addr`
       drule_all >> decide_tac) >>
  `!name p k. local_region ce ee.scopes u name p k ==>
     addr+capacity <= p \/ p+k <= addr` by
    (rpt strip_tac >>
     `local_region ce ee.scopes z name p k` by
       (drule_all exprSimCopyTheory.copy_buffer_local_region_frame >> metis_tac[]) >>
     metis_tac[]) >>
  `!x. not_fresh_at fr x ==> lookup_var x u = lookup_var x z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!name p k. local_region ce ees.scopes sf name p k ==>
    mem_bytes_at p k u.vs_memory = mem_bytes_at p k z.vs_memory` by
    (rpt strip_tac >>
     qpat_x_assum `!name p k. local_region ce ees.scopes sf name p k ==> _`
       drule >> strip_tac >> first_x_assum irule >> decide_tac) >>
  `locals_kept ce ees ee sf u` by
    (irule exprSimPropsTheory.locals_kept_regions_tail >>
     qexists_tac `z` >> fs[wb_frame_def] >> metis_tac[]) >>
  `wb_frame ce ees ee fr sf u` by
    (qpat_x_assum `wb_frame ce ees ee fr sf z` mp_tac >>
     pure_rewrite_tac[wb_frame_def] >> strip_tac >> simp[] >>
     rpt gen_tac >> strip_tac >> rename1 `FLOOKUP sf.vs_allocas old = SOME (p,k)` >>
     `mem_bytes_at p k u.vs_memory = mem_bytes_at p k z.vs_memory` by
       (qpat_x_assum `!p k. _ ==> mem_bytes_at p k u.vs_memory = _` irule >>
        qpat_x_assum `!old p k. FLOOKUP sf.vs_allocas old = _ /\ _ ==> addr+capacity <= p \/ p+k <= addr`
          drule_all >> decide_tac) >> metis_tac[]) >>
  `(pure ==> pure_frame ce func ees fr sf u)` by
    (strip_tac >> irule exprSimPropsTheory.pure_frame_buffer_tail >>
     qexistsl_tac [`addr`, `capacity`, `mk_inst aid ALLOCA [Lit(n2w capacity)] [root]`, `z`] >>
     simp[] >> conj_tac
     >- metis_tac[loweringStateRelDefsTheory.regions_disjoint_def] >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!p k. _ ==> mem_bytes_at p k u.vs_memory = _` irule >>
     gvs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  `literal_prefix_ok (cells ++ [(ftv,v,addr+off,n)]) tn2 u` by
    (simp[bodyPtrMakeArrayMemoryFrameTheory.literal_prefix_cell] >> metis_tac[exprSimPropsTheory.val_footprint_le]) >>
  `ptr_covers G2 tn2 root u capacity` by
    (gvs[bodyPtrDefsTheory.ptr_covers_def] >> metis_tac[]) >>
  `su.cs_next_var <= ss.cs_next_var /\ su.cs_next_id <= ss.cs_next_id` by
    fs[exprLoweringPropsTheory.ci_mono_def] >>
  `not_fresh_at ss root` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  simp[arithmeticTheory.ADD_COMM] >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  gvs[EVERY_MEM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  qpat_x_assum `!a b p k. MEM (a,b,p,k) cells ==> _` drule >>
  strip_tac >> simp[] >> decide_tac
QED

Theorem structlit_fields_cons_continuation[local]:
  !inv'. inv' = (\H ee cs G tn s cells off.
    stmt_state_rel H ctx func ce cx ee s /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d ce cx ee G tn s /\
    wb_frame ce ees ee fr sf s /\ ghost_kept_at lo ce ees fr Gf tnf sf G tn /\
    MAP FDOM ees.scopes = MAP FDOM ee.scopes /\
    ~s.vs_halted /\ s.vs_current_bb = cs.cs_current_bb /\
    s.vs_inst_idx = LENGTH cs.cs_current_insts /\
    alloca_history func s /\ sf.vs_alloca_next <= s.vs_alloca_next /\
    not_fresh_at cs root /\ lookup_var root s = SOME (n2w addr) /\
    ptr_covers G tn root s capacity /\
    FLOOKUP s.vs_allocas aid = SOME (addr,capacity) /\
    MEM (mk_inst aid ALLOCA [Lit(n2w capacity)] [root]) (fn_insts func) /\
    lo <= addr /\ addr+capacity < dimword(:256) /\
    fr.cs_next_id <= aid /\ aid < cs.cs_next_id /\
    fr.cs_next_var <= cs.cs_next_var /\ off <= capacity /\
    (!name p k. local_region ce ee.scopes s name p k ==>
      addr+capacity <= p \/ p+k <= addr) /\
    (!name p k. local_region ce ees.scopes sf name p k ==>
      addr+capacity <= p \/ p+k <= addr) /\
    (!old p k. FLOOKUP sf.vs_allocas old = SOME(p,k) /\ old < fr.cs_next_id ==>
      addr+capacity <= p \/ p+k <= addr) /\
    EVERY (\(tv,v,p,k). addr <= p /\ p+k <= addr+off) cells /\
    literal_prefix_ok cells tn s /\
    (pure ==> pure_frame ce func ees fr sf s)) ==>
  read_result cx tv mid = (INL v,mid) /\ value_has_type ftv v /\
  mid.gas_obs = [] /\ ~t.vs_halted /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (t,G1,tn1) [] (OK u,G2,tn2)) /\
  ctor_immutable_kept lo (expr_accesses ce.ce_modules e) ce cx s0 tn0 u tn2 /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) ce.ce_modules cx st0
    (eval_exprs cx (MAP SND fs)) (mid,u,G2,tn2)
    (\H res ee G tn z. ?vs added. res = INL vs /\ expr_sim_inv_mods mods ce cx env ee /\
      LIST_REL value_has_type tvs vs /\
      ghost_sites_placed ctx G z /\
      inv' H ee sb G tn z
        ((cells++[(ftv,v,addr+off,type_memory_size ftv)])++added)
        ((off+type_memory_size ftv)+type_memory_size_list tvs) /\
      (!m. mem_agree_outside tn.t_mem z.vs_memory m ==>
        fields_in_memory (ZIP(MAP FST fs,vs)) (ZIP(MAP FST fs,tvs))
          (addr+(off+type_memory_size ftv)) m) /\
      ctor_immutable_kept lo (FLAT (MAP (expr_accesses ce.ce_modules) (MAP SND fs)))
        ce cx u tn2 z tn)
    (\H res ee gt r. ?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r /\
      halt_exit H cx ee (INR exc : eval_result + exception) r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) ce.ce_modules cx st0
    (bind (read_result cx tv) (\v. bind (eval_exprs cx (MAP SND fs))
      (\vs. return (v::vs)))) (mid,t,G1,tn1)
    (\H res ee G tn z. ?vs added. res = INL vs /\ expr_sim_inv_mods mods ce cx env ee /\
      LIST_REL value_has_type (ftv::tvs) vs /\
      ghost_sites_placed ctx G z /\
      inv' H ee sb G tn z (cells++added) (off+type_memory_size_list (ftv::tvs)) /\
      (!m. mem_agree_outside tn.t_mem z.vs_memory m ==>
        fields_in_memory (ZIP(fname::MAP FST fs,vs))
          (ZIP(fname::MAP FST fs,ftv::tvs)) (addr+off) m) /\
      ctor_immutable_kept lo
        (expr_accesses ce.ce_modules e ++ FLAT (MAP (expr_accesses ce.ce_modules) (MAP SND fs)))
        ce cx s0 tn0 z tn)
    (\H res ee gt r. ?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r /\
      halt_exit H cx ee (INR exc : eval_result + exception) r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  gen_tac >> disch_then (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  strip_tac >>
  `mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
  (* The source read consumes no gas observations; its target prefix ends at u. *)
  irule (gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all
    |> Q.INST [`Q1` |-> `\H res ee G tn z.
      res = INL v /\ ee = mid /\ G = G2 /\ tn = tn2 /\ z = u`]) >>
  BETA_TAC >> rpt conj_tac
  >~ [`storage_trace_frame (read_result _ _)`]
  >- simp[storage_trace_frame_read_result]
  >- (gen_tac >> irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_return])
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[]) >>
  qexistsl_tac [`G2`,`mid`,`tn2`,`u`,`v`] >> reverse conj_tac
  >- (irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
      qexistsl_tac [`G2`,`mid`,`INL v`,`u`,`tn2`] >>
      simp[exprSimMemorySourceTheory.read_result_gas_obs]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `!H. valid_horizon cx st0 H reached.storage_trace ==> _ = INL v /\ _` >>
  qpat_x_assum `!H. valid_horizon _ _ H reached.storage_trace ==> _ = INL v /\ _`
    (qspec_then `storage_trace_horizon reached.storage_trace` mp_tac) >>
  (impl_tac >- fs[storage_trace_domain_def]) >>
  disch_then (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  disj1_tac >> qexists_tac `v` >> simp[NoAsms] >>
  (* Cons changes only the successful source value, not the run or the exception. *)
  qabbrev_tac `f = \(res : value list + exception).
    case res of INL vs => INL (v::vs) | INR exc => INR exc` >>
  `!es'. bind (eval_exprs cx (MAP SND fs)) (\vs. return (v::vs)) es' =
          (f (FST (eval_exprs cx (MAP SND fs) es')), SND (eval_exprs cx (MAP SND fs) es'))` by
    (gen_tac >> Cases_on `eval_exprs cx (MAP SND fs) es'` >>
     rename1 `eval_exprs _ _ es' = (res,ee)` >>
     Cases_on `res` >> simp[Abbr `f`, bind_def, return_def]) >>
  drule_at Any (GEN_ALL gasOutcomeFullMapModsTheory.gas_outcome_full_mods_source_map) >>
  simp[Abbr `f`] >>
  disch_then drule >> strip_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind _ _) _ _ _` (irule_at Any) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      qexists_tac `(ftv,v,addr+off,type_memory_size ftv)::added` >>
      conj_tac >-
        (qpat_assum `inv' _ _ sb _ _ _ _ _` mp_tac >>
         pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >>
         simp[valueEncodingTheory.type_memory_size_def]) >>
      reverse conj_tac
      >- (irule ctor_immutable_kept_append >> qexistsl_tac [`u`,`tn2`] >> asm_rewrite_tac[]) >>
      rpt strip_tac >> simp[Once valueEncodingDefsTheory.val_in_memory_def, GSYM arithmeticTheory.ADD_ASSOC] >>
      `literal_prefix_ok (cells ++ [(ftv,v,addr+off,type_memory_size ftv)] ++ added) tn' t'` by
        (qpat_assum `inv' _ _ sb _ _ _ _ _` mp_tac >>
         simp[Abbr `inv'`, NoAsms] >> strip_tac >> first_assum ACCEPT_TAC) >>
      irule (cj 3 bodyPtrMakeArrayMemoryFrameTheory.literal_prefix_lookup) >>
      goal_assum (drule_at Any) >> simp[] >> qexists_tac `type_memory_size ftv` >> simp[]) >>
  rpt gen_tac >> strip_tac >> gvs[]
QED

Theorem structlit_fields_bundled_full:
  !inv'. inv' = (\H ee cs G tn s cells off.
    stmt_state_rel H ctx func ce cx ee s /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d ce cx ee G tn s /\
    wb_frame ce ees ee fr sf s /\ ghost_kept_at lo ce ees fr Gf tnf sf G tn /\
    MAP FDOM ees.scopes = MAP FDOM ee.scopes /\
    ~s.vs_halted /\ expr_sim_full_endpoint func cs sf s /\
    not_fresh_at cs root /\ lookup_var root s = SOME (n2w addr) /\
    ptr_covers G tn root s capacity /\
    FLOOKUP s.vs_allocas aid = SOME (addr,capacity) /\
    MEM (mk_inst aid ALLOCA [Lit(n2w capacity)] [root]) (fn_insts func) /\
    lo <= addr /\ addr+capacity < dimword(:256) /\
    fr.cs_next_id <= aid /\ aid < cs.cs_next_id /\
    fr.cs_next_var <= cs.cs_next_var /\ off <= capacity /\
    (!name p k. local_region ce ee.scopes s name p k ==>
      addr+capacity <= p \/ p+k <= addr) /\
    (!name p k. local_region ce ees.scopes sf name p k ==>
      addr+capacity <= p \/ p+k <= addr) /\
    (!old p k. FLOOKUP sf.vs_allocas old = SOME(p,k) /\ old < fr.cs_next_id ==>
      addr+capacity <= p \/ p+k <= addr) /\
    EVERY (\(tv,v,p,k). addr <= p /\ p+k <= addr+off) cells /\
    literal_prefix_ok cells tn s /\
    (pure ==> pure_frame ce func ees fr sf s)) ==>
  !fs tys tvs es si sb shadow_si shadow_sb s0 G0 tn0 cells off out.
    compile_struct_lit compile_expr ce (StructT nsid) fs (Var root) off si = (out,sb) /\
    compile_struct_lit compile_expr (gas_shadow_env T ce) (StructT nsid)
      (MAP (I ## gas_shadow_expr) fs) (Var root) off shadow_si = (out,shadow_sb) /\
    expr_sim_full_code (ctx,shadow_ctx,func,shadow_func) (si,sb,shadow_si,shadow_sb) /\
    body_const_cells_agree mods cx env es /\
    (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_exprs_full_ok_mods mods exps cx (MAP SND fs) /\
    (?Hbase. stmt_state_rel Hbase ctx func ce cx ees sf) /\
    LIST_REL (\t (name,e). ALOOKUP
      (get_struct_fields ce.ce_struct_fields (nsid_to_string nsid)) name =
      SOME(t,type_memory_bytes ce t)) tys fs /\
    LIST_REL (\t e. arg_type_fits (expr_type e) t) tys (MAP SND fs) /\
    OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
    local_ptrs_reserved ce si /\ local_ptrs_reserved ce fr /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo ce cx) /\
    (!x sz. ce.ce_return_buf = SOME(PtrVar(Var x) sz) ==> not_fresh_at si x) /\
    (!x sz. ce.ce_return_pc = SOME(PtrVar(Var x) sz) ==> not_fresh_at si x) /\
    return_buf_frame d ce si s0 /\
    (!e st. MEM e (MAP SND fs) /\ expr_sim_inv_mods mods ce cx env st ==>
      expr_body_pre_mods mods ce cx env e st) /\
    (pure ==> ~EXISTS expr_has_effect (MAP SND fs)) /\ expr_sim_inv_mods mods ce cx env es /\
    storage_trace_domain cx st0 es.storage_trace /\
    off + type_memory_size_list tvs <= capacity /\
    gas_admissible (eval_exprs cx (MAP SND fs))
      (\rr. case rr of INL vs => T | INR exc => expr_res_ok (INR exc)) es /\
    ghost_sites_placed ctx G0 s0 /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      inv' H es si G0 tn0 s0 cells off) ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      ce.ce_modules cx st0 (eval_exprs cx (MAP SND fs)) (es,s0,G0,tn0)
      (\H res ee G tn z. ?vs added. res = INL vs /\ expr_sim_inv_mods mods ce cx env ee /\
        LIST_REL value_has_type tvs vs /\
        ghost_sites_placed ctx G z /\
        inv' H ee sb G tn z (cells++added) (off+type_memory_size_list tvs) /\
        (!m. mem_agree_outside tn.t_mem z.vs_memory m ==>
          fields_in_memory (ZIP(MAP FST fs,vs)) (ZIP(MAP FST fs,tvs)) (addr+off) m) /\
        ctor_immutable_kept lo (FLAT (MAP (expr_accesses ce.ce_modules) (MAP SND fs)))
          ce cx s0 tn0 z tn)
      (\H res ee gt r. ?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r /\
        halt_exit H cx ee (INR exc : eval_result + exception) r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  PURE_REWRITE_TAC [expr_sim_full_endpoint_def, GSYM CONJ_ASSOC] >>
  gen_tac >>
  disch_then (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  Induct
  >- (simp_tac bool_ss [expr_sim_full_code_def] >> rpt strip_tac >>
      gvs[exprLoweringTheory.compile_struct_lit_def, comp_return_def] >>
      `~s0.vs_halted` by
        (`valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
           fs[storage_trace_domain_def] >>
         qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
           (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
         simp[Abbr `inv'`]) >>
      irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
      qexistsl_tac [`G0`, `es`, `INL []`, `s0`, `tn0`] >>
      conj_tac >- simp[Once vyperInterpreterTheory.evaluate_def, return_def] >>
      rpt gen_tac >> strip_tac >>
      conj_tac >- metis_tac[fragGasOriginPtrTheory.gas_origin_ptr_path_rules] >>
      BETA_TAC >>
      qexists_tac `[]` >> simp[valueEncodingTheory.type_memory_size_def] >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` drule >>
      simp[Abbr `inv'`, valueEncodingDefsTheory.val_in_memory_def,
           stmt_state_rel_start_gas_obs,ctor_immutable_kept_def] >> strip_tac >>
      `!b. get_storage cx (es with gas_obs := []) b = get_storage cx es b` by
        (Cases >> simp[vyperStorageBackendTheory.get_storage_def]) >>
      gvs[storage_well_formed_on_def, bodyPtrDefsTheory.ghost_inv_at_def,
          wb_frame_def, locals_kept_def] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> simp_tac bool_ss [expr_sim_full_code_def] >> rpt disch_tac >>
  PairCases_on `h` >> Cases_on `tys` >>
  gvs[LIST_REL_CONS1] >>
  rename1 `ALOOKUP _ fname = SOME (fty,type_memory_bytes ce fty)` >>
  rename1 `arg_type_fits (expr_type e) fty` >>
  rename1 `evaluate_type (get_tenv cx) fty = SOME ftv` >>
  rename1 `OPT_MMAP (evaluate_type (get_tenv cx)) rest_tys = SOME rest_tvs` >>
  Cases_on `compile_expr ce (expr_type e) e si` >>
  rename1 `compile_expr ce (expr_type e) e si = (vv,sm)` >>
  Cases_on `emit_op ADD [Var root; Lit(n2w off)] sm` >>
  rename1 `emit_op ADD _ sm = (dst,sn)` >>
  Cases_on `unwrap_value ce vv sn` >>
  rename1 `unwrap_value ce vv sn = (op,su)` >>
  Cases_on `compile_store_memory ce op dst fty (lowered_value_type ce e) su` >>
  rename1 `compile_store_memory ce op dst fty (lowered_value_type ce e) su = (uu,ss)` >>
  qpat_x_assum `compile_struct_lit _ _ _ ((fname,e)::_) _ _ _ = _` mp_tac >>
  simp[Once exprLoweringTheory.compile_struct_lit_def, comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
  `?shadow_sm. compile_expr (gas_shadow_env T ce) (expr_type e) (gas_shadow_expr e)
      shadow_si = (vv,shadow_sm) /\ gas_shadow_state sm shadow_sm` by
    (mp_tac (cj 1 gas_shadow_compile_expr_env |> Q.INST [`sd` |-> `T`] |>
       Q.SPECL [`ce`, `expr_type e`, `e`, `T`]) >>
     simp[gasShadowStateTheory.gas_shadow_compiles_def] >>
     qpat_x_assum `gas_shadow_state sb shadow_sb` kall_tac >>
     disch_then drule >> simp[] >>
     Cases_on `compile_expr (gas_shadow_env T ce) (expr_type e)
       (gas_shadow_expr e) shadow_si` >> simp[]) >>
  `?shadow_sn. emit_op ADD [Var root; Lit(n2w off)] shadow_sm =
      (dst,shadow_sn) /\ gas_shadow_state sn shadow_sn` by
    (mp_tac (gasShadowCompileContextTheory.gas_shadow_compiles_emit_op_same |>
       Q.INST [`opc` |-> `ADD`, `ops` |-> `[Var root; Lit(n2w off)]`] |>
       REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
     disch_then (qspecl_then [`sm`, `shadow_sm`] mp_tac) >> simp[] >>
     Cases_on `emit_op ADD [Var root; Lit(n2w off)] shadow_sm` >> gvs[]) >>
  `?shadow_su. unwrap_value ce vv shadow_sn = (op,shadow_su) /\
      gas_shadow_state su shadow_su` by
    (mp_tac (gasShadowCompileConvertTheory.gas_shadow_compiles_unwrap_value |>
       Q.INST [`cenv` |-> `ce`, `vv` |-> `vv`] |>
       REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
     disch_then (qspecl_then [`sn`, `shadow_sn`] mp_tac) >> simp[] >>
     Cases_on `unwrap_value ce vv shadow_sn` >> gvs[]) >>
  `?shadow_ss. compile_store_memory ce op dst fty (lowered_value_type ce e) shadow_su =
      (uu,shadow_ss) /\ gas_shadow_state ss shadow_ss` by
    (mp_tac (gasShadowCompileContextTheory.gas_shadow_compiles_store_memory |>
       Q.INST [`cenv` |-> `ce`, `src` |-> `op`, `dst` |-> `dst`,
         `dst_ty` |-> `fty`, `src_ty` |-> `lowered_value_type ce e`] |>
       REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
     disch_then (qspecl_then [`su`, `shadow_su`] mp_tac) >> simp[] >>
     Cases_on `compile_store_memory ce op dst fty (lowered_value_type ce e) shadow_su` >> gvs[]) >>
  qpat_x_assum `compile_struct_lit _ _ _ ((fname,gas_shadow_expr e)::_) _ _ _ = _` mp_tac >>
  simp[Once exprLoweringTheory.compile_struct_lit_def, comp_ignore_bind_def,
       comp_bind_def, gasShadowTheory.gas_shadow_expr_type] >> strip_tac >>
  `cs_extends si sm /\ cs_extends sm sn /\ cs_extends sn su /\
   cs_extends su ss /\ cs_extends ss sb` by
    (imp_res_tac compile_expr_extends >> imp_res_tac unwrap_value_extends >>
     mp_tac (Q.SPECL [`ADD`, `[Var root; Lit(n2w off)]`, `sm`] ci_mono_emit_op) >>
     mp_tac (Q.SPECL [`ce`, `op`, `dst`, `fty`, `lowered_value_type ce e`, `su`]
       ci_mono_compile_store_memory) >>
     mp_tac (Q.SPECL [`compile_expr`, `ce`, `StructT nsid`, `fs`, `Var root`,
       `off + type_memory_bytes ce fty`, `ss`] ci_mono_compile_struct_lit_cfn) >>
     simp[ci_mono_def] >>
     (impl_tac >- (rpt gen_tac >> Cases_on `compile_expr cenv' ty' e' sa'` >>
       drule (cj 1 compile_expr_grows) >> simp[])) >> simp[]) >>
  `cs_extends shadow_si shadow_sm /\ cs_extends shadow_sm shadow_sn /\
   cs_extends shadow_sn shadow_su /\ cs_extends shadow_su shadow_ss /\
   cs_extends shadow_ss shadow_sb` by
    (imp_res_tac compile_expr_extends >> imp_res_tac unwrap_value_extends >>
     mp_tac (Q.SPECL [`ADD`, `[Var root; Lit(n2w off)]`, `shadow_sm`] ci_mono_emit_op) >>
     mp_tac (Q.SPECL [`ce`, `op`, `dst`, `fty`, `lowered_value_type ce e`, `shadow_su`]
       ci_mono_compile_store_memory) >>
     mp_tac (Q.SPECL [`compile_expr`, `gas_shadow_env T ce`, `StructT nsid`,
       `MAP (I ## gas_shadow_expr) fs`, `Var root`,
       `off + type_memory_bytes ce fty`, `shadow_ss`] ci_mono_compile_struct_lit_cfn) >>
     simp[ci_mono_def] >>
     (impl_tac >- (rpt gen_tac >> Cases_on `compile_expr cenv' ty' e' sa'` >>
       drule (cj 1 compile_expr_grows) >> simp[])) >> simp[]) >>
  `fn_has_code si sm func /\ fn_has_code sm sn func /\
   fn_has_code sn su func /\ fn_has_code su ss func /\ fn_has_code ss sb func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  `fn_has_code shadow_si shadow_sm shadow_func /\
   fn_has_code shadow_sm shadow_sn shadow_func /\
   fn_has_code shadow_sn shadow_su shadow_func /\
   fn_has_code shadow_su shadow_ss shadow_func /\
   fn_has_code shadow_ss shadow_sb shadow_func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  `expr_body_pre_mods mods ce cx env e es` by
    (qpat_assum `!e' st. _ ==> expr_body_pre_mods _ _ _ _ e' st`
       (qspecl_then [`e`,`es`] mp_tac) >> simp[]) >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es` by
    (irule exprSimMemorySourceTheory.forced_expr_admissible_raw >>
     drule_then ACCEPT_TAC linkedExprReadAdmissibleTheory.linked_expr_read_admissible) >>
  `body_expr_full_ok_mods mods exps cx e` by
    (qpat_assum `body_exprs_full_ok_mods _ _ _ (e::_)`
       (mp_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     simp[]) >>
  `cenv_module_pins_mods mods ce` by fs[bodyInvSplitTheory.contract_inv_def] >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      ce cx (expr_type e) e es` by
    (drule_all_then (fn th => rewrite_tac[GSYM th])
       bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
     qpat_assum `body_expr_full_ok_mods mods exps cx e`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_assum `!A B C D E F G H I J K L M N. _ ==> expr_sim_full_mods bool$F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`ce.ce_module`,`tops`,`ctx`,
         `shadow_ctx`,`func`,`shadow_func`,`ce`,`env`,`expr_type e`,`es`] mp_tac) >> simp[]) >>
  `inv' (storage_trace_horizon es.storage_trace) es si G0 tn0 s0 cells off` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> inv' _ _ _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     gvs[storage_trace_domain_def]) >>
  `alloca_history func s0` by gvs[Abbr `inv'`] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s0` by
    (qpat_assum `Abbrev (inv' = _)` (fn eq =>
       qpat_assum `inv' _ es si G0 tn0 s0 cells off`
         (mp_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] eq])) >>
     BETA_TAC >> disch_then (ACCEPT_TAC o MATCH_MP
       bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC bodyFullIfExpReachTheory.body_inv_no_phi_mods) >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ e _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `si`, `sm`, `shadow_si`, `shadow_sm`,
                          `vv`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >-
    (simp[] >> gvs[Abbr `inv'`] >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     rpt strip_tac >> first_assum (drule_then strip_assume_tac) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  rewrite_tac[exprSimWordArgsTheory.eval_exprs_cons_action, bind_assoc] >>
  irule gas_outcome_full_mods_bind_all_path >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_result >>
      qexistsl_tac [`mid`, `t`, `v`] >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >- (gen_tac >> simp[] >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_read_result] >> gen_tac >>
      irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_return]) >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      first_assum (irule_at Any) >> simp[Abbr `childR`] >>
      rpt gen_tac >> Cases_on `res` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `childQ (storage_trace_horizon mid.storage_trace) res mid G1 tn1 t /\
   ~t.vs_halted /\ mid.gas_obs = []` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _ H res mid G1 tn1 t`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     gvs[storage_trace_domain_def]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  `gas_origin_ptr_path F (DF (storage_trace_horizon mid.storage_trace),lo,
      gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s0,G0,tn0) marks (OK t,G1,tn1)` by
    (qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==>
         gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t,G1,tn1)` drule >> simp[]) >>
  `!fn inst s. frag_reachable ctx func t fn inst s ==> dalloca_fmp_headroom inst s` by
    (qpat_assum `gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t,G1,tn1)` (fn path =>
       qpat_assum `!bb. MEM bb func.fn_blocks ==> _` (fn no_phi =>
       qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _` (fn safe =>
         ACCEPT_TAC (MATCH_MP bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom
           (LIST_CONJ [path,no_phi,safe])))))) >>
  qpat_assum `Abbrev (childQ = _)` (fn eq =>
    qpat_x_assum `childQ _ _ _ _ _ _`
      (mp_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] eq])) >>
  BETA_TAC >> strip_tac >> gvs[] >>
  `not_fresh_at si root /\ lookup_var root s0 = SOME (n2w addr) /\
   ptr_covers G0 tn0 root s0 capacity /\ addr + capacity < dimword(:256) /\
   off <= capacity` by
    (qpat_assum `inv' _ es si G0 tn0 s0 cells off` mp_tac >>
     simp[Abbr `inv'`, NoAsms] >> strip_tac >> simp[]) >>
  `lookup_var root t = SOME (n2w addr) /\ ~t.vs_halted` by
    (conj_tac >-
       (qpat_assum `vv_post _ _ _ _ _ e _ _ _ _ _ _ vv t`
          (strip_assume_tac o PURE_REWRITE_RULE [vv_post_def]) >>
        first_x_assum (qspecl_then [`root`, `n2w addr`] mp_tac) >> simp[]) >>
     first_assum ACCEPT_TAC) >>
  `op_taint tn1 (Var root) = {} /\
   ?region_base cap. FLOOKUP G1 root = SOME (region_base,cap) /\
     region_base <= w2n (n2w addr : bytes32) /\
     w2n (n2w addr : bytes32) + capacity <= region_base + cap` by
    (fs[ghost_kept_at_def, ptr_covers_def] >> gvs[]) >>
  `ptr_covers G1 tn1 root t capacity` by
    (simp[ptr_covers_def] >> gvs[]) >>
  `si.cs_next_var <= sm.cs_next_var` by
    (qspec_then `ce` mp_tac (CONJUNCT1 compile_expr_ci_mono) >>
     disch_then (qspecl_then [`expr_type e`, `e`, `si`] mp_tac) >>
     simp[ci_mono_def]) >>
  `!p. vv_operand vv = Var p ==> not_fresh_at sm p` by
    metis_tac[exprOperandVarTheory.compiler_compile_var] >>
  `alloca_inv t` by fs[vv_post_def, stmt_state_rel_def] >>
  `w2n (n2w addr : bytes32) + off < dimword(:256) /\
   off + type_memory_size ftv <= capacity` by
    (gvs[valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  drule_all emit_op_fetch_boundary >> strip_tac >> gvs[] >>
  `w2n (n2w addr : bytes32) + off < dimword(:256)` by
    (simp[] >> decide_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by simp[] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       vv_post H ctx func ce cx e es si sm s0 mid tv vv t /\
       ghost_inv_at (DF H) lo d ce cx mid G1 tn1 t` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _ H (INL tv) mid G1 tn1 t`
       (drule_then mp_tac) >>
     simp[Abbr `childQ`, NoAsms]) >>
  `!p. MEM (Var p) (vv_refs vv) ==> not_fresh_at sm p` by
    (drule_all exprOperandRefsTheory.compiler_compile_refs_not_fresh >>
     simp[listTheory.EVERY_MEM]) >>
  drule_all (structlit_child_add_full |> Q.INST
    [`n` |-> `type_memory_size ftv`, `sm` |-> `sm`, `sn` |-> `sn`]) >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  `t'.vs_labels = t.vs_labels` by
    (qpat_assum `!D lo' explicit. allocas_from lo' t ==> _`
       (qspecl_then [`DF (storage_trace_horizon mid.storage_trace)`, `0`,
                     `gas_explicit_sites ctx shadow_ctx`] mp_tac) >>
     (impl_tac >- simp[ptrDisciplineTheory.allocas_from_def]) >>
     disch_then (mp_then Any mp_tac
       (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_projections)) >>
     disch_then (mp_then Any mp_tac fragGasPathPtrTheory.gas_path_ptr_erase) >>
     disch_then (mp_then Any mp_tac fragGasPathTheory.gas_path_labels) >> simp[]) >>
  `eval_operand (vv_operand vv) t' = eval_operand (vv_operand vv) t` by
    (irule structlit_operand_frame >> simp[] >> metis_tac[]) >>
  `si.cs_next_id <= sm.cs_next_id` by
    (qspec_then `ce` mp_tac (CONJUNCT1 compile_expr_ci_mono) >>
     disch_then (qspecl_then [`expr_type e`, `e`, `si`] mp_tac) >>
     simp[ci_mono_def]) >>
  `sm.cs_next_var <= sn.cs_next_var /\ sm.cs_next_id <= sn.cs_next_id` by
    (mp_tac (Q.SPECL [`ADD`, `[Var root; Lit(n2w off)]`, `sm`] ci_mono_emit_op) >>
     simp[ci_mono_def]) >>
  `local_ptrs_reserved ce sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `eval_expr cx e (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL tv,mid)` by
    (`mid with gas_obs := [] = mid` by
       (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
     qpat_assum `!tail. eval_expr _ _ _ = _` (qspec_then `[]` mp_tac) >>
     pure_rewrite_tac[APPEND_NIL] >> asm_rewrite_tac[]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (drule vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom >> simp[]) >>
  `expr_body_pre_mods mods ce cx env e es` by
    (qpat_assum `!e' st. _ ==> expr_body_pre_mods _ _ _ _ e' st`
       (qspecl_then [`e`,`es`] mp_tac) >> simp[]) >>
  drule_then (qx_choose_then `tv'` strip_assume_tac)
    bodyFullAssignImmutableFrontierTheory.body_post_value_read_typed_mods >>
  drule_then assume_tac bodyFullAssignImmutableFrontierTheory.body_post_type_allocation_bound_mods >>
  `!v. read_result cx tv mid = (INL v,mid) ==> value_has_type tv' v` by
    (rpt strip_tac >>
     qpat_assum `!gs tv ee v. _ ==> value_has_type tv' v`
       (qspecl_then [`gas_explicit marks s0.vs_gas_readings`,`tv`,`mid`,`v`] mp_tac) >>
     simp[]) >>
  qpat_assum `compile_expr ce (expr_type e) e si = (vv,sm)`
    (mp_then Any mp_tac bodyFullUnwrapTheory.unwrap_value_origin_ptr_lo_frame) >>
  disch_then (fn th => qpat_assum `unwrap_value ce vv sn = (op,su)`
    (mp_then (Pat `unwrap_value _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `vv_store_bound _ _ _ mid tv vv t'`
    (mp_then (Pat `vv_store_bound _ _ _ _ _ _ _`) mp_tac th)) >>
  disch_then (drule_at (Pat `ghost_kept_at _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
  disch_then (drule_at (Pat `storage_trace_domain _ _ _`)) >>
  disch_then (fn th => qpat_assum `evaluate_type _ (post_value_type ce e) = SOME tv'`
    (mp_then (Pat `evaluate_type _ _ = SOME _`) mp_tac th)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `d`, `ctx`, `PG`, `DF`] mp_tac) >>
  (impl_tac >- (simp[] >> strip_tac >>
    qpat_assum `ce.ce_is_ctor /\ vv_location vv = SOME LocCode ==> _` mp_tac >>
    (impl_tac >- simp[]) >> strip_tac >> qexists_tac `val` >> simp[] >>
    metis_tac[])) >> strip_tac >>
  `expr_post (storage_trace_horizon mid.storage_trace) ctx func ce cx e es si su s0 mid v op z /\
   ghost_inv_at (DF (storage_trace_horizon mid.storage_trace)) lo d ce cx mid G'' tn'' z` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     gvs[storage_trace_domain_def]) >>
  `bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    simp[bind_def] >>
  `not_fresh_at sn (STRING #"%" (toString sm.cs_next_var))` by
    (qpat_assum `emit_op ADD _ sm = _` mp_tac >>
     disch_then (mp_then Any strip_assume_tac emitHelperPropsTheory.emitted_insts_emit_op) >>
     gvs[] >> simp[loweringStateRelDefsTheory.not_fresh_at_def, ASCIInumbersTheory.toString_inj]) >>
  `lookup_var (STRING #"%" (toString sm.cs_next_var)) z = SOME (n2w (addr+off)) /\
   ptr_covers G'' tn'' (STRING #"%" (toString sm.cs_next_var)) z (type_memory_size ftv)` by
    (qpat_assum `!x. not_fresh_at sn x ==> _`
       (qspec_then `STRING #"%" (toString sm.cs_next_var)` mp_tac) >>
     simp[] >> strip_tac >> fs[ptr_covers_def, wordsTheory.word_add_n2w] >>
     `addr + off < dimword (:256)` by decide_tac >>
     fs[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     inv' H mid su G'' tn'' z cells off` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >>
     qpat_assum `inv' _ es si G0 tn0 s0 cells off` mp_tac >>
     pure_rewrite_tac[markerTheory.Abbrev_def] >>
     simp[Abbr `inv'`, NoAsms] >> strip_tac >>
     `wb_frame ce es mid si s0 z` by
       metis_tac[exprSimWordArgsTheory.expr_post_frame] >>
     `fr.cs_next_id <= si.cs_next_id /\
      si.cs_next_id <= su.cs_next_id /\ si.cs_next_var <= su.cs_next_var` by
       (qspec_then `ce` mp_tac ci_mono_unwrap_value >>
        disch_then (qspecl_then [`vv`, `sn`] mp_tac) >>
        simp[ci_mono_def] >> decide_tac) >>
     `wb_frame ce ees mid fr sf z` by
       (irule exprSimWordArgsTheory.wb_frame_trans >> simp[] >>
        reverse conj_tac >- metis_tac[] >>
        qexistsl_tac [`es`, `si`, `s0`] >> simp[]) >>
     `!name p k. local_region ce mid.scopes z name p k <=>
                 local_region ce es.scopes s0 name p k` by
       metis_tac[wordArgsPtrTheory.wb_frame_local_regions] >>
     `pure ==> pure_frame ce func ees fr sf z` by
       (strip_tac >> irule exprSimPropsTheory.pure_frame_trans >> simp[] >>
        qexistsl_tac [`es`, `si`, `s0`] >> simp[] >>
        conj_tac >- (qpat_assum `wb_frame ce ees es fr sf s0`
          (mp_tac o SIMP_RULE (srw_ss()) [wb_frame_def]) >> simp[]) >>
        conj_tac >- (qpat_assum `wb_frame ce es mid si s0 z`
          (mp_tac o SIMP_RULE (srw_ss()) [wb_frame_def]) >> simp[]) >>
        qpat_assum `expr_post H ctx func ce cx e es si su s0 mid v op z`
          (mp_tac o SIMP_RULE (srw_ss()) [expr_post_def]) >> simp[]) >>
     `lookup_var root z = SOME (n2w addr) /\
      FLOOKUP z.vs_allocas aid = SOME (addr,capacity)` by
       (qpat_assum `wb_frame ce es mid si s0 z`
          (mp_tac o SIMP_RULE (srw_ss()) [wb_frame_def]) >> simp[]) >>
     `ptr_covers G'' tn'' root z capacity` by
       (qpat_assum `ghost_kept_at lo ce es si G0 tn0 s0 G'' tn''`
          (mp_tac o Q.SPEC `root` o CONJUNCT1 o
           SIMP_RULE (srw_ss()) [ghost_kept_at_def]) >>
         (impl_tac >- simp[]) >> disch_then strip_assume_tac >>
         qpat_assum `ptr_covers G0 tn0 root s0 capacity`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [ptr_covers_def]) >>
         qpat_x_assum `lookup_var root s0 = SOME w` mp_tac >>
         simp[] >> disch_then SUBST_ALL_TAC >>
         simp[ptr_covers_def, wordsTheory.w2n_n2w]) >>
     `ghost_kept_at lo ce ees fr Gf tnf sf G'' tn''` by
       (irule structlit_ghost_kept_trans >> simp[] >>
        conj_tac >- metis_tac[] >>
        qexistsl_tac [`G0`, `es`, `s0`, `si`, `tn0`] >> simp[]) >>
     `EVERY (\(tv,v,p,k). addr <= p /\ p+k <= addr+capacity) cells` by
       (qpat_assum `EVERY _ cells` mp_tac >>
        qpat_assum `off <= capacity` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[EVERY_MEM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
        first_x_assum drule >> strip_tac >> decide_tac) >>
     `literal_prefix_ok cells tn'' z` by
       (irule (INST_TYPE [``:'a`` |-> ``:num # num``] structlit_prefix_child_frame) >>
        qexistsl_tac [`G''`, `G0`, `addr`, `aid`, `capacity`, `ce`, `mid`, `es`, `lo`, `s0`, `si`, `tn0`] >>
        simp[] >> first_assum ACCEPT_TAC) >>
     simp[] >>
     qpat_assum `expr_post H ctx func ce cx e es si su s0 mid v op z`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [expr_post_def]) >>
     simp[] >>
     conj_tac
     >- (qpat_assum `gas_origin_ptr_path F _ _ _ _`
           (mp_then Any mp_tac (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_projections)) >>
         metis_tac[fragGasSeqPtrTheory.gas_path_ptr_ok_not_halted]) >>
     conj_tac
     >- (qpat_assum `not_fresh_at si root`
           (mp_tac o SIMP_RULE (srw_ss()) [loweringStateRelDefsTheory.not_fresh_at_def]) >>
         simp[loweringStateRelDefsTheory.not_fresh_at_def] >> decide_tac) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func ce cx mid z` by
    (qpat_assum `expr_post (storage_trace_horizon mid.storage_trace) ctx func ce cx e es si su s0 mid v op z`
       (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [expr_post_def])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp z` by
    (qpat_assum `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func ce cx mid z`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule bodyCopyReadPhysicalTypeModsTheory.copy_lowered_fits_mods >>
     qexistsl [`cx`,`env`,`es`,`mods`] >>
     simp[] >> drule_then ACCEPT_TAC expr_body_pre_mods_well_typed) >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e)` by
    (simp[type_widens_to_def, well_formed_type_def] >>
     drule_then mp_tac bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
     simp[]) >>
  `post_value_type ce e = lowered_value_type ce e \/
   is_bytestring_type (post_value_type ce e) /\ is_bytestring_type (lowered_value_type ce e)` by
    (Cases_on `is_word_type (expr_type e)`
     >- (`lowered_value_type ce e = expr_type e` by metis_tac[type_widens_to_word] >>
         simp[post_value_type_word]) >>
     drule_all abiEncodeMaterializeTheory.materialize_post_lowered_classify >> simp[]) >>
  `?u G2 tn2.
     (!D. gas_origin_ptr_path F (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (z,G'',tn'') [] (OK u,G2,tn2)) /\
     val_wf ftv v /\
     typed_copy_state_frame su (addr+off) (type_memory_size ftv) z u /\
     ~u.vs_halted /\ u.vs_current_bb = ss.cs_current_bb /\
     u.vs_inst_idx = LENGTH ss.cs_current_insts /\
     tn2.t_imm = tn''.t_imm /\ tn2.t_stor = tn''.t_stor /\ tn2.t_trans = tn''.t_trans /\
     (!i. ~(addr+off <= i /\ i < addr+off+type_memory_size ftv) ==>
       (i IN tn2.t_mem <=> i IN tn''.t_mem)) /\
     (!mem. mem_agree_outside tn2.t_mem u.vs_memory mem ==>
       val_in_memory ftv v (addr+off) mem) /\
     (!p. not_fresh_at su p ==> FLOOKUP G2 p = FLOOKUP G'' p /\
       op_taint tn2 (Var p) = op_taint tn'' (Var p))` by
   (Cases_on `is_word_type (lowered_value_type ce e)`
  >- (`is_word_type (expr_type e) /\ is_word_type fty` by
        metis_tac[type_widens_to_def, aggregateEvaluatedLayoutTheory.arg_type_fits_word_type] >>
      `lowered_value_type ce e = expr_type e` by
        metis_tac[compileEnvTheory.type_widens_to_word] >>
      `expr_type e = fty` by
        (irule compileEnvTheory.type_widens_to_word >>
         conj_tac >- simp[] >> qexists_tac `get_tenv cx` >>
         simp[type_widens_to_def, well_formed_type_def]) >>
      `~is_bytestring_type (lowered_value_type ce e)` by
        (qpat_assum `is_word_type (lowered_value_type ce e)` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >>
         Cases_on `lowered_value_type ce e` >>
         simp[is_word_type_def, is_bytestring_type_def] >>
         rename1 `BaseT bt` >> Cases_on `bt` >>
         gvs[is_word_type_def, is_bytestring_type_def] >>
         rename1 `BytesT bd` >> Cases_on `bd` >>
         gvs[is_word_type_def, is_bytestring_type_def]) >>
      `post_value_type ce e = fty` by simp[] >>
      `value_has_type ftv v` by
        metis_tac[optionTheory.SOME_11] >>
      `val_wf ftv v` by drule_all_then ACCEPT_TAC valueCopyBytesTheory.word_type_value_wf >>
      `eval_operand op z = SOME (typed_val_to_w256 ftv v)` by
        metis_tac[expr_post_def, expr_val_at_def, expr_val_rel_def] >>
      `type_memory_size ftv = 32` by metis_tac[exprSimPropsTheory.word_tv_memory_size] >>
      `op_taint tn'' op = {} /\ allocas_from lo z /\ lo <= z.vs_alloca_next` by
        (fs[ptr_val_ok_def, ghost_inv_at_def]) >>
      `addr+capacity <= s0.vs_alloca_next` by
        (qpat_assum `inv' _ es si _ _ s0 _ _` mp_tac >>
         simp[Abbr `inv'`] >>
         metis_tac[allocaSiteResourceTheory.alloca_site_registered_below,
                   stmt_state_rel_def]) >>
      `addr+off+32 < dimword (:256) /\ addr+off+32 <= z.vs_alloca_next` by
        (fs[] >> decide_tac) >>
      `w2n ((n2w (addr+off)):256 word) = addr+off` by
        (simp[wordsTheory.w2n_n2w] >> fs[] >> decide_tac) >>
      `~z.vs_halted` by
        (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
           (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
         (impl_tac >- gvs[storage_trace_domain_def]) >>
         disch_then (mp_tac o CONJUNCT1) >>
         disch_then (mp_then Any mp_tac
           (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_projections)) >>
         disch_then (mp_then Any ACCEPT_TAC fragGasSeqPtrTheory.gas_path_ptr_ok_not_halted)) >>
      qpat_assum `compile_store_memory ce op _ fty _ su = ((),ss)`
        (mp_then Any mp_tac logStoreDataOriginPtrTheory.compile_store_memory_word_origin_ptr_path) >>
      disch_then (drule_at (Pat `eval_operand _ _ = _`)) >>
      disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
      disch_then (drule_at (Pat `lookup_var _ _ = SOME _`)) >>
      disch_then (drule_at (Pat `fn_has_code _ _ _`)) >>
      disch_then (mp_tac o Q.INST
        [`lo` |-> `lo`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `PG` |-> `PG`,
         `ctx` |-> `ctx`, `tn` |-> `tn''`, `G` |-> `G''`] o SPEC_ALL) >>
      (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
      goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `expr_post (storage_trace_horizon mid.storage_trace) ctx func ce cx e
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) si su s0 mid v op z` by
    simp[gasOutcomeInitialObsPtrTheory.expr_post_initial_obs] >>
  qpat_assum `expr_post _ ctx func ce cx e (es with gas_obs := _) si su s0 mid v op z`
    (mp_then Any mp_tac structlit_unwrapped_physical_inputs) >>
  disch_then (drule_at (Pat `ptr_val_ok _ _ _ _ _ _ _`)) >>
  disch_then (mp_tac o SPEC_ALL) >>
  (impl_tac >- (simp[] >>
    qpat_assum `bind (eval_expr cx e) (read_result cx) _ = _` mp_tac >>
    CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[])) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) fty` by
    (irule typedCopyCompatibilityTheory.type_widens_to_trans >>
     qexists_tac `expr_type e` >> simp[type_widens_to_def, well_formed_type_def]) >>
  `~is_word_type fty` by metis_tac[compileEnvTheory.type_widens_to_word] >>
  `value_has_type ftv v /\ val_wf ftv v` by
    (mp_tac (Q.INST [`tenv` |-> `get_tenv cx`,
       `t` |-> `lowered_value_type ce e`, `u` |-> `fty`, `tv` |-> `stv`, `v` |-> `v`]
       vyperTypeArgFitsTheory.type_widens_to_value_has_type) >>
     simp[] >> strip_tac >>
     `val_in_memory stv v (w2n sw) z.vs_memory` by
       (first_x_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
     drule_all memoryValueTypingTheory.widened_memory_value_wf >> simp[]) >>
  `type_memory_bytes ce fty = type_memory_size ftv` by
    (irule bodyFullIntCallReturnLayoutTheory.expr_body_pre_mods_memory_bytes >>
     goal_assum (drule_at Any) >> simp[]) >>
  `sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
   (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
     ALL_DISTINCT (MAP FST fields) /\
     EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
       sz = type_memory_size tv) fields)` by
    (qpat_assum `expr_sim_inv_mods mods ce cx env es` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[expr_sim_inv_mods_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `acyclic_struct_metadata ce.ce_struct_fields` by
    (drule_then ACCEPT_TAC contract_inv_acyclic_struct_metadata) >>
  `sn.cs_next_var <= su.cs_next_var` by
    (qspec_then `ce` mp_tac ci_mono_unwrap_value >>
     disch_then (qspecl_then [`vv`, `sn`] mp_tac) >> simp[ci_mono_def]) >>
  `not_fresh_at su (STRING #"%" (toString sm.cs_next_var))` by
    (irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists_tac `sn` >> simp[]) >>
  Cases_on `type_memory_size stv = 0`
  >- (`lowered_value_type ce e = fty` by
        metis_tac[wideningZeroLayoutTheory.type_widens_to_zero_layout] >>
      `ftv = stv` by metis_tac[optionTheory.SOME_11] >>
      `~z.vs_halted` by
        (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
           (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
         (impl_tac >- gvs[storage_trace_domain_def]) >>
         disch_then (mp_then Any mp_tac
           (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_projections) o CONJUNCT1) >>
         metis_tac[fragGasSeqPtrTheory.gas_path_ptr_ok_not_halted]) >>
      qpat_assum `compile_store_memory ce op _ fty _ su = ((),ss)`
        (mp_then Any mp_tac structlit_zero_physical_store_path) >>
      disch_then (drule_at (Pat `eval_operand _ _ = _`)) >>
      disch_then (drule_at (Pat `lookup_var _ _ = _`)) >>
      disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
      disch_then (mp_tac o Q.INST
        [`lo` |-> `lo`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `PG` |-> `PG`,
         `ctx` |-> `ctx`, `tn` |-> `tn''`, `G` |-> `G''`, `dtv` |-> `ftv`] o SPEC_ALL) >>
      (impl_tac >- (simp[wordsTheory.w2n_lt] >>
        qpat_assum `Abbrev (inv' = _)` (fn eq =>
          qpat_assum `!H. valid_horizon _ _ H _ ==> inv' H mid su _ _ _ _ _`
            (qspec_then `storage_trace_horizon mid.storage_trace`
             (mp_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] eq]))) >>
        BETA_TAC >>
        (impl_tac >- gvs[storage_trace_domain_def]) >>
        strip_tac >> fs[bodyPtrDefsTheory.ghost_inv_at_def])) >>
      strip_tac >> goal_assum (drule_at Any) >> simp[] >>
      qexists_tac `t''` >>
      `addr + off < dimword(:256)` by decide_tac >>
      simp[wordsTheory.w2n_n2w] >>
      conj_tac
      >- (qpat_assum `typed_copy_state_frame su _ _ z t''` mp_tac >>
          qpat_assum `ftv = stv` mp_tac >>
          qpat_assum `type_memory_size stv = 0` mp_tac >>
          qpat_assum `addr + off < dimword(:256)` mp_tac >>
          POP_ASSUM_LIST (K all_tac) >> simp[]) >>
      qpat_assum `!mem. mem_agree_outside _ _ mem ==> val_in_memory ftv _ _ mem` mp_tac >>
      qpat_assum `ftv = stv` mp_tac >>
      qpat_assum `addr + off < dimword(:256)` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `0 < type_memory_size stv` by decide_tac >>
  qpat_assum `0 < type_memory_size stv ==> _` drule >> strip_tac >>
  `sn.cs_next_var <= su.cs_next_var` by
    (qspec_then `ce` mp_tac ci_mono_unwrap_value >>
     disch_then (qspecl_then [`vv`, `sn`] mp_tac) >> simp[ci_mono_def]) >>
  `addr + off < dimword(:256)` by decide_tac >>
  `w2n ((n2w (addr+off)):256 word) = addr+off` by simp[] >>
  `not_fresh_at su src` by
    (qpat_assum `unwrap_value ce vv sn = (op,su)`
       (mp_then Any mp_tac exprOperandVarTheory.compiler_unwrap_value_var) >>
     disch_then (qspec_then `src` mp_tac) >> simp[] >>
     (impl_tac >-
       (qpat_assum `!p. vv_operand vv = Var p ==> _` mp_tac >>
        qpat_assum `sm.cs_next_var <= sn.cs_next_var` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> Cases_on `vv` >>
        simp[contextTheory.vv_operand_def] >> rpt strip_tac >>
        irule loweringShapeDefsTheory.not_fresh_at_mono >>
        qexists_tac `sm` >> simp[])) >> simp[]) >>
  `not_fresh_at su (STRING #"%" (toString sm.cs_next_var))` by
    (irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists_tac `sn` >> simp[]) >>
  `z.vs_alloca_next < dimword(:256)` by
    (qpat_assum `stmt_state_rel _ ctx func ce cx mid z` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[stmt_state_rel_def, alloca_room_def,
          wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `w2n sw + type_memory_size stv < dimword(:256)` by decide_tac >>
  `addr+capacity <= z.vs_alloca_next` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> inv' H mid su _ _ _ _ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     (impl_tac >- gvs[storage_trace_domain_def]) >>
     qpat_assum `Abbrev (inv' = _)`
       (fn eq => PURE_ONCE_REWRITE_TAC[REWRITE_RULE [markerTheory.Abbrev_def] eq]) >>
     BETA_TAC >> strip_tac >>
     qpat_assum `FLOOKUP z.vs_allocas aid = SOME (addr,capacity)` mp_tac >>
     qpat_assum `stmt_state_rel _ ctx func ce cx mid z`
       (mp_tac o CONJUNCT2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[allocaSiteResourceTheory.alloca_site_registered_below]) >>
  `addr+off+type_memory_size ftv < dimword(:256) /\
   addr+off+type_memory_size ftv <= z.vs_alloca_next` by decide_tac >>
  `lookup_var src z = SOME sw` by
    (qpat_assum `eval_operand op z = SOME sw` mp_tac >>
     qpat_assum `op = Var src` mp_tac >> POP_ASSUM_LIST (K all_tac) >>
     simp[venomStateTheory.eval_operand_def]) >>
  `allocas_from lo z /\ lo <= z.vs_alloca_next` by
    (qpat_assum `ghost_inv_at _ lo d ce cx mid G'' tn'' z` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[ghost_inv_at_def]) >>
  `~z.vs_halted` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     (impl_tac >- gvs[storage_trace_domain_def]) >>
     disch_then (mp_tac o CONJUNCT1) >>
     disch_then (mp_then Any mp_tac
       (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_projections)) >>
     disch_then (mp_then Any ACCEPT_TAC fragGasSeqPtrTheory.gas_path_ptr_ok_not_halted)) >>
  Cases_on `is_bytestring_type fty`
  >- (`is_bytestring_type (lowered_value_type ce e)` by
        metis_tac[typedMemoryCopyTheory.typed_copy_bytestring_source] >>
      qpat_assum `op = Var src` (fn eq =>
        qpat_assum `compile_store_memory ce op _ fty _ su = ((),ss)`
          (mp_then Any mp_tac structlit_bytes_store_origin_ptr_path o PURE_REWRITE_RULE [eq])) >>
      disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
      disch_then (drule_at (Pat `lookup_var src z = SOME sw`)) >>
      disch_then (mp_tac o Q.INST
        [`lo` |-> `lo`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `PG` |-> `PG`,
         `ctx` |-> `ctx`, `tn` |-> `tn''`, `G` |-> `G''`, `dtv` |-> `ftv`,
         `dw` |-> `(n2w (addr+off)):256 word`] o SPEC_ALL) >>
      (impl_tac >- simp[]) >>
      strip_tac >> goal_assum (drule_at Any) >> simp[] >>
      goal_assum (drule_at Any) >> simp[] >>
      qpat_assum `typed_copy_state_frame su _ _ z u` mp_tac >>
      qpat_assum `!mem. mem_agree_outside tn2.t_mem u.vs_memory mem ==> _` mp_tac >>
      qpat_assum `w2n ((n2w (addr+off)):256 word) = addr+off` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `~is_bytestring_type (lowered_value_type ce e)` by
    metis_tac[typedMemoryCopyTheory.type_widens_from_bytestring] >>
  `post_value_type ce e = lowered_value_type ce e` by simp[] >>
  `val_footprint stv v = type_memory_size stv` by
    metis_tac[exprSimAggregateChildrenTheory.evaluated_nonbytes_footprint] >>
  `expr_val_at ce cx (lowered_value_type ce e) si su mid v op z` by
    metis_tac[expr_post_def] >>
  `aid < si.cs_next_id` by
    (qpat_assum `inv' _ es si G0 tn0 s0 cells off` mp_tac >>
     qpat_assum `Abbrev (inv' = _)` (fn eq =>
       PURE_ONCE_REWRITE_TAC[REWRITE_RULE [markerTheory.Abbrev_def] eq]) >>
     BETA_TAC >> strip_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_assum `stmt_state_rel _ ctx func ce cx mid z`
    (mp_then Any mp_tac structlit_physical_footprint_bounds) >>
  disch_then (drule_at (Pat `expr_val_at _ _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `eval_operand op z = SOME sw`)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (mp_tac o Q.INST
    [`did` |-> `aid`, `b` |-> `addr`, `k` |-> `capacity`,
     `dst` |-> `addr+off`, `dlen` |-> `type_memory_size ftv`] o SPEC_ALL) >>
  (impl_tac >- (
    qpat_assum `!H. valid_horizon _ _ H _ ==> inv' H mid su _ _ z cells off`
      (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
    (impl_tac >- gvs[storage_trace_domain_def]) >>
    qpat_assum `Abbrev (inv' = _)` (fn eq =>
      PURE_ONCE_REWRITE_TAC[REWRITE_RULE [markerTheory.Abbrev_def] eq]) >>
    BETA_TAC >> strip_tac >>
    simp[] >> rpt strip_tac >>
    qpat_assum `!name p k. local_region ce mid.scopes z name p k ==> _`
      (drule_then strip_assume_tac) >>
    decide_tac)) >>
  strip_tac >>
  qpat_assum `op = Var src` (fn eq =>
    qpat_assum `compile_store_memory ce op _ fty _ su = ((),ss)`
      (mp_then Any mp_tac logStoreDataOriginPtrTheory.compile_store_memory_origin_ptr_path o
       PURE_REWRITE_RULE [eq])) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (drule_at (Pat `lookup_var src z = SOME sw`)) >>
  disch_then (mp_tac o Q.INST
    [`lo` |-> `lo`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `PG` |-> `PG`,
     `ctx` |-> `ctx`, `tn` |-> `tn''`, `G` |-> `G''`, `dtv` |-> `ftv`,
     `dw` |-> `(n2w (addr+off)):256 word`, `retaint` |-> `F`] o SPEC_ALL) >>
  (impl_tac >- simp[]) >>
  strip_tac >> goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  qpat_assum `typed_copy_state_frame su _ _ z u` mp_tac >>
  qpat_assum `!mem. mem_agree_outside tn2.t_mem u.vs_memory mem ==> _` mp_tac >>
  qpat_assum `w2n ((n2w (addr+off)):256 word) = addr+off` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `alloca_inv z` by
    (qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ z`
       (mp_tac o SIMP_RULE (srw_ss()) [expr_post_def]) >>
     metis_tac[stmt_state_rel_def, loweringStateRelDefsTheory.state_rel_def]) >>
  `lo <= addr` by
    (qpat_assum `inv' _ es si G0 tn0 s0 cells off` mp_tac >>
     simp[NoAsms,Abbr `inv'`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo [] ce cx t tn1 u tn2` by
    (qpat_assum `typed_copy_state_frame su _ _ z u`
       (strip_assume_tac o REWRITE_RULE
          [typedMemoryCopyTheory.typed_copy_state_frame_def,typedMemoryCopyTheory.typed_copy_frame_def]) >>
     simp[NoAsms,ctor_immutable_kept_def] >>
     qx_genl_tac [`source`,`name`,`slot_off`,`ity`,`itv`] >> strip_tac >> conj_tac
     >- (`mem_bytes_at slot_off (type_memory_size itv) u.vs_memory =
           mem_bytes_at slot_off (type_memory_size itv) z.vs_memory` by
           (qpat_assum `!a n. _ ==> mem_bytes_at a n u.vs_memory = _`
              (qspecl_then [`slot_off`,`type_memory_size itv`] irule) >> decide_tac) >>
         qpat_assum `!a n. a+n <= lo ==> mem_bytes_at a n z.vs_memory = _`
           (qspecl_then [`slot_off`,`type_memory_size itv`] mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >> disch_tac >> simp[]) >>
     qx_gen_tac `i` >> strip_tac >>
     `i < lo /\ ~(addr+off <= i)` by decide_tac >>
     `i IN tn''.t_mem` by
       (qpat_assum `!i. ~(addr+off <= i /\ _) ==> _`
          (qspec_then `i` mp_tac) >>
        impl_tac >- decide_tac >> disch_then (fn eq =>
          qpat_assum `i IN tn2.t_mem` (ACCEPT_TAC o EQ_MP eq))) >>
     qpat_assum `tn'.t_mem = tn1.t_mem` (fn same =>
       qpat_assum `!i. i < lo /\ i IN tn''.t_mem ==> _`
         (qspec_then `i` (mp_tac o REWRITE_RULE [same]))) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `ctor_immutable_kept lo (expr_accesses ce.ce_modules e) ce cx s0 tn0 u tn2` by
    (qpat_assum `ctor_immutable_kept lo (expr_accesses ce.ce_modules e) ce cx s0 tn0 t tn1`
       (fn child => qpat_assum `ctor_immutable_kept lo [] ce cx t tn1 u tn2`
         (ACCEPT_TAC o REWRITE_RULE [APPEND_NIL] o MATCH_MP ctor_immutable_kept_append o CONJ child))) >>
  `alloca_history func u` by
    (qpat_assum `!D. gas_origin_ptr_path F _ (z,_,_) [] (OK u,_,_)`
      (qspec_then `DF (storage_trace_horizon mid.storage_trace)` mp_tac) >>
     strip_tac >> drule_all body_full_path_alloca_history >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     inv' H mid ss G2 tn2 u
       (cells++[(ftv,v,addr+off,type_memory_size ftv)]) (off+type_memory_size ftv)` by
    (rpt strip_tac >>
     qpat_assum `addr+capacity < dimword(:256)` (fn bound =>
       qpat_assum `Abbrev (inv' = _)`
         (mp_then Any mp_tac
           (SIMP_RULE pure_ss [bound, arithmeticTheory.ADD_COMM, boolTheory.AND_CLAUSES]
             (Q.INST [`addr` |-> `addr`, `capacity` |-> `capacity`]
                (SPEC_ALL structlit_store_inv_step))) o
          REWRITE_RULE [markerTheory.Abbrev_def])) >>
     disch_then (fn step =>
       qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> inv' H mid su _ _ z cells off`
         (qspec_then `H` mp_tac) >>
       (impl_tac >- simp[]) >>
       disch_then (mp_then Any
         (mp_tac o Q.INST [`n` |-> `type_memory_size ftv`] o SPEC_ALL) step)) >>
     simp_tac pure_ss [arithmeticTheory.ADD_COMM] >>
     disch_then irule >>
     simp[] >>
     `si.cs_next_var <= su.cs_next_var` by
       (qspec_then `ce` mp_tac ci_mono_unwrap_value >>
        disch_then (qspecl_then [`vv`, `sn`] mp_tac) >> simp[ci_mono_def] >> decide_tac) >>
     `local_ptrs_reserved ce su` by
       (irule local_ptrs_reserved_next_var >> qexists_tac `si` >> simp[]) >>
     `ci_mono su ss` by
       (qspec_then `ce` mp_tac ci_mono_compile_store_memory >>
        disch_then (qspecl_then [`op`, `Var (STRING #"%" (toString sm.cs_next_var))`,
          `fty`, `lowered_value_type ce e`, `su`] mp_tac) >> simp[]) >>
     simp[] >> rpt conj_tac
     >- (rpt strip_tac >> simp[loweringStateRelDefsTheory.not_fresh_at_def] >>
         qpat_x_assum `!x sz. ce.ce_return_buf = _ ==> _` drule >>
         simp[loweringStateRelDefsTheory.not_fresh_at_def])
     >- (rpt strip_tac >> simp[loweringStateRelDefsTheory.not_fresh_at_def] >>
         qpat_x_assum `!x sz. ce.ce_return_pc = _ ==> _` drule >>
         simp[loweringStateRelDefsTheory.not_fresh_at_def]) >>
     metis_tac[local_ptrs_reserved_imm_base]) >>
  `type_memory_bytes ce fty = type_memory_size ftv` by
    (irule bodyFullIntCallReturnLayoutTheory.expr_body_pre_mods_memory_bytes >>
     goal_assum (drule_at Any) >> simp[]) >>
  `allocas_from lo t` by
    (qpat_assum `ghost_inv_at _ lo d ce cx mid G1 tn1 t`
       (mp_tac o SIMP_RULE (srw_ss()) [ghost_inv_at_def]) >>
     POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (t,G1,tn1) [] (OK u,G2,tn2)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ (t',_,_) _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >>
     irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
     qexistsl_tac [`G'`, `t'`, `tn'`] >> conj_tac
     >- (qpat_assum `!D lo' explicit. allocas_from lo' t ==> _`
          (qspecl_then [`DF H`, `lo`, `gas_explicit_sites ctx shadow_ctx`] mp_tac) >> simp[]) >>
     irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
     qexistsl_tac [`G''`, `z`, `tn''`] >> simp[]) >>
  `gas_origin_ptr_path F (DF (storage_trace_horizon mid.storage_trace),lo,
      gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (t,G1,tn1) [] (OK u,G2,tn2)` by simp[] >>
  `ghost_sites_placed ctx G2 u` by
    (qpat_assum `gas_origin_ptr_path _ _ (t,G1,tn1) [] (OK u,G2,tn2)` (fn path =>
       qpat_assum `contract_inv mods exps ctx ce cx` (fn inv =>
         mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
           (Q.INST [`sa` |-> `sm`, `sb` |-> `ss`]
             bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment)) path) inv))) >>
     disch_then (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]) >>
     rpt conj_tac
     >~ [`EVERY _ (added_insts sm ss)`] >-
       (irule bodyFullMakeArrayStoreTheory.added_insts_add_unwrap_store_no_param >>
        qpat_assum `emit_op ADD _ sm = _` (irule_at Any) >>
        qpat_assum `unwrap_value ce vv sn = _` (irule_at Any) >>
        qpat_assum `compile_store_memory ce op _ fty _ su = ((),ss)` (irule_at Any)) >>
     FIRST [first_assum ACCEPT_TAC, metis_tac[compileEnvTheory.cs_extends_trans, fn_has_code_split]]) >>
  `!fn inst s. frag_reachable ctx func u fn inst s ==> dalloca_fmp_headroom inst s` by
    (qpat_assum `gas_origin_ptr_path F _ (t,G1,tn1) [] (OK u,G2,tn2)` (fn path =>
       qpat_assum `!bb. MEM bb func.fn_blocks ==> _` (fn no_phi =>
       qpat_assum `!fn inst s. frag_reachable ctx func t fn inst s ==> _` (fn safe =>
         ACCEPT_TAC (MATCH_MP bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom
           (LIST_CONJ [path,no_phi,safe])))))) >>
  `body_const_cells_agree mods cx env mid` by
    (irule body_const_cells_agree_expr >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >> simp[] >>
     disj1_tac >> drule_then ACCEPT_TAC expr_body_pre_mods_well_typed) >>
  `expr_sim_inv_mods mods ce cx env mid` by
    (irule bodySimStmtFactsTheory.expr_body_pre_eval_result_mods >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >>
     fs[expr_body_pre_mods_def]) >>
  qpat_assum `!tys tvs' es' si' sb' shadow_si' shadow_sb' s0' G0' tn0' cells' off' out'. _`
    (fn ih => qpat_assum `compile_struct_lit compile_expr ce (StructT nsid) fs (Var root) _ ss = _`
      (mp_then Any mp_tac ih)) >>
  disch_then (drule_at (Pat `OPT_MMAP _ _ = SOME _`)) >>
  disch_then (fn ih =>
    qpat_assum `type_memory_bytes ce fty = type_memory_size ftv` (fn layout =>
      qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> inv' H mid ss G2 tn2 u _ _`
        (mp_then (Pat `!H. valid_horizon _ _ H _ ==> inv' H _ _ _ _ _ _ _`)
          mp_tac (REWRITE_RULE [layout] ih)))) >>
  disch_then (qspecl_then [`shadow_ss`, `shadow_sb`] mp_tac) >>
  simp[expr_sim_full_code_def] >>
  `si.cs_next_var <= ss.cs_next_var` by
    (qspec_then `ce` mp_tac ci_mono_unwrap_value >>
     disch_then (qspecl_then [`vv`, `sn`] mp_tac) >>
     qspec_then `ce` mp_tac ci_mono_compile_store_memory >>
     disch_then (qspecl_then [`op`, `Var (STRING #"%" (toString sm.cs_next_var))`,
       `fty`, `lowered_value_type ce e`, `su`] mp_tac) >>
     simp[ci_mono_def] >> decide_tac) >>
  (impl_tac >- (simp[GSYM typeLayoutPropsTheory.type_memory_size_list_sum] >>
    rpt conj_tac
    >- metis_tac[]
    >- (qpat_assum `body_exprs_full_ok_mods _ _ _ (e::_)` mp_tac >>
        pure_rewrite_tac[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >> strip_tac >>
        qpat_x_assum `( ?s tv t s1 v t1. _) ==> body_exprs_full_ok_mods _ _ _ _` irule >>
        qpat_assum `eval_expr cx e (es with gas_obs := _) = (INL tv,mid)` (irule_at Any) >>
        goal_assum (drule_at Any))
    >- (irule local_ptrs_reserved_next_var >> qexists_tac `si` >> simp[])
    >- FIRST_ASSUM ACCEPT_TAC
    >- (rpt strip_tac >> simp[loweringStateRelDefsTheory.not_fresh_at_def] >>
        qpat_x_assum `!x sz. ce.ce_return_buf = _ ==> _` drule >>
        simp[loweringStateRelDefsTheory.not_fresh_at_def])
    >- (rpt strip_tac >> simp[loweringStateRelDefsTheory.not_fresh_at_def] >>
        qpat_x_assum `!x sz. ce.ce_return_pc = _ ==> _` drule >>
        simp[loweringStateRelDefsTheory.not_fresh_at_def])
    >- (`wb_frame ce es mid si s0 z` by
          (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
             (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
           (impl_tac >- gvs[storage_trace_domain_def]) >> strip_tac >>
           metis_tac[exprSimWordArgsTheory.expr_post_frame]) >>
        `si.cs_next_var <= su.cs_next_var` by
          (qspec_then `ce` mp_tac ci_mono_unwrap_value >>
           disch_then (qspecl_then [`vv`, `sn`] mp_tac) >>
           simp[ci_mono_def] >> decide_tac) >>
        `z.vs_alloca_next <= u.vs_alloca_next` by
          (qpat_assum `typed_copy_state_frame su _ _ z u`
             (mp_tac o SIMP_RULE (srw_ss()) [typedMemoryCopyTheory.typed_copy_state_frame_def]) >>
           disch_then (mp_tac o AP_TERM ``\s:venom_state. s.vs_alloca_next`` o cj 1) >> simp[]) >>
        irule return_buf_frame_frame >>
        qexistsl_tac [`ce`, `s0`, `si`] >> simp[] >>
        (qpat_assum `wb_frame ce es mid si s0 z`
              (mp_tac o SIMP_RULE (srw_ss()) [wb_frame_def]) >>
            qpat_assum `typed_copy_state_frame su _ _ z u`
              (mp_tac o SIMP_RULE (srw_ss()) [typedMemoryCopyTheory.typed_copy_state_frame_def]) >>
            simp[loweringStateRelDefsTheory.not_fresh_at_def] >> metis_tac[]))
    >- (qpat_assum `off + type_memory_size_list (ftv::rest_tvs) <= capacity` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[typeLayoutPropsTheory.type_memory_size_list_sum] >> decide_tac)
    >> qpat_assum `gas_admissible (eval_exprs cx (e::_)) _ es` mp_tac >>
       qpat_assum `!tail. eval_expr cx e _ = _` mp_tac >>
       qpat_assum `read_result cx tv mid = (INL v,mid)` mp_tac >>
       qpat_assum `mid.gas_obs = []` mp_tac >>
       POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
       irule (SRULE [gas_admissible_gas_obs] structlit_tail_admissible) >>
       qexistsl_tac [`e`, `es`, `gas_explicit marks s0.vs_gas_readings`, `v`] >>
       simp[bind_def] >> metis_tac[exprSimMemorySourceTheory.read_result_gas_obs])) >>
  strip_tac >>
  `value_has_type ftv v` by
    (`expr_body_pre_mods mods ce cx env e
        (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by fs[expr_body_pre_mods_def] >>
     drule_all_then strip_assume_tac (REWRITE_RULE [ETA_AX] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
     `env.type_defs = get_tenv cx` by
       (drule_then (ACCEPT_TAC o MATCH_MP vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv)
         expr_sim_inv_mods_env) >>
     qpat_x_assum `!w. INL v = INL w ==> value_runtime_typed _ _ _` (qspec_then `v` mp_tac) >>
     simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >> strip_tac >>
     drule_all (cj 1 vyperTypeArgFitsTheory.arg_type_fits_value_has_type) >> simp[]) >>
  qspec_then `inv'` mp_tac
    (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
             `e` |-> `e`, `s0` |-> `s0`, `tn0` |-> `tn0`,
             `tvs` |-> `rest_tvs`] structlit_fields_cons_continuation) >>
  (impl_tac >- simp[Abbr `inv'`]) >>
  disch_then (irule o PURE_REWRITE_RULE [LIST_REL_CONS1, ZIP]) >>
  simp[]
QED
Theorem structlit_allocated_fields_bundled_full[local]:
  !ctx func ce cx DF lo d es sa s0 G0 tn0 pure root w tvs inv'
    shadow_ctx shadow_func PG env st0 nsid fs tys sm sb shadow_sm shadow_sb
    out t G tn.
  inv' = (\H ee cs G tn s cells off.
    stmt_state_rel H ctx func ce cx ee s /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d ce cx ee G tn s /\
    wb_frame ce es ee sa s0 s /\ ghost_kept_at lo ce es sa G0 tn0 s0 G tn /\
    MAP FDOM es.scopes = MAP FDOM ee.scopes /\
    ~s.vs_halted /\ expr_sim_full_endpoint func cs s0 s /\
    not_fresh_at cs root /\ lookup_var root s = SOME (n2w (w2n w)) /\
    ptr_covers G tn root s (type_memory_size_list tvs) /\
    FLOOKUP s.vs_allocas sa.cs_next_id = SOME (w2n w,type_memory_size_list tvs) /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit(n2w (type_memory_size_list tvs))] [root])
      (fn_insts func) /\
    lo <= w2n w /\ w2n w+type_memory_size_list tvs < dimword(:256) /\
    sa.cs_next_id <= sa.cs_next_id /\ sa.cs_next_id < cs.cs_next_id /\
    sa.cs_next_var <= cs.cs_next_var /\ off <= type_memory_size_list tvs /\
    (!name p k. local_region ce ee.scopes s name p k ==>
      w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
    (!name p k. local_region ce es.scopes s0 name p k ==>
      w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
    (!old p k. FLOOKUP s0.vs_allocas old = SOME(p,k) /\ old < sa.cs_next_id ==>
      w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
    EVERY (\(tv,v,p,k). w2n w <= p /\ p+k <= w2n w+off) cells /\
    literal_prefix_ok cells tn s /\
    (pure ==> pure_frame ce func es sa s0 s)) /\
  compile_struct_lit compile_expr ce (StructT nsid) fs (Var root) 0 sm = (out,sb) /\
  compile_struct_lit compile_expr (gas_shadow_env T ce) (StructT nsid)
    (MAP (I ## gas_shadow_expr) fs) (Var root) 0 shadow_sm = (out,shadow_sb) /\
  expr_sim_full_code (ctx,shadow_ctx,func,shadow_func) (sm,sb,shadow_sm,shadow_sb) /\
  body_const_cells_agree mods cx env es /\
  (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\ body_exprs_full_ok_mods mods exps cx (MAP SND fs) /\
  (?Hbase. stmt_state_rel Hbase ctx func ce cx es s0) /\
  LIST_REL (\t (name,e). ALOOKUP
    (get_struct_fields ce.ce_struct_fields (nsid_to_string nsid)) name =
    SOME(t,type_memory_bytes ce t)) tys fs /\
  LIST_REL (\t e. arg_type_fits (expr_type e) t) tys (MAP SND fs) /\
  OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
  local_ptrs_reserved ce sm /\ local_ptrs_reserved ce sa /\
    (!fn inst s. frag_reachable ctx func t fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. dead_lo_ok H (DF H) lo ce cx) /\
  (!x sz. ce.ce_return_buf = SOME(PtrVar(Var x) sz) ==> not_fresh_at sm x) /\
  (!x sz. ce.ce_return_pc = SOME(PtrVar(Var x) sz) ==> not_fresh_at sm x) /\
  return_buf_frame d ce sm t /\
  (!e st. MEM e (MAP SND fs) /\ expr_sim_inv_mods mods ce cx env st ==>
    expr_body_pre_mods mods ce cx env e st) /\
  (pure ==> ~EXISTS expr_has_effect (MAP SND fs)) /\ expr_sim_inv_mods mods ce cx env es /\
  storage_trace_domain cx st0 es.storage_trace /\
  gas_admissible (eval_exprs cx (MAP SND fs))
    (\rr. case rr of INL vs => T | INR exc => expr_res_ok (INR exc)) es /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func ce cx es t /\
    storage_well_formed_on cx es (FST H) /\ ghost_inv_at (DF H) lo d ce cx es G tn t) /\
  ghost_sites_placed ctx G t /\
  wb_frame ce es es sa s0 t /\ pure_frame ce func es sa s0 t /\
  ghost_kept_at lo ce es sa G0 tn0 s0 G tn /\
  ~t.vs_halted /\ expr_sim_full_endpoint func sm s0 t /\
  not_fresh_at sm root /\ lookup_var root t = SOME w /\
  ptr_covers G tn root t (type_memory_size_list tvs) /\
  FLOOKUP t.vs_allocas sa.cs_next_id = SOME(w2n w,type_memory_size_list tvs) /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit(n2w (type_memory_size_list tvs))] [root])
    (fn_insts func) /\
  lo <= w2n w /\ w2n w+type_memory_size_list tvs < dimword(:256) /\
  sa.cs_next_id < sm.cs_next_id /\ sa.cs_next_var <= sm.cs_next_var /\
  (!name p k. local_region ce es.scopes t name p k ==>
    w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
  (!name p k. local_region ce es.scopes s0 name p k ==>
    w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
  (!old p k. FLOOKUP s0.vs_allocas old = SOME(p,k) /\ old < sa.cs_next_id ==>
    w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    ce.ce_modules cx st0 (eval_exprs cx (MAP SND fs)) (es,t,G,tn)
    (\H res ee G tnf z. ?vs added. res = INL vs /\ expr_sim_inv_mods mods ce cx env ee /\
      LIST_REL value_has_type tvs vs /\
      ghost_sites_placed ctx G z /\
      inv' H ee sb G tnf z ([]++added) (0+type_memory_size_list tvs) /\
      (!m. mem_agree_outside tnf.t_mem z.vs_memory m ==>
        fields_in_memory (ZIP(MAP FST fs,vs)) (ZIP(MAP FST fs,tvs)) (w2n w+0) m) /\
      ctor_immutable_kept lo (FLAT (MAP (expr_accesses ce.ce_modules) (MAP SND fs)))
        ce cx t tn z tnf)
    (\H res ee gt r. ?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r /\
      halt_exit H cx ee (INR exc : eval_result + exception) r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  rpt gen_tac >> strip_tac >>
  drule structlit_fields_bundled_full >> disch_then irule >>
  simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qexists `Hbase` >> simp[]) >>
  conj_tac >-
    (qpat_assum `pure ==> ~EXISTS expr_has_effect (MAP SND fs)` mp_tac >>
     simp[EXISTS_MEM, EVERY_MEM, combinTheory.o_THM]) >>
  conj_tac >-
    (qexistsl_tac [`nsid`, `out`, `shadow_func`, `shadow_sb`, `shadow_sm`, `sm`, `tys`] >>
     fs[arithmeticTheory.ADD_COMM] >>
     gen_tac >> disch_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `exps` >> simp[]) >>
  qexists `tops` >> simp[]
QED

Theorem structlit_endpoint_full_post[local]:
  !H ctx func ce cx v7 nsid kes tvs vs root ba w es sa sb s0 ee G tn s.
  v7 = StructT nsid /\ ba.buf_operand = Var root /\
  evaluate_type (get_tenv cx) v7 = SOME (StructTV (ZIP(MAP FST kes,tvs))) /\
  LENGTH kes = LENGTH tvs /\ LIST_REL value_has_type tvs vs /\
  type_memory_bytes ce v7 = type_memory_size_list tvs /\
  stmt_state_rel H ctx func ce cx ee s /\ storage_well_formed_on cx ee (FST H) /\
  wb_frame ce es ee sa s0 s /\
  (~expr_has_effect (StructLit v7 nsid kes) ==> pure_frame ce func es sa s0 s) /\
  lookup_var root s = SOME (w:bytes32) /\
  ptr_covers G tn root s (type_memory_size_list tvs) /\
  FLOOKUP s.vs_allocas sa.cs_next_id = SOME(w2n w,type_memory_size_list tvs) /\
  sa.cs_next_id < sb.cs_next_id /\
  (!name p k. local_region ce ee.scopes s name p k ==>
    w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    fields_in_memory (ZIP(MAP FST kes,vs)) (ZIP(MAP FST kes,tvs)) (w2n w) m) ==>
  vv_post H ctx func ce cx (StructLit v7 nsid kes) es sa sb s0 ee
    (Value(StructV(ZIP(MAP FST kes,vs))))
    (LocatedValue (expr_type(StructLit v7 nsid kes)) (base_ptr ba)) s /\
  vv_store_bound cx (expr_type(StructLit v7 nsid kes))
    (lowered_value_type ce (StructLit v7 nsid kes)) ee
    (Value(StructV(ZIP(MAP FST kes,vs))))
    (LocatedValue (expr_type(StructLit v7 nsid kes)) (base_ptr ba)) s /\
  ptr_vv_ok cx (expr_type(StructLit v7 nsid kes))
    (Value(StructV(ZIP(MAP FST kes,vs))))
    (LocatedValue (expr_type(StructLit v7 nsid kes)) (base_ptr ba)) ee G tn s /\
  ptr_buf_ok ce (StructLit v7 nsid kes) (base_ptr ba).ptr_operand G s
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `v7 = _` SUBST_ALL_TAC >>
  `LENGTH tvs = LENGTH vs` by metis_tac[LIST_REL_LENGTH] >>
  `type_memory_size (StructTV (ZIP(MAP FST kes,tvs))) = type_memory_size_list tvs` by
    simp[valueEncodingTheory.type_memory_size_def, struct_layout_size_zip] >>
  `value_has_type (StructTV (ZIP(MAP FST kes,tvs)))
    (StructV(ZIP(MAP FST kes,vs)))` by
    (simp[value_has_type_def] >>
     irule vyperTypeEvalCaseProofsTheory.struct_has_type_zip_same_names_stmt >> simp[]) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (StructTV (ZIP(MAP FST kes,tvs)))
      (StructV(ZIP(MAP FST kes,vs))) (w2n w) m` by
    simp[valueEncodingDefsTheory.val_in_memory_def] >>
  `val_in_memory (StructTV (ZIP(MAP FST kes,tvs)))
      (StructV(ZIP(MAP FST kes,vs))) (w2n w) s.vs_memory` by
    (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  `val_wf (StructTV (ZIP(MAP FST kes,tvs))) (StructV(ZIP(MAP FST kes,vs)))` by
    drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >>
  `val_footprint (StructTV (ZIP(MAP FST kes,tvs)))
      (StructV(ZIP(MAP FST kes,vs))) <= type_memory_size_list tvs` by
    metis_tac[exprSimPropsTheory.val_footprint_le] >>
  conj_tac
  >- (simp[vv_post_def, vv_holds_def, vv_at_def, post_value_type_def,
        contextTheory.base_ptr_def, expr_type_def, is_word_type_def,
        vyperStateTheory.read_result_def, vyperStateTheory.return_def, venomStateTheory.eval_operand_def] >>
      conj_tac
      >- (disj1_tac >> qexistsl_tac [`sa.cs_next_id`, `w2n w`, `type_memory_size_list tvs`] >>
          simp[] >> rpt strip_tac >>
          qpat_x_assum `!name p k. local_region ce ee.scopes s name p k ==> _`
            (drule_then mp_tac) >> decide_tac) >>
      fs[wb_frame_def] >> metis_tac[]) >>
  `w2n w + type_memory_size_list tvs <= s.vs_alloca_next` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ _ _`
       (mp_tac o SIMP_RULE (srw_ss()) [stmt_state_rel_def, venomMemDefsTheory.alloca_inv_def,
         venomMemDefsTheory.alloca_next_valid_def]) >> metis_tac[]) >>
  conj_tac
  >- (simp[exprSimMemDefsTheory.vv_store_bound_def, contextTheory.base_ptr_def, expr_type_def,
        exprLoweringTheory.lowered_value_type_def, vyperStateTheory.read_result_def, vyperStateTheory.return_def,
        venomStateTheory.eval_operand_def, exprSimPropsTheory.val_store_size_def] >>
      rpt gen_tac >> strip_tac >> gvs[]) >>
  simp[ptr_vv_ok_def, ptr_mem_ok_def, ptr_buf_ok_def,
    contextTheory.base_ptr_def, expr_type_def, exprLoweringTheory.lowered_value_type_def,
    vyperStateTheory.read_result_def, vyperStateTheory.return_def,
    venomStateTheory.eval_operand_def] >>
  gvs[ptr_covers_def, exprSimPropsTheory.val_store_size_def]
QED

Theorem structlit_argument_accesses[local]:
  MEM acc (FLAT (MAP (expr_accesses mods) (MAP SND fs))) ==>
  MEM acc (expr_accesses mods (StructLit a nsid fs))
Proof
  `accesses_named_exprs fs = FLAT (MAP accesses_expr (MAP SND fs))` by
    (Induct_on `fs` >> simp[pairTheory.FORALL_PROD,vyperSubscriptOverlapTheory.accesses_expr_def]) >>
  simp[MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `MEM acc (expr_accesses mods _)` mp_tac >>
  simp[NoAsms,vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.reached_functions_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,
       vyperTypeCallGraphTheory.int_calls_expr_def] >>
  qpat_assum `accesses_named_exprs fs = _` (rewrite_tac o single) >>
  simp[GSYM vyperTypeEvalProofsTheory.int_calls_exprs_MAP_SND,
       vyperReadOnlyEvalTheory.int_calls_exprs_FLAT_MAP,
       MEM_nub,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Theorem structlit_vv_sim_full[local]:
  !cx v7 src_id_opt id kes DF lo d PG tops ctx shadow_ctx func shadow_func
     cenv env ty es.
    body_exprs_full_ok_mods mods exps cx (MAP SND kes) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (StructLit v7 (src_id_opt,id) kes) es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (StructLit v7 (src_id_opt,id) kes) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac struct_fields_layout_mods >> gvs[] >>
  simp[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `n = type_memory_size_list tvs` >>
  `expr_sim_full_code (ctx,shadow_ctx,func,shadow_func)
    (sa,sb,shadow_sa,shadow_sb)` by simp[expr_sim_full_code_def] >>
  drule_all_then strip_assume_tac struct_literal_paired_compile >>
  rename1 `compile_alloc_buffer n sa = (ba,sm)` >>
  `fn_has_code sa sm func /\ sm.cs_next_var <= sb.cs_next_var /\
   sm.cs_next_id <= sb.cs_next_id` by fs[expr_sim_full_code_def, ci_mono_def] >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[evaluate_storage_trace_frame] >> strip_tac >>
  `?(Hbase:(bool # bytes32 # type_value) list # num list).
     stmt_state_rel Hbase ctx func cenv cx es s0` by
    (qexists `storage_trace_horizon es.storage_trace` >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     fs[storage_trace_domain_def]) >>
  `n < dimword(:256)` by simp[] >>
  drule_all structlit_alloc_init_full_kept >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`] strip_assume_tac) >>
  `ghost_sites_placed ctx G t` by
    (qpat_assum `ghost_sites_placed ctx G0 s0 ==> _` (drule_then ACCEPT_TAC)) >>
  rename1 `ba.buf_operand = Var root` >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists `sa` >> simp[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    (fs[loweringStateRelDefsTheory.not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `return_buf_frame d cenv sm t` by
    (irule return_buf_frame_frame >> qexistsl_tac [`cenv`, `s0`, `sa`] >>
     simp[] >> metis_tac[]) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC bodyFullIfExpReachTheory.body_inv_no_phi_mods) >>
  `!fn inst s. frag_reachable ctx func t fn inst s ==> dalloca_fmp_headroom inst s` by
    (qpat_assum `!D. gas_origin_ptr_path F _ _ [] (OK t,G,tn)`
       (qspec_then `DF (storage_trace_horizon es.storage_trace)` assume_tac) >>
     rpt strip_tac >>
     drule_all_then ACCEPT_TAC bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
  `!e st. MEM e (MAP SND kes) /\ expr_sim_inv_mods mods cenv cx env st ==>
    expr_body_pre_mods mods cenv cx env e st` by
    (rpt strip_tac >> irule struct_field_pre_mods >> simp[] >>
     qexistsl_tac [`StructT (src_id_opt,id)`, `es`, `kes`, `(src_id_opt,id)`] >> simp[]) >>
  `gas_admissible (eval_exprs cx (MAP SND kes))
    (\rr. case rr of INL vs => T | INR exc => expr_res_ok (INR exc)) es` by
    (drule_then ACCEPT_TAC structlit_list_admissible) >>
  unabbrev_all_tac >>
  qabbrev_tac `inv' = (\H ee cs Gh th s cells off.
    stmt_state_rel H ctx func cenv cx ee s /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee Gh th s /\
    wb_frame cenv es ee sa s0 s /\ ghost_kept_at lo cenv es sa G0 tn0 s0 Gh th /\
    MAP FDOM es.scopes = MAP FDOM ee.scopes /\
    ~s.vs_halted /\ expr_sim_full_endpoint func cs s0 s /\
    not_fresh_at cs root /\ lookup_var root s = SOME (n2w (w2n w)) /\
    ptr_covers Gh th root s (type_memory_size_list tvs) /\
    FLOOKUP s.vs_allocas sa.cs_next_id = SOME (w2n w,type_memory_size_list tvs) /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit(n2w (type_memory_size_list tvs))] [root])
      (fn_insts func) /\
    lo <= w2n w /\ w2n w+type_memory_size_list tvs < dimword(:256) /\
    sa.cs_next_id <= sa.cs_next_id /\ sa.cs_next_id < cs.cs_next_id /\
    sa.cs_next_var <= cs.cs_next_var /\ off <= type_memory_size_list tvs /\
    (!name p k. local_region cenv ee.scopes s name p k ==>
      w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
    (!name p k. local_region cenv es.scopes s0 name p k ==>
      w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
    (!old p k. FLOOKUP s0.vs_allocas old = SOME (p,k) /\ old < sa.cs_next_id ==>
      w2n w+type_memory_size_list tvs <= p \/ p+k <= w2n w) /\
    EVERY (\(tv,v,p,k). w2n w <= p /\ p+k <= w2n w+off) cells /\
    literal_prefix_ok cells th s /\
    (~expr_has_effect (StructLit (StructT (src_id_opt,id)) (src_id_opt,id) kes) ==>
      pure_frame cenv func es sa s0 s))` >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (eval_exprs cx (MAP SND kes)) (es,t,G,tn)
    (\H res ee Gh th z. ?vs added. res = INL vs /\ expr_sim_inv_mods mods cenv cx env ee /\
      LIST_REL value_has_type tvs vs /\ ghost_sites_placed ctx Gh z /\
      inv' H ee sb Gh th z added (type_memory_size_list tvs) /\
      (!m. mem_agree_outside th.t_mem z.vs_memory m ==>
         fields_in_memory (ZIP (MAP FST kes,vs)) (ZIP (MAP FST kes,tvs)) (w2n w) m) /\
      ctor_immutable_kept lo (FLAT (MAP (expr_accesses cenv.ce_modules) (MAP SND kes)))
        cenv cx t tn z th)
    (\H res ee gt r. ?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r /\
      halt_exit H cx ee (INR exc : eval_result + exception) r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))` by
    (irule (PURE_REWRITE_RULE [APPEND, arithmeticTheory.ADD_CLAUSES, wordsTheory.n2w_w2n]
       (INST_TYPE [alpha |-> ``:256``] structlit_allocated_fields_bundled_full)) >>
     `expr_sim_inv_mods mods cenv cx env es` by
       (drule_then ACCEPT_TAC expr_body_pre_mods_inv) >>
     qpat_x_assum `type_memory_size_list tvs = SUM _` kall_tac >>
     asm_rewrite_tac[AND_CLAUSES] >>
     conj_tac >- (qexists `exps` >> simp[]) >>
     conj_tac >- (qexists `tops` >> simp[]) >>
     qexistsl_tac [`G0`, `d`, `(src_id_opt,id)`, `Var root`,
       `~expr_has_effect (StructLit (StructT (src_id_opt,id)) (src_id_opt,id) kes)`,
       `root`, `s0`, `sa`, `shadow_func`, `shadow_sb`, `m'`, `sm`, `tn0`,
       `MAP (FST o SND) (get_struct_fields cenv.ce_struct_fields
                         (nsid_to_string (src_id_opt,id)))`] >>
     qpat_assum `ba.buf_operand = Var root` (fn eq =>
       qpat_assum `compile_struct_lit compile_expr cenv _ kes ba.buf_operand 0 sm = _`
         (assume_tac o PURE_REWRITE_RULE [eq]) >>
       qpat_assum `compile_struct_lit compile_expr (gas_shadow_env T cenv) _ _ ba.buf_operand 0 m' = _`
         (assume_tac o PURE_REWRITE_RULE [eq])) >>
     qpat_assum `Abbrev (inv' = _)`
       (fn eq => pure_rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] eq,
          wordsTheory.n2w_w2n, REFL_CLAUSE, AND_CLAUSES]) >>
     asm_rewrite_tac[AND_CLAUSES] >>
     simp[expr_sim_full_endpoint_def, EVERY_MAP, combinTheory.o_DEF] >>
     qexists `Hbase` >> simp[]) >>
  drule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`)
    (Q.INST [`retaint` |-> `F`] gas_outcome_full_mods_zero_prefix) >>
  disch_then (mp_tac o Q.INST [`s0` |-> `s0`, `G0` |-> `G0`, `tn0` |-> `tn0`] o SPEC_ALL) >>
  (impl_tac >- (gen_tac >> first_x_assum (qspec_then `DF H` ACCEPT_TAC))) >>
  strip_tac >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ (es,t,G,tn) _ _` kall_tac >>
  drule_then assume_tac (Q.INST
    [`ann` |-> `StructT (src_id_opt,id)`, `nsid` |-> `(src_id_opt,id)`]
    gas_outcome_full_mods_struct_lit) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ (eval_exprs _ _) _ _ _` kall_tac >>
  qpat_x_assum `!sid name. gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (qspecl_then [`src_id_opt`, `id`] assume_tac) >>
  drule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`)
    (Q.INST [`retaint` |-> `F`] gas_outcome_full_mods_post_mono) >>
  disch_then irule >>
  reverse conj_tac >- (rpt gen_tac >> simp[] >> strip_tac >> gvs[]) >>
  rpt gen_tac >> simp[] >> strip_tac >> gvs[Abbr `inv'`, expr_sim_full_endpoint_def] >>
  rename1 `wb_frame cenv es ee sa s0 z` >>
  rename1 `ghost_inv_at (DF H) lo d cenv cx ee Gz tz z` >>
  `LENGTH kes = LENGTH tvs` by
    (qpat_assum `LIST_REL (\t (name,e). _) _ kes`
       (mp_tac o MATCH_MP LIST_REL_LENGTH) >>
     drule vyperTypeABITheory.OPT_MMAP_LENGTH >> simp[]) >>
  `type_memory_bytes cenv (StructT (src_id_opt,id)) = type_memory_size_list tvs` by
    simp[compileEnvTheory.type_memory_bytes_def] >>
  drule_at (Pat `wb_frame _ _ _ _ _ _`)
    (SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:256``] structlit_endpoint_full_post)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = _`)) >>
  disch_then (drule_at (Pat `lookup_var _ _ = _`)) >>
  disch_then (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `_.buf_operand = Var _`)) >>
  simp[] >>
  disch_then (qspecl_then [`vs`, `sb`, `Gz`, `tz`] mp_tac) >>
  (impl_tac >- (simp[] >>
    qpat_assum `!name p k. local_region cenv ee.scopes z name p k ==> _` mp_tac >>
    simp[NoAsms, arithmeticTheory.ADD_COMM])) >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp z` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx ee z`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  simp[contextTheory.base_ptr_def, contextTheory.vv_location_def] >>
  simp[vv_own_def, post_value_type_def, expr_type_def,
    contextTheory.base_ptr_def, read_result_def, return_def,
    venomStateTheory.eval_operand_def] >>
  rpt strip_tac >> gvs[]
  >~ [`ctor_immutable_kept lo (expr_accesses cenv.ce_modules _) cenv cx s0 tn0 z tz`]
  >- (irule ctor_immutable_kept_accesses_mono >>
      qexists_tac `FLAT (MAP (expr_accesses cenv.ce_modules) (MAP SND kes))` >> reverse conj_tac
      >- (qpat_assum `ctor_immutable_kept lo [] cenv cx s0 tn0 t tn` (fn alloc =>
            qpat_assum `ctor_immutable_kept lo (FLAT _) cenv cx t tn z tz`
              (mp_tac o MATCH_MP ctor_immutable_kept_append o CONJ alloc)) >> simp[]) >>
      simp[structlit_argument_accesses]) >>
  disj1_tac >> disj1_tac >>
  qexistsl_tac [`sa.cs_next_id`, `w2n w`, `type_memory_size_list tvs`] >>
  simp[] >> conj_tac
  >- simp[val_footprint_def, valueEncodingTheory.type_memory_size_def, struct_layout_size_zip] >>
  rpt strip_tac >>
  qpat_x_assum `!name p k. local_region cenv ee.scopes z name p k ==> _`
    (drule_then mp_tac) >> decide_tac
QED

Theorem structlit_expr_full_ok:
  !cx v7 src_id_opt id kes.
    (!ks. ks = MAP FST kes ==> body_exprs_full_ok_mods mods exps cx (MAP SND kes)) ==>
    body_expr_full_ok_mods mods exps cx (StructLit v7 (src_id_opt,id) kes)
Proof
  rpt gen_tac >> disch_tac >>
  `body_exprs_full_ok_mods mods exps cx (MAP SND kes)` by
    (first_x_assum (qspec_then `MAP FST kes` mp_tac) >> simp[]) >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  rpt gen_tac >> strip_tac >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >> gvs[] >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
       cenv cx ty (StructLit v7 (src_id_opt,id) kes) es` by
    (irule structlit_vv_sim_full >>
     qexistsl [`env`, `exps`, `mods`, `tops`] >> simp[]) >>
  reverse conj_tac
  >- (irule (iffRL bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide) >>
      conj_tac
      >- (qexistsl [`mods`, `cenv.ce_module`, `tops`] >> fs[bodyInvSplitTheory.contract_inv_def]) >>
      first_assum ACCEPT_TAC) >>
  drule_then (strip_assume_tac o MATCH_MP structFieldsPropsTheory.struct_literal_decl_types)
    exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  gvs[] >> irule bodyFullStructLitReadTheory.structlit_value_read_full >> simp[]
QED
