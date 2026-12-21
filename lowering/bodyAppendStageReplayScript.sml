Theory bodyAppendStageReplay
Ancestors
  bodyAppendStageRead bodyAppendStageStore bodyGhostSiteFragment
  exprSimProps exprLoweringProps exprPtrUnwrapMarked exprSimUnwrap
  immutableDeployAssignRanges exprSimPtrLiteralBuffer exprSimIfExpCompat
  bodyMemoryDefs stmtSimDefs bodyFullMemoryFrames stateRelProj
  allocaSiteResource typedMemoryCopy compileEnv loweringPosts loweringStateRelDefs
  bodyPtrDefs loweringShapeDefs ctorCallFreeValues loweringParamPrefix
  freshWrites finite_map list vyperStorageFootprint vyperTypeSystem vyperState
  valueEncodingDefs exprLowering context[qualified,ignore_grammar]
  fragGasOriginPtr[qualified,ignore_grammar] fragExec[qualified,ignore_grammar]
  venomState[qualified,ignore_grammar] venomMemDefs[qualified,ignore_grammar]
  ptrDiscipline[qualified,ignore_grammar] words[qualified,ignore_grammar]

(* The source of the replay store belongs to an allocation at or after
   the unwrap cut. The stage site's instruction ID is before that cut. *)
Theorem append_replay_source_separation[local]:
  alloca_inv s /\
  vv_own cenv cx sty sc su ee (Value v)
    (LocatedValue sty (mk_ptr (Var xs) LocMemory)) s /\
  evaluate_type (get_tenv cx) sty = SOME tv /\
  ~is_bytestring_type sty /\ 0 < type_memory_size tv /\
  lookup_var xs s = SOME sw /\ ra.cs_next_id < sc.cs_next_id /\
  FLOOKUP s.vs_allocas ra.cs_next_id = SOME (b,n) /\ 0 < n ==>
  w2n sw + type_memory_size tv <= b \/ b+n <= w2n sw
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `val_footprint tv v = type_memory_size tv` by
    metis_tac[nonbytes_evaluated_val_footprint] >>
  qpat_x_assum `vv_own _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[vv_own_def,vyperStateTheory.read_result_def,vyperStateTheory.return_def,
       contextTheory.mk_ptr_def,venomStateTheory.eval_operand_def] >> strip_tac >>
  `aid <> ra.cs_next_id` by decide_tac >>
  drule_all alloca_site_registered_disjoint >>
  simp[venomMemDefsTheory.regions_disjoint_def] >> decide_tac
QED

Theorem append_stage_old_site_separation[local]:
  alloca_inv u /\ allocas_from lo u /\
  FLOOKUP u.vs_allocas ra.cs_next_id = SOME (b,n) /\ 0 < n /\
  (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP u.vs_allocas aid = SOME ent) ==>
  lo <= b /\
  (!aid off sz. aid < ra.cs_next_id /\ 0 < sz /\ FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
     off+sz <= b \/ b+n <= off)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- metis_tac[ptrDisciplineTheory.allocas_from_def] >>
  rpt strip_tac >> `aid <> ra.cs_next_id` by decide_tac >>
  `FLOOKUP u.vs_allocas aid = SOME (off,sz)` by metis_tac[] >>
  drule_all alloca_site_registered_disjoint >>
  simp[venomMemDefsTheory.regions_disjoint_def] >> decide_tac
QED

Theorem append_stage_live_local_disjoint[local]:
  stmt_state_rel H ctx func cenv cx ee u /\ fn_inst_ids_distinct func /\
  compile_alloc_buffer n ra = (buf,sc) /\ fn_has_code ra sc func /\
  local_ptrs_reserved cenv ra /\
  FLOOKUP u.vs_allocas ra.cs_next_id = SOME (b,n) /\
  local_region cenv ee.scopes u name a len ==>
  regions_disjoint b n a len
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all exprSimAllocTheory.buffer_alloc_code >> strip_tac >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `not_local_ptr cenv ee.scopes (STRING #"%" (toString ra.cs_next_var))` by
    (simp[not_local_ptr_def] >> rpt strip_tac >>
     `not_fresh_at ra (STRING #"%" (toString ra.cs_next_var))` by
       metis_tac[local_ptrs_reserved_def] >> fs[not_fresh_at_def]) >>
  rpt strip_tac >> irule localPtrsPropsTheory.local_ptrs_rel_alloca_disjoint >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  goal_assum (drule_at (Pat `local_region _ _ _ _ _ _`)) >>
  qexistsl_tac [`func`, `mk_inst ra.cs_next_id ALLOCA [Lit (n2w n)]
     [STRING #"%" (toString ra.cs_next_var)]`] >>
  simp[venomInstTheory.mk_inst_def]
QED

(* The store's exterior is relative to the post-read state, not to the
   receiver cut. Compose it only on the protected windows. *)
Theorem append_replay_protected_frames[local]:
  stmt_state_rel H ctx func cenv cx ee s /\ local_ptrs_reserved cenv ra /\
  wb_frame cenv ee ee ra s u /\ ghost_kept_at lo cenv ee ra G tn s Gu tu /\
  (!x. not_fresh_at ra x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gfin x = FLOOKUP G x /\ op_taint tt (Var x) = op_taint tn (Var x)) /\
  typed_copy_state_frame su b n u t /\
  (!i. ~(b <= i /\ i < b+n) ==> (i IN tt.t_mem <=> i IN tu.t_mem)) /\
  (!name a len. local_region cenv ee.scopes s name a len ==> regions_disjoint b n a len) /\
  (!aid off sz. aid < ra.cs_next_id /\ 0 < sz /\ FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
    off+sz <= b \/ b+n <= off) /\
  lo <= b /\
  (!off len. off+len <= lo ==> mem_bytes_at off len u.vs_memory = mem_bytes_at off len s.vs_memory) /\
  (!i. i < lo /\ i IN tu.t_mem ==> i IN tn.t_mem) ==>
  alloca_frame cenv ee ra s cenv ee t /\
  ghost_kept_at lo cenv ee ra G tn s Gfin tt /\
  (!off len. off+len <= lo ==> mem_bytes_at off len t.vs_memory = mem_bytes_at off len s.vs_memory) /\
  (!i. i < lo /\ i IN tt.t_mem ==> i IN tn.t_mem) /\
  ctor_immutable_kept lo [] cenv cx s tn t tt
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  `!off len. off+len <= lo ==> mem_bytes_at off len t.vs_memory = mem_bytes_at off len s.vs_memory` by
    (rpt strip_tac >> `off+len <= b` by decide_tac >> metis_tac[]) >>
  `!i. i < lo /\ i IN tt.t_mem ==> i IN tn.t_mem` by
    (rpt strip_tac >> `~(b <= i /\ i < b+n)` by decide_tac >> metis_tac[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- suspend "old_memory"
  >- suspend "old_ghost"
  >- (irule ctor_immutable_kept_from_frame >> simp[] >> metis_tac[])
QED

Resume append_replay_protected_frames[old_memory]:
  irule stmtSimDefsTheory.alloca_frame_of_mem_frame >> simp[] >>
  reverse conj_tac >- (qexistsl_tac [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
  qpat_x_assum `wb_frame _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [wb_frame_def]) >>
  rpt strip_tac >> Cases_on `sz = 0` >- simp[mem_bytes_at_def] >>
  metis_tac[arithmeticTheory.NOT_ZERO_LT_ZERO]
QED

Resume append_replay_protected_frames[old_ghost]:
  qpat_x_assum `ghost_kept_at _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
  simp[ghost_kept_at_def] >> conj_tac
  >- (rpt strip_tac >> `0 < sz` by decide_tac >>
      `off+sz <= b \/ b+n <= off` by metis_tac[] >>
      `~(b <= i /\ i < b+n)` by decide_tac >> metis_tac[]) >>
  rpt strip_tac >>
  `b+n <= b' \/ b'+sz <= b` by metis_tac[regions_disjoint_def] >>
  `~(b <= i /\ i < b+n)` by decide_tac >> metis_tac[]
QED

Finalise append_replay_protected_frames[local]

(* A storage, transient or code reference is read from its saved location
   after allocation; the resulting operand (not the earlier read buffer)
   supplies the typed store's source. *)
Theorem append_aggregate_stage_nonmemory_ready[local]:
  compile_expr cenv elem e sa = (LocatedValue ann p,sv) /\ p.ptr_location <> LocMemory /\
  compile_alloc_buffer n sr = (buf,sc) /\
  unwrap_value cenv (LocatedValue ann p) sc = (arg,su) /\
  compile_store_memory cenv arg buf.buf_operand elem (lowered_value_type cenv e) su = ((),sd) /\
  ci_mono sa sv /\ ci_mono sv sr /\
  fn_has_code sr sc func /\ fn_has_code sc su func /\ fn_has_code su sd func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\ alloca_history func s /\ ghost_sites_placed ctx G s /\
  ~s.vs_halted /\ s.vs_current_bb = sr.cs_current_bb /\ s.vs_inst_idx = LENGTH sr.cs_current_insts /\
  s0.vs_alloca_next <= s.vs_alloca_next /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    vv_post H ctx func cenv cx e es sa sv s0 ee tv (LocatedValue ann p) s /\
    ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
    type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
    type_memory_size rt < 2**64) /\
  read_result cx tv ee = (INL v,ee) /\
  ptr_vv_ok cx (post_value_type cenv e) tv (LocatedValue ann p) ee G tn s /\
  (cenv.ce_is_ctor /\ p.ptr_location = LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand p.ptr_operand s = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                       val_in_memory rt v (w2n w) mem)) /\
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  type_widens_to env.type_defs (expr_type e) elem /\ ~is_word_type elem /\
  evaluate_type (get_tenv cx) elem = SOME dtv /\ type_memory_size dtv = n /\
  type_memory_bytes cenv elem = n /\ 0 < n /\ n + 64 < dimword (:256) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) ==>
  ?t root b Gf tf.
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee t /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sd.cs_current_bb /\ t.vs_inst_idx = LENGTH sd.cs_current_insts /\
    buf.buf_operand = Var root /\ not_fresh_at sd root /\
    lookup_var root t = SOME (n2w b) /\ ptr_covers Gf tf root t n /\ op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas sr.cs_next_id = SOME (b,n) /\ lo <= b /\
    b+n < dimword (:256) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv ee.scopes t name a len ==> regions_disjoint b n a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory dtv v b mem) /\
    value_has_type dtv v /\ val_wf dtv v /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP t.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sr x ==> not_fresh_at sd x /\ lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    s.vs_alloca_next <= t.vs_alloca_next /\ alloca_history func t /\
    alloca_frame cenv ee sr s cenv ee t /\ ghost_kept_at lo cenv ee sr G tn s Gf tf /\
    ctor_immutable_kept lo [] cenv cx s tn t tf
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_word_type (expr_type e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  drule_all (SRULE [SF ETA_ss] bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_mods) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`rty`,`phys`] strip_assume_tac))) >>
  `n < dimword (:256)` by decide_tac >>
  drule_all append_alloc_read_nonmemory >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choosel_then [`u`,`Gu`,`tu`,`root`,`w`] (map_every assume_tac o CONJUNCTS))) >>
  qabbrev_tac `hz = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 hz ee.storage_trace` by fs[Abbr `hz`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `hz` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  `0 < type_memory_size dtv` by simp[] >>
  `~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e arg Gu u` by simp[] >>
  drule_all (SRULE [SF ETA_ss] append_aggregate_input_at_read) >>
  disch_then (qx_choosel_then [`tv_src`,`xs`,`sw`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `arg = Var xs` SUBST_ALL_TAC >>
  suspend "store_setup"
QED

Resume append_aggregate_stage_nonmemory_ready[store_setup]:
  `stmt_state_rel hz ctx func cenv cx ee s` by
    (qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ s /\ _`
       (qspec_then `hz` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [vv_post_def] o CONJUNCT1)) >>
  `stmt_state_rel hz ctx func cenv cx ee u` by fs[expr_post_def] >>
  `alloca_inv u` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `allocas_from lo u /\ lo <= u.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  `ci_mono sr sc /\ ci_mono sc su /\ ci_mono su sd` by
    metis_tac[ci_mono_compile_alloc_buffer,ci_mono_unwrap_value,
      ci_mono_compile_store_memory,pairTheory.SND] >>
  `ci_mono sa sr /\ ci_mono sa su /\ ci_mono sr su /\ ci_mono sr sd` by metis_tac[ci_mono_trans] >>
  `local_ptrs_reserved cenv sr /\ local_ptrs_reserved cenv su` by
    metis_tac[local_ptrs_reserved_next_var,ci_mono_def] >>
  `(!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at su x) /\
   (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at su x)` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `lookup_var root u = SOME (n2w (w2n (w:bytes32)))` by
    fs[venomStateTheory.eval_operand_def] >>
  `!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP u.vs_allocas aid = SOME ent` by
    fs[wb_frame_def] >>
  drule_all append_stage_old_site_separation >> strip_tac >>
  `!name a len. local_region cenv ee.scopes u name a len ==> regions_disjoint (w2n w) n a len` by
    (rpt strip_tac >> irule (INST_TYPE [alpha |-> ``:256``] append_stage_live_local_disjoint) >>
     goal_assum (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ u`)) >>
     goal_assum (drule_at (Pat `compile_alloc_buffer _ _ = _`)) >>
     goal_assum (drule_at (Pat `local_region _ _ _ _ _ _`)) >> simp[]) >>
  SUBGOAL_THEN
    ``~is_bytestring_type (lowered_value_type cenv e) ==>
      w2n (sw:bytes32) + type_memory_size tv_src <= w2n (w:bytes32) \/ w2n w+n <= w2n sw``
    ASSUME_TAC >-
    (strip_tac >>
     `post_value_type cenv e = lowered_value_type cenv e` by metis_tac[] >>
     `~is_bytestring_type (post_value_type cenv e) /\
      evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME tv_src` by metis_tac[] >>
     drule_all append_replay_source_separation >> simp[]) >>
  suspend "store"
QED

Resume append_aggregate_stage_nonmemory_ready[store]:
  `!name entry p sz word.
    lookup_scopes name ee.scopes = SOME entry /\
    FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) sz) /\ lookup_var p u = SOME word ==>
    val_wf entry.type entry.value /\
    (!i. w2n word <= i /\ i < w2n word + val_footprint entry.type entry.value ==>
      ~(w2n w <= i /\ i < w2n w+n))` by
      (mp_tac (Q.INST [`s` |-> `u`,`es` |-> `ee`,`H` |-> `hz`,`b` |-> `w2n (w:bytes32)`]
         (SPEC_ALL (INST_TYPE [alpha |-> ``:256``]
           exprSimPtrLiteralBufferTheory.literal_ptr_local_footprint_exterior))) >>
       asm_rewrite_tac[] >> simp[]) >>
  mp_tac (Q.INST [`ra` |-> `sr`, `alloc_out` |-> `sc`, `sm` |-> `su`, `sb` |-> `sd`,
    `b` |-> `w2n (w:bytes32)`, `G1` |-> `Gu`, `tn1` |-> `tu`, `es` |-> `ee`,
    `sw` |-> `sw:bytes32`, `sty` |-> `lowered_value_type cenv e`, `dty` |-> `elem`,
    `tv` |-> `tv_src`] (SPEC_ALL (INST_TYPE [alpha |-> ``:256``]
      append_preallocated_stage_store_ready))) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `!x. not_fresh_at sr x ==> not_fresh_at sd x /\ lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> `not_fresh_at su x` by
       metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
     qpat_assum `!x. not_fresh_at su x ==> not_fresh_at sd x /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >>
     qpat_assum `!x. not_fresh_at sr x ==> lookup_var x u = _ /\ _`
       (qspec_then `x` (drule_then strip_assume_tac)) >> simp[]) >>
  `!name a len. local_region cenv ee.scopes s name a len ==> regions_disjoint (w2n w) n a len` by
    (rpt gen_tac >> REWRITE_TAC[local_region_def] >> strip_tac >>
     `not_fresh_at sr p'` by metis_tac[local_ptrs_reserved_def] >>
     first_x_assum (qspecl_then [`name`,`a`,`len`] irule) >>
     simp[local_region_def] >> metis_tac[]) >>
  suspend "store_post"
QED

Resume append_aggregate_stage_nonmemory_ready[store_post]:
  `!x. not_fresh_at sr x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by metis_tac[] >>
  mp_tac (Q.INST [`H` |-> `hz`,`ra` |-> `sr`,`Gfin` |-> `Gf`,`tt` |-> `tf`,
    `b` |-> `w2n (w:bytes32)`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:256``,beta |-> ``:num # num``]
      append_replay_protected_frames))) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> (rpt strip_tac >> metis_tac[]))) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qexistsl_tac [`t`,`root`,`w2n (w:bytes32)`,`Gf`,`tf`] >>
  conj_tac >-
    (rpt strip_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
     qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]) >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> gas_origin_ptr_path F _ (s,G,tn) _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2
       (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [expr_post_def]) assume_tac)) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC))) >>
  `s.vs_alloca_next <= t.vs_alloca_next` by simp[] >>
  `!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP t.vs_allocas aid = SOME ent` by metis_tac[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[] >>
  first_assum ACCEPT_TAC
QED

Finalise append_aggregate_stage_nonmemory_ready[local]

Theorem append_aggregate_unwrap_identity[local]:
  vv_location vv = NONE \/ (vv_location vv = SOME LocMemory /\
    !ann p. vv = LocatedValue ann p ==> ~is_word_type ann) ==>
  unwrap_value cenv vv st = (vv_operand vv,st)
Proof
  Cases_on `vv` >>
  simp[contextTheory.vv_location_def,contextTheory.vv_operand_def,
    unwrap_value_def,comp_return_def]
QED

(* The memory-backed cases run the original adjacent allocation/store. *)
Theorem append_aggregate_stage_identity_ready[local]:
  compile_alloc_buffer n sr = (buf,sc) /\
  compile_store_memory cenv (Var xs) buf.buf_operand elem sty sc = ((),sd) /\
  fn_has_code sr sc func /\ fn_has_code sc sd func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sr /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sr x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sr x) /\
  alloca_history func s /\ ~s.vs_halted /\
  s.vs_current_bb = sr.cs_current_bb /\ s.vs_inst_idx = LENGTH sr.cs_current_insts /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee s /\ storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  evaluate_type (get_tenv cx) elem = SOME dtv /\ type_memory_size dtv = n /\
  type_memory_bytes cenv elem = n /\ ~is_word_type elem /\ n + 64 < dimword (:256) /\
  type_widens_to (get_tenv cx) sty elem /\
  evaluate_type (get_tenv cx) sty = SOME tv /\
  ~is_word_type sty /\ type_memory_bytes cenv sty = type_memory_size tv /\ 0 < type_memory_size tv /\
  value_has_type tv v /\ value_has_type dtv v /\ val_wf tv v /\ val_wf dtv v /\
  expr_val_at cenv cx sty start sr ee v (Var xs) s /\
  not_fresh_at sr xs /\ lookup_var xs s = SOME sw /\ ptr_covers G tn xs s (type_memory_size tv) /\
  w2n sw + val_store_size tv v < dimword (:256) /\
  w2n sw + val_store_size tv v <= s.vs_alloca_next /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory tv v (w2n sw) mem) ==>
  ?t root b Gf tf.
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee t /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sd.cs_current_bb /\ t.vs_inst_idx = LENGTH sd.cs_current_insts /\
    buf.buf_operand = Var root /\ not_fresh_at sd root /\
    lookup_var root t = SOME (n2w b) /\ ptr_covers Gf tf root t n /\ op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas sr.cs_next_id = SOME (b,n) /\ lo <= b /\
    b+n < dimword (:256) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv ee.scopes t name a len ==> regions_disjoint b n a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory dtv v b mem) /\
    value_has_type dtv v /\ val_wf dtv v /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP t.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sr x ==> not_fresh_at sd x /\ lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    s.vs_alloca_next <= t.vs_alloca_next /\ alloca_history func t /\
    alloca_frame cenv ee sr s cenv ee t /\ ghost_kept_at lo cenv ee sr G tn s Gf tf /\
    ctor_immutable_kept lo [] cenv cx s tn t tf
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `hz = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 hz ee.storage_trace` by fs[Abbr `hz`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
    (qspec_then `hz` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  drule_all (INST_TYPE [beta |-> ``:256``] append_storage_aggregate_stage_ready) >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choosel_then [`t`,`root`,`b`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS))) >>
  `!name a len. local_region cenv ee.scopes s name a len ==> local_region cenv ee.scopes t name a len` by
    (rpt strip_tac >> fs[local_region_def] >> metis_tac[local_ptrs_reserved_def]) >>
  `ghost_kept_at lo cenv ee sr G tn s Gf tf` by suspend "ghost" >>
  `ctor_immutable_kept lo [] cenv cx s tn t tf` by suspend "immutable" >>
  qexistsl_tac [`t`,`root`,`b`,`Gf`,`tf`] >> simp[] >>
  (metisTools.METIS_TAC [])
QED

Resume append_aggregate_stage_identity_ready[ghost]:
  simp[ghost_kept_at_def] >> conj_tac
  >- (rpt strip_tac >> metis_tac[]) >>
  rpt strip_tac >>
  `local_region cenv ee.scopes t n' b' sz` by metis_tac[] >>
  `regions_disjoint b n b' sz` by metis_tac[] >>
  `~(b <= i /\ i < b+n)` by (fs[regions_disjoint_def] >> decide_tac) >>
  metis_tac[]
QED

Resume append_aggregate_stage_identity_ready[immutable]:
  irule ctor_immutable_kept_from_frame >> conj_tac
  >- (rpt strip_tac >> irule abiDecodeStaticPropsTheory.mem_bytes_at_bytewise >>
      rpt strip_tac >> `~(b <= i /\ i < b+n)` by decide_tac >> metis_tac[]) >>
  rpt strip_tac >> `~(b <= i /\ i < b+n)` by decide_tac >> metis_tac[]
QED

Finalise append_aggregate_stage_identity_ready[local]

Theorem append_stage_alloc_no_param[local]:
  compile_alloc_buffer n sr = (buf,sc) ==>
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts sr sc)
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
    `prefix_len` |-> `LENGTH (state_insts sr)`, `st` |-> `sr`, `sz` |-> `n`]
      (SPEC_ALL ctorCallFreeValuesTheory.opcode_every_alloc_buffer)) >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def, DROP_LENGTH_NIL]
QED

Theorem append_stage_store_no_param[local]:
  compile_store_memory ce src dst dty sty st = ((),out) ==>
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts st out)
Proof
  strip_tac >>
  mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
    `prefix_len` |-> `LENGTH (state_insts st)`]
      (SPEC_ALL ctorCallFreeValuesTheory.opcode_every_store_memory)) >>
  simp[ctorCallFreeRulesTheory.state_inst_suffix_def, added_insts_def, DROP_LENGTH_NIL]
QED

Theorem append_stage_replay_code[local]:
  compile_alloc_buffer n sr = (buf,sc) /\ unwrap_value cenv vv sc = (arg,su) /\
  compile_store_memory cenv arg buf.buf_operand elem sty su = ((),sd) /\
  fn_has_code sr sd func ==>
  ci_mono sr sd /\ fn_has_code sr sc func /\ fn_has_code sc su func /\ fn_has_code su sd func /\
  EVERY (\i. i.inst_opcode <> PARAM) (added_insts sr sd)
Proof
  strip_tac >>
  `ci_mono sr sc /\ ci_mono sc su /\ ci_mono su sd` by
    metis_tac[ci_mono_compile_alloc_buffer,ci_mono_unwrap_value,
      ci_mono_compile_store_memory,pairTheory.SND] >>
  `ci_mono sr sd /\ ci_mono sc sd` by metis_tac[ci_mono_trans] >>
  `cs_extends sr sc /\ cs_extends sc su /\ cs_extends su sd /\ cs_extends sc sd` by
    fs[ci_mono_def] >>
  `fn_has_code sr sc func /\ fn_has_code sc sd func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `fn_has_code sc su func /\ fn_has_code su sd func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  drule_then assume_tac append_stage_alloc_no_param >>
  drule_then assume_tac added_insts_unwrap_value_no_param >>
  drule_then assume_tac append_stage_store_no_param >>
  `cs_extends sc sd /\ fn_has_code sc sd func /\
   EVERY (\i. i.inst_opcode <> PARAM) (added_insts sc sd)` by
    (irule no_param_fragment_append >> qexists `su` >> simp[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  `cs_extends sr sd /\ fn_has_code sr sd func /\
   EVERY (\i. i.inst_opcode <> PARAM) (added_insts sr sd)` suffices_by simp[] >>
  irule no_param_fragment_append >> qexists `sc` >> simp[]
QED

Theorem append_replay_nonword_location[local]:
  vv_post H ctx func cenv cx e es sa sv s0 ee tv vv s /\
  ~is_word_type (post_value_type cenv e) ==>
  (!ann p. vv = LocatedValue ann p ==> ~is_word_type ann) /\
  vv_location vv <> SOME LocCalldata
Proof
  Cases_on `vv` >> simp[contextTheory.vv_location_def] >>
  metis_tac[vv_post_located_type, vv_post_calldata, valueCopyBytesTheory.is_bytestring_word_type]
QED

(* Start at the successful recheck. Only the identity case reuses the first
   read's memory operand; other locations read the saved vv again. *)
Theorem append_aggregate_stage_replay_ready:
  compile_expr cenv elem e sa = (vv,sv) /\
  unwrap_value cenv vv sv = (raw,sm) /\
  compile_alloc_buffer n sr = (buf,sc) /\ unwrap_value cenv vv sc = (arg,su) /\
  compile_store_memory cenv arg buf.buf_operand elem (lowered_value_type cenv e) su = ((),sd) /\
  ci_mono sa sv /\ ci_mono sv sr /\ fn_has_code sr sd func /\ fn_inst_ids_distinct func /\
  contract_inv mods exps ctx cenv cx /\ MEM func ctx.ctx_functions /\
  local_ptrs_reserved cenv sa /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\ alloca_history func s /\ ghost_sites_placed ctx G s /\
  ~s.vs_halted /\ s.vs_current_bb = sr.cs_current_bb /\ s.vs_inst_idx = LENGTH sr.cs_current_insts /\
  s0.vs_alloca_next <= s.vs_alloca_next /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    vv_post H ctx func cenv cx e es sa sv s0 ee tv vv s /\
    ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
    type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
    type_memory_size rt < 2**64) /\
  read_result cx tv ee = (INL v,ee) /\ ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) s = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                       val_in_memory rt v (w2n w) mem)) /\
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  type_widens_to env.type_defs (expr_type e) elem /\ ~is_word_type elem /\
  evaluate_type (get_tenv cx) elem = SOME dtv /\ type_memory_size dtv = n /\
  type_memory_bytes cenv elem = n /\ 0 < n /\ n + 64 < dimword (:256) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  ((vv_location vv = NONE \/ vv_location vv = SOME LocMemory) ==>
    ?src_tv xs sw start.
      raw = Var xs /\
      type_widens_to (get_tenv cx) (lowered_value_type cenv e) elem /\
      evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME src_tv /\
      ~is_word_type (lowered_value_type cenv e) /\
      type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size src_tv /\
      0 < type_memory_size src_tv /\
      value_has_type src_tv v /\ value_has_type dtv v /\ val_wf src_tv v /\ val_wf dtv v /\
      expr_val_at cenv cx (lowered_value_type cenv e) start sr ee v (Var xs) s /\
      not_fresh_at sr xs /\ lookup_var xs s = SOME sw /\ ptr_covers G tn xs s (type_memory_size src_tv) /\
      w2n sw + val_store_size src_tv v < dimword (:256) /\
      w2n sw + val_store_size src_tv v <= s.vs_alloca_next /\
      (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory src_tv v (w2n sw) mem)) ==>
  ?t root b Gf tf.
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee t /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sd.cs_current_bb /\ t.vs_inst_idx = LENGTH sd.cs_current_insts /\
    buf.buf_operand = Var root /\ not_fresh_at sd root /\
    lookup_var root t = SOME (n2w b) /\ ptr_covers Gf tf root t n /\ op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas sr.cs_next_id = SOME (b,n) /\ lo <= b /\
    b+n < dimword (:256) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv ee.scopes t name a len ==> regions_disjoint b n a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory dtv v b mem) /\
    value_has_type dtv v /\ val_wf dtv v /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP t.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sr x ==> not_fresh_at sd x /\ lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    s.vs_alloca_next <= t.vs_alloca_next /\ alloca_history func t /\
    alloca_frame cenv ee sr s cenv ee t /\ ghost_kept_at lo cenv ee sr G tn s Gf tf /\
    ctor_immutable_kept lo [] cenv cx s tn t tf /\
    ci_mono sr sd /\ EVERY (\i. i.inst_opcode <> PARAM) (added_insts sr sd) /\
    ghost_sites_placed ctx Gf t /\
    (return_buf_frame d cenv sr s ==> return_buf_frame d cenv sd t) /\
    (ret_pc_ok cenv sr s ==> ret_pc_ok cenv sd t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all append_stage_replay_code >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `hz = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 hz ee.storage_trace` by fs[Abbr `hz`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ s /\ _`
    (qspec_then `hz` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  `stmt_state_rel hz ctx func cenv cx ee s` by fs[vv_post_def] >>
  `alloca_inv s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `~is_word_type (expr_type e)` by metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  `~is_word_type (post_value_type cenv e)` by
    (drule_all (SRULE [SF ETA_ss] bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_mods) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  drule_all append_replay_nonword_location >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "branch"
QED

Resume append_aggregate_stage_replay_ready[branch]:
  `?t root b Gf tf.
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee t /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sd.cs_current_bb /\ t.vs_inst_idx = LENGTH sd.cs_current_insts /\
    buf.buf_operand = Var root /\ not_fresh_at sd root /\
    lookup_var root t = SOME (n2w b) /\ ptr_covers Gf tf root t n /\ op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas sr.cs_next_id = SOME (b,n) /\ lo <= b /\
    b+n < dimword (:256) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv ee.scopes t name a len ==> regions_disjoint b n a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==> val_in_memory dtv v b mem) /\
    value_has_type dtv v /\ val_wf dtv v /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==> FLOOKUP t.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sr x ==> not_fresh_at sd x /\ lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    s.vs_alloca_next <= t.vs_alloca_next /\ alloca_history func t /\
    alloca_frame cenv ee sr s cenv ee t /\ ghost_kept_at lo cenv ee sr G tn s Gf tf /\
    ctor_immutable_kept lo [] cenv cx s tn t tf` by
    (Cases_on `vv_location vv = NONE \/ vv_location vv = SOME LocMemory`
     >- suspend "identity" >> suspend "nonmemory") >>
  qexistsl_tac [`t`,`root`,`b`,`Gf`,`tf`] >>
  (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC))
  >- suspend "placement"
  >- suspend "return"
  >> suspend "ret_pc"
QED

Resume append_aggregate_stage_replay_ready[identity]:
  `unwrap_value cenv vv sv = (vv_operand vv,sv) /\
   unwrap_value cenv vv sc = (vv_operand vv,sc)` by
    metis_tac[append_aggregate_unwrap_identity] >>
  qpat_assum `(vv_location vv = NONE \/ _) ==> _`
    (drule_then (qx_choosel_then [`src_tv`,`xs`,`sw`,`start`] (map_every assume_tac o CONJUNCTS))) >>
  `arg = Var xs /\ su = sc` by metis_tac[pairTheory.PAIR_EQ] >>
  qpat_x_assum `su = sc` SUBST_ALL_TAC >> qpat_x_assum `arg = Var xs` SUBST_ALL_TAC >>
  `ci_mono sa sr` by metis_tac[ci_mono_trans] >>
  `local_ptrs_reserved cenv sr` by metis_tac[local_ptrs_reserved_next_var,ci_mono_def] >>
  `(!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sr x) /\
   (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sr x)` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee s /\ storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee G tn s` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ s /\ _`
       (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [vv_post_def]))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all append_aggregate_stage_identity_ready >>
  disch_then (qspecl_then [`explicit`,`PG`] ACCEPT_TAC)
QED

Resume append_aggregate_stage_replay_ready[nonmemory]:
  Cases_on `vv` >> fs[contextTheory.vv_location_def,contextTheory.vv_operand_def] >>
  irule append_aggregate_stage_nonmemory_ready >> simp[] >>
  conj_tac >- (rpt strip_tac >> res_tac) >>
  qexistsl_tac [`t`,`arg`,`e`,`elem`,`env`,`es`,`mods`,`p`,`s0`,`sa`,`su`,`sv`,`tv`] >>
  simp[arithmeticTheory.ADD_COMM] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >> res_tac
QED

Resume append_aggregate_stage_replay_ready[placement]:
  `cs_extends sr sd` by fs[ci_mono_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ [] _`
    (qspec_then `hz` (drule_then assume_tac)) >>
  drule_all ghost_sites_placed_compiled_fragment >> simp[]
QED

Resume append_aggregate_stage_replay_ready[return]:
  strip_tac >>
  irule return_buf_frame_frame >>
  goal_assum (drule_at (Pat `return_buf_frame _ _ _ _`)) >>
  fs[ci_mono_def] >> metis_tac[]
QED

Resume append_aggregate_stage_replay_ready[ret_pc]:
  strip_tac >>
  irule stmtSimPropsTheory.ret_pc_ok_frame >>
  goal_assum (drule_at (Pat `ret_pc_ok _ _ _`)) >>
  fs[ci_mono_def] >> metis_tac[]
QED

Finalise append_aggregate_stage_replay_ready
