Theory bodyAppendStageStore
Ancestors
  bodyFullMemoryStore bodyFullMemorySameTypeStore bodyFullMemoryFrames
  bodyFullPathHistory bodyPtrMakeArrayCopyStateFrame bodyMemAggregatePath
  immutableDeployAssignRanges robustCopyTransportPtr stateRelProj
  exprLoweringProps typedMemoryCopy typedCopyOriginPtrBase loweringStateRelDefs loweringPosts bodyPtrDefs
  compileEnv vyperTypeSystem vyperContext vyperState supportedTypes
  valueEncodingDefs finite_map list bodySimFull exprSimSource
  context[qualified,ignore_grammar] fragExec[qualified,ignore_grammar]
  fragGasOriginPtr[qualified,ignore_grammar] venomState[qualified,ignore_grammar]
  venomMemDefs[qualified,ignore_grammar] ptrDiscipline[qualified,ignore_grammar]
  pair[qualified,ignore_grammar] words[qualified,ignore_grammar] arithmetic[qualified,ignore_grammar]

Theorem append_staged_store_path[local]:
  compile_store_memory cenv (Var xs) (Var xd) dty sty sa = ((),sb) /\
  ~is_word_type dty /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields tenv /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv. evaluate_type tenv fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  type_widens_to tenv sty dty /\
  evaluate_type tenv sty = SOME stv /\ evaluate_type tenv dty = SOME dtv /\
  0 < type_memory_size stv /\ type_memory_size dtv + 64 < dimword (:256) /\
  type_memory_bytes cenv sty = type_memory_size stv /\
  type_memory_bytes cenv dty = type_memory_size dtv /\
  value_has_type stv v /\ value_has_type dtv v /\ val_wf stv v /\ val_wf dtv v /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory stv v (w2n sw) mem) /\
  ptr_covers G tn xs s (type_memory_size stv) /\
  ptr_covers G tn xd s (type_memory_size dtv) /\
  w2n sw + val_store_size stv v < dimword (:256) /\
  w2n dw + type_memory_size dtv < dimword (:256) /\
  w2n sw + val_store_size stv v <= s.vs_alloca_next /\
  w2n dw + type_memory_size dtv <= s.vs_alloca_next /\
  (~is_bytestring_type sty ==> w2n sw + type_memory_size stv <= w2n dw \/
    w2n dw + type_memory_size dtv <= w2n sw) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    typed_copy_state_frame sa (w2n dw) (type_memory_size dtv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n dw <= i /\ i < w2n dw+type_memory_size dtv) ==>
      (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `is_bytestring_type sty`
  >- suspend "bytestring" >>
  `val_store_size stv v = type_memory_size stv` by
    metis_tac[bodyDeclMemoryCoreTheory.val_store_size_non_bytestring] >>
  mp_tac (SPEC_ALL (Q.INST [`retaint` |-> `F`] bodyFullMemoryStoreTheory.body_full_memory_store_path)) >>
  fs[] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Resume append_staged_store_path[bytestring]:
  `is_bytestring_type dty` by
    metis_tac[typedMemoryCopyTheory.type_widens_from_bytestring] >>
  `~is_word_type sty` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  `compile_store_memory cenv (Var xs) (Var xd) sty sty sa = ((),sb)` by
    fs[contextTheory.compile_store_memory_def] >>
  `arg_type_fits sty dty` by fs[vyperTypeSystemTheory.type_widens_to_def] >>
  `type_memory_bytes cenv sty <= type_memory_bytes cenv dty` by
    simp[memoryLocalRhsPropsTheory.arg_type_fits_bytestring_memory_bytes] >>
  `type_memory_size stv <= type_memory_size dtv` by fs[] >>
  `type_memory_size stv + 64 < dimword (:256)` by decide_tac >>
  `ptr_covers G tn xd s (type_memory_size stv)` by
    metis_tac[reasonCopySourcePtrTheory.ptr_covers_mono] >>
  `w2n dw + type_memory_size stv < dimword (:256) /\
    w2n dw + type_memory_size stv <= s.vs_alloca_next` by decide_tac >>
  drule_all (Q.INST [`retaint` |-> `F`] bodyFullMemorySameTypeStoreTheory.body_full_memory_same_type_store_path) >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `typed_copy_state_frame sa (w2n dw) (type_memory_size dtv) s t` by
    (irule typedMemoryCopyTheory.typed_copy_state_frame_subinterval >>
     qexistsl_tac [`w2n dw`,`type_memory_size stv`] >> simp[]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[] >>
  conj_tac >- metis_tac[valueCopyBytesTheory.bytestring_val_in_memory_transfer] >>
  rpt strip_tac >> metis_tac[valueCopyBytesTheory.bytestring_val_in_memory_transfer]
QED

Finalise append_staged_store_path[local]

(* The allocation site and the store-entry cut need not be adjacent:
   a second read may have allocated other buffers between them. *)
Theorem append_preallocated_stage_store_ready:
  alloca_inv u /\
  compile_alloc_buffer n ra = (buf,alloc_out) /\ fn_has_code ra alloc_out func /\
  compile_store_memory cenv (Var xs) buf.buf_operand dty sty sm = ((),sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sm /\ alloca_history func u /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sm x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sm x) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  type_widens_to (get_tenv cx) sty dty /\
  evaluate_type (get_tenv cx) sty = SOME tv /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ type_memory_size dtv = n /\
  ~is_word_type dty /\ 0 < type_memory_size tv /\ n + 64 < dimword (:256) /\
  type_memory_bytes cenv sty = type_memory_size tv /\ type_memory_bytes cenv dty = n /\
  value_has_type tv v /\ value_has_type dtv v /\ val_wf tv v /\ val_wf dtv v /\
  not_fresh_at sm xs /\ lookup_var xs u = SOME sw /\
  (!mem. mem_agree_outside tn1.t_mem u.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem) /\
  ptr_covers G1 tn1 xs u (type_memory_size tv) /\
  w2n sw + val_store_size tv v < dimword (:256) /\
  w2n sw + val_store_size tv v <= u.vs_alloca_next /\
  (~is_bytestring_type sty ==> w2n sw + type_memory_size tv <= b \/ b+n <= w2n sw) /\
  buf.buf_operand = Var root /\ not_fresh_at sm root /\
  lookup_var root u = SOME (n2w b) /\ ptr_covers G1 tn1 root u n /\
  FLOOKUP u.vs_allocas ra.cs_next_id = SOME (b,n) /\
  lo <= b /\ b+n < dimword (:256) /\ b+n <= u.vs_alloca_next /\
  (!name a len. local_region cenv es.scopes u name a len ==>
    regions_disjoint b n a len) /\
  (!name entry p sz w.
    lookup_scopes name es.scopes = SOME entry /\
    FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) sz) /\
    lookup_var p u = SOME w ==>
    val_wf entry.type entry.value /\
    (!i. w2n w <= i /\ i < w2n w + val_footprint entry.type entry.value ==>
      ~(b <= i /\ i < b+n))) /\
  allocas_from lo u /\ lo <= u.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  ~u.vs_halted /\ u.vs_current_bb = sm.cs_current_bb /\
  u.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (u,G1,tn1) [] (OK t,Gf,tf)) /\
    (!H. stmt_state_rel H ctx func cenv cx es u ==>
      stmt_state_rel H ctx func cenv cx es t) /\
    (!D d. ghost_inv_at D lo d cenv cx es G1 tn1 u ==>
      ghost_inv_at D lo d cenv cx es Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    not_fresh_at sb root /\ lookup_var root t = SOME (n2w b) /\
    ptr_covers Gf tf root t n /\ op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas ra.cs_next_id = SOME (b,n) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv es.scopes t name a len <=>
      local_region cenv es.scopes u name a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v b mem) /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ alloca_history func t /\
    t.vs_allocas = u.vs_allocas /\ t.vs_alloca_next = u.vs_alloca_next /\
    (!x. not_fresh_at sm x ==>
      not_fresh_at sb x /\ lookup_var x t = lookup_var x u /\
      FLOOKUP Gf x = FLOOKUP G1 x /\ op_taint tf (Var x) = op_taint tn1 (Var x)) /\
    typed_copy_state_frame sm b n u t /\
    tf.t_stor = tn1.t_stor /\ tf.t_trans = tn1.t_trans /\ tf.t_imm = tn1.t_imm /\
    (!i. ~(b <= i /\ i < b+n) ==>
      mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 u.vs_memory /\
      (i IN tf.t_mem <=> i IN tn1.t_mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `w2n ((n2w b):bytes32) = b` by simp[] >>
  mp_tac (Q.INST [`sa` |-> `sm`, `s` |-> `u`, `tn` |-> `tn1`,
    `G` |-> `G1`, `xd` |-> `root`, `dw` |-> `(n2w b):bytes32`,
    `tenv` |-> `get_tenv cx`, `stv` |-> `tv`]
    (SPEC_ALL append_staged_store_path)) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
  qpat_assum `w2n ((n2w b):bytes32) = b` (fn addr =>
    qpat_assum `type_memory_size dtv = n` (fn size =>
      RULE_ASSUM_TAC (PURE_REWRITE_RULE [addr,size]))) >>
  `t.vs_allocas = u.vs_allocas /\ t.vs_alloca_next = u.vs_alloca_next` by
    (fs[typed_copy_state_frame_def,venomStateTheory.venom_state_component_equality]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `ci_mono sm sb` by metis_tac[ci_mono_compile_store_memory,pairTheory.SND] >>
  `!x. not_fresh_at sm x ==> not_fresh_at sb x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `lookup_var root t = SOME (n2w b) /\
    FLOOKUP Gf root = FLOOKUP G1 root /\
    op_taint tf (Var root) = op_taint tn1 (Var root)` by metis_tac[] >>
  `ptr_covers Gf tf root t n` by metis_tac[assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame] >>
  `op_taint tf buf.buf_operand = {}` by fs[ptr_covers_def] >>
  `!name a len. local_region cenv es.scopes t name a len <=>
    local_region cenv es.scopes u name a len` by
    (rw[local_region_def] >> metis_tac[local_ptrs_reserved_def]) >>
  `allocas_from lo t` by (fs[ptrDisciplineTheory.allocas_from_def] >> metis_tac[]) >>
  `alloca_history func t` by
    (qpat_assum `!D. gas_origin_ptr_path F _ (u,G1,tn1) _ _`
       (qspec_then `ARB` assume_tac) >>
     drule_all bodyFullPathHistoryTheory.body_full_path_alloca_history >> simp[]) >>
  SUBGOAL_THEN
    ``!i. ~(b <= i /\ i < b+n) ==>
      mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 u.vs_memory /\
      (i IN tf.t_mem <=> i IN tn1.t_mem)``
    ASSUME_TAC >- suspend "exterior" >>
  qexistsl_tac [`t`,`Gf`,`tf`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- suspend "state" >>
  conj_tac >- suspend "ghost" >> simp[] >> metis_tac[]
QED

Resume append_preallocated_stage_store_ready[exterior]:
  qx_gen_tac `i` >> strip_tac >>
  `i+1 <= b \/ b+n <= i` by decide_tac >>
  qpat_assum `typed_copy_state_frame sm b n u t`
    (qspecl_then [`i`,`1`] mp_tac o cj 3 o
      PURE_REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  simp[]
QED

Resume append_preallocated_stage_store_ready[state]:
  rpt strip_tac >>
  `copy_static t = copy_static u` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o AP_TERM ``copy_static`` o CONJUNCT1 o
        REWRITE_RULE [typed_copy_state_frame_def]) >> simp[exprSimStorageCopyTheory.copy_static_def]) >>
  `MEM (mk_inst ra.cs_next_id ALLOCA [Lit (n2w n)]
    [STRING #"%" (toString ra.cs_next_var)]) (fn_insts func)` by
    metis_tac[exprSimAllocTheory.buffer_alloc_code] >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE
      [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  irule literal_copy_window_stmt_state_rel >>
  qexistsl_tac [`ra.cs_next_id`,`b`,`n`,
    `STRING #"%" (toString ra.cs_next_var)`,`sm`,`sm`,`u`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[]
QED

Resume append_preallocated_stage_store_ready[ghost]:
  rpt strip_tac >>
  `t.vs_call_ctx = u.vs_call_ctx /\ t.vs_immutables = u.vs_immutables /\
   t.vs_accounts = u.vs_accounts /\ t.vs_transient = u.vs_transient` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o AP_TERM ``\z. (z.vs_call_ctx,z.vs_immutables,z.vs_accounts,z.vs_transient)`` o
        CONJUNCT1 o REWRITE_RULE [typed_copy_state_frame_def]) >> simp[]) >>
  irule bodyFullMemoryFramesTheory.body_full_memory_ghost_frame >>
  simp[] >> qexistsl_tac [`G1`,`u`,`sm`,`tn1`,`{i | b <= i /\ i < b+n}`] >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac[])
  >- (qx_gen_tac `i` >> strip_tac >>
      `~(b <= i /\ i < b+n)` by decide_tac >> metis_tac[]) >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE
      [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  qpat_assum `!a len. a+len <= b \/ b+n <= a ==> _`
    (qspecl_then [`0`,`lo`] mp_tac) >> simp[]
QED

Finalise append_preallocated_stage_store_ready

(* Immediate allocation/store, with no intervening read. *)
Theorem append_storage_aggregate_stage_ready:
  stmt_state_rel H0 ctx func cenv cx es s /\
  compile_alloc_buffer n sa = (buf,sm) /\
  compile_store_memory cenv (Var xs) buf.buf_operand dty sty sm = ((),sb) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type (get_tenv cx) fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  type_widens_to (get_tenv cx) sty dty /\
  fn_has_code sa sm func /\ fn_has_code sm sb func /\
  local_ptrs_reserved cenv sa /\ fn_inst_ids_distinct func /\
  n + 64 < dimword (:256) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\
  (!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa x) /\
  not_fresh_at sa xs /\ lookup_var xs s = SOME sw /\
  evaluate_type (get_tenv cx) sty = SOME tv /\ ~is_word_type sty /\
  ~is_word_type dty /\ type_memory_bytes cenv sty = type_memory_size tv /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ type_memory_size dtv = n /\
  type_memory_bytes cenv dty = n /\ 0 < type_memory_size tv /\
  value_has_type tv v /\ value_has_type dtv v /\ val_wf tv v /\ val_wf dtv v /\
  expr_val_at cenv cx sty start sa es v (Var xs) s /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem) /\
  ptr_covers G tn xs s (type_memory_size tv) /\
  w2n sw + val_store_size tv v < dimword (:256) /\
  w2n sw + val_store_size tv v <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t root b Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    (!H. stmt_state_rel H ctx func cenv cx es s ==>
      stmt_state_rel H ctx func cenv cx es t) /\
    (!D d. ghost_inv_at D lo d cenv cx es G tn s ==>
      ghost_inv_at D lo d cenv cx es Gf tf t) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    buf.buf_operand = Var root /\ not_fresh_at sb root /\
    lookup_var root t = SOME (n2w b) /\ ptr_covers Gf tf root t n /\
    op_taint tf buf.buf_operand = {} /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (b,n) /\
    lo <= b /\ b+n < dimword (:256) /\ b+n <= t.vs_alloca_next /\
    (!name a len. local_region cenv es.scopes t name a len ==>
      regions_disjoint b n a len) /\
    (!mem. mem_agree_outside tf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v b mem) /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!aid ent. FLOOKUP s.vs_allocas aid = SOME ent ==>
      FLOOKUP t.vs_allocas aid = SOME ent) /\
    (!x. not_fresh_at sa x ==>
      not_fresh_at sb x /\ lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    s.vs_alloca_next <= t.vs_alloca_next /\
    alloca_history func t /\ alloca_frame cenv es sa s cenv es t /\
    (!aid off sz. aid < sa.cs_next_id /\
      FLOOKUP s.vs_allocas aid = SOME (off,sz) ==>
      !i. off <= i /\ i < off+sz ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!i. ~(b <= i /\ i < b+n) ==>
      mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory /\
      (i IN tf.t_mem <=> i IN tn.t_mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `n < dimword (:256)` by decide_tac >>
  drule_all bodyFullMemoryFramesTheory.body_full_alloc_buffer_path >>
  disch_then (qspecl_then [`tn`,`explicit`,`PG`,`G`] strip_assume_tac) >>
  `b < dimword (:256)` by decide_tac >>
  `not_fresh_at sm xs /\ lookup_var xs u = SOME sw` by metis_tac[] >>
  `!name a len. local_region cenv es.scopes u name a len <=>
    local_region cenv es.scopes s name a len` by
    (rw[loweringStateRelDefsTheory.local_region_def] >>
     metis_tac[loweringStateRelDefsTheory.local_ptrs_reserved_def]) >>
  `!mem. mem_agree_outside tn1.t_mem u.vs_memory mem ==>
    val_in_memory tv v (w2n sw) mem` by suspend "source" >>
  `s.vs_alloca_next <= u.vs_alloca_next` by suspend "frontier" >>
  `w2n sw + val_store_size tv v <= u.vs_alloca_next` by decide_tac >>
  `alloca_inv u` by suspend "alloca_inv" >>
  `b+n <= u.vs_alloca_next` by
    (qpat_assum `alloca_inv u` (mp_tac o REWRITE_RULE
      [venomMemDefsTheory.alloca_inv_def,venomMemDefsTheory.alloca_next_valid_def]) >>
     metis_tac[]) >>
  `ptr_covers G1 tn1 xs u (type_memory_size tv)` by metis_tac[] >>
  SUBGOAL_THEN
    ``~is_bytestring_type sty ==>
      w2n (sw:bytes32) + type_memory_size tv <= b \/ b+n <= w2n sw``
    ASSUME_TAC >- suspend "separation" >>
  `alloca_history func u` by
    (irule bodyFullPathHistoryTheory.body_full_path_alloca_history >>
     goal_assum (drule_at Any) >>
     metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca]) >>
  `(!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sm x) /\
   (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sm x)` by
    metis_tac[] >>
  mp_tac (Q.INST [`ra` |-> `sa`, `alloc_out` |-> `sm`]
    (SPEC_ALL (INST_TYPE [alpha |-> beta] append_preallocated_stage_store_ready))) >>
  (impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     suspend "footprint")) >> strip_tac >>
  `!x. not_fresh_at sa x ==> not_fresh_at sb x /\
    lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
    op_taint tf (Var x) = op_taint tn (Var x)` by metis_tac[] >>
  qexistsl_tac [`t`,`root`,`b`,`Gf`,`tf`] >>
  conj_tac >- suspend "path" >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  simp[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- suspend "frame" >>
  suspend "older_taint"
QED

Resume append_storage_aggregate_stage_ready[source]:
  mp_tac (Q.SPECL [`tn.t_mem`,`tn1.t_mem`,`s.vs_memory`,`u.vs_memory`,
    `{i | b <= i /\ i < b+n}`,`tv`,`v`,`w2n (sw:bytes32)`]
    robust_val_in_memory_exterior_frame) >>
  (impl_tac >-
    (simp[] >> rpt strip_tac >>
     qpat_assum `expr_val_at _ _ _ _ _ _ _ _ _`
       (mp_tac o Q.SPEC `tv` o REWRITE_RULE [loweringPostsTheory.expr_val_at_def]) >>
     simp[venomStateTheory.eval_operand_def] >> strip_tac >>
     gvs[regions_disjoint_def] >> res_tac >> decide_tac)) >> simp[]
QED

Resume append_storage_aggregate_stage_ready[separation]:
  strip_tac >>
  `eval_operand (Var xs) s = SOME sw` by simp[venomStateTheory.eval_operand_def] >>
  drule_all immutableDeployAssignRangesTheory.immutable_assign_nonbytes_source_owned >>
  strip_tac
  >- fs[]
  >- (`regions_disjoint b n b' sz` by metis_tac[] >>
      fs[regions_disjoint_def] >> decide_tac) >>
  `regions_disjoint b n b' sz` by metis_tac[] >>
  fs[regions_disjoint_def] >> decide_tac
QED

Resume append_storage_aggregate_stage_ready[frontier]:
  qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
    (qspec_then `cx_dead H0 cx` mp_tac) >>
  disch_then (strip_assume_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections) >>
  drule fragGasOriginTheory.gas_origin_path_erase >> strip_tac >>
  drule fragGasModeTheory.gas_marked_path_exec >> strip_tac >>
  drule bodyMemBopRestWordPathTheory.rest_word_path_frontier >> simp[]
QED

Resume append_storage_aggregate_stage_ready[alloca_inv]:
  `alloca_inv s` by
    metis_tac[stateRelProjTheory.stmt_state_rel_local_ptrs_alloca] >>
  qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
    (qspec_then `cx_dead H0 cx` mp_tac) >>
  disch_then (strip_assume_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections) >>
  `gas_path_mem ctx func s 0 (OK u)` by
    (drule fragGasOriginTheory.gas_origin_path_erase >>
     simp[fragGasModeTheory.gas_marked_path_def]) >>
  metis_tac[bodyMemAggregatePathTheory.aggregate_mem_path_alloca_inv]
QED

Resume append_storage_aggregate_stage_ready[footprint]:
  qx_genl_tac [`name`,`entry`,`p`,`cap`,`w`] >> strip_tac >>
  `not_fresh_at sa p` by metis_tac[local_ptrs_reserved_def] >>
  `lookup_var p s = SOME w` by metis_tac[] >>
  `!name a len. local_region cenv es.scopes s name a len ==>
    regions_disjoint b n a len` by
    (qpat_assum `!name a len. local_region cenv es.scopes u name a len ==> _` mp_tac >>
     simp[]) >>
  drule_all exprSimPtrLiteralBufferTheory.literal_ptr_local_footprint_exterior >> simp[]
QED

Resume append_storage_aggregate_stage_ready[path]:
  gen_tac >>
  qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
    (qspec_then `D` (mp_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_append)) >>
  disch_then (qspecl_then [`u`,`G1`,`tn1`,`[]`,`OK t`,`Gf`,`tf`] mp_tac) >>
  simp[]
QED

Resume append_storage_aggregate_stage_ready[frame]:
  irule stmtSimDefsTheory.alloca_frame_of_mem_frame >>
  simp[] >> reverse conj_tac
  >- (qexistsl_tac [`H0`,`ctx`,`cx`,`func`] >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `regions_disjoint b n off sz` by metis_tac[] >>
  fs[typed_copy_state_frame_def,typed_copy_frame_def,regions_disjoint_def] >>
  metis_tac[]
QED

Resume append_storage_aggregate_stage_ready[older_taint]:
  rpt strip_tac >>
  `regions_disjoint b n off sz` by metis_tac[] >>
  `~(b <= i /\ i < b+n)` by (fs[regions_disjoint_def] >> decide_tac) >>
  metis_tac[]
QED

Finalise append_storage_aggregate_stage_ready
