(* The arm step of a ternary whose selected arm is a shorter bytestring
   than the ternary's: allocate a buffer of the ternary's type, unwrap the
   arm's value, copy it in, as one joint path with no GAS site, and give
   the ternary's posts at the arm's end at one horizon H.  The shared
   joint unwrap_value, alloc and bytestring-copy lemmas are premises until
   they land. *)
Theory bodyFullIfExpWiden
Ancestors
  vyperStorageFootprint bodySimFull fragGasOriginPtrExec fragGasOriginPtr exprSimIfExp exprSimDefs exprSimMemDefs
  bodyPtrDefs loweringPosts exprLowering exprLoweringProps fragExec
  emitHelper compileEnv allocaHistory stmtSimDefs vyperAST
  vyperInterpreter vyperState venomState fragGasSeqPtr fragGasEmitCtrl
  instMemFrontier memSafeRun ptrSafeRun ptrDiscipline venomInst
  ctorDeployMemoryRunPtrMono exprOperandVar exprSimVVFrame exprSimProps
  venomExecSemantics loweringStateRelDefs finite_map robustCopyTransportPtr
  exprSimUnwrap loweringHalt context exprSimAlloc
  exprSimIfExpWidenedPosts valueCopy emitHelperProps words
  representationCleanPtr valueCopyBytes valueTypingMemoryProps vfmConstants
  vyperTyping valueEncoding venomMemProofs valueEncodingDefs valueEncodingProps exprSimHyps
  memoryLocalRhsProps[qualified]

(* Conditional ghost boundary for the actual copy endpoint.  The window
   premises are the bytewise consequences of the copy's memory/taint equations;
   separation is required only for protected footprints and kept regions. *)
Theorem ifexp_widen_copy_ghost_finish:
  compile_ifexp_arm cenv t armty vv sm = (op,sb) /\
  ~is_word_type t /\ is_bytestring_type t /\
  evaluate_type (get_tenv cx) t = SOME rt /\
  val_wf rt v /\ val_footprint rt v <= n /\
  val_store_size rt v <= cap /\ type_memory_bytes cenv t <= cap /\
  op = Var dst /\ lookup_var dst s' = SOME dw /\
  FLOOKUP G' dst = SOME (w2n dw,cap) /\ op_taint tn' (Var dst) = {} /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory rt v src m) /\
  mem_bytes_at (w2n dw) n s'.vs_memory = mem_bytes_at src n s.vs_memory /\
  (!i. i < n ==> (w2n dw+i IN tn'.t_mem <=> src+i IN tn.t_mem)) /\
  ghost_inv_at D lo d cenv cx es G tn s /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x. lo <> 0 /\ cenv.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa x ==> lookup_var x s' = lookup_var x s /\
       FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
  (!name entry p sz w. lookup_scopes name es.scopes = SOME entry /\
       FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) sz) /\
       lookup_var p s = SOME w ==>
       val_wf entry.type entry.value /\
       (!i. w2n w <= i /\ i < w2n w + val_footprint entry.type entry.value ==>
            i NOTIN writes)) /\
  (!i. i NOTIN writes ==> mem_bytes_at i 1 s'.vs_memory = mem_bytes_at i 1 s.vs_memory /\
       (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
  (!i. i < lo ==> i NOTIN writes) /\
  mem_bytes_at 0 lo s'.vs_memory = mem_bytes_at 0 lo s.vs_memory /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
  s'.vs_call_ctx = s.vs_call_ctx /\ s'.vs_accounts = s.vs_accounts /\
  s'.vs_transient = s.vs_transient /\ s'.vs_immutables = s.vs_immutables /\
  s'.vs_allocas = s.vs_allocas /\ s'.vs_alloca_next = s.vs_alloca_next /\
  ghost_kept_at lo cenv es0 sa0 G0 tn0 s0 G tn /\
  (!x. not_fresh_at sa0 x ==> not_fresh_at sa x) /\
  (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id /\
       (!name b k. local_region cenv es0.scopes s0 name b k ==>
            off+sz <= b \/ b+k <= off) /\ off <= i /\ i < off+sz ==> i NOTIN writes) /\
  (!name b k i. local_region cenv es0.scopes s0 name b k /\
       b <= i /\ i < b+k ==> i NOTIN writes) ==>
  ghost_inv_at D lo d cenv cx es G' tn' s' /\
  ptr_val_ok cx t v op G' tn' s' /\
  (!e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G' s') /\
  ghost_kept_at lo cenv es0 sa0 G0 tn0 s0 G' tn'
Proof
  strip_tac >>
  `!p k. not_fresh_at sa p /\ ptr_covers G tn p s k ==>
          ptr_covers G' tn' p s' k` by
    (rpt strip_tac >> gvs[ptr_covers_def] >> metis_tac[]) >>
  conj_tac >- suspend "inv" >>
  conj_tac >- suspend "value" >>
  conj_tac >- (rpt strip_tac >> simp[ptr_buf_ok_def, eval_operand_def] >> metis_tac[]) >>
  suspend "kept"
QED

Resume ifexp_widen_copy_ghost_finish[inv]:
  qpat_x_assum `ghost_inv_at _ _ _ _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[ghost_inv_at_def] >> strip_tac >>
  conj_tac >- suspend "locals" >>
  conj_tac >- (Cases_on `d` >> gvs[return_buf_ptr_def] >>
    PairCases_on `x` >> gvs[return_buf_ptr_def] >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- gvs[stor_taint_ok_at_def] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- metis_tac[] >>
  gvs[allocas_from_def] >> metis_tac[]
QED

Resume ifexp_widen_copy_ghost_finish[locals]:
  rpt gen_tac >> strip_tac >>
  `not_fresh_at sa p` by metis_tac[local_ptrs_reserved_def] >>
  conj_tac >- metis_tac[] >>
  rpt gen_tac >> strip_tac >>
  `lookup_var p s = SOME w` by metis_tac[] >>
  irule robust_val_in_memory_exterior_frame >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`s.vs_memory`, `s'.vs_memory`, `tn.t_mem`, `tn'.t_mem`, `writes`] >>
  metis_tac[]
QED

Resume ifexp_widen_copy_ghost_finish[value]:
  simp[ptr_val_ok_def, ptr_mem_ok_def, eval_operand_def] >>
  rpt strip_tac >> irule robust_val_in_memory_copy_transport >>
  conj_tac >- simp[] >>
  qexistsl_tac [`s.vs_memory`, `s'.vs_memory`, `n`, `src`, `tn.t_mem`, `tn'.t_mem`] >>
  simp[]
QED

Resume ifexp_widen_copy_ghost_finish[kept]:
  qpat_x_assum `ghost_kept_at _ _ _ _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[ghost_kept_at_def] >> metis_tac[]
QED

Finalise ifexp_widen_copy_ghost_finish

(* Fixed-endpoint semantic half of the copy boundary.  The ordinary copy
   execution is used only to recover state frames at the supplied endpoint. *)
Theorem ifexp_widen_copy_endpoint_posts:
  compile_ifexp_arm ce t lt vv sm = (dst,sb) /\
  compile_store_bytestring src dst sn = ((),sb) /\
  run_inst_seq (emitted_insts sn sb) s = OK sf /\
  q = sf with vs_inst_idx := idx /\
  expr_post H ctx func ce cx e es origin sn s0 ee v src s /\
  read_result cx raw ee = (INL v,ee) /\
  is_bytestring_type t /\ ~is_word_type t /\
  evaluate_type (get_tenv cx) t = SOME tv /\ value_has_type tv v /\
  eval_operand src s = SOME sw /\ eval_operand dst s = SOME dw /\
  val_in_memory tv v (w2n sw) s.vs_memory /\
  mem_word_at (w2n sw) s.vs_memory = n2w len /\
  val_store_size tv v = 32 + 32 * word_size len /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at sn x) /\
  type_memory_size tv < dimword (:256) /\ type_memory_size tv <= N /\
  FLOOKUP s.vs_allocas aid = SOME (w2n dw,N) /\
  w2n dw + N <= s.vs_alloca_next /\
  local_ptrs_reserved ce sn /\
  (!name b sz. local_region ce ee.scopes s name b sz ==>
    b+sz <= w2n dw \/ w2n dw+N <= b) /\
  (ce.ce_is_ctor ==> !name itv iv off.
    FLOOKUP ce.ce_module_vars (ce.ce_module,name) = SOME (ImmutableLoc off) /\
    FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables ce.ce_module imms) name = SOME (itv,iv) ==>
    regions_disjoint off (type_memory_size itv) (w2n dw) N) /\
  (!name b sz. local_region ce es.scopes s0 name b sz ==>
    local_region ce ee.scopes s name b sz) /\
  (!old off len. FLOOKUP s0.vs_allocas old = SOME (off,len) /\
    old < origin.cs_next_id ==> w2n dw+N <= off \/ off+len <= w2n dw) /\
  origin.cs_next_var <= sn.cs_next_var /\
  origin.cs_next_id <= aid /\ aid < sb.cs_next_id /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\ inst.inst_id = aid /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) ==>
  expr_post H ctx func ce cx (IfExp t c a b) es origin sb s0 ee v dst q /\
  vv_at ce cx t origin sb ee raw (LocatedValue t (mk_ptr dst LocMemory)) q /\
  expr_store_bound cx t v dst q /\
  (!rt w. evaluate_type (get_tenv cx) t = SOME rt /\ eval_operand dst q = SOME w ==>
    type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= q.vs_alloca_next) /\
  (sf with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
  (!off len. off+len <= w2n dw \/ w2n dw+N <= off ==>
    mem_bytes_at off len q.vs_memory = mem_bytes_at off len s.vs_memory)
Proof
  strip_tac >>
  `stmt_state_rel H ctx func ce cx ee s` by fs[expr_post_def] >>
  `val_wf tv v` by metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf] >>
  `32 + 32 * word_size len <= type_memory_size tv` by metis_tac[val_store_size_le] >>
  `32 + 32 * word_size len < dimword (:256)` by decide_tac >>
  drule store_bytestring_run_exact >>
  disch_then (qspecl_then [`s`, `sw`, `dw`, `len`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = OK t'` mp_tac >>
  simp[] >> disch_then SUBST_ALL_TAC >>
  rename1 `q = sf with vs_inst_idx := idx` >>
  `sf.vs_allocas = s.vs_allocas /\ sf.vs_alloca_next = s.vs_alloca_next /\
   sf.vs_labels = s.vs_labels` by
    (qpat_x_assum `sf with <|vs_vars := _; vs_memory := _|> = s` mp_tac >>
     simp[venom_state_component_equality]) >>
  `!off k. off+k <= w2n dw \/ w2n dw+N <= off ==>
     mem_bytes_at off k sf.vs_memory = mem_bytes_at off k s.vs_memory` by
    (rpt strip_tac >> simp[] >> irule mem_bytes_at_mcopy_disjoint >> decide_tac) >>
  `LENGTH s.vs_memory <= LENGTH sf.vs_memory` by
    simp[mcopy_def, immutableMemoryFrameTheory.immutable_write_memory_capacity,
         arithmeticTheory.MAX_DEF] >>
  `val_in_memory tv v (w2n dw) sf.vs_memory` by suspend "encoding" >>
  `stmt_state_rel H ctx func ce cx ee sf` by suspend "state" >>
  `eval_operand dst sf = SOME dw` by
    (Cases_on `dst` >> gvs[eval_operand_def] >> metis_tac[]) >>
  `!name lb sz. local_region ce ee.scopes sf name lb sz ==>
     local_region ce ee.scopes s name lb sz` by
    (rpt strip_tac >> irule local_region_frame >>
     conj_tac >- (qexists_tac `func` >> fs[stmt_state_rel_def, state_rel_def]) >>
     qexistsl [`sn`, `ee.scopes`, `sf`] >> simp[]) >>
  conj_tac >- suspend "post" >>
  conj_tac >- suspend "vv_at" >>
  conj_tac >- suspend "store" >>
  simp[] >> rpt strip_tac >> gvs[] >> decide_tac
QED

Resume ifexp_widen_copy_endpoint_posts[encoding]:
  irule exprSimMemoryTransportTheory.val_in_memory_relocate_footprint >>
  conj_tac >- simp[] >>
  qexistsl [`s.vs_memory`, `w2n sw`] >> simp[] >>
  sym_tac >>
  `val_footprint tv v <= 32 + 32 * word_size len` by
    metis_tac[val_footprint_le_store_size] >>
  irule listTheory.LIST_EQ >> simp[] >> rpt strip_tac >>
  simp[valueEncodingProofsTheory.EL_mem_bytes_at,
       GSYM allocaRemapDefsTheory.mem_byte_at_def] >>
  pure_rewrite_tac[GSYM arithmeticTheory.ADD_ASSOC] >>
  once_rewrite_tac[arithmeticTheory.ADD_COMM] >>
  irule (SRULE [LET_THM] copyFwdEquivTheory.mcopy_establishes_equiv) >> decide_tac
QED

Resume ifexp_widen_copy_endpoint_posts[state]:
  irule exprSimLiteralBufferTheory.literal_state_memory_frame >>
  qexists_tac `s` >> simp[] >>
  conj_tac >- (rpt strip_tac >>
    qpat_x_assum `!name b sz. local_region _ _ _ _ _ _ ==> _` drule >>
    strip_tac >> irule mem_bytes_at_mcopy_disjoint >> decide_tac) >>
  conj_tac >- (rpt strip_tac >>
    qpat_x_assum `local_ptrs_reserved ce sn` mp_tac >>
    simp[local_ptrs_reserved_def] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_x_assum `local_ptrs_reserved ce sn` mp_tac >>
    simp[local_ptrs_reserved_def] >> metis_tac[]) >>
  disch_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `regions_disjoint off (type_memory_size tv') (w2n dw) N` by
    (`immutable_alloca_sep func (ce with ce_module := src') cx ee s` by
       (fs[stmt_state_rel_def, optionTheory.IS_SOME_EXISTS] >>
        Cases_on `src' = ce.ce_module` >>
        gvs[compileEnvTheory.compile_env_component_equality] >> metis_tac[]) >>
     qpat_x_assum `immutable_alloca_sep _ _ _ _ _`
       (mp_tac o CONJUNCT2 o REWRITE_RULE [immutable_alloca_sep_def]) >>
     simp[] >> disch_then (drule_all_then strip_assume_tac) >>
     qpat_x_assum `!inst b sz. MEM inst _ /\ _ ==> regions_disjoint _ _ b sz`
       (qspecl_then [`inst`, `w2n (dw:bytes32)`, `N`] mp_tac) >>
     simp[]) >>
  irule mem_bytes_at_mcopy_disjoint >> gvs[regions_disjoint_def] >> decide_tac
QED

Resume ifexp_widen_copy_endpoint_posts[post]:
  drule allocated_result_expr_post_frame >> disch_then irule >>
  simp[expr_type_def, expr_val_rel_def, stmt_state_rel_inst_idx] >>
  conj_tac >- (rpt strip_tac >>
    qpat_x_assum `!name lb sz. local_region _ _ sf _ _ _ ==> _` irule >>
    fs[local_region_def, lookup_var_def]) >>
  conj_tac >- (simp[lookup_var_def] >> rpt strip_tac >>
    `not_fresh_at sn x` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
    qpat_x_assum `!x. not_fresh_at sn x ==> _` drule >> simp[lookup_var_def]) >>
  reverse conj_tac >- (qpat_x_assum `val_in_memory tv v (w2n dw) sf.vs_memory` mp_tac >> simp[]) >>
  qexistsl [`N`, `w2n dw`, `inst`] >> simp[] >>
  `val_footprint tv v <= type_memory_size tv` by metis_tac[val_footprint_le] >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  conj_tac >- metis_tac[arithmeticTheory.ADD_COMM] >>
  conj_tac >- (rpt strip_tac >> irule mem_bytes_at_mcopy_disjoint >> decide_tac) >>
  decide_tac
QED

Resume ifexp_widen_copy_endpoint_posts[vv_at]:
  simp[vv_at_def, mk_ptr_def] >> rpt strip_tac >>
  disj1_tac >> qexistsl [`aid`, `w2n dw`, `N`] >>
  simp[] >> conj_tac >- metis_tac[val_footprint_le, arithmeticTheory.LESS_EQ_TRANS] >>
  rpt strip_tac >>
  `local_region ce ee.scopes sf n lb lsz` by fs[local_region_def, lookup_var_def] >>
  `local_region ce ee.scopes s n lb lsz` by metis_tac[] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Resume ifexp_widen_copy_endpoint_posts[store]:
  simp[expr_store_bound_def] >> rpt strip_tac >> gvs[]
QED

Finalise ifexp_widen_copy_endpoint_posts

Theorem ifexp_widen_copy_endpoint_windows:
  compile_ifexp_arm ce t lt vv sm = (op,sb) /\
  s'.vs_memory = (mcopy dst src n s).vs_memory /\
  tf.t_mem = (tn.t_mem DIFF {i | dst <= i /\ i < dst+n}) UNION
             {dst+i | i < n /\ src+i IN tn.t_mem} /\
  lo <= dst ==>
  mem_bytes_at dst n s'.vs_memory = mem_bytes_at src n s.vs_memory /\
  (!i. i < n ==> (dst+i IN tf.t_mem <=> src+i IN tn.t_mem)) /\
  (!i. i NOTIN {j | dst <= j /\ j < dst+n} ==>
    mem_bytes_at i 1 s'.vs_memory = mem_bytes_at i 1 s.vs_memory /\
    (i IN tf.t_mem <=> i IN tn.t_mem)) /\
  (!i. i < lo ==> i NOTIN {j | dst <= j /\ j < dst+n}) /\
  mem_bytes_at 0 lo s'.vs_memory = mem_bytes_at 0 lo s.vs_memory
Proof
  strip_tac >>
  conj_tac >- simp[valueEncodingPropsTheory.mcopy_mem_bytes_at_same] >>
  conj_tac >- (simp[] >> rpt strip_tac >> simp[pred_setTheory.IN_UNION,
    pred_setTheory.IN_DIFF, pred_setTheory.GSPECIFICATION] >> metis_tac[]) >>
  conj_tac >- (gen_tac >> disch_tac >> conj_tac
    >- (simp[] >> irule mem_bytes_at_mcopy_disjoint >> fs[])
    >> simp[pred_setTheory.IN_UNION, pred_setTheory.IN_DIFF,
            pred_setTheory.GSPECIFICATION] >>
       fs[] >> eq_tac >- (strip_tac >> gvs[] >> decide_tac) >> simp[]) >>
  conj_tac >- simp[] >>
  simp[] >> irule mem_bytes_at_mcopy_disjoint >> simp[]
QED

Theorem ifexp_widen_empty_dead_path:
  compile_ifexp_arm cenv t sty vv sm = (op,sb) /\
  gas_origin_ptr_path F
    (<|d_stor := (\a st. {}); d_trans := (\a st. {});
       d_imm := (\im. {}); d_ret := (\ret. {})|>,
     lo,explicit,ctx,func,PG) (s,G,tn) marks (r,Gf,tf) ==>
  !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) marks (r,Gf,tf)
Proof
  qabbrev_tac `E = <|d_stor := (\a st. {}); d_trans := (\a st. {});
                     d_imm := (\im. {}); d_ret := (\ret. {})|>` >>
  `!lo fuel ctx fn PG G tn inst s D.
     ptr_safe_step F E lo fuel ctx fn PG G tn inst s ==>
     ptr_safe_step F D lo fuel ctx fn PG G tn inst s` by
    (rpt strip_tac >> irule (cj 1 ptr_safe_dead_mono) >>
     qexists_tac `E` >> simp[Abbr `E`]) >>
  `!lo explicit ctx fn PG st marks out D.
     gas_origin_ptr_edge F (E,lo,explicit,ctx,fn,PG) st marks out ==>
     gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) st marks out` by
    (rpt gen_tac >> PairCases_on `st` >> PairCases_on `out` >>
     simp[gas_origin_ptr_edge_def, fragGasPathPtrTheory.gas_path_ptr_edge_def] >>
     metis_tac[]) >>
  `!cfg st marks out.
     gas_origin_ptr_path F cfg st marks out ==>
     !lo explicit ctx fn PG.
       cfg = (E,lo,explicit,ctx,fn,PG) ==>
       !D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) st marks out` by
    (ho_match_mp_tac gas_origin_ptr_path_ind >> rpt conj_tac >>
     rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     gvs[] >> metis_tac[gas_origin_ptr_path_rules]) >>
  metis_tac[]
QED

Theorem ifexp_widen_copy_parts:
  ~is_word_type dty /\ ~same_memory_layout ce sty dty /\
  compile_ifexp_arm ce dty sty vv sa = (op,sb) ==>
  ?buf sm src sn.
    compile_alloc_buffer (type_memory_bytes ce dty) sa = (buf,sm) /\
    unwrap_value ce vv sm = (src,sn) /\
    compile_store_memory ce src buf.buf_operand dty sty sn = ((),sb) /\
    op = buf.buf_operand
Proof
  strip_tac >>
  gvs[compile_ifexp_arm_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem ifexp_widen_vv_post_alloc_frame:
  compile_ifexp_arm ce dty sty vv sm = (armop,armend) /\
  vv_post H ctx func ce cx e es sa sm s0 ee tv vv s /\
  stmt_state_rel H ctx func ce cx ee u /\
  u.vs_memory = s.vs_memory /\
  contract_storage u = contract_storage s /\
  contract_transient u = contract_transient s /\
  eval_operand (vv_operand vv) u = eval_operand (vv_operand vv) s /\
  EVERY (\op. eval_operand op u = eval_operand op s) (vv_refs vv) /\
  (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s) /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
    FLOOKUP u.vs_allocas aid = SOME entry) /\
  (!n b sz. local_region ce ee.scopes u n b sz <=>
            local_region ce ee.scopes s n b sz) /\
  sm.cs_next_id <= sn.cs_next_id ==>
  vv_post H ctx func ce cx e es sa sn s0 ee tv vv u
Proof
  strip_tac >>
  qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  `vv_holds ce cx (post_value_type ce e) tv vv ee u` by
    (irule vv_holds_vars_frame >> goal_assum (drule_at Any) >> simp[] >>
     qpat_assum `stmt_state_rel H ctx func ce cx ee s`
       (assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
     qpat_assum `stmt_state_rel H ctx func ce cx ee u`
       (assume_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero) >>
     fs[loweringStateRelDefsTheory.immutable_base_zero_def]) >>
  `vv_at ce cx (post_value_type ce e) sa sn ee tv vv u` by
    (irule exprSimVVFrameTheory.vv_at_alloc_mono_frame >>
     qexistsl [`s`, `sm`] >> simp[]) >>
  `post_value_type ce e <> expr_type e ==>
    vv_own ce cx (post_value_type ce e) sa sn ee tv vv u` by
    (strip_tac >>
     irule exprSimVVFrameTheory.vv_own_alloc_mono_frame >>
     qexistsl [`s`, `sm`] >> simp[]) >>
  `locals_kept ce es ee s0 u` by
    (irule locals_kept_mem_tail >> goal_assum (drule_at Any) >> simp[]) >>
  `vv_storage_live H cx vv ee s ==> vv_storage_live H cx vv ee u` by
    (Cases_on `vv` >> fs[contextTheory.vv_operand_def]) >>
  `~expr_has_effect e ==> pure_frame ce func es sa s0 u` by
    (strip_tac >> irule pure_frame_mem_tail >> qexists_tac `s` >> simp[]) >>
  `vv_place_ptr ce cx ee u tv vv` by
    (irule vv_place_ptr_region_frame >> conj_tac
     >- (Cases_on `vv` >> fs[vv_holds_def] >>
         BasicProvers.every_case_tac >>
         fs[storage_holds_def, immutable_holds_def] >> metis_tac[]) >>
     qexists_tac `s` >> simp[]) >>
  simp[vv_post_def] >> rpt strip_tac >> metis_tac[]
QED

Theorem ifexp_widen_alloc_resources_frame:
  compile_ifexp_arm cenv t lt vv sm = (op,sb) /\
  ~is_word_type (post_value_type cenv e) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!v. read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
  vv_store_bound cx (post_value_type cenv e) lt ee tv vv s /\
  (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
     ptr_buf_ok cenv e op0 G s) /\
  (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
     ptr_buf_ok cenv e p.ptr_operand G s) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   ?val. read_result cx tv ee = (INL val,ee) /\
     !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
            eval_operand (vv_operand vv) s = SOME w ==>
       w2n w + type_memory_size rt <= lo /\
       (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
          val_in_memory rt val (w2n w) mem)) /\
  eval_operand (vv_operand vv) q = eval_operand (vv_operand vv) s /\
  op_taint tq (vv_operand vv) = op_taint tn (vv_operand vv) /\
  op_prov Gq (vv_operand vv) = op_prov G (vv_operand vv) /\
  (!x. vv_operand vv = Var x ==> FLOOKUP Gq x = FLOOKUP G x) /\
  q.vs_memory = s.vs_memory /\ q.vs_accounts = s.vs_accounts /\
  q.vs_call_ctx = s.vs_call_ctx /\ q.vs_transient = s.vs_transient /\
  tq.t_stor = tn.t_stor /\ tq.t_trans = tn.t_trans /\
  s.vs_alloca_next <= q.vs_alloca_next /\ lo <= s.vs_alloca_next /\
  (!i. i < s.vs_alloca_next ==> (i IN tq.t_mem <=> i IN tn.t_mem)) ==>
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee Gq tq q /\
  vv_store_bound cx (post_value_type cenv e) lt ee tv vv q /\
  (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
     ptr_buf_ok cenv e op0 Gq q) /\
  (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
     ptr_buf_ok cenv e p.ptr_operand Gq q) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   ?val. read_result cx tv ee = (INL val,ee) /\
     !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
            eval_operand (vv_operand vv) q = SOME w ==>
       w2n w + type_memory_size rt <= lo /\
       (!mem. mem_agree_outside tq.t_mem q.vs_memory mem ==>
          val_in_memory rt val (w2n w) mem))
Proof
  strip_tac >>
  `!v p. val_wf rty v /\
      (val_store_size rty v = 0 \/ p + val_store_size rty v <= s.vs_alloca_next) /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory rty v p m) ==>
      !m. mem_agree_outside tq.t_mem q.vs_memory m ==> val_in_memory rty v p m` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     rpt gen_tac >> disch_tac >> irule robust_val_in_memory_exterior_frame >>
     conj_tac >- simp[] >>
     map_every qexists_tac [`s.vs_memory`, `q.vs_memory`, `tn.t_mem`, `tq.t_mem`,
                   `{i | s.vs_alloca_next <= i}`] >>
     simp[] >> rpt strip_tac >>
     mp_tac (Q.SPECL [`rty`, `v`] val_footprint_le_store_size) >> decide_tac) >>
  conj_tac >- suspend "pointer" >>
  conj_tac >- suspend "bound" >>
  conj_tac >- (rpt strip_tac >> Cases_on `vv` >> gvs[vv_operand_def, ptr_buf_ok_def] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >> Cases_on `vv` >> gvs[vv_operand_def, ptr_buf_ok_def] >> metis_tac[]) >>
  suspend "ctor"
QED

Resume ifexp_widen_alloc_resources_frame[pointer]:
  Cases_on `vv` >> gvs[vv_operand_def, ptr_vv_ok_def, ptr_val_ok_def] >>
  TRY (rename1 `p.ptr_operand` >> Cases_on `p.ptr_location` >>
       gvs[] >> NO_TAC) >>
  gvs[ptr_mem_ok_def] >> rpt strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac >>
  `!v off. value_has_type rty v /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory rty v off m) ==>
     val_wf rty v` by
    (rpt strip_tac >> irule (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >>
     simp[] >> qexistsl_tac [`s.vs_memory`,`off`] >> simp[mem_agree_outside_def]) >>
  gvs[vv_store_bound_def] >> metis_tac[]
QED
Resume ifexp_widen_alloc_resources_frame[bound]:
  qpat_x_assum `vv_store_bound _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `eval_operand _ q = _` mp_tac >>
  qpat_x_assum `s.vs_alloca_next <= q.vs_alloca_next` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  Cases_on `vv` >> simp[vv_operand_def, vv_store_bound_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED
Resume ifexp_widen_alloc_resources_frame[ctor]:
  strip_tac >>
  qpat_x_assum `cenv.ce_is_ctor /\ _ ==> _` mp_tac >>
  simp[] >> strip_tac >> qexists_tac `val` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> simp[] >> strip_tac >>
  `val_wf rty val` by
    (irule (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >> simp[] >>
     qexistsl_tac [`s.vs_memory`,`w2n (w:256 word)`] >> simp[mem_agree_outside_def]) >>
  `val_footprint rty val <= type_memory_size rty` by
    simp[val_footprint_le] >>
  rpt strip_tac >> irule robust_val_in_memory_exterior_frame >>
  conj_tac >- simp[] >>
  map_every qexists_tac [`s.vs_memory`, `q.vs_memory`, `tn.t_mem`, `tq.t_mem`,
                        `{i | s.vs_alloca_next <= i}`] >>
  simp[] >> rpt strip_tac >> decide_tac
QED
Finalise ifexp_widen_alloc_resources_frame

(* Concrete allocation boundary; the cursor update is deliberately separate
   from execution of the instruction body. *)
Theorem ifexp_widen_alloc_boundary:
  compile_ifexp_arm cenv t src_ty vv sm = (op,sb) /\
  compile_alloc_buffer n sm = (buf,sc) /\ buf.buf_operand = Var out /\
  FLOOKUP s.vs_allocas sm.cs_next_id = NONE /\ n < dimword (:256) /\
  step_inst_base (mk_inst sm.cs_next_id ALLOCA [Lit (n2w n)] [out]) s = OK az /\
  q = az with vs_inst_idx := SUC s.vs_inst_idx /\
  Ga = step_prov PG G (mk_inst sm.cs_next_id ALLOCA [Lit (n2w n)] [out]) az /\
  ta = step_taint (mk_inst sm.cs_next_id ALLOCA [Lit (n2w n)] [out]) s az tn /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) ==>
  q.vs_memory = s.vs_memory /\ q.vs_accounts = s.vs_accounts /\
  q.vs_call_ctx = s.vs_call_ctx /\ q.vs_transient = s.vs_transient /\
  q.vs_immutables = s.vs_immutables /\ q.vs_labels = s.vs_labels /\
  q.vs_current_bb = s.vs_current_bb /\ q.vs_halted = s.vs_halted /\
  q.vs_inst_idx = SUC s.vs_inst_idx /\
  q.vs_alloca_next = s.vs_alloca_next + n /\
  s.vs_alloca_next <= q.vs_alloca_next /\
  eval_operand (vv_operand vv) q = eval_operand (vv_operand vv) s /\
  (!x. not_fresh_at sm x ==>
    lookup_var x q = lookup_var x s /\ FLOOKUP Ga x = FLOOKUP G x /\
    op_taint ta (Var x) = op_taint tn (Var x)) /\
  ta.t_stor = tn.t_stor /\ ta.t_trans = tn.t_trans /\ ta.t_imm = tn.t_imm /\
  (!i. i < s.vs_alloca_next ==> (i IN ta.t_mem <=> i IN tn.t_mem)) /\
  Ga = G |+ (out,(s.vs_alloca_next,n)) /\
  ta = tn with <|t_mem := tn.t_mem UNION
      {i | s.vs_alloca_next <= i /\ i < s.vs_alloca_next+n};
      t_var := tn.t_var |+ (out,{})|>
Proof
  strip_tac >>
  `az = update_var out (n2w s.vs_alloca_next)
    (s with <|vs_allocas := s.vs_allocas |+
      (sm.cs_next_id,(s.vs_alloca_next,n));
      vs_alloca_next := s.vs_alloca_next+n|>)` by
    (drule_all step_alloca_fresh >> disch_then (qspec_then `out` mp_tac) >> gvs[]) >>
  `new_site_bytes s az =
      {i | s.vs_alloca_next <= i /\ i < s.vs_alloca_next+n}` by
    (rw[new_site_bytes_def, update_var_def, FLOOKUP_UPDATE,
        pred_setTheory.EXTENSION] >>
     gvs[AllCaseEqs(), FLOOKUP_DEF] >> eq_tac
     >- (strip_tac >> gvs[] >> decide_tac) >>
     strip_tac >> qexistsl [`sm.cs_next_id`, `s.vs_alloca_next`, `n`] >> simp[]) >>
  `Ga = G |+ (out,(s.vs_alloca_next,n)) /\
   ta = tn with <|t_mem := tn.t_mem UNION
      {i | s.vs_alloca_next <= i /\ i < s.vs_alloca_next+n};
      t_var := tn.t_var |+ (out,{})|>` by
    (simp[step_prov_def, out_prov_def, set_prov_def, mk_inst_def,
       update_var_def, FLOOKUP_UPDATE, step_taint_def, mem_taint_def,
       step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
       range_bytes_def, written_taint_def, set_var_taint_def, out_taint_def,
       eval_operand_def, store_taint_def, imm_taint_def, adopt_reset_def] >>
     simp[taint_component_equality]) >>
  `!x. not_fresh_at sm x ==> x <> out` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     simp[compile_alloc_buffer_def, emit_op_def, comp_bind_def, comp_return_def,
       comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
     strip_tac >> gvs[not_fresh_at_def, ASCIInumbersTheory.toString_11] >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  qpat_x_assum `Ga = step_prov _ _ _ _` kall_tac >>
  qpat_x_assum `ta = step_taint _ _ _ _` kall_tac >>
  gvs[update_var_def] >>
  simp[lookup_var_def, FLOOKUP_UPDATE, op_taint_def] >>
  Cases_on `vv_operand vv` >> simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem ifexp_widen_alloc_boundary_general:
  compile_ifexp_arm cenv t src_ty vv sm = (op,sb) /\
  compile_alloc_buffer n sm = (buf,sc) /\ buf.buf_operand = Var out /\
  n < dimword (:256) /\
  step_inst_base (mk_inst sm.cs_next_id ALLOCA [Lit (n2w n)] [out]) s = OK az /\
  q = az with vs_inst_idx := SUC s.vs_inst_idx /\
  Ga = step_prov PG G (mk_inst sm.cs_next_id ALLOCA [Lit (n2w n)] [out]) az /\
  ta = step_taint (mk_inst sm.cs_next_id ALLOCA [Lit (n2w n)] [out]) s az tn /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) ==>
  q.vs_memory = s.vs_memory /\ q.vs_accounts = s.vs_accounts /\
  q.vs_call_ctx = s.vs_call_ctx /\ q.vs_transient = s.vs_transient /\
  q.vs_immutables = s.vs_immutables /\ q.vs_labels = s.vs_labels /\
  q.vs_current_bb = s.vs_current_bb /\ q.vs_halted = s.vs_halted /\
  q.vs_inst_idx = SUC s.vs_inst_idx /\
  s.vs_alloca_next <= q.vs_alloca_next /\
  eval_operand (vv_operand vv) q = eval_operand (vv_operand vv) s /\
  op_prov Ga (vv_operand vv) = op_prov G (vv_operand vv) /\
  op_taint ta (vv_operand vv) = op_taint tn (vv_operand vv) /\
  (!x. not_fresh_at sm x ==>
    lookup_var x q = lookup_var x s /\ FLOOKUP Ga x = FLOOKUP G x /\
    op_taint ta (Var x) = op_taint tn (Var x)) /\
  (!x. vv_operand vv = Var x ==> FLOOKUP Ga x = FLOOKUP G x) /\
  ta.t_stor = tn.t_stor /\ ta.t_trans = tn.t_trans /\ ta.t_imm = tn.t_imm /\
  (!i. i < s.vs_alloca_next ==> (i IN ta.t_mem <=> i IN tn.t_mem))
Proof
  strip_tac >>
  `!x. not_fresh_at sm x ==> x <> out` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     simp[compile_alloc_buffer_def, emit_op_def, comp_bind_def, comp_return_def,
       comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
     strip_tac >> gvs[not_fresh_at_def, ASCIInumbersTheory.toString_11] >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  Cases_on `FLOOKUP s.vs_allocas sm.cs_next_id`
  >- (drule_all ifexp_widen_alloc_boundary >> strip_tac >>
      gvs[] >> Cases_on `vv_operand vv` >>
      simp[op_prov_def, op_taint_def, FLOOKUP_UPDATE] >> metis_tac[]) >>
  PairCases_on `x` >>
  `az = update_var out (n2w x0) s` by
    (gvs[step_inst_base_opcode_eqs, mk_inst_def, exec_alloca_def]) >>
  `new_site_bytes s az = {}` by
    (simp[new_site_bytes_def, update_var_def, FLOOKUP_DEF,
          pred_setTheory.EXTENSION] >> metis_tac[]) >>
  `Ga = G |+ (out,(x0,x1)) /\ ta = tn with t_var := tn.t_var |+ (out,{})` by
    (simp[step_prov_def, out_prov_def, set_prov_def, mk_inst_def,
       update_var_def, FLOOKUP_UPDATE, step_taint_def, mem_taint_def,
       step_writes_def, codegenRelTheory.source_memory_write_ranges_def,
       range_bytes_def, written_taint_def, set_var_taint_def, out_taint_def,
       eval_operand_def, store_taint_def, imm_taint_def, adopt_reset_def] >>
     simp[taint_component_equality]) >>
  qpat_x_assum `Ga = step_prov _ _ _ _` kall_tac >>
  qpat_x_assum `ta = step_taint _ _ _ _` kall_tac >>
  gvs[update_var_def] >>
  simp[lookup_var_def, FLOOKUP_UPDATE, op_taint_def] >>
  Cases_on `vv_operand vv` >>
  simp[eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, op_prov_def, op_taint_def] >>
  metis_tac[]
QED

Theorem ifexp_widen_source_resources:
  compile_ifexp_arm cenv dstty armty vv sm = (op,sb) /\
  is_bytestring_type t /\ ~is_word_type t /\
  evaluate_type (get_tenv cx) t = SOME rt /\
  value_has_type rt v /\ type_memory_size rt < 2**64 /\
  ptr_val_ok cx t v src G tn s /\ eval_operand src s = SOME a ==>
  ?x len n.
    src = Var x /\ lookup_var x s = SOME a /\
    n = 32 + 32*((len+31) DIV 32) /\ n = val_store_size rt v /\
    val_footprint rt v <= n /\ n <= type_memory_size rt /\
    len+31 < dimword(:256) /\ n < dimword(:256) /\
    mload (w2n a) s = n2w len /\ ptr_covers G tn x s n /\
    (!i. w2n a <= i /\ i < w2n a+32 ==> i NOTIN tn.t_mem)
Proof
  strip_tac >>
  `(?k. rt = BaseTV (BytesT (Dynamic k))) \/
   (?k. rt = BaseTV (StringT k))` by metis_tac[bytestring_type_value] >>
  `op_taint tn src = {}` by fs[ptr_val_ok_def] >>
  `(!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
       val_in_memory rt v (w2n a) mem) /\
   (val_footprint rt v <> 0 ==> ?x b sz. src = Var x /\
       FLOOKUP G x = SOME (b,sz) /\ b <= w2n a /\
       w2n a + val_store_size rt v <= b+sz)` by
    (fs[ptr_val_ok_def, ptr_mem_ok_def] >> metis_tac[]) >>
  Cases_on `v` >> gvs[value_has_type_def] >>
  rename1 `LENGTH payload <= k` >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      mem_word_at (w2n a) mem = n2w (LENGTH payload)` by
    (rpt strip_tac >> first_x_assum drule >> simp[val_in_memory_def]) >>
  `!i. w2n a <= i /\ i < w2n a+32 ==> i NOTIN tn.t_mem` by
    (drule robust_mem_word_at_clean >> simp[]) >>
  `mload (w2n a) s = n2w (LENGTH payload)` by
    (qpat_x_assum `!mem. _ ==> mem_word_at _ _ = _`
       (qspec_then `s.vs_memory` mp_tac) >>
     simp[mem_agree_outside_def, mem_word_at_eq_mload]) >>
  gvs[val_footprint_def, val_store_size_def] >>
  qexists `LENGTH payload` >>
  `32 * word_size (LENGTH payload) + 32 <= 32 * word_size k + 32` by
    (imp_res_tac word_size_monotone >> decide_tac) >>
  `LENGTH payload <= 32 * word_size (LENGTH payload)` by
    simp[word_size_capacity] >>
  gvs[type_memory_size_def, ptr_covers_def, eval_operand_def,
      word_size_def, wordsTheory.dimword_def]
QED

Theorem ifexp_widen_arm_step_full:
  (* The shared joint unwrap_value lemma on H (r8, family form), here a
     premise until it lands. *)
  (!ty e sa vv sm sb op sc es ee s0 s tv rty G tn Gi ti st0.
    compile_expr cenv ty e sa = (vv,sm) /\
    sm.cs_next_var <= sb.cs_next_var /\ sm.cs_next_id <= sb.cs_next_id /\
    unwrap_value cenv vv sb = (op,sc) /\
    local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
    MAP FDOM es.scopes = MAP FDOM ee.scopes /\
    sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
    fn_has_code sb sc func /\ fn_inst_ids_distinct func /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
    (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
      ~is_word_type (post_value_type cenv e) ==>
      type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
      type_memory_size rt < 2**64) /\
    evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
    (!v. read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
    storage_trace_domain cx st0 ee.storage_trace /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
       ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
    vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv s /\
    alloca_history func s /\ s0.vs_alloca_next <= s.vs_alloca_next /\
    ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\
    s.vs_inst_idx = LENGTH sb.cs_current_insts /\
    ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
    (!t op0. vv = StackValue t op0 /\ ~is_word_type (post_value_type cenv e) ==>
      ptr_buf_ok cenv e op0 G s) /\
    (!t p. vv = LocatedValue t p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok cenv e p.ptr_operand G s) /\
    (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
     ?val. read_result cx tv ee = (INL val, ee) /\
           !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                  eval_operand (vv_operand vv) s = SOME w ==>
                  w2n w + type_memory_size rt <= lo /\
                  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                         val_in_memory rt val (w2n w) mem)) /\
    ghost_kept_at lo cenv es sa Gi ti s0 G tn /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
    ?v z G' tn'.
      ((!off len. off + len <= lo ==>
         mem_bytes_at off len z.vs_memory = mem_bytes_at off len s.vs_memory) /\
       (!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem)) /\
      read_result cx tv ee = (INL v, ee) /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
         gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
           (s, G, tn) [] (OK z, G', tn') /\
         expr_post H ctx func cenv cx e es sa sc s0 ee v op z /\
         ghost_inv_at (DF H) lo d cenv cx ee G' tn' z) /\
      (~is_word_type (post_value_type cenv e) ==>
       vv_at cenv cx (post_value_type cenv e) sa sc ee tv
         (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
      (~is_word_type (post_value_type cenv e) ==>
       vv_at cenv cx (post_value_type cenv e) sa sm ee tv
         (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z \/
       vv_at cenv cx (post_value_type cenv e) sb sc ee tv
         (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
      expr_store_bound cx (post_value_type cenv e) v op z /\
      z.vs_current_bb = sc.cs_current_bb /\
      z.vs_inst_idx = LENGTH sc.cs_current_insts /\
      alloca_history func z /\ s.vs_alloca_next <= z.vs_alloca_next /\
      s0.vs_alloca_next <= z.vs_alloca_next /\
      ptr_val_ok cx (post_value_type cenv e) v op G' tn' z /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G' z) /\
      (~is_word_type (post_value_type cenv e) ==>
       !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
              eval_operand op z = SOME w ==>
              type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next) /\
      ghost_kept_at lo cenv es sa Gi ti s0 G' tn' /\
      (!x. not_fresh_at sb x ==>
           lookup_var x z = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
           op_taint tn' (Var x) = op_taint tn (Var x)) /\
      wb_frame cenv ee ee sb s z /\
      ghost_kept_at lo cenv ee sb G tn s G' tn') /\
  (* ifexp_alloca_origin_ptr_edge *)
  (!s ctx lo fn bb id n p u D explicit PG G tn.
    ~s.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
    lo <= s.vs_alloca_next /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME (mk_inst id ALLOCA [Lit n] [p]) /\
    step_inst_base (mk_inst id ALLOCA [Lit n] [p]) s = OK u ==>
    gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
       step_prov PG G (mk_inst id ALLOCA [Lit n] [p]) u,
       step_taint (mk_inst id ALLOCA [Lit n] [p]) s u tn)) /\
  (* compile_alloc_buffer_ghost_frame_at *)
  (!H D lo ctx fn cenv cx es sa sb n buf sc s out u d PG G tn.
      stmt_state_rel (H:(bool # 256 word # type_value) list # num list)
        ctx fn cenv cx es s /\
      ghost_inv_at D lo d cenv cx es G tn s /\
      local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sb.cs_next_var /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
      compile_alloc_buffer n sb = (buf,sc) /\ fn_has_code sb sc fn /\
      buf.buf_operand = Var out /\ n < dimword (:256) /\
      step_inst_base (mk_inst sb.cs_next_id ALLOCA [Lit (n2w n)] [out]) s = OK u ==>
      ghost_inv_at D lo d cenv cx es
        (step_prov PG G (mk_inst sb.cs_next_id ALLOCA [Lit (n2w n)] [out]) u)
        (step_taint (mk_inst sb.cs_next_id ALLOCA [Lit (n2w n)] [out]) s u tn) u) /\
  (* compile_alloc_buffer_kept_frame_at *)
  (!H lo ctx fn cenv cx e es sa sb s0 es' tv vv s n buf sc out u PG G0 tn0 G tn.
      vv_post (H:(bool # 256 word # type_value) list # num list)
        ctx fn cenv cx e es sa sb s0 es' tv vv s /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      lo <= s.vs_alloca_next /\
      local_ptrs_reserved cenv sa /\ MAP FDOM es.scopes = MAP FDOM es'.scopes /\
      sa.cs_next_var <= sb.cs_next_var /\
      compile_alloc_buffer n sb = (buf,sc) /\ buf.buf_operand = Var out /\
      n < dimword (:256) /\
      step_inst_base (mk_inst sb.cs_next_id ALLOCA [Lit (n2w n)] [out]) s = OK u ==>
      ghost_kept_at lo cenv es sa G0 tn0 s0
        (step_prov PG G (mk_inst sb.cs_next_id ALLOCA [Lit (n2w n)] [out]) u)
        (step_taint (mk_inst sb.cs_next_id ALLOCA [Lit (n2w n)] [out]) s u tn)) /\
  (* compile_store_bytestring_origin_ptr_path *)
  (!lo explicit ctx fn PG sa sb src dst G tn s a b len n bb.
      compile_store_bytestring (Var src) (Var dst) sa = ((),sb) /\
      not_fresh_at sa src /\ not_fresh_at sa dst /\
      lookup_var src s = SOME a /\ lookup_var dst s = SOME b /\
      n = 32 + 32 * ((len+31) DIV 32) /\
      len+31 < dimword(:256) /\ n < dimword(:256) /\
      mload (w2n a) s = n2w len /\
      ptr_covers G tn src s n /\ ptr_covers G tn dst s n /\
      (!i. w2n a <= i /\ i < w2n a+32 ==> i NOTIN tn.t_mem) /\
      allocas_from lo s /\ lo <= s.vs_alloca_next /\
      run_inst_seq_mem_ok (emitted_insts sa sb) s /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions) ==>
      ?Gf tnf sf.
        (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
          (OK (sf with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sb)),Gf,tnf)) /\
        run_inst_seq (emitted_insts sa sb) s = OK sf /\
        tnf.t_imm = tn.t_imm /\ sf.vs_call_ctx = s.vs_call_ctx /\
        sf.vs_accounts = s.vs_accounts /\ sf.vs_transient = s.vs_transient /\
        sf.vs_memory = (mcopy (w2n b) (w2n a) n s).vs_memory /\
        tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
        tnf.t_mem = (tn.t_mem DIFF {i | w2n b <= i /\ i < w2n b+n}) UNION
          {w2n b+i | i < n /\ w2n a+i IN tn.t_mem} /\
        (!p. not_fresh_at sa p ==>
          lookup_var p sf = lookup_var p s /\ FLOOKUP Gf p = FLOOKUP G p /\
          op_taint tnf (Var p) = op_taint tn (Var p))) /\
  compile_expr cenv ty e sa = (vv,sm) /\
  (is_word_type (post_value_type cenv e) ==> is_word_type (expr_type e)) /\
  compile_ifexp_arm cenv t (lowered_value_type cenv e) vv sm = (op,sb) /\
  ~is_word_type t /\ ~same_memory_layout cenv (lowered_value_type cenv e) t /\
  is_bytestring_type t /\ is_bytestring_type (lowered_value_type cenv e) /\
  arg_type_fits (lowered_value_type cenv e) t /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (e = a \/ e = b) /\
  is_bytestring_type (post_value_type cenv e) /\
  arg_type_fits (post_value_type cenv e) t /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv /\
  (!v. read_result cx tva ee = (INL v,ee) ==> value_has_type ptv v) /\
  (!ty' tvt. evaluate_type (get_tenv cx) ty' = SOME tvt ==>
     type_memory_bytes cenv ty' = type_memory_size tvt) /\
  (!tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ ~is_word_type t ==>
     type_memory_size tvt < 2 ** 64) /\
  evaluate_type (get_tenv cx) t = SOME rty /\
  (!v. read_result cx tva ee = (INL v,ee) ==> value_has_type rty v) /\
  MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     vv_post H ctx func cenv cx e es1 sa sm u ee tva vv z /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn z) /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tva vv z /\
  z.vs_current_bb = sm.cs_current_bb /\
  z.vs_inst_idx = LENGTH sm.cs_current_insts /\ ~z.vs_halted /\
  alloca_history func z /\ u.vs_alloca_next <= z.vs_alloca_next /\
  ptr_vv_ok cx (post_value_type cenv e) tva vv ee G tn z /\
  (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
     ptr_buf_ok cenv e op0 G z) /\
  (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
     ptr_buf_ok cenv e p.ptr_operand G z) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   ?val. read_result cx tva ee = (INL val,ee) /\
         !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                eval_operand (vv_operand vv) z = SOME w ==>
                w2n w + type_memory_size rt <= lo /\
                (!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
                       val_in_memory rt val (w2n w) mem)) /\
  ghost_kept_at lo cenv es1 sa G1 tn1 u G tn ==>
  ?v z' Gz tf.
    read_result cx tva ee = (INL v,ee) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
         (z, G, tn) [] (OK z', Gz, tf) /\
       expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z' /\
       ghost_inv_at (DF H) lo d cenv cx ee Gz tf z') /\
    (~is_word_type t ==>
     vv_at cenv cx t sa sb ee tva (LocatedValue t (mk_ptr op LocMemory)) z') /\
    expr_store_bound cx t v op z' /\
    z'.vs_current_bb = sb.cs_current_bb /\
    z'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func z' /\ u.vs_alloca_next <= z'.vs_alloca_next /\
    ptr_val_ok cx t v op Gz tf z' /\
    (~is_word_type t ==>
     !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op Gz z') /\
    (~is_word_type t ==>
     !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
            eval_operand op z' = SOME w ==>
            type_memory_size rt = 0 \/
            w2n w + type_memory_size rt <= z'.vs_alloca_next) /\
    ghost_kept_at lo cenv es1 sa G1 tn1 u Gz tf /\
    ctor_immutable_kept lo [] cenv cx z tn z' tf
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "unwrap")
    (CONJUNCTS_THEN2 (mk_asm "edge")
      (CONJUNCTS_THEN2 (mk_asm "alloc_ghost")
        (CONJUNCTS_THEN2 (mk_asm "alloc_kept")
          (CONJUNCTS_THEN2 (mk_asm "copy")
            (map_every assume_tac o CONJUNCTS)))))) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    gvs[storage_trace_domain_def] >>
  `stmt_state_rel (storage_trace_horizon ee.storage_trace) ctx func cenv cx ee z` by
    (first_x_assum drule >> simp[vv_post_def] >> metis_tac[]) >>
  drule_all ifexp_widen_copy_parts >> strip_tac >>
  rename1 `compile_alloc_buffer (type_memory_bytes cenv t) sm = (buf,salloc)` >>
  `compile_store_bytestring src buf.buf_operand sn = ((),sb)` by
    gvs[compile_store_memory_def] >>
  `cs_extends sn sb` by
    (qpat_x_assum `compile_store_bytestring _ _ _ = _` mp_tac >>
     simp[compile_store_bytestring_def, compile_bytestring_copy_len_def, compile_bytestring_rounded_len_def,
       emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
     strip_tac >> gvs[cs_extends_def, same_blocks_def,
       rich_listTheory.IS_PREFIX_APPEND]) >>
  `cs_extends sm salloc /\ cs_extends salloc sn` by
    (conj_tac >- (drule compile_alloc_buffer_extends >> simp[]) >>
     drule unwrap_value_extends >> simp[]) >>
  `fn_has_code sm salloc func /\ fn_has_code salloc sn func /\ fn_has_code sn sb func` by
    (map_every (fn s => asm_x s kall_tac)
       ["unwrap", "edge", "alloc_ghost", "alloc_kept", "copy"] >>
     metis_tac[fn_has_code_split, cs_extends_trans]) >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `type_memory_bytes cenv t = type_memory_size rty` by simp[] >>
  `type_memory_size rty < 2 ** 64` by simp[] >>
  `~is_word_type (post_value_type cenv e)` by metis_tac[is_bytestring_word_type] >>
  `type_memory_bytes cenv (post_value_type cenv e) = type_memory_size ptv` by simp[] >>
  `type_memory_size ptv < 2 ** 64` by
    (mp_tac (Q.SPECL [`cenv`,`post_value_type cenv e`,`t`]
       memoryLocalRhsPropsTheory.arg_type_fits_bytestring_memory_bytes) >>
     simp[] >> strip_tac >> irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
     qexists `type_memory_size rty` >>
     simp[] >> qpat_assum `type_memory_size rty < 2 ** 64` mp_tac >> simp[NoAsms]) >>
  `type_memory_bytes cenv t < dimword (:256)` by
    (qpat_x_assum `type_memory_size rty < _` mp_tac >>
     qpat_x_assum `type_memory_bytes cenv t = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[wordsTheory.dimword_def] >> decide_tac) >>
  drule_all buffer_alloc_code >> strip_tac >>
  drule_all literal_alloc_buffer_run >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sm salloc) z = OK az` >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee az` by
    (gen_tac >> strip_tac >>
     `stmt_state_rel H ctx func cenv cx ee z` by
       (first_x_assum drule >> simp[vv_post_def] >> metis_tac[]) >>
     drule_all literal_alloc_buffer_run >> strip_tac >> gvs[]) >>
  `emitted_insts sm salloc =
     [mk_inst sm.cs_next_id ALLOCA [Lit (n2w (type_memory_bytes cenv t))] [p]] /\
   salloc.cs_current_bb = sm.cs_current_bb /\
   salloc.cs_current_insts = sm.cs_current_insts ++
     [mk_inst sm.cs_next_id ALLOCA [Lit (n2w (type_memory_bytes cenv t))] [p]]` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     simp[compile_alloc_buffer_def, emit_op_def, comp_bind_def, comp_return_def,
       comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
     strip_tac >> gvs[emitted_insts_def, rich_listTheory.DROP_APPEND1]) >>
  `step_inst_base (mk_inst sm.cs_next_id ALLOCA
     [Lit (n2w (type_memory_bytes cenv t))] [p]) z = OK az` by
    gvs[run_inst_seq_def, AllCaseEqs()] >>
  qabbrev_tac `ai = mk_inst sm.cs_next_id ALLOCA
    [Lit (n2w (type_memory_bytes cenv t))] [p]` >>
  qabbrev_tac `Ga = step_prov PG G ai az` >>
  qabbrev_tac `ta = step_taint ai z az tn` >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    (qpat_assum `compile_expr _ _ _ _ = _`
       (mp_then Any mp_tac (CONJUNCT1 compiler_compile_var)) >> simp[]) >>
  `salloc.cs_next_var >= sm.cs_next_var /\
   salloc.cs_next_id >= sm.cs_next_id` by
    (qspecl_then [`type_memory_bytes cenv t`, `sm`] mp_tac
       ci_mono_compile_alloc_buffer >> simp[ci_mono_def]) >>
  `allocas_from lo z /\ lo <= z.vs_alloca_next` by
    (qpat_x_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` drule >>
     simp[ghost_inv_at_def] >> rpt strip_tac >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       ghost_inv_at (DF H) lo d cenv cx ee Ga ta az` by
    (gen_tac >> strip_tac >>
     simp_tac bool_ss [Abbr `Ga`, Abbr `ta`, Abbr `ai`] >>
     asm "alloc_ghost" irule
     >- (simp[] >> conj_tac >- (qexists `sa` >> simp[]) >>
         qexistsl [`storage_trace_horizon ee.storage_trace`, `ctx`, `func`] >> simp[]) >>
     qpat_x_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` drule >>
     simp[]) >>
  `az.vs_call_ctx = z.vs_call_ctx /\ az.vs_accounts = z.vs_accounts /\
   az.vs_transient = z.vs_transient /\ az.vs_immutables = z.vs_immutables /\
   az.vs_current_bb = z.vs_current_bb /\ az.vs_inst_idx = z.vs_inst_idx /\
   az.vs_halted = z.vs_halted /\ az.vs_labels = z.vs_labels /\
   z.vs_alloca_next <= az.vs_alloca_next` by
    (qpat_x_assum `step_inst_base _ z = OK az` mp_tac >>
     simp_tac bool_ss [Abbr `ai`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[step_inst_base_def, mk_inst_def, eval_operands_def, eval_operand_def,
       exec_alloca_def, update_var_def] >>
     Cases_on `FLOOKUP z.vs_allocas sm.cs_next_id` >> simp[] >>
     TRY (PairCases_on `x` >> simp[]) >> strip_tac >> gvs[]) >>
  `!n b k. local_region cenv ee.scopes az n b k <=>
            local_region cenv ee.scopes z n b k` by
    (rpt gen_tac >> eq_tac
     >- (strip_tac >> irule local_region_frame >>
         conj_tac
         >- (qexists `func` >>
             qpat_x_assum `stmt_state_rel _ _ _ _ _ ee z` mp_tac >>
             POP_ASSUM_LIST (K all_tac) >>
             simp[stmt_state_rel_def, state_rel_def]) >>
         qexistsl [`sm`, `ee.scopes`, `az`] >> simp[]) >>
     strip_tac >> irule local_region_frame_fwd >>
     qexistsl [`z`, `sm`, `ee.scopes`] >> simp[]) >>
  `EVERY (\r. eval_operand r az = eval_operand r z) (vv_refs vv)` by
    (drule_all exprOperandRefsTheory.compiler_compile_refs_not_fresh >>
     simp[listTheory.EVERY_MEM] >> strip_tac >>
     Cases >> simp[eval_operand_def] >> rpt strip_tac >> res_tac) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       vv_post H ctx func cenv cx e es1 sa sm u ee tva vv az` by
    (gen_tac >> strip_tac >> irule ifexp_widen_vv_post_alloc_frame >>
     conj_tac >- (first_x_assum drule >> simp[]) >>
     qexistsl [`sb`, `op`, `t`, `z`, `sm`, `lowered_value_type cenv e`] >>
     simp[] >> rpt conj_tac
     >- (rpt strip_tac >> first_x_assum irule >>
         irule freshWritesTheory.not_fresh_at_mono >> qexists `sa` >> simp[])
     >- simp[contract_storage_def]
     >- simp[contract_transient_def] >>
     Cases_on `vv_operand vv` >> simp[eval_operand_def] >>
     first_x_assum irule >> first_x_assum irule >> simp[]) >>
  `ghost_kept_at lo cenv es1 sa G1 tn1 u Ga ta` by
    (simp_tac bool_ss [Abbr `Ga`, Abbr `ta`, Abbr `ai`] >>
     asm "alloc_kept" irule >>
     simp[] >>
     qexistsl [`storage_trace_horizon ee.storage_trace`, `ctx`, `cx`, `e`,
       `ee`, `func`, `tva`, `vv`] >> simp[] >>
     qpat_x_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` drule >> simp[]) >>
  qabbrev_tac `q = az with vs_inst_idx := SUC z.vs_inst_idx` >>
  `q.vs_memory = z.vs_memory /\ q.vs_accounts = z.vs_accounts /\
   q.vs_call_ctx = z.vs_call_ctx /\ q.vs_transient = z.vs_transient /\
   z.vs_alloca_next <= q.vs_alloca_next /\
   eval_operand (vv_operand vv) q = eval_operand (vv_operand vv) z /\
   op_prov Ga (vv_operand vv) = op_prov G (vv_operand vv) /\
   op_taint ta (vv_operand vv) = op_taint tn (vv_operand vv) /\
   (!x. vv_operand vv = Var x ==> FLOOKUP Ga x = FLOOKUP G x) /\
   ta.t_stor = tn.t_stor /\ ta.t_trans = tn.t_trans /\
   (!i. i < z.vs_alloca_next ==> (i IN ta.t_mem <=> i IN tn.t_mem))` by
    (mp_tac (Q.INST [`s` |-> `z`, `sc` |-> `salloc`, `out` |-> `p`,
       `n` |-> `type_memory_bytes cenv t`,
       `src_ty` |-> `lowered_value_type cenv e`] ifexp_widen_alloc_boundary_general) >>
     simp[Abbr `q`, Abbr `Ga`, Abbr `ta`, Abbr `ai`]) >>
  `ptr_vv_ok cx (post_value_type cenv e) tva vv ee Ga ta q /\
   vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tva vv q /\
   (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
     ptr_buf_ok cenv e op0 Ga q) /\
   (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
     ptr_buf_ok cenv e p.ptr_operand Ga q) /\
   (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    ?val. read_result cx tva ee = (INL val,ee) /\
      !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
       eval_operand (vv_operand vv) q = SOME w ==>
       w2n w + type_memory_size rt <= lo /\
       (!mem. mem_agree_outside ta.t_mem q.vs_memory mem ==>
         val_in_memory rt val (w2n w) mem))` by
    (mp_tac (Q.INST [`s` |-> `z`, `Gq` |-> `Ga`, `tq` |-> `ta`,
       `tv` |-> `tva`, `lt` |-> `lowered_value_type cenv e`, `rty` |-> `ptv`]
       ifexp_widen_alloc_resources_frame) >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    vv_post H ctx func cenv cx e es1 sa sm u ee tva vv q /\
    ghost_inv_at (DF H) lo d cenv cx ee Ga ta q` by
    (gen_tac >> strip_tac >> conj_tac
     >- (simp[Abbr `q`] >>
         qpat_x_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ az` drule >> simp[]) >>
     qpat_x_assum `!H. valid_horizon _ _ _ _ ==> ghost_inv_at _ _ _ _ _ _ _ _ az` drule >>
     simp[Abbr `q`, ghost_inv_at_def, ptr_covers_def, lookup_var_def,
       stor_taint_ok_at_def, allocas_from_def] >>
     strip_tac >> simp[] >>
     `!s k. return_buf_ptr d cenv Ga ta (s with vs_inst_idx := k) =
              return_buf_ptr d cenv Ga ta s` by
       (POP_ASSUM_LIST (K all_tac) >> Cases_on `d` >> simp[return_buf_ptr_def] >>
        PairCases_on `x` >> simp[return_buf_ptr_def, ptr_covers_def, lookup_var_def]) >>
     simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb z.vs_inst_idx = SOME ai` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[Abbr `ai`]) >>
  `!D. gas_origin_ptr_edge F (D,lo,explicit,ctx,func,PG) (z,G,tn) [] (OK q,Ga,ta)` by
    (gen_tac >> simp_tac bool_ss [Abbr `q`, Abbr `Ga`, Abbr `ta`, Abbr `ai`] >>
     asm "edge" irule >> simp[] >>
     qpat_x_assum `get_instruction bb z.vs_inst_idx = _` mp_tac >> simp[]) >>
  `alloca_inv z` by
    (qpat_x_assum `stmt_state_rel _ _ _ _ _ ee z` mp_tac >>
     simp[stmt_state_rel_def, state_rel_def]) >>
  `alloca_history func q` by
    (`step_inst_base ai z = OK az` by simp[Abbr `ai`] >>
     `lookup_block z.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
     drule_all alloca_history_base_step >> simp[Abbr `q`, Abbr `ai`, mk_inst_def, is_terminator_def]) >>
  `~q.vs_halted /\ q.vs_current_bb = salloc.cs_current_bb /\
   q.vs_inst_idx = LENGTH salloc.cs_current_insts /\
   u.vs_alloca_next <= q.vs_alloca_next` by
    simp[Abbr `q`] >>
  asm "unwrap" (drule_at (Pat `unwrap_value _ _ _ = _`)) >>
  disch_then drule >>
  simp[] >>
  disch_then (drule_at (Pat `storage_trace_domain _ _ _`)) >>
  disch_then (drule_at (Pat `vv_store_bound _ _ _ _ _ _ _`)) >>
  simp[] >>
  disch_then (drule_at (Pat `ptr_vv_ok _ _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `ghost_kept_at _ _ _ _ _ _ _ _ _`)) >>
  simp[] >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      FIRST [
        (qpat_assum `type_memory_size ptv < 2 ** 64` mp_tac >> simp[NoAsms] >> NO_TAC),
        (qpat_x_assum `cenv.ce_is_ctor /\ _ ==> ?val. _ /\ !rt w. _ ==>
            _ /\ !mem. mem_agree_outside ta.t_mem q.vs_memory mem ==> _` mp_tac >>
         simp[])]) >>
  disch_then (qx_choose_then `v` (qx_choose_then `su`
    (qx_choose_then `Gu` (qx_choose_then `tu`
      (map_every assume_tac o CONJUNCTS))))) >>
  rename1 `ptr_val_ok cx (post_value_type cenv e) v src Gu tu su` >>
  `expr_post (storage_trace_horizon ee.storage_trace) ctx func cenv cx e es1 sa sn u ee v src su` by
    (qpat_x_assum `!H. valid_horizon _ _ _ _ ==> gas_origin_ptr_path F _ _ _ _ /\ _` drule >> simp[]) >>
  `value_has_type rty v` by simp[] >>
  `value_has_type ptv v` by simp[] >>
  `expr_val_rel cx (post_value_type cenv e) v src su` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms,expr_post_def]) >>
  qpat_x_assum `expr_val_rel cx (post_value_type cenv e) v src su` mp_tac >>
  simp[expr_val_rel_def] >> disch_then (qx_choose_then `sw` strip_assume_tac) >>
  drule_all ifexp_widen_source_resources >> strip_tac >>
  `val_store_size ptv v = val_store_size rty v` by
    (mp_tac (Q.SPECL [`get_tenv cx`,`post_value_type cenv e`,`t`,`ptv`,`rty`,`v`]
       bytestring_val_store_size_eq) >> simp[]) >>
  `!mem. mem_agree_outside tu.t_mem su.vs_memory mem ==>
     val_in_memory rty v (w2n sw) mem` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`get_tenv cx`,`post_value_type cenv e`,`t`,`ptv`,`rty`,
       `v`,`w2n (sw:256 word)`,`mem`] bytestring_val_in_memory_transfer) >>
     simp[] >> qpat_x_assum `ptr_val_ok cx (post_value_type cenv e) v src Gu tu su` mp_tac >>
     simp[ptr_val_ok_def, ptr_mem_ok_def] >>
     disch_then (qspecl_then [`ptv`,`sw`] mp_tac) >> simp[]) >>
  `val_in_memory rty v (w2n sw) su.vs_memory` by
    simp[mem_agree_outside_def] >>
  `val_wf rty v` by
    (drule_all_then ACCEPT_TAC (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf)) >>
  `n = val_store_size rty v` by simp[] >>
  `n <= type_memory_size rty` by
    (qpat_assum `n = val_store_size rty v` SUBST1_TAC >> simp[val_store_size_le]) >>
  `salloc.cs_next_var <= sn.cs_next_var /\ salloc.cs_next_id <= sn.cs_next_id` by
    (qspecl_then [`cenv`, `vv`, `salloc`] mp_tac ci_mono_unwrap_value >>
     simp[ci_mono_def]) >>
  `not_fresh_at sn p` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists `salloc` >> simp[]) >>
  `lookup_var p su = SOME w` by
    (qpat_x_assum `!x. not_fresh_at salloc x ==> _` (qspec_then `p` mp_tac) >>
     simp[Abbr `q`, GSYM eval_operand_def] >> fs[]) >>
  `w2n sw + n <= su.vs_alloca_next` by
    (qpat_x_assum `expr_store_bound cx (post_value_type cenv e) v src su` mp_tac >>
     simp[expr_store_bound_def] >> disch_then (qspecl_then [`ptv`, `sw`] mp_tac) >>
     simp[] >> decide_tac) >>
  `ptr_covers Ga ta p az (type_memory_bytes cenv t)` by
    (simp[Abbr `Ga`, Abbr `ta`, Abbr `ai`, ptr_covers_def,
       step_prov_def, out_prov_def, set_prov_def, mk_inst_def,
       step_taint_def, set_var_taint_def, out_taint_def,
       op_taint_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
     qexists `w` >> simp[] >>
     qpat_x_assum `eval_operand buf.buf_operand az = SOME w` mp_tac >>
     simp[eval_operand_def, lookup_var_def]) >>
  `ptr_covers Gu tu p su n` by
    (qpat_x_assum `ptr_covers Ga ta p az _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at salloc x ==> _` (qspec_then `p` mp_tac) >>
     simp[ptr_covers_def, Abbr `q`, lookup_var_def] >> strip_tac >> strip_tac >>
     qexists `w` >> simp[] >>
     qpat_x_assum `n = val_store_size rty v` mp_tac >>
     qpat_x_assum `n <= type_memory_size rty` mp_tac >>
     qpat_x_assum `SOME w = FLOOKUP az.vs_vars p` mp_tac >>
     qpat_x_assum `FLOOKUP az.vs_vars p = SOME _` mp_tac >>
     qpat_x_assum `FLOOKUP Gu p = FLOOKUP Ga p` mp_tac >>
     qpat_x_assum `op_taint tu (Var p) = op_taint ta (Var p)` mp_tac >>
     qpat_x_assum `op_taint ta (Var p) = {}` mp_tac >>
     qpat_x_assum `FLOOKUP Ga p = SOME _` mp_tac >>
     qpat_x_assum `_ <= w2n w'` mp_tac >>
     qpat_x_assum `type_memory_size rty + w2n w' <= _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> gvs[] >> decide_tac) >>
  `FLOOKUP su.vs_allocas sm.cs_next_id = SOME (w2n w,type_memory_bytes cenv t)` by
    (qpat_x_assum `wb_frame cenv ee ee salloc q su` mp_tac >>
     simp[wb_frame_def, Abbr `q`] >> strip_tac >> first_x_assum irule >> simp[]) >>
  `alloca_inv su /\ fmp_room ctx func su` by
    (qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ su` mp_tac >>
     pure_rewrite_tac[expr_post_def, stmt_state_rel_def] >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp su)` by
    (strip_tac >>
     qpat_x_assum `alloca_inv su` mp_tac >>
     qpat_x_assum `fmp_room ctx func su` mp_tac >>
     simp[allocas_below_fmp_def, fmp_room_def,
       venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
     rpt strip_tac >> res_tac >> decide_tac) >>
  `w2n w + n <= su.vs_alloca_next` by
    (qpat_x_assum `alloca_inv su` mp_tac >>
     simp[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >> strip_tac >>
     first_x_assum drule >> simp[] >> decide_tac) >>
  `not_fresh_at sn x` by
    (drule compiler_unwrap_value_var >>
     disch_then (qspec_then `x` mp_tac) >>
     (impl_tac >- (Cases_on `vv` >> simp[vv_operand_def] >> rpt strip_tac >>
       irule freshWritesTheory.not_fresh_at_mono >> qexists `sm` >> simp[] >>
       qpat_x_assum `!x. vv_operand _ = Var x ==> _` mp_tac >>
       simp[vv_operand_def])) >>
     simp[]) >>
  `run_inst_seq_mem_ok (emitted_insts sn sb) su` by
    (map_every (fn s => asm_x s kall_tac) ["unwrap", "edge", "alloc_ghost", "alloc_kept", "copy"] >>
     `!n a b c ops0 ws ops xs ops' ys ops'' zs s.
       run_inst_seq_mem_ok
        [mk_inst n NOT ops0 ws; mk_inst a ADD ops xs;
         mk_inst b AND ops' ys; mk_inst c ADD ops'' zs] s` by
       (POP_ASSUM_LIST (K all_tac) >> rpt gen_tac >>
        irule fragExecMemTheory.run_inst_seq_mem_ok_every >>
        simp[below_frontier_no_ranges, mk_inst_def,
          memSafeRunTheory.inst_dload_in_section_def]) >>
     `!src sa out sb s w. compile_bytestring_copy_len src sa = (out,sb) /\
       eval_operand src s = SOME w /\ w2n w + 32 <= s.vs_alloca_next ==>
       run_inst_seq_mem_ok (emitted_insts sa sb) s` by
       (POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
        gvs[compile_bytestring_copy_len_def, compile_bytestring_rounded_len_def, emit_op_def, comp_bind_def,
          comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
          emit_def, emitted_insts_def, listTheory.DROP_APPEND1] >>
        pure_once_rewrite_tac[fragExecMemTheory.run_inst_seq_mem_ok_cons] >>
        simp[below_frontier_MLOAD] >>
        CASE_TAC >> simp[] >>
        irule fragExecMemTheory.run_inst_seq_mem_ok_every >>
        simp[below_frontier_no_ranges, mk_inst_def,
          memSafeRunTheory.inst_dload_in_section_def]) >>
     qpat_x_assum `compile_store_bytestring _ _ _ = _` mp_tac >>
     simp_tac bool_ss [compile_store_bytestring_def, comp_bind_def, LET_THM] >>
     pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> strip_tac >>
     rename1 `compile_bytestring_copy_len src sn = (out,mid)` >>
     `!src out sa sb s w len.
        compile_bytestring_copy_len src sa = (out,sb) /\
        eval_operand src s = SOME w /\ mload (w2n w) s = n2w len /\
        len + 31 < dimword (:256) /\
        32 + 32 * word_size len < dimword (:256) ==>
        ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
          eval_operand out q = SOME (n2w (32 + 32 * word_size len)) /\
          (q with vs_vars := s.vs_vars) = s /\
          (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s)` by
       (POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
        gvs[compile_bytestring_copy_len_def, compile_bytestring_rounded_len_def, emit_op_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_id_def, fresh_var_def, emit_def] >>
        drule_then assume_tac step_MLOAD >>
        simp[emitted_insts_def, listTheory.DROP_APPEND1, run_inst_seq_def] >>
        qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst nid NOT nops [v0]) s0` >>
        `step_inst_base (mk_inst nid NOT nops [v0]) s0 =
          OK (update_var v0 (~31w) s0)` by
          (qunabbrev_tac `nops` >> irule step_NOT >> simp[eval_operand_def]) >>
        simp[] >>
        qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst aid ADD ops [v1]) s1` >>
        `step_inst_base (mk_inst aid ADD ops [v1]) s1 =
          OK (update_var v1 ((n2w len:bytes32) + 31w) s1)` by
          (simp[Abbr `ops`, Abbr `nops`] >> irule step_ADD >>
           simp[Abbr `s1`, Abbr `s0`, Abbr `v0`, eval_operand_def,
             lookup_var_update_var, ASCIInumbersTheory.toString_11]) >>
        simp[] >>
        qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst bid AND bops [v2]) s2` >>
        `step_inst_base (mk_inst bid AND bops [v2]) s2 =
          OK (update_var v2 (((n2w len:bytes32) + 31w) && ~31w) s2)` by
          (qunabbrev_tac `bops` >> irule step_AND >>
           simp[Abbr `s2`, Abbr `s1`, Abbr `v1`, Abbr `v0`, eval_operand_def,
             lookup_var_update_var, ASCIInumbersTheory.toString_11]) >>
        simp[] >>
        qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst cid ADD cops [v3]) s3` >>
        `step_inst_base (mk_inst cid ADD cops [v3]) s3 =
          OK (update_var v3 ((((n2w len:bytes32) + 31w) && ~31w) + 32w) s3)` by
          (simp[Abbr `cops`] >> irule step_ADD >> simp[Abbr `s3`, eval_operand_def,
             lookup_var_update_var]) >>
        simp[] >> conj_tac
        >- (`!k. k + 31 < dimword (:256) ==> (((n2w k:bytes32) + 31w) && ~31w) + 32w =
                    n2w (32 + 32 * word_size k)` by
              (POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
               `(~31w:bytes32) = integer_word$i2w (- &32)` by
                 (simp[integer_wordTheory.i2w_def] >> blastLib.BBLAST_TAC) >>
               pop_assum SUBST1_TAC >>
               rewrite_tac[exprSimPropsTheory.buffer_round_mask, word_add_n2w] >>
               simp[GSYM n2w_DIV, word_size_def, word_lsl_n2w, word_add_n2w]) >>
            first_x_assum (qspec_then `len` mp_tac) >>
            simp[eval_operand_def, lookup_var_update_var]) >>
        simp[Abbr `s3`, Abbr `s2`, Abbr `s1`, Abbr `s0`, update_var_def] >>
        rpt strip_tac >>
        gvs[not_fresh_at_def, Abbr `v0`, Abbr `v1`, Abbr `v2`, Abbr `v3`,
          ASCIInumbersTheory.toString_11, lookup_var_def, FLOOKUP_UPDATE]) >>
     `32 + 32 * word_size len < dimword (:256)` by fs[word_size_def] >>
     first_assum (drule_at (Pat `compile_bytestring_copy_len _ _ = _`)) >>
     disch_then (qspecl_then [`su`, `sw`, `len`] mp_tac) >> simp[] >> strip_tac >>
     `same_blocks sn mid /\ mid.cs_current_insts = sn.cs_current_insts ++ emitted_insts sn mid /\
       mid.cs_next_var = sn.cs_next_var + 5 /\ mid.cs_next_id = sn.cs_next_id + 5` by
       (qpat_x_assum `compile_bytestring_copy_len _ _ = _` mp_tac >>
        simp[compile_bytestring_copy_len_def, compile_bytestring_rounded_len_def, emit_op_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_id_def, fresh_var_def, emit_def] >>
        POP_ASSUM_LIST (K all_tac) >> strip_tac >>
        gvs[same_blocks_def, emitted_insts_def, listTheory.DROP_APPEND1,
          listTheory.APPEND_ASSOC]) >>
     drule emit_void_extends >> strip_tac >>
     `emitted_insts sn sb = emitted_insts sn mid ++ emitted_insts mid sb` by
       (irule emitted_insts_append >> simp[]) >>
     `run_inst_seq_mem_ok (emitted_insts sn mid) su` by
       (first_x_assum irule >> qexistsl [`out`, `src`, `sw`] >> simp[] >> decide_tac) >>
     `q'.vs_alloca_next = su.vs_alloca_next` by
       (qpat_x_assum `_ with vs_vars := _ = su` mp_tac >>
        disch_then (mp_tac o Q.AP_TERM `\s. s.vs_alloca_next`) >> simp[]) >>
     `lookup_var p q' = SOME w /\ lookup_var x q' = SOME sw` by simp[] >>
     `emitted_insts mid sb = [mk_inst mid.cs_next_id MCOPY [Var p; Var x; out] []]` by
       (qpat_x_assum `emit_void MCOPY _ _ = _` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[emit_void_def, comp_bind_def, fresh_id_def, emit_def, comp_return_def] >>
        strip_tac >> gvs[emitted_insts_def, listTheory.DROP_APPEND1]) >>
     `run_inst_seq_mem_ok (emitted_insts mid sb) q'` by
       (simp[fragExecMemTheory.run_inst_seq_mem_ok_last, below_frontier_MCOPY,
          eval_operand_def, word_size_def] >>
        qpat_x_assum `n = 32 + 32 * _` mp_tac >>
        simp_tac std_ss [arithmeticTheory.ADD_COMM] >>
        disch_then (SUBST1_TAC o SYM) >> fs[]) >>
     qpat_x_assum `emitted_insts sn sb = _` SUBST1_TAC >>
     qpat_x_assum `run_inst_seq_mem_ok (emitted_insts mid sb) q'` mp_tac >>
     qpat_x_assum `run_inst_seq_mem_ok (emitted_insts sn mid) su` mp_tac >>
     qpat_x_assum `run_inst_seq (emitted_insts sn mid) su = OK q'` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     irule fragExecMemTheory.run_inst_seq_mem_ok_append >> simp[]) >>
  `sb.cs_current_bb = sn.cs_current_bb /\
   sb.cs_current_insts = sn.cs_current_insts ++ emitted_insts sn sb` by
    (qpat_x_assum `compile_store_bytestring _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[compile_store_bytestring_def, compile_bytestring_copy_len_def, compile_bytestring_rounded_len_def,
       emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
     strip_tac >> gvs[emitted_insts_def, listTheory.DROP_APPEND1,
       listTheory.APPEND_ASSOC]) >>
  `?bb. lookup_block su.vs_current_bb func.fn_blocks = SOME bb /\
     isPREFIX (emitted_insts sn sb) (DROP su.vs_inst_idx bb.bb_instructions)` by
    (qpat_x_assum `fn_has_code sn sb func` mp_tac >>
     simp[fn_has_code_def] >> strip_tac >>
     goal_assum (drule_at Any) >>
     qpat_x_assum `isPREFIX _ _` mp_tac >>
     simp[rich_listTheory.IS_PREFIX_APPEND] >> strip_tac >>
     simp[listTheory.DROP_APPEND]) >>
  pop_assum strip_assume_tac >>
  rename1 `isPREFIX (emitted_insts sn sb) (DROP su.vs_inst_idx copybb.bb_instructions)` >>
  `allocas_from lo su /\ lo <= su.vs_alloca_next /\ ~su.vs_halted` by
    (qpat_assum `!H. valid_horizon _ _ _ _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     conj_tac >- fs[ghost_inv_at_def] >>
     conj_tac >- fs[ghost_inv_at_def] >>
     qpat_x_assum `gas_origin_ptr_path F _ _ _ (OK su,Gu,tu)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >>
     drule gas_origin_ptr_path_exec >> simp[exit_result_def]) >>
  `compile_store_bytestring (Var x) (Var p) sn = ((),sb)` by fs[] >>
  asm "copy" (drule_at (Pat `compile_store_bytestring _ _ _ = _`)) >>
  disch_then (qspecl_then [`lo`, `explicit`, `ctx`, `func`, `PG`, `Gu`, `tu`, `su`, `sw`, `w`, `len`, `n`, `copybb`] mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  map_every (fn s => asm_x s kall_tac) ["unwrap", "edge", "alloc_ghost", "alloc_kept", "copy"] >>
  `local_ptrs_reserved cenv sn` by
    (irule local_ptrs_reserved_next_var >> qexists `sm` >> simp[]) >>
  `!name b k. local_region cenv ee.scopes su name b k ==>
      b+k <= w2n w \/ w2n w+type_memory_bytes cenv t <= b` by
    (map_every qx_gen_tac [`name`, `lb`, `k`] >> strip_tac >>
     `local_region cenv ee.scopes q name lb k` by
       (qpat_x_assum `local_region cenv ee.scopes su name lb k` mp_tac >>
        qpat_x_assum `!x. not_fresh_at salloc x ==> _` mp_tac >>
        `local_ptrs_reserved cenv salloc` by
          (irule local_ptrs_reserved_next_var >> qexists `sm` >> simp[]) >>
        pop_assum mp_tac >> POP_ASSUM_LIST (K all_tac) >>
        simp[local_region_def, local_ptrs_reserved_def] >> metis_tac[]) >>
     `local_region cenv ee.scopes az name lb k` by fs[Abbr `q`, local_region_def, lookup_var_def] >>
     qpat_x_assum `!name b len. local_region _ _ az _ _ _ ==> _` drule >>
     simp[regions_disjoint_def] >> decide_tac) >>
  `cenv.ce_is_ctor ==> !name itv iv off.
    FLOOKUP cenv.ce_module_vars (cenv.ce_module,name) = SOME (ImmutableLoc off) /\
    FLOOKUP (case ALOOKUP ee.immutables cx.txn.target of NONE => FEMPTY
      | SOME imms => get_source_immutables cenv.ce_module imms) name = SOME (itv,iv) ==>
    regions_disjoint off (type_memory_size itv) (w2n w) (type_memory_bytes cenv t)` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ su` mp_tac >>
     qpat_assum `FLOOKUP su.vs_allocas sm.cs_next_id = _` mp_tac >>
     qpat_assum `MEM (mk_inst _ _ _ _) (fn_insts func)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[expr_post_def, stmt_state_rel_def, immutable_alloca_sep_def, mk_inst_def] >>
     rpt strip_tac >>
     qpat_x_assum `cenv.ce_is_ctor ==> _` mp_tac >>
     simp[] >> disch_then drule >> disch_then drule >> strip_tac >>
     qpat_x_assum `!inst b sz. MEM inst (fn_insts func) /\ _ ==> _` irule >>
     goal_assum (drule_at Any) >> simp[mk_inst_def]) >>
  `!name lb k. local_region cenv es1.scopes u name lb k ==>
      local_region cenv ee.scopes su name lb k` by
    (rpt strip_tac >> irule local_region_frame_fwd >>
     qexistsl [`u`, `sa`, `es1.scopes`] >> simp[] >>
     qpat_x_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ su` mp_tac >>
     pure_rewrite_tac[expr_post_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `!old off k. FLOOKUP u.vs_allocas old = SOME (off,k) /\ old < sa.cs_next_id ==>
      w2n w+type_memory_bytes cenv t <= off \/ off+k <= w2n w` by
    (rpt strip_tac >>
     `FLOOKUP z.vs_allocas old = SOME (off,k)` by
       (qpat_x_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ z /\ _` drule >>
        simp[vv_post_def] >> metis_tac[]) >>
     `old < sm.cs_next_id` by decide_tac >>
     qpat_x_assum `!aid b len. aid < sm.cs_next_id /\ _ ==> _`
       (qspecl_then [`old`, `off`, `k`] mp_tac) >>
     simp[regions_disjoint_def] >> decide_tac) >>
  `sn.cs_next_id <= sb.cs_next_id` by
    (qspecl_then [`src`, `buf.buf_operand`, `sn`] mp_tac
      ci_mono_compile_store_bytestring >> simp[ci_mono_def]) >>
  `p = STRING #"%" (toString sm.cs_next_var)` by
    (qpat_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     qpat_assum `buf.buf_operand = Var p` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[compile_alloc_buffer_def, emit_op_def, comp_bind_def, comp_return_def,
       comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
     rpt strip_tac >> gvs[]) >>
  qabbrev_tac `final = sf with vs_inst_idx := su.vs_inst_idx + LENGTH (emitted_insts sn sb)` >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v (Var p) final /\
     vv_at cenv cx t sa sb ee tva (LocatedValue t (mk_ptr (Var p) LocMemory)) final /\
     expr_store_bound cx t v (Var p) final /\
     (!rt w'. evaluate_type (get_tenv cx) t = SOME rt /\ eval_operand (Var p) final = SOME w' ==>
       type_memory_size rt = 0 \/ w2n w' + type_memory_size rt <= final.vs_alloca_next) /\
     (sf with <|vs_vars := su.vs_vars; vs_memory := su.vs_memory|>) = su /\
     (!off k. off+k <= w2n w \/ w2n w+type_memory_bytes cenv t <= off ==>
        mem_bytes_at off k final.vs_memory = mem_bytes_at off k su.vs_memory)` by
    (gen_tac >> strip_tac >> irule ifexp_widen_copy_endpoint_posts >>
     asm_rewrite_tac[eval_operand_def] >>
     simp[Abbr `final`, GSYM arithmeticTheory.ADD_ASSOC] >>
     conj_tac >- (qpat_x_assum `alloca_inv su` mp_tac >>
       qpat_x_assum `FLOOKUP su.vs_allocas sm.cs_next_id = _` mp_tac >>
       qpat_x_assum `type_memory_bytes cenv t = type_memory_size rty` mp_tac >>
       POP_ASSUM_LIST (K all_tac) >>
       simp[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
     conj_tac >- (qexistsl [`lowered_value_type cenv e`, `sm`, `vv`] >> simp[]) >>
     conj_tac >- metis_tac[] >>
     conj_tac >- (qexists `ai` >>
       qpat_x_assum `MEM (mk_inst _ _ _ _) (fn_insts func)` mp_tac >>
       qpat_x_assum `type_memory_bytes cenv t = type_memory_size rty` mp_tac >>
       qpat_x_assum `buf.buf_operand = Var p` mp_tac >>
       qpat_x_assum `Abbrev (ai = _)` mp_tac >>
       qpat_x_assum `p = STRING _ _` mp_tac >>
       simp[markerTheory.Abbrev_def, mk_inst_def]) >>
     qexistsl [`e`, `len`, `sn`, `src`, `sw`] >>
     simp[] >>
     conj_tac >- metis_tac[] >>
     conj_tac >- (rpt strip_tac >> metis_tac[]) >>
     conj_tac >- (fs[wordsTheory.dimword_def] >> decide_tac) >>
     qpat_x_assum `mload (w2n sw) su = _` mp_tac >>
     qpat_x_assum `n = val_store_size rty v` mp_tac >>
     qpat_x_assum `n = 32 + 32 * _` mp_tac >>
     qpat_x_assum `compile_store_bytestring src buf.buf_operand sn = _` mp_tac >>
     simp[mload_def, mem_word_at_def, word_size_def]) >>
  `lo <= w2n w` by
    (qpat_x_assum `allocas_from lo su` mp_tac >>
     qpat_x_assum `FLOOKUP su.vs_allocas sm.cs_next_id = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[allocas_from_def] >> metis_tac[]) >>
  `mem_bytes_at (w2n w) n final.vs_memory = mem_bytes_at (w2n sw) n su.vs_memory /\
   (!i. i < n ==> (w2n w+i IN tnf.t_mem <=> w2n sw+i IN tu.t_mem)) /\
   (!i. i NOTIN {j | w2n w <= j /\ j < w2n w+n} ==>
     mem_bytes_at i 1 final.vs_memory = mem_bytes_at i 1 su.vs_memory /\
     (i IN tnf.t_mem <=> i IN tu.t_mem)) /\
   (!i. i < lo ==> i NOTIN {j | w2n w <= j /\ j < w2n w+n}) /\
   mem_bytes_at 0 lo final.vs_memory = mem_bytes_at 0 lo su.vs_memory` by
    (irule ifexp_widen_copy_endpoint_windows >>
     simp[Abbr `final`] >>
     qexistsl [`cenv`, `lowered_value_type cenv e`, `op`, `sb`, `sm`, `t`, `vv`] >>
     simp[]) >>
  `ctor_immutable_kept lo [] cenv cx z tn final tnf` by
    (simp[NoAsms,ctor_immutable_kept_def] >> rpt gen_tac >> strip_tac >>
     conj_tac >-
       (qpat_assum `!H. valid_horizon _ _ H _ ==>
         expr_post _ _ _ _ _ (IfExp _ _ _ _) _ _ _ _ _ _ _ _ /\ _`
         (drule_then strip_assume_tac) >>
        `mem_bytes_at off (type_memory_size itv) final.vs_memory =
         mem_bytes_at off (type_memory_size itv) su.vs_memory` by
          (qpat_assum `!a len. _ ==> mem_bytes_at a len final.vs_memory = _` irule >>
           disj1_tac >> decide_tac) >>
        qpat_assum `mem_bytes_at off (type_memory_size itv) final.vs_memory = _`
          (fn th => pure_once_rewrite_tac [th]) >>
        qpat_assum `!a len. _ ==> mem_bytes_at a len su.vs_memory = _` irule >>
        decide_tac) >>
     rpt strip_tac >>
     `i < lo` by decide_tac >>
     qpat_assum `!i. i NOTIN _ ==> mem_bytes_at i 1 final.vs_memory = _ /\ _`
       (qspec_then `i` mp_tac) >>
     impl_tac >- (first_assum irule >> first_assum ACCEPT_TAC) >>
     strip_tac >>
     `i IN tu.t_mem` by
       (qpat_assum `i IN tnf.t_mem <=> i IN tu.t_mem`
          (fn th => pure_once_rewrite_tac [GSYM th]) >> first_assum ACCEPT_TAC) >>
     qpat_assum `!i. i < lo /\ i IN tu.t_mem ==> i IN tn.t_mem` irule >> simp[]) >>
  `sf with <|vs_vars := su.vs_vars; vs_memory := su.vs_memory|> = su` by
    (qpat_x_assum `!H. valid_horizon _ _ _ _ ==> expr_post _ _ _ _ _ (IfExp _ _ _ _) _ _ _ _ _ _ _ _ /\ _` drule >> simp[]) >>
  `final.vs_allocas = su.vs_allocas /\ final.vs_alloca_next = su.vs_alloca_next /\
   final.vs_immutables = su.vs_immutables /\ final.vs_call_ctx = su.vs_call_ctx /\
   final.vs_accounts = su.vs_accounts /\ final.vs_transient = su.vs_transient` by
    (simp[Abbr `final`] >>
     qpat_x_assum `sf with <|vs_vars := _; vs_memory := _|> = su` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     disch_then (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
  `FLOOKUP Gu p = SOME (w2n w,type_memory_bytes cenv t) /\ op_taint tu (Var p) = {}` by
    (qpat_x_assum `!x. not_fresh_at salloc x ==> _` (qspec_then `p` mp_tac) >>
     simp[Abbr `Ga`, Abbr `ta`, Abbr `ai`, step_prov_def, out_prov_def,
       set_prov_def, mk_inst_def, step_taint_def, set_var_taint_def, out_taint_def,
       op_taint_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, Abbr `q`]) >>
  `lookup_var p final = SOME w /\ FLOOKUP Gf p = SOME (w2n w,type_memory_bytes cenv t) /\
   op_taint tnf (Var p) = {}` by
    (qpat_x_assum `!p. not_fresh_at sn p ==> _` (qspec_then `p` mp_tac) >>
     simp[Abbr `final`, lookup_var_def]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    ghost_inv_at (DF H) lo d cenv cx ee Gf tnf final /\
    ptr_val_ok cx t v (Var p) Gf tnf final /\
    (!e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' (Var p) Gf final) /\
    ghost_kept_at lo cenv es1 sa G1 tn1 u Gf tnf` by
    (gen_tac >> strip_tac >> irule ifexp_widen_copy_ghost_finish >>
     asm_rewrite_tac[] >>
     conj_tac >- (qexistsl [`lowered_value_type cenv e`, `sb`, `sm`, `vv`] >> simp[]) >>
     qexistsl [`Gu`, `type_memory_bytes cenv t`, `p`, `w`, `n`, `rty`, `su`, `sn`,
       `w2n sw`, `tu`, `{j | w2n w <= j /\ j < w2n w+n}`] >>
     simp[] >>
     conj_tac >- (map_every qx_gen_tac [`name`, `lb`, `k`, `i`] >> strip_tac >>
       `local_region cenv ee.scopes su name lb k` by metis_tac[] >>
       qpat_x_assum `!name b k. local_region cenv ee.scopes su _ _ _ ==> _` drule >>
       qpat_x_assum `n = val_store_size rty v` mp_tac >>
       qpat_x_assum `n <= type_memory_size rty` mp_tac >>
       simp[] >> decide_tac) >>
     conj_tac >- (map_every qx_gen_tac [`name`, `entry`, `lp`, `sz`, `lw`] >> strip_tac >>
       `val_wf entry.type entry.value /\ type_memory_size entry.type <= sz` by
         (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ su` mp_tac >>
          qpat_assum `lookup_scopes name ee.scopes = SOME entry` mp_tac >>
          qpat_assum `FLOOKUP cenv.ce_vars name = SOME _` mp_tac >>
          POP_ASSUM_LIST (K all_tac) >>
          simp[expr_post_def, stmt_state_rel_def, state_rel_def, local_ptrs_rel_def] >>
          metis_tac[]) >>
       simp[] >>
       `local_region cenv ee.scopes su name (w2n lw) sz` by
         (simp[local_region_def] >> metis_tac[]) >>
       qpat_x_assum `!name b k. local_region cenv ee.scopes su _ _ _ ==> _` drule >>
       `val_footprint entry.type entry.value <= sz` by
         metis_tac[val_footprint_le_store_size, val_store_size_le, arithmeticTheory.LESS_EQ_TRANS] >>
       qpat_x_assum `n <= type_memory_size rty` mp_tac >>
       qpat_x_assum `n = val_store_size rty v` mp_tac >> simp[] >> decide_tac) >>
     conj_tac >- (rpt strip_tac >>
       irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >>
       simp[]) >>
     conj_tac >- (rpt strip_tac >>
       irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >>
       simp[]) >>
     conj_tac >- (qpat_x_assum `local_ptrs_reserved cenv sn` mp_tac >>
       simp[local_ptrs_reserved_def]) >>
     conj_tac >- (rpt strip_tac >>
       qpat_x_assum `!p. not_fresh_at sn p ==> _` drule >>
       simp[Abbr `final`, lookup_var_def]) >>
     conj_tac >- (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
       qexists_tac `sa` >> simp[]) >>
     conj_tac >- (rpt strip_tac >>
       qpat_x_assum `!old off k. FLOOKUP u.vs_allocas old = _ /\ _ ==> _` drule_all >>
       qpat_x_assum `n <= type_memory_size rty` mp_tac >>
       qpat_x_assum `n = val_store_size rty v` mp_tac >> simp[] >> decide_tac) >>
     simp[val_footprint_le_store_size] >>
     qpat_x_assum `!i. i NOTIN {j | w2n w <= j /\ j < w2n w+n} ==>
       mem_bytes_at i 1 final.vs_memory = _ /\ _` mp_tac >>
     simp[] >> POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (z,G,tn) [] (OK final,Gf,tnf)` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!H. valid_horizon _ _ _ _ ==> gas_origin_ptr_path F _ (q,Ga,ta) _ _ /\ _` drule >>
     strip_tac >>
     qpat_x_assum `!D. gas_origin_ptr_edge F _ _ _ _` (qspec_then `DF H` mp_tac) >>
     qpat_x_assum `!D. gas_origin_ptr_path F _ _ _ _` (qspec_then `DF H` mp_tac) >>
     qpat_x_assum `gas_origin_ptr_path F _ (q,Ga,ta) _ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (q,Ga,ta) [] (OK final,Gf,tnf)` by
       metis_tac[gas_origin_ptr_path_append, listTheory.APPEND] >>
     metis_tac[gas_origin_ptr_path_rules, listTheory.APPEND]) >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> expr_post _ _ _ _ _ (IfExp _ _ _ _) _ _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> ghost_inv_at _ _ _ _ _ _ Gf tnf final /\ _`
    (drule_then strip_assume_tac) >>
  qexistsl [`final`, `Gf`, `tnf`] >>
  qpat_x_assum `p = STRING _ _` kall_tac >>
  asm_rewrite_tac[] >>
  conj_tac >- (gen_tac >> strip_tac >>
    qpat_x_assum `!H. valid_horizon _ _ _ _ ==> gas_origin_ptr_path F _ (z,G,tn) _ _` drule >>
    qpat_x_assum `!H. valid_horizon _ _ _ _ ==> expr_post _ _ _ _ _ (IfExp _ _ _ _) _ _ _ _ _ _ _ _ /\ _` drule >>
    qpat_x_assum `!H. valid_horizon _ _ _ _ ==> ghost_inv_at _ _ _ _ _ _ Gf tnf final /\ _` drule >>
    POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  `final.vs_current_bb = su.vs_current_bb` by
    (simp[NoAsms, Abbr `final`] >>
     qpat_x_assum `sf with <|vs_vars := _; vs_memory := _|> = su` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     disch_then (fn th => once_rewrite_tac[GSYM th]) >> simp[]) >>
  conj_tac >- asm_rewrite_tac[] >>
  conj_tac >- simp[Abbr `final`, listTheory.LENGTH_APPEND] >>
  reverse conj_tac >- (rpt strip_tac >>
    qpat_x_assum `!rt w'. evaluate_type _ _ = _ /\ eval_operand _ final = _ ==> _`
      (qspecl_then [`rty`, `w'`] mp_tac) >> simp[arithmeticTheory.ADD_COMM]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sn sb)` by
    (qpat_x_assum `compile_store_bytestring (Var x) (Var p) sn = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >>
     gvs[compile_store_bytestring_def, compile_bytestring_copy_len_def, compile_bytestring_rounded_len_def,
       emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_id_def, fresh_var_def, emit_def,
       emitted_insts_def, listTheory.DROP_APPEND1] >>
     simp[mk_inst_def, is_terminator_def]) >>
  qunabbrev_tac `final` >>
  irule allocaHistoryFragmentTheory.alloca_history_run_inst_seq >>
  asm_rewrite_tac[] >>
  qexistsl [`copybb`, `DROP (LENGTH (emitted_insts sn sb))
    (DROP su.vs_inst_idx copybb.bb_instructions)`] >>
  simp[] >>
  qpat_x_assum `isPREFIX (emitted_insts sn sb) _` mp_tac >>
  qpat_x_assum `su.vs_inst_idx = LENGTH sn.cs_current_insts` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[rich_listTheory.IS_PREFIX_APPEND] >>
  rpt strip_tac >> gvs[listTheory.DROP_APPEND1]
QED
