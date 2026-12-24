Theory bodyFullExtendStage
Ancestors
  bodyFullAbiEncodeCopy assignTuplePtrCopyEndpoint bodyPtrMakeArrayPrimitiveInstall
  bodyFullDynamicBuffer bodyPtrMakeArrayEmission venomLayout
  bodyPtrDefs context fragExec fragGasOriginPtr compileEnv emitHelper memSafeRun
  ptrDiscipline unitTransformDefs venomExecSemantics venomInst venomState
  codegenRel contextCodegenRel words arithmetic
  allocasBelowFmpUpdatesProps assignTuplePtrCopyLen fragExecPtr
  robustCopyTransportPtr valueEncodingProps
  loweringPosts valueEncoding valueEncodingDefs
  emitHelperProps exprLoweringProps stmtLowering
  bodyFullExtendCodeCuts reasonCopySourcePtr stmtLoweringMono
  bodyFullStoreSlotsAddresses typedCopyOriginPtrDynArray typedCopyOriginPtrBase
  typedMemoryCopy stmtSimStoreCopy freshWrites fragGasOriginPtrLoop fragGasOriginPtrDead
  bodyCreateDallocaCutMods contextRawReachable stmtReasonLitFragMemory
  vyperArith vyperValue dallocaBounds

Theorem extend_allocate_scratch:
  compile_alloc_dynamic count_op sa = (scratch,sb) /\
  fn_has_code sa sb func /\ MEM func ctx.ctx_functions /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  eval_operand count_op s = SOME n /\ op_taint tn count_op = {} /\
  allocas_from lo s /\ allocas_below_fmp s /\
  w2n s.vs_fmp + venomLayout$ceil32 (w2n n) < dimword (:256) /\
  (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==>
   dalloca_size_bound
     (mk_inst sa.cs_next_id DALLOCA [count_op] ["%" ++ toString sa.cs_next_var]) s) ==>
  ?scratch_name t Gf tf.
    scratch = Var scratch_name /\
    ~not_fresh_at sa scratch_name /\
    t = (update_var scratch_name s.vs_fmp
          (s with vs_fmp := s.vs_fmp + n2w (venomLayout$ceil32 (w2n n)))
          with vs_inst_idx := LENGTH sb.cs_current_insts) /\
    t.vs_current_bb = sb.cs_current_bb /\ ~t.vs_halted /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,Gf,tf)) /\
    ptr_covers Gf tf scratch_name t (w2n n) /\
    lookup_var scratch_name t = SOME s.vs_fmp /\
    op_taint tf (Var scratch_name) = {} /\
    t.vs_memory = s.vs_memory /\ t.vs_initial_fmp = s.vs_initial_fmp /\
    t.vs_alloca_next = s.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n n) /\
    tf.t_mem = tn.t_mem UNION {j | w2n s.vs_fmp <= j /\ j < w2n t.vs_fmp} /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  PURE_REWRITE_TAC[compile_alloc_dynamic_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all emit_op_fetch_boundary >> strip_tac >>
  qabbrev_tac `inst = mk_inst sa.cs_next_id DALLOCA [count_op] [tmp]` >>
  `get_instruction bb s.vs_inst_idx = SOME inst /\
   inst.inst_opcode = DALLOCA /\ inst.inst_operands = [count_op] /\
   inst.inst_outputs = [tmp]` by simp[Abbr `inst`, mk_inst_def] >>
  `LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound inst s` by
    fs[dalloca_size_bound_def, mk_inst_def] >>
  mp_tac (Q.INST [`inst` |-> `inst`, `out` |-> `tmp`, `size_op` |-> `count_op`,
    `sz` |-> `n:bytes32`] dalloca_origin_region_exact) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`t`, `Gf`, `tf`] (map_every assume_tac o CONJUNCTS)) >>
  `allocas_from lo t` by
    (PURE_REWRITE_TAC[allocas_from_def] >>
     qpat_assum `t.vs_allocas = _` (REWRITE_TAC o single) >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  qexistsl_tac [`tmp`, `t`, `Gf`, `tf`] >> simp[] >>
  strip_tac >> first_x_assum drule >> simp[]
QED

Theorem extend_stage_copy_same_type:
  compile_copy_memory_dynamic (Var dest) (Var source) count_op sa = ((),sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var dest s = SOME b /\ lookup_var source s = SOME a /\
  eval_operand count_op s = SOME n /\ op_taint tn count_op = {} /\
  ptr_covers G tn dest s (w2n n) /\ ptr_covers G tn source s (w2n n) /\
  allocas_from lo s /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  w2n a + w2n n <= s.vs_alloca_next /\
  w2n s.vs_initial_fmp <= w2n b /\ w2n b + w2n n <= w2n s.vs_fmp /\
  val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  w2n n = 32 + LENGTH vs * type_memory_size tv /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap))
         (ArrayV (DynArrayV vs)) (w2n a) m) ==>
  ?t tf.
    t = (mcopy (w2n b) (w2n a) (w2n n) s
      with vs_inst_idx := LENGTH sb.cs_current_insts) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    tf.t_var = tn.t_var /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n b <= i /\ i < w2n b + w2n n) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,G,tf)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n b) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `compile_copy_memory_dynamic _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [compile_copy_memory_dynamic_def]) >>
  drule_all emit_void_fetch_boundary >> strip_tac >>
  qabbrev_tac `i = mk_inst sa.cs_next_id MCOPY [Var dest;Var source;count_op] []` >>
  qabbrev_tac `u = mcopy (w2n b) (w2n a) (w2n n) s` >>
  qabbrev_tac `tf = step_taint i s u tn` >>
  `mem_safe_step 0 ctx i s` by
    simp[Abbr `i`, mk_inst_def, mem_safe_step_non_invoke,
         inst_mem_below_frontiers_def, inst_dload_in_section_def,
         source_memory_read_ranges_def, source_memory_write_ranges_def,
         sized_source_write_range_def, eval_operand_def] >>
  `tf.t_var = tn.t_var /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
   tf.t_mem = (tn.t_mem DIFF {j | w2n b <= j /\ j < w2n b+w2n n}) UNION
     {w2n b+j | j < w2n n /\ w2n a+j IN tn.t_mem}` by
    (qspecl_then [`PG`, `G`, `tn`, `s`, `sa.cs_next_id`, `Var dest`, `Var source`,
        `count_op`, `a`, `b`, `n`] mp_tac mcopy_operand_ghost_frame >>
     simp[Abbr `i`, Abbr `u`, Abbr `tf`, eval_operand_def]) >>
  `tf.t_imm = tn.t_imm` by
    simp[Abbr `tf`, Abbr `i`, step_taint_def, set_var_taint_def, adopt_reset_def,
         imm_taint_def, mk_inst_def] >>
  qexistsl_tac [`u with vs_inst_idx := LENGTH sb.cs_current_insts`,`tf`] >>
  conj_tac >- simp[Abbr `u`] >>
  conj_tac >- simp[Abbr `u`, mcopy_def, write_memory_with_expansion_def] >>
  conj_tac >- simp[Abbr `u`, mcopy_def, write_memory_with_expansion_def] >>
  asm_rewrite_tac[] >> conj_tac
  >- (qx_gen_tac `k` >> disch_tac >>
      `!offset. offset < LENGTH vs * type_memory_size tv + 32 ==> k <> offset + w2n b` by
        decide_tac >>
      simp[PULL_EXISTS] >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >>
      qspecl_then [`s`, `ctx`, `func`, `bb`, `sa.cs_next_id`, `dest`, `source`,
        `count_op`, `a`, `b`, `n`, `D`, `lo`, `explicit`, `PG`, `G`, `tn`]
        mp_tac mcopy_origin_ptr_path >> simp[Abbr `i`, Abbr `u`, Abbr `tf`]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`dst` |-> `Var dest`, `src` |-> `Var source`,
    `cap` |-> `cap:num`, `dst_cap` |-> `dst_cap:num`, `id` |-> `sa.cs_next_id`]
    mcopy_dynarray_live_robust_ptr) >>
  gvs[Abbr `i`, Abbr `u`, Abbr `tf`, eval_operand_def]
QED

Triviality extend_preserve_source_during_alloc:
  val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  w2n (a:bytes32) + 32 + LENGTH vs * type_memory_size tv <= start /\
  (!m. mem_agree_outside before_taint mem m ==>
       val_in_memory (ArrayTV tv (Dynamic cap))
         (ArrayV (DynArrayV vs)) (w2n a) m) /\
  mem_agree_outside (before_taint UNION {j | start <= j /\ j < scratch_end}) mem m ==>
  val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n a) m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `val_in_memory (ArrayTV tv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs))
     (w2n a) m` suffices_by simp[val_in_memory_dynarray] >>
  qabbrev_tac `new_bytes = {j | start <= j /\ j < scratch_end}` >>
  qspecl_then [`before_taint`, `before_taint UNION new_bytes`, `mem`, `mem`,
    `new_bytes`, `ArrayTV tv (Dynamic (LENGTH vs))`, `ArrayV (DynArrayV vs)`,
    `w2n a`] mp_tac robust_val_in_memory_exterior_frame >>
  fs[Abbr `new_bytes`, val_wf_def, val_footprint_def, type_memory_size_def,
     val_in_memory_dynarray] >>
  decide_tac
QED

Theorem extend_allocate_copy_same_type:
  compile_alloc_dynamic count_op sa = (scratch,sb) /\
  compile_copy_memory_dynamic scratch (Var source) count_op sb = ((),sc) /\
  fn_has_code sa sb func /\ fn_has_code sb sc func /\
  MEM func ctx.ctx_functions /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  eval_operand count_op s = SOME n /\ op_taint tn count_op = {} /\
  (!x. count_op = Var x ==> not_fresh_at sa x) /\ not_fresh_at sa source /\
  lookup_var source s = SOME a /\ ptr_covers G tn source s (w2n n) /\
  allocas_from lo s /\ allocas_below_fmp s /\
  w2n a + w2n n <= s.vs_alloca_next /\ w2n a + w2n n <= w2n s.vs_fmp /\
  w2n s.vs_fmp + venomLayout$ceil32 (w2n n) < dimword (:256) /\
  (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==>
   dalloca_size_bound
     (mk_inst sa.cs_next_id DALLOCA [count_op] ["%" ++ toString sa.cs_next_var]) s) /\
  val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  w2n n = 32 + LENGTH vs * type_memory_size tv /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap))
         (ArrayV (DynArrayV vs)) (w2n a) m) ==>
  ?scratch_name t Gf tf.
    scratch = Var scratch_name /\ ~not_fresh_at sa scratch_name /\
    lookup_var scratch_name t = SOME s.vs_fmp /\
    ptr_covers Gf tf scratch_name t (w2n n) /\
    ~t.vs_halted /\ t.vs_current_bb = sc.cs_current_bb /\
    t.vs_inst_idx = LENGTH sc.cs_current_insts /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,Gf,tf)) /\
    w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n n) /\
    t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_alloca_next = s.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    typed_copy_state_frame sa (w2n s.vs_fmp) (w2n n) (s with vs_fmp := t.vs_fmp) t /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tf (Var x) = op_taint tn (Var x)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n s.vs_fmp) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`PG` |-> `PG`, `G` |-> `G`] extend_allocate_scratch) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`x`,`p`,`Gp`,`tp`] (map_every assume_tac o CONJUNCTS)) >>
  `p.vs_inst_idx = LENGTH sb.cs_current_insts /\ p.vs_labels = s.vs_labels` by
    simp[update_var_def] >>
  `typed_copy_state_frame sa (w2n s.vs_fmp) (w2n n) (s with vs_fmp := p.vs_fmp) p` by
    (rewrite_tac[typed_copy_state_frame_def] >> conj_tac
     >- (qpat_assum `p = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
         simp[venom_state_component_equality, update_var_def]) >>
     simp[typed_copy_frame_refl] >> qx_gen_tac `old_name` >> disch_tac >>
     `lookup_var old_name p = lookup_var old_name s` by metis_tac[] >>
     simp[lookup_var_def]) >>
  qpat_x_assum `p = _` (K ALL_TAC) >>
  `eval_operand count_op p = SOME n /\ op_taint tp count_op = {}` by
    (Cases_on `count_op` >> gvs[eval_operand_def, op_taint_def] >> metis_tac[]) >>
  `lookup_var source p = SOME a /\ ptr_covers Gp tp source p (w2n n)` by
    (qpat_assum `!x. not_fresh_at sa x ==> _`
       (qspec_then `source` (fn th => qpat_assum `not_fresh_at sa source`
         (map_every assume_tac o CONJUNCTS o MATCH_MP th))) >>
     conj_tac >- asm_rewrite_tac[] >>
     irule ptr_covers_lookup_frame >> qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  `w2n p.vs_initial_fmp <= w2n s.vs_fmp` by fs[allocas_below_fmp_def] >>
  `w2n a + w2n n <= p.vs_alloca_next` by
    (qpat_assum `p.vs_alloca_next = _` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  `w2n s.vs_fmp + w2n n <= w2n p.vs_fmp` by
    (qpat_assum `w2n p.vs_fmp = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac std_ss [LE_ADD_LCANCEL, venomLayoutTheory.ceil32_ge]) >>
  `(!m. mem_agree_outside tp.t_mem p.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap))
         (ArrayV (DynArrayV vs)) (w2n a) m)` by
    (rpt strip_tac >> mp_tac (Q.INST [`mem` |-> `s.vs_memory`, `before_taint` |-> `tn.t_mem`,
       `scratch_end` |-> `w2n p.vs_fmp`, `start` |-> `w2n s.vs_fmp`]
       extend_preserve_source_during_alloc) >>
     disch_then irule >> rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- decide_tac
     >- first_assum ACCEPT_TAC
     >- (qpat_assum `tp.t_mem = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
         qpat_assum `p.vs_memory = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
         first_assum ACCEPT_TAC)) >>
  qpat_x_assum `scratch = Var x` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`dest` |-> `x`, `sa` |-> `sb`, `sb` |-> `sc`,
    `s` |-> `p`, `G` |-> `Gp`, `tn` |-> `tp`, `b` |-> `s.vs_fmp`]
    extend_stage_copy_same_type) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`t`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `t.vs_inst_idx = LENGTH sc.cs_current_insts /\ t.vs_fmp = p.vs_fmp /\
   t.vs_initial_fmp = p.vs_initial_fmp /\ t.vs_alloca_next = p.vs_alloca_next /\
   t.vs_vars = p.vs_vars /\ t.vs_allocas = p.vs_allocas` by
    simp[mcopy_def, write_memory_with_expansion_def] >>
  `typed_copy_state_frame sa (w2n s.vs_fmp) (w2n n) p t` by
    (qpat_assum `t = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[typed_copy_mcopy_state_frame]) >>
  qpat_x_assum `t = _` (K ALL_TAC) >>
  `ptr_covers Gp tf x t (w2n n) /\ lookup_var x t = SOME s.vs_fmp` by
    fs[ptr_covers_def, lookup_var_def, op_taint_def] >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
     (s,G,tn) [] (OK t,Gp,tf)` by
    (rpt gen_tac >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (s,G,tn) [] _`
       (qspecl_then [`D`,`explicit`] (mp_tac o MATCH_MP gas_origin_ptr_path_append)) >>
     disch_then (qspecl_then [`p`,`Gp`,`tp`,`[]`,`OK t`,`Gp`,`tf`] mp_tac) >> simp[]) >>
  `allocas_below_fmp t /\ allocas_from lo t` by
    (conj_tac >- (drule_all allocas_below_fmp_fields >> simp[]) >>
     PURE_REWRITE_TAC[allocas_from_def] >>
     qpat_assum `t.vs_allocas = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `allocas_from lo p` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `typed_copy_state_frame sa (w2n s.vs_fmp) (w2n n) (s with vs_fmp := t.vs_fmp) t` by
    metis_tac[typed_copy_state_frame_trans] >>
  `w2n n <= venomLayout$ceil32 (w2n n)` by simp[venomLayoutTheory.ceil32_ge] >>
  `w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (w2n n)` by metis_tac[] >>
  `!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)` by
    (gen_tac >> disch_tac >>
     `~(w2n s.vs_fmp <= i /\ i < w2n s.vs_fmp + w2n n)` by decide_tac >>
     `~(w2n s.vs_fmp <= i /\ i < w2n p.vs_fmp)` by metis_tac[] >>
     `i IN tp.t_mem <=> i IN tn.t_mem` by
       (qpat_assum `tp.t_mem = _` (PURE_ONCE_REWRITE_TAC o single) >>
        simp_tac (srw_ss()) [] >> metis_tac[]) >>
     metis_tac[]) >>
  `!p. op_taint tf (Var p) = op_taint tp (Var p)` by simp[op_taint_def] >>
  qexistsl_tac [`x`,`t`,`Gp`,`tf`] >> simp[] >> metis_tac[]
QED

Triviality extend_stage_same_type_cuts:
  stage_extend_source cenv (Var source) elem elem sa = (scratch,sf) /\
  fn_has_code sa sf func ==>
  ?len size total sb sc sd se.
    emit_op MLOAD [Var source] sa = (Var len,sb) /\
    emit_op MUL [Var len; Lit (n2w (type_memory_bytes cenv elem))] sb = (size,sc) /\
    emit_op ADD [Lit 32w;size] sc = (total,sd) /\
    compile_alloc_dynamic total sd = (scratch,se) /\
    compile_copy_memory_dynamic scratch (Var source) total se = ((),sf) /\
    ci_mono sa sb /\ ci_mono sb sc /\ ci_mono sc sd /\ ci_mono sd se /\
    fn_has_code sa sb func /\ fn_has_code sb sd func /\
    fn_has_code sd se func /\ fn_has_code se sf func
Proof
  simp[stage_extend_source_def, LET_THM, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  gvs[] >>
  rpt conj_tac >>
  metis_tac[fn_has_code_split, cs_extends_trans, ci_mono_def, ci_mono_emit_op,
            ci_mono_compile_copy_memory_dynamic, compile_alloc_dynamic_def, pairTheory.SND]
QED

Triviality extend_alloc_emits_dalloca:
  compile_alloc_dynamic count_op sa = (scratch,sb) /\ fn_has_code sa sb func /\
  MEM func ctx.ctx_functions ==> ctx_has_dalloca ctx
Proof
  PURE_REWRITE_TAC[compile_alloc_dynamic_def] >>
  strip_tac >>
  drule_then strip_assume_tac emit_op_extends >>
  drule_then strip_assume_tac emitted_insts_emit_op >>
  fs[same_blocks_def] >>
  qpat_assum `fn_has_code sa sb func`
    (mp_then Any mp_tac fn_has_code_code) >>
  disch_then (qspec_then `emitted_insts sa sb` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[ctx_has_dalloca_def, listTheory.EXISTS_MEM] >> qexists_tac `func` >> simp[] >>
  qexists_tac `mk_inst sa.cs_next_id DALLOCA [count_op] [STRING #"%" (toString sa.cs_next_var)]` >>
  conj_tac >- (first_x_assum irule >> simp[]) >> simp[mk_inst_def]
QED

Theorem extend_stage_allocation_site:
  stage_extend_source cenv (Var source) src_ty elem sa = (scratch,sf) /\
  fn_has_code sa sf func /\ MEM func ctx.ctx_functions ==>
  ctx_has_dalloca ctx /\ (!x. scratch = Var x ==> not_fresh_at sf x)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `src_ty = elem`
  >- (gvs[] >> drule_all_then strip_assume_tac extend_stage_same_type_cuts >>
      conj_tac >- drule_all_then ACCEPT_TAC extend_alloc_emits_dalloca >>
      `ci_mono se sf` by metis_tac[ci_mono_compile_copy_memory_dynamic,pairTheory.SND] >>
      qpat_assum `compile_alloc_dynamic _ _ = _`
        (assume_tac o MATCH_MP typed_copy_emit_op_fresh o REWRITE_RULE [compile_alloc_dynamic_def]) >>
      metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]) >>
  drule_all_then strip_assume_tac extend_stage_widened_cuts >>
  conj_tac >- drule_all_then ACCEPT_TAC extend_alloc_emits_dalloca >>
  `ci_mono after_alloc before_loop /\ ci_mono before_loop sf` by
    (conj_tac >- metis_tac[ci_mono_trans] >>
     `ci_mono before_loop loop_body /\ ci_mono loop_body after_src_off /\
      ci_mono after_src_off after_dst_off /\ ci_mono after_dst_off after_src_elem /\
      ci_mono after_src_elem before_copy /\ ci_mono before_copy after_copy /\
      ci_mono after_copy sf` by
       (rpt conj_tac >> metis_tac[ci_mono_slot_loops,ci_mono_emit_op,
          (cj 1 ci_mono_typed_memory_family),pairTheory.SND]) >>
     metis_tac[ci_mono_trans]) >>
  qpat_assum `compile_alloc_dynamic _ _ = _`
    (assume_tac o MATCH_MP typed_copy_emit_op_fresh o REWRITE_RULE [compile_alloc_dynamic_def]) >>
  rpt strip_tac >>
  `not_fresh_at after_alloc x` by simp[] >>
  `not_fresh_at before_loop x` by metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

Theorem extend_stage_has_dalloca:
  stage_extend_source cenv (Var source) src_ty elem sa = (scratch,sf) /\
  fn_has_code sa sf func /\ MEM func ctx.ctx_functions ==> ctx_has_dalloca ctx
Proof
  metis_tac[extend_stage_allocation_site]
QED

Theorem extend_stage_allocation_size:
  evaluate_type tenv (ArrayT sty (Dynamic cap)) = SOME (ArrayTV stv (Dynamic cap)) /\
  val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  type_memory_size (ArrayTV stv (Dynamic cap)) < 2 ** 64 /\
  stride < 2 ** 64 ==>
  LENGTH vs < 2 ** 64 /\ venomLayout$ceil32 (32 + LENGTH vs * stride) <= 2 ** 255 + 2 ** 64
Proof
  strip_tac >>
  `0 < type_slot_size stv` by fs[evaluate_type_def, AllCaseEqs()] >>
  `0 < type_memory_size stv` by simp[type_memory_size_pos] >>
  `cap <= cap * type_memory_size stv` by
    (`cap * 1 <= cap * type_memory_size stv` by
       (irule LESS_MONO_MULT2 >> simp[] >> decide_tac) >> fs[]) >>
  `LENGTH vs <= cap` by fs[typed_copy_dynarray_wf] >>
  `LENGTH vs < 2 ** 64` by
    (qpat_assum `type_memory_size (ArrayTV stv (Dynamic cap)) < _`
       (assume_tac o REWRITE_RULE [type_memory_size_def]) >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `LENGTH vs * stride <= 2 ** 64 * 2 ** 64` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  irule LESS_EQ_TRANS >> qexists_tac `32 * 2 ** 128` >> reverse conj_tac >- EVAL_TAC >>
  irule dallocaBoundsTheory.ceil32_le_multiple >>
  qpat_assum `LENGTH vs * stride <= _` mp_tac >>
  PURE_REWRITE_TAC[EVAL ``2 ** 64 * 2 ** 64:num``, EVAL ``32 * 2 ** 128:num``] >>
  decide_tac
QED

Triviality extend_copy_frame_allocas_from:
  typed_copy_state_frame sa off len s t ==>
  (allocas_from lo t <=> allocas_from lo s)
Proof
  simp[typed_copy_state_frame_def, venom_state_component_equality, allocas_from_def]
QED

Triviality extend_copy_frame_fmp:
  typed_copy_state_frame sa off len s t ==>
  typed_copy_state_frame sa off len (s with vs_fmp := fmp) (t with vs_fmp := fmp)
Proof
  simp[typed_copy_state_frame_def, venom_state_component_equality, lookup_var_def]
QED

Triviality extend_stage_count_path:
  emit_op MLOAD [Var source] sa = (Var len_name,after_load) /\
  emit_op MUL [Var len_name;Lit (n2w stride)] after_load = (payload_op,after_mul) /\
  emit_op ADD [Lit 32w;payload_op] after_mul = (count_op,before_alloc) /\
  ci_mono sa after_load /\
  fn_has_code sa after_load func /\ fn_has_code after_load before_alloc func /\
  fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ not_fresh_at sa source /\
  lookup_var source s = SOME src_ref /\ ptr_covers G tn source s 32 /\
  w2n src_ref + 32 <= s.vs_alloca_next /\ w2n src_ref + 32 < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       mem_word_at (w2n src_ref) m = n2w n) ==>
  ?count_name t Gf tf.
    count_op = Var count_name /\ not_fresh_at before_alloc count_name /\
    eval_operand count_op t = SOME (n2w (32 + n * stride)) /\ op_taint tf count_op = {} /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = before_alloc.cs_current_bb /\
    t.vs_inst_idx = LENGTH before_alloc.cs_current_insts /\
    typed_copy_state_frame sa 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_below_fmp t /\ allocas_from lo t /\
    tf.t_mem = tn.t_mem /\ tf.t_imm = tn.t_imm /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
    (!p. not_fresh_at sa p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p)) /\
    (!p span. not_fresh_at sa p /\ ptr_covers G tn p s span ==>
      ptr_covers Gf tf p t span)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`a` |-> `sa`, `b` |-> `after_load`, `xs` |-> `source`,
    `sw` |-> `src_ref`, `lv` |-> `len_name`, `N` |-> `n:num`,
    `off` |-> `0:num`, `len` |-> `0:num`] (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_dyn_read_path_bounded)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`p`,`Gp`,`tp`] (map_every assume_tac o CONJUNCTS)) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK p,Gp,tp)` by
    (irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  `allocas_below_fmp p /\ allocas_from lo p` by
    (conj_tac >- (drule typed_copy_state_frame_allocas_below_fmp >> simp[]) >>
     qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def, venom_state_component_equality]) >>
     PURE_REWRITE_TAC[allocas_from_def] >>
     qpat_assum `p.vs_allocas = s.vs_allocas` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `not_fresh_at after_load len_name` by
    (qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any mp_tac typed_copy_emit_op_fresh) >> simp[]) >>
  `lookup_var len_name p = SOME (n2w n)` by fs[eval_operand_def] >>
  `eval_operand (Lit 32w) p = SOME 32w /\ op_taint tp (Lit 32w) = {}` by
    simp[eval_operand_def,op_taint_def] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp p) /\
   (!x. Lit 32w = Var x ==> not_fresh_at after_load x)` by simp[] >>
  drule_all (Q.INST [`bop` |-> `Lit 32w`] store_scaled_address_uniform) >>
  disch_then (qspecl_then [`explicit`,`PG`,`Gp`]
    (qx_choosel_then [`total_name`,`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS))) >>
  `!x. not_fresh_at sa x ==> not_fresh_at after_load x` by
    metis_tac[not_fresh_at_mono, ci_mono_def] >>
  `typed_copy_state_frame sa 0 0 p u` by
    (qpat_assum `store_copy_normalize p u = p`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [store_copy_normalize_def, venom_state_component_equality]) >>
     simp[typed_copy_state_frame_def, venom_state_component_equality] >>
     metis_tac[]) >>
  `typed_copy_state_frame sa 0 0 s u` by metis_tac[typed_copy_state_frame_trans] >>
  `allocas_below_fmp u` by
    (qpat_assum `typed_copy_state_frame sa 0 0 s u`
       (mp_then Any (fn th => rewrite_tac[th]) typed_copy_state_frame_allocas_below_fmp) >>
     first_assum ACCEPT_TAC) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu)` by
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gp`,`p`,`tp`] >> simp[]) >>
  qexistsl_tac [`total_name`,`u`,`Gu`,`tu`] >>
  simp[GSYM word_add_n2w] >>
  rpt strip_tac >>
  irule ptr_covers_lookup_frame >> qexistsl_tac [`Gp`,`p`,`tp`] >>
  metis_tac[]
QED

Triviality extend_alloc_cut_headroom:
  compile_alloc_dynamic count_op sa = (scratch,sb) /\ fn_has_code sa sb func /\
  u.vs_current_bb = sa.cs_current_bb /\ u.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  MEM func ctx.ctx_functions /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu) /\
  (!fn i st. frag_reachable ctx func s fn i st ==> dalloca_fmp_headroom i st) /\
  venomLayout$ceil32 n <= 2 ** 255 + 2 ** 64 ==>
  w2n u.vs_fmp + venomLayout$ceil32 n < dimword (:256)
Proof
  PURE_REWRITE_TAC[compile_alloc_dynamic_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all emit_op_fetch_boundary >>
  disch_then (qx_choosel_then [`dst`,`bb`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `alloc_inst = mk_inst sa.cs_next_id DALLOCA [count_op] [dst]` >>
  `get_instruction bb u.vs_inst_idx = SOME alloc_inst /\
   alloc_inst.inst_opcode = DALLOCA` by simp[Abbr `alloc_inst`,mk_inst_def] >>
  drule_all create_dalloca_cut_bound_no_phi >> simp[]
QED

Theorem stage_extend_source_same_type:
  stage_extend_source cenv (Var source) elem elem sa = (scratch,sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  MEM func ctx.ctx_functions /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ not_fresh_at sa source /\
  lookup_var source s = SOME src_ref /\
  ptr_covers G tn source s (32 + LENGTH vs * type_memory_size tv) /\
  w2n src_ref + (32 + LENGTH vs * type_memory_size tv) <= s.vs_alloca_next /\
  w2n src_ref + (32 + LENGTH vs * type_memory_size tv) <= w2n s.vs_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!fn i u. frag_reachable ctx func s fn i u ==> dalloca_fmp_headroom i u) /\
  venomLayout$ceil32 (32 + LENGTH vs * type_memory_size tv) <= 2 ** 255 + 2 ** 64 /\
  type_memory_bytes cenv elem = type_memory_size tv /\
  val_wf (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap))
         (ArrayV (DynArrayV vs)) (w2n src_ref) m) ==>
  ?scratch_name t Gf tf.
    scratch = Var scratch_name /\ lookup_var scratch_name t = SOME s.vs_fmp /\
    ptr_covers Gf tf scratch_name t (32 + LENGTH vs * type_memory_size tv) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (32 + LENGTH vs * type_memory_size tv) /\
    t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_alloca_next = s.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    typed_copy_state_frame sa (w2n s.vs_fmp) (32 + LENGTH vs * type_memory_size tv)
      (s with vs_fmp := t.vs_fmp) t /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!p. not_fresh_at sa p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n s.vs_fmp) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac extend_stage_same_type_cuts >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`len_name`,`payload_op`,`count_op`,`after_load`,`after_mul`,`before_alloc`,`after_alloc`]
    (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `payload = LENGTH (vs:value list) * type_memory_size tv` >>
  `ptr_covers G tn source s 32` by (fs[ptr_covers_def] >> qexists_tac `src_ref` >> simp[]) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       mem_word_at (w2n src_ref) m = n2w (LENGTH vs)` by fs[val_in_memory_dynarray] >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >>
  `w2n src_ref + 32 < dimword (:256) /\ w2n src_ref + 32 <= s.vs_alloca_next /\
   32 + payload < dimword (:256)` by (fs[Abbr `payload`] >> decide_tac) >>
  mp_tac (Q.INST [`n` |-> `LENGTH (vs:value list)`,
    `stride` |-> `type_memory_bytes cenv elem`] extend_stage_count_path) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`total_name`,`u`,`Gu`,`tu`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `type_memory_bytes cenv elem = type_memory_size tv`
    (fn eq => qpat_x_assum `eval_operand count_op u = _`
      (assume_tac o PURE_REWRITE_RULE [eq])) >>
  `u.vs_fmp = s.vs_fmp /\ u.vs_initial_fmp = s.vs_initial_fmp /\
   u.vs_alloca_next = s.vs_alloca_next /\
   lookup_var source u = SOME src_ref` by
    (qpat_assum `typed_copy_state_frame sa 0 0 s u`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def, venom_state_component_equality]) >>
     simp[]) >>
  `ptr_covers Gu tu source u (32 + payload)` by
    (first_assum irule >> simp[Abbr `payload`]) >>
  `eval_operand count_op u = SOME (n2w (32 + payload))` by simp[Abbr `payload`] >>
  `w2n (n2w (32 + payload):bytes32) = 32 + payload` by simp[w2n_n2w] >>
  `not_fresh_at before_alloc source` by metis_tac[not_fresh_at_mono, ci_mono_def] >>
  `!x. count_op = Var x ==> not_fresh_at before_alloc x` by simp[] >>
  `w2n u.vs_fmp + venomLayout$ceil32 (32 + payload) < dimword (:256)` by
    (`venomLayout$ceil32 (32 + payload) <= 2 ** 255 + 2 ** 64` by simp[Abbr `payload`] >>
     drule_all extend_alloc_cut_headroom >> simp[]) >>
  qpat_assum `u.vs_fmp = s.vs_fmp` (fn eq =>
    qpat_assum `w2n u.vs_fmp + venomLayout$ceil32 (32 + payload) < dimword (:256)`
      (assume_tac o PURE_REWRITE_RULE [eq])) >>
  `w2n src_ref + w2n (n2w (32 + payload):bytes32) <= u.vs_alloca_next /\
   w2n src_ref + w2n (n2w (32 + payload):bytes32) <= w2n u.vs_fmp /\
   w2n u.vs_fmp + venomLayout$ceil32 (w2n (n2w (32 + payload):bytes32)) < dimword (:256) /\
   ptr_covers Gu tu source u (w2n (n2w (32 + payload):bytes32)) /\
   w2n (n2w (32 + payload):bytes32) = 32 + LENGTH vs * type_memory_size tv` by
     fs[Abbr `payload`] >>
  `!m. mem_agree_outside tu.t_mem u.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap))
         (ArrayV (DynArrayV vs)) (w2n src_ref) m` by simp[] >>
  `32 + payload <= 2 ** 255 + 2 ** 64` by
    (irule LESS_EQ_TRANS >> qexists_tac `venomLayout$ceil32 (32 + payload)` >>
     simp[Abbr `payload`, venomLayoutTheory.ceil32_ge]) >>
  `LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==>
   dalloca_size_bound (mk_inst before_alloc.cs_next_id DALLOCA [count_op]
      ["%" ++ toString before_alloc.cs_next_var]) u` by
    gvs[dalloca_size_bound_def, mk_inst_def] >>
  drule_all extend_allocate_copy_same_type >>
  disch_then (qspec_then `PG` (qx_choosel_then [`snapshot_name`,`staged_state`,`staged_prov`,`staged_taint`]
    (map_every assume_tac o CONJUNCTS))) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK staged_state,staged_prov,staged_taint)` by
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]) >>
  `ci_mono sa before_alloc` by metis_tac[ci_mono_trans] >>
  `typed_copy_state_frame sa (w2n s.vs_fmp) (32 + payload)
     (s with vs_fmp := staged_state.vs_fmp) staged_state` by
    (irule typed_copy_state_frame_trans >> qexists_tac `u with vs_fmp := staged_state.vs_fmp` >> conj_tac
     >- (`typed_copy_state_frame sa (w2n s.vs_fmp) (32 + payload) s u` by
           (qpat_assum `typed_copy_state_frame sa 0 0 s u`
              (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
            simp[typed_copy_state_frame_def, typed_copy_frame_refl]) >>
         irule extend_copy_frame_fmp >> first_assum ACCEPT_TAC) >>
     irule typed_copy_state_frame_mono >> qexists_tac `before_alloc` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `typed_copy_state_frame before_alloc _ _ _ staged_state` (fn th =>
       qpat_assum `u.vs_fmp = s.vs_fmp` (fn fmp_eq =>
       qpat_assum `w2n (n2w (32 + payload):bytes32) = 32 + payload`
         (fn size_eq => ACCEPT_TAC (PURE_REWRITE_RULE [fmp_eq,size_eq] th))))) >>
  `!i. ~(w2n s.vs_fmp <= i /\ i < w2n staged_state.vs_fmp) ==>
     (i IN staged_taint.t_mem <=> i IN tn.t_mem)` by metis_tac[] >>
  qpat_assum `u.vs_fmp = s.vs_fmp` (fn fmp_eq =>
    qpat_assum `w2n (n2w (32 + payload):bytes32) = 32 + payload` (fn size_eq =>
    qpat_x_assum `w2n staged_state.vs_fmp = _`
      (assume_tac o PURE_REWRITE_RULE [fmp_eq,size_eq]))) >>
  qexistsl_tac [`snapshot_name`,`staged_state`,`staged_prov`,`staged_taint`] >>
  fs[Abbr `payload`] >> rpt conj_tac >-
    (qpat_assum `LENGTH vs * type_memory_size tv + 32 < dimword (:256)` (fn bound =>
       qpat_assum `ptr_covers staged_prov staged_taint snapshot_name staged_state _`
         (ACCEPT_TAC o REWRITE_RULE [MATCH_MP LESS_MOD bound]))) >>
  metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

Triviality extend_stage_typed_loop:
  begin_slot_loop "typed_elem_copy" length sa = (slot_loop,stb) /\
  emit_op MUL [Var (FST slot_loop); Lit (n2w (type_memory_size stv))] stb = (so,b1) /\
  emit_op MUL [Var (FST slot_loop); Lit (n2w (type_memory_size dtv))] b1 = (doff,b2) /\
  emit_op ADD [Var xs;so] b2 = (sp,b3) /\
  emit_op ADD [Var xd;doff] b3 = (dp,b4) /\
  compile_store_memory_typed cenv dp dty sp sty b4 = ((),b5) /\
  end_slot_loop slot_loop b5 = ((),stx) ==>
  (!x. length = Var x ==>
       not_fresh_at sa x /\ FLOOKUP G x = NONE /\ op_taint tn (Var x) = {}) /\
  eval_operand length s = SOME (n2w N) /\ N < dimword (:256) /\
  (!i. i < N ==> typed_copy_origin_ptr_entry F cenv ctx dty sty dtv stv (f i) /\
                   val_wf stv (f i) /\ val_wf dtv (f i)) /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  (!i mem. i < N /\ mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory stv (f i) (w2n sw + i * type_memory_size stv) mem) /\
  w2n sw + N * type_memory_size stv < dimword (:256) /\
  w2n dw + N * type_memory_size dtv < dimword (:256) /\
  (N * type_memory_size stv = 0 \/
   w2n sw + N * type_memory_size stv <= s.vs_alloca_next) /\
  copy_range_below_frontiers ctx s (w2n dw) (N * type_memory_size dtv) /\
  (w2n sw + N * type_memory_size stv <= w2n dw \/
   w2n dw + N * type_memory_size dtv <= w2n sw) /\
  ptr_covers G tn xs s (N * type_memory_size stv) /\
  ptr_covers G tn xd s (N * type_memory_size dtv) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa stx func /\ fn_inst_ids_distinct func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf.
    gas_origin_ptr_path F
      (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {};
          d_ret := K {} |>,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tnf) /\
    (!i. i < N ==> val_in_memory dtv (f i)
       (w2n dw + i * type_memory_size dtv) t.vs_memory) /\
    typed_copy_state_frame sa (w2n dw) (N * type_memory_size dtv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = stx.cs_current_bb /\
    t.vs_inst_idx = LENGTH stx.cs_current_insts /\
    tnf.t_imm = tn.t_imm /\ tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + N * type_memory_size dtv) ==>
         (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    (!i mem. i < N /\ mem_agree_outside tnf.t_mem t.vs_memory mem ==>
       val_in_memory dtv (f i) (w2n dw + i * type_memory_size dtv) mem) /\
    (!p. not_fresh_at sa p ==>
       FLOOKUP Gf p = FLOOKUP G p /\ op_taint tnf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `begin_slot_loop _ _ _ = _` mp_tac >>
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  qpat_x_assum `end_slot_loop _ _ = _` mp_tac >>
  simp[end_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `fresh_var _ = (counter,init)` >>
  rename1 `emit_inst ASSIGN [Lit 0w] [counter] init = ((),st0)` >>
  rename1 `emit_op MUL _ loop_body = (so,b1)` >>
  rename1 `new_block exit_lbl _ = (_,stx)` >>
  drule_all typed_copy_index_loop_layout >> strip_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_index_loop)) >> pure_asm_rewrite_tac [] >> simp_tac bool_ss [] >>
  qpat_assum `emit_inst ASSIGN [Lit 0w] _ _ = _`
    (irule_at (Pat `emit_inst ASSIGN [Lit 0w] _ _ = _`)) >>
  qpat_assum `emit_op LT _ _ = _` (irule_at (Pat `emit_op LT _ _ = _`)) >>
  qpat_assum `emit_op ISZERO _ _ = _` (irule_at (Pat `emit_op ISZERO _ _ = _`)) >>
  qpat_assum `emit_inst JNZ _ _ _ = _` (irule_at (Pat `emit_inst JNZ _ _ _ = _`)) >>
  qpat_assum `compile_store_memory_typed _ _ _ _ _ _ = _`
    (irule_at (Pat `compile_store_memory_typed _ _ _ _ _ _ = _`)) >>
  qpat_assum `emit_op ADD [Var xs;so] b2 = (sp,b3)`
    (irule_at (Pat `emit_op ADD [Var _;_] _ = _`)) >>
  qpat_assum `emit_op MUL [Var counter; Lit (n2w (type_memory_size stv))] loop_body = (so,b1)`
    (irule_at (Pat `emit_op MUL _ stb = _`)) >>
  rpt (goal_assum (drule_at Any)) >> gvs[]
QED

Triviality extend_stage_widened_data:
  emit_void MSTORE [Var xd; Var lv] sa = ((),sb) /\
  emit_op ADD [Var xs; Lit 32w] sb = (Var sdv,sc) /\
  emit_op ADD [Var xd; Lit 32w] sc = (Var ddv,sl) /\
  begin_slot_loop "typed_elem_copy" (Var lv) sl = (slot_loop,stb) /\
  emit_op MUL [Var (FST slot_loop); Lit (n2w (type_memory_size stv))] stb = (so,b1) /\
  emit_op MUL [Var (FST slot_loop); Lit (n2w (type_memory_size dtv))] b1 = (doff,b2) /\
  emit_op ADD [Var sdv;so] b2 = (sp,b3) /\
  emit_op ADD [Var ddv;doff] b3 = (dp,b4) /\
  compile_store_memory_typed cenv dp dty sp sty b4 = ((),b5) /\
  end_slot_loop slot_loop b5 = ((),sf) /\
  ci_mono sa sl /\ not_fresh_at sl sdv /\ not_fresh_at sl ddv /\
  fn_has_code sa sl func /\ fn_has_code sl sf func /\ fn_inst_ids_distinct func /\
  not_fresh_at sa xs /\ not_fresh_at sa xd /\ not_fresh_at sa lv /\
  lookup_var xs s = SOME sw /\ lookup_var xd s = SOME dw /\
  eval_operand (Var lv) s = SOME (n2w (LENGTH vs)) /\
  FLOOKUP G lv = NONE /\ op_taint tn (Var lv) = {} /\
  LENGTH vs < dimword (:256) /\
  (!i. i < LENGTH vs ==>
    typed_copy_origin_ptr_entry F cenv ctx dty sty dtv stv (EL i vs) /\
    val_wf dtv (EL i vs)) /\
  val_wf (ArrayTV stv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (ArrayTV stv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) (w2n sw) m) /\
  w2n sw + (32 + LENGTH vs * type_memory_size stv) < dimword (:256) /\
  w2n dw + (32 + LENGTH vs * type_memory_size dtv) < dimword (:256) /\
  w2n sw + (32 + LENGTH vs * type_memory_size stv) <= s.vs_alloca_next /\
  w2n sw + (32 + LENGTH vs * type_memory_size stv) <= w2n dw /\
  copy_range_below_frontiers ctx s (w2n dw) (32 + LENGTH vs * type_memory_size dtv) /\
  ptr_covers G tn xs s (32 + LENGTH vs * type_memory_size stv) /\
  ptr_covers G tn xd s (32 + LENGTH vs * type_memory_size dtv) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    typed_copy_state_frame sa (w2n dw) (32 + LENGTH vs * type_memory_size dtv) s t /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\
    tf.t_imm = tn.t_imm /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + (32 + LENGTH vs * type_memory_size dtv)) ==>
      (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
      val_in_memory (ArrayTV dtv (Dynamic dst_cap)) (ArrayV (DynArrayV vs)) (w2n dw) m) /\
    (!p. not_fresh_at sa p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `src_bytes = 32 + LENGTH (vs:value list) * type_memory_size stv` >>
  qabbrev_tac `dst_bytes = 32 + LENGTH (vs:value list) * type_memory_size dtv` >>
  mp_tac ((Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_dyn_data_path) |> Q.SPECL [`src_bytes`,`dst_bytes`] |>
    Q.INST [`a` |-> `sa`, `b` |-> `sb`, `c` |-> `sc`, `d` |-> `sl`,
      `w` |-> `n2w (LENGTH (vs:value list)):bytes32`]) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `src_bytes`, Abbr `dst_bytes`]) >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `!m. mem_agree_outside tu.t_mem u.vs_memory m ==>
    val_in_memory (ArrayTV stv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) (w2n sw) m` by
    (rpt strip_tac >> irule robust_val_in_memory_exterior_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`s.vs_memory`,`u.vs_memory`,`tn.t_mem`,`tu.t_mem`,
       `{i | w2n dw <= i /\ i < w2n dw + 32}`] >>
     asm_rewrite_tac[] >> simp[] >> conj_tac
     >- (qpat_assum `typed_copy_state_frame sa _ _ s u`
           (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def, typed_copy_frame_def]) >>
         simp[] >> rpt strip_tac >> simp[]) >>
     simp[val_footprint_def, type_memory_size_def, Abbr `src_bytes`] >> decide_tac) >>
  `w2n (sw + 32w) = w2n sw + 32 /\ w2n (dw + 32w) = w2n dw + 32` by
    (`w2n sw + 32 < dimword (:256) /\ w2n dw + 32 < dimword (:256)` by
       (fs[Abbr `src_bytes`, Abbr `dst_bytes`] >> decide_tac) >>
     simp[wordsTheory.w2n_add_2, LESS_MOD]) >>
  `!i. i < LENGTH vs ==>
    typed_copy_origin_ptr_entry F cenv ctx dty sty dtv stv (EL i vs) /\
    val_wf stv (EL i vs) /\ val_wf dtv (EL i vs)` by
    (qpat_assum `val_wf (ArrayTV stv (Dynamic (LENGTH vs))) _`
       (strip_assume_tac o REWRITE_RULE [typed_copy_dynarray_wf]) >>
     rpt strip_tac >> metis_tac[]) >>
  `!i m. i < LENGTH vs /\ mem_agree_outside tu.t_mem u.vs_memory m ==>
    val_in_memory stv (EL i vs) (w2n (sw + 32w) + i * type_memory_size stv) m` by
    (rpt strip_tac >>
     qpat_assum `!m. mem_agree_outside tu.t_mem _ _ ==> val_in_memory _ _ _ _`
       (mp_tac o REWRITE_RULE [typed_copy_dynarray_representation]) >>
     simp[]) >>
  `allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (reverse conj_tac >- metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
     qpat_assum `typed_copy_state_frame sa _ _ s u`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def, venom_state_component_equality]) >>
     PURE_REWRITE_TAC[allocas_from_def] >>
     qpat_assum `u.vs_allocas = s.vs_allocas` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `copy_range_below_frontiers ctx u (w2n (dw + 32w)) (LENGTH vs * type_memory_size dtv)` by
    (`copy_range_below_frontiers ctx u (w2n dw) dst_bytes` by
        metis_tac[copy_range_below_frontiers_frame] >>
     qpat_assum `copy_range_below_frontiers ctx u (w2n dw) _`
       (mp_then Any match_mp_tac copy_range_below_frontiers_subinterval) >>
     simp[Abbr `dst_bytes`]) >>
  `not_fresh_at sl lv /\ lookup_var sdv u = SOME (sw + 32w) /\
   lookup_var ddv u = SOME (dw + 32w)` by
    (conj_tac >- metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
     fs[eval_operand_def]) >>
  mp_tac (extend_stage_typed_loop |> Q.INST [`sa` |-> `sl`, `stx` |-> `sf`,
    `s` |-> `u`, `G` |-> `Gu`, `tn` |-> `tu`, `xs` |-> `sdv`, `xd` |-> `ddv`,
    `length` |-> `Var lv`, `f` |-> `\i. EL i vs`, `N` |-> `LENGTH (vs:value list)`,
    `sw` |-> `sw + 32w`, `dw` |-> `dw + 32w`] |> CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  impl_tac >- asm_rewrite_tac[] >>
  impl_tac >-
    (simp[Abbr `src_bytes`, Abbr `dst_bytes`] >> rpt conj_tac
     >~ [`ptr_covers Gu tu sdv u _`] >-
       (qpat_assum `ptr_covers Gu tu sdv u _`
          (mp_then Any match_mp_tac ptr_covers_mono) >> simp[] >> decide_tac)
     >~ [`ptr_covers Gu tu ddv u _`] >-
       (qpat_assum `ptr_covers Gu tu ddv u _`
          (mp_then Any match_mp_tac ptr_covers_mono) >> simp[] >> decide_tac) >>
     decide_tac) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `mem_bytes_at (w2n dw) 32 t.vs_memory = mem_bytes_at (w2n dw) 32 u.vs_memory` by
    (qpat_assum `typed_copy_state_frame sl _ _ u t`
       (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def, typed_copy_frame_def]) >>
     first_x_assum irule >> simp[] >> decide_tac) >>
  `!i. i < 32 ==> (w2n dw + i IN tf.t_mem <=> w2n dw + i IN tu.t_mem)` by
    (rpt strip_tac >> first_x_assum irule >> simp[] >> decide_tac) >>
  `!m. mem_agree_outside tf.t_mem t.vs_memory m ==> mem_word_at (w2n dw) m = n2w (LENGTH vs)` by
    (rpt strip_tac >>
     drule_all copied_window_agree_witness >>
     disch_then (qx_choose_then `mix` strip_assume_tac) >>
     `mem_word_at (w2n dw) mix = n2w (LENGTH vs)` by metis_tac[] >>
     gvs[mem_word_at_def, GSYM mem_bytes_at_def]) >>
  `typed_copy_state_frame sa (w2n dw) (32 + LENGTH vs * type_memory_size dtv) s t` by
    (irule typed_copy_state_frame_trans >> qexists_tac `u` >> conj_tac
     >- (irule typed_copy_state_frame_subinterval >> qexistsl_tac [`w2n dw`,`32`] >>
         simp[]) >>
     irule typed_copy_state_frame_subinterval >>
     qexistsl_tac [`w2n (dw + 32w)`,`LENGTH vs * type_memory_size dtv`] >>
     conj_tac >- simp[] >>
     conj_tac >- (simp[Abbr `dst_bytes`] >> decide_tac) >>
     irule typed_copy_state_frame_mono >> qexists_tac `sl` >> asm_rewrite_tac[]) >>
  `!i. ~(w2n dw <= i /\ i < w2n dw + (32 + LENGTH vs * type_memory_size dtv)) ==>
     (i IN tf.t_mem <=> i IN tn.t_mem)` by
    (gen_tac >> disch_tac >>
     `~(w2n dw <= i /\ i < w2n dw + 32) /\
      ~(w2n (dw + 32w) <= i /\ i < w2n (dw + 32w) + LENGTH vs * type_memory_size dtv)` by
       (simp[Abbr `dst_bytes`] >> decide_tac) >>
     metis_tac[]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[Abbr `dst_bytes`] >> rpt conj_tac
  >- (irule gas_origin_ptr_path_from_no_dead >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >> simp[])
  >- (rpt strip_tac >> simp[typed_copy_dynarray_representation] >>
     rpt strip_tac >>
     `w2n dw + (i * type_memory_size dtv + 32) =
      w2n (dw + 32w) + i * type_memory_size dtv` by decide_tac >>
     pop_assum SUBST1_TAC >>
     qpat_assum `!i m. _ /\ mem_agree_outside tf.t_mem _ _ ==> _`
       (qspecl_then [`i`,`m`] match_mp_tac) >> asm_rewrite_tac[]) >>
  metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

Theorem stage_extend_source_widened:
  src_ty <> elem /\
  stage_extend_source cenv (Var source) src_ty elem sa = (scratch,sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  MEM func ctx.ctx_functions /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ not_fresh_at sa source /\
  lookup_var source s = SOME src_ref /\
  ptr_covers G tn source s (32 + LENGTH vs * type_memory_size stv) /\
  w2n src_ref + (32 + LENGTH vs * type_memory_size stv) <= s.vs_alloca_next /\
  w2n src_ref + (32 + LENGTH vs * type_memory_size stv) <= w2n s.vs_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!fn i u. frag_reachable ctx func s fn i u ==> dalloca_fmp_headroom i u) /\
  venomLayout$ceil32 (32 + LENGTH vs * type_memory_size dtv) <= 2 ** 255 + 2 ** 64 /\
  type_memory_bytes cenv src_ty = type_memory_size stv /\
  type_memory_bytes cenv elem = type_memory_size dtv /\
  LENGTH vs < dimword (:256) /\
  val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  (!i. i < LENGTH vs ==>
    typed_copy_origin_ptr_entry F cenv ctx elem src_ty dtv stv (EL i vs) /\
    val_wf dtv (EL i vs)) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n src_ref) m) ==>
  ?scratch_name t Gf tf.
    scratch = Var scratch_name /\ lookup_var scratch_name t = SOME s.vs_fmp /\
    ptr_covers Gf tf scratch_name t (32 + LENGTH vs * type_memory_size dtv) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (32 + LENGTH vs * type_memory_size dtv) /\
    t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_alloca_next = s.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    typed_copy_state_frame sa (w2n s.vs_fmp) (32 + LENGTH vs * type_memory_size dtv)
      (s with vs_fmp := t.vs_fmp) t /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!p. not_fresh_at sa p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV dtv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n s.vs_fmp) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all extend_stage_widened_cuts >>
  disch_then (qx_choosel_then [`len_op`,`payload_op`,`count_op`,`loop_count`,`src_data`,
    `dst_data`,`slot_loop`,`so`,`doff`,`sp`,`dp`,`after_load`,`after_mul`,`before_alloc`,
    `after_alloc`,`after_read`,`after_store`,`after_src_base`,`before_loop`,`stb`,
    `b1`,`b2`,`b3`,`b4`,`b5`] (map_every assume_tac o CONJUNCTS)) >>
  `?lv. len_op = Var lv` by
    (qpat_assum `emit_op MLOAD _ sa = _` (mp_then Any mp_tac emitted_insts_emit_op) >>
     metis_tac[]) >>
  `?lv. loop_count = Var lv` by
    (qpat_assum `emit_op MLOAD _ after_alloc = _` (mp_then Any mp_tac emitted_insts_emit_op) >>
     metis_tac[]) >>
  `?dv. src_data = Var dv` by
    (qpat_assum `emit_op ADD _ after_store = _` (mp_then Any mp_tac emitted_insts_emit_op) >>
     metis_tac[]) >>
  `?dv. dst_data = Var dv` by
    (qpat_assum `emit_op ADD _ after_src_base = _` (mp_then Any mp_tac emitted_insts_emit_op) >>
     metis_tac[]) >>
  qpat_x_assum `len_op = Var _` SUBST_ALL_TAC >>
  qpat_x_assum `loop_count = Var _` SUBST_ALL_TAC >>
  qpat_x_assum `src_data = Var _` SUBST_ALL_TAC >>
  qpat_x_assum `dst_data = Var _` SUBST_ALL_TAC >>
  rename1 `emit_op MLOAD [Var source] sa = (Var len_name,after_load)` >>
  rename1 `emit_op MLOAD [Var source] after_alloc = (Var lv,after_read)` >>
  rename1 `emit_op ADD [Var source;Lit 32w] after_store = (Var sdv,after_src_base)` >>
  rename1 `emit_op ADD [_;Lit 32w] after_src_base = (Var ddv,before_loop)` >>
  qabbrev_tac `src_bytes = 32 + LENGTH (vs:value list) * type_memory_size stv` >>
  qabbrev_tac `dst_bytes = 32 + LENGTH (vs:value list) * type_memory_size dtv` >>
  `venomLayout$ceil32 dst_bytes <= 2 ** 255 + 2 ** 64` by simp[Abbr `dst_bytes`] >>
  `dst_bytes <= venomLayout$ceil32 dst_bytes` by simp[venomLayoutTheory.ceil32_ge] >>
  `dst_bytes < dimword (:256)` by
    (irule lt_dimword_256 >> qexists_tac `256` >> PURE_REWRITE_TAC[LESS_EQ_REFL,AND_CLAUSES] >>
     irule LESS_EQ_LESS_TRANS >> qexists_tac `2 ** 255 + 2 ** 64` >>
     conj_tac >- EVAL_TAC >>
     irule LESS_EQ_TRANS >> qexists_tac `venomLayout$ceil32 dst_bytes` >> asm_rewrite_tac[]) >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >>
  `w2n src_ref + 32 <= s.vs_alloca_next /\ w2n src_ref + 32 < dimword (:256) /\
   w2n src_ref + src_bytes < dimword (:256)` by
    (fs[Abbr `src_bytes`] >> decide_tac) >>
  `ptr_covers G tn source s 32` by
    (qpat_assum `ptr_covers G tn source s src_bytes`
       (mp_then Any match_mp_tac ptr_covers_mono) >> simp[Abbr `src_bytes`]) >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       mem_word_at (w2n src_ref) m = n2w (LENGTH vs)` by fs[val_in_memory_dynarray] >>
  mp_tac (Q.INST [`n` |-> `LENGTH (vs:value list)`,
    `stride` |-> `type_memory_bytes cenv elem`] extend_stage_count_path) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`count_name`,`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `u.vs_fmp = s.vs_fmp /\ u.vs_initial_fmp = s.vs_initial_fmp /\
   u.vs_alloca_next = s.vs_alloca_next /\ lookup_var source u = SOME src_ref` by
    (qpat_assum `typed_copy_state_frame sa 0 0 s u`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def, venom_state_component_equality]) >>
     simp[]) >>
  `eval_operand count_op u = SOME (n2w dst_bytes)` by simp[Abbr `dst_bytes`] >>
  `w2n (n2w dst_bytes:bytes32) = dst_bytes` by simp[wordsTheory.w2n_n2w] >>
  `not_fresh_at before_alloc source /\ not_fresh_at after_alloc source /\
   not_fresh_at after_read source` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `ptr_covers Gu tu source u src_bytes` by (first_assum irule >> simp[]) >>
  `w2n s.vs_fmp + venomLayout$ceil32 dst_bytes < dimword (:256)` by
    (qpat_assum `u.vs_fmp = s.vs_fmp` (PURE_REWRITE_TAC o single o SYM) >>
     drule_all extend_alloc_cut_headroom >> simp[]) >>
  `dst_bytes <= 2 ** 255 + 2 ** 64` by
    (irule LESS_EQ_TRANS >> qexists_tac `venomLayout$ceil32 dst_bytes` >> simp[]) >>
  `LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==>
   dalloca_size_bound (mk_inst before_alloc.cs_next_id DALLOCA [count_op]
      ["%" ++ toString before_alloc.cs_next_var]) u` by
    gvs[dalloca_size_bound_def, mk_inst_def] >>
  mp_tac (extend_allocate_scratch |> Q.INST [`s` |-> `u`, `G` |-> `Gu`, `tn` |-> `tu`,
    `sa` |-> `before_alloc`, `sb` |-> `after_alloc`, `n` |-> `n2w dst_bytes:bytes32`]) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`xd`,`p`,`Gp`,`tp`] (map_every assume_tac o CONJUNCTS)) >>
  `p.vs_inst_idx = LENGTH after_alloc.cs_current_insts /\
   p.vs_fmp = s.vs_fmp + n2w (venomLayout$ceil32 dst_bytes)` by simp[update_var_def] >>
  `typed_copy_state_frame before_alloc 0 0 (u with vs_fmp := p.vs_fmp) p` by
    (rewrite_tac[typed_copy_state_frame_def] >> conj_tac
     >- (qpat_assum `p = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
         simp[venom_state_component_equality, update_var_def]) >>
     simp[typed_copy_frame_refl] >> rpt strip_tac >>
     `lookup_var x p = lookup_var x u` by metis_tac[] >>
     simp[lookup_var_def]) >>
  qpat_x_assum `p = _` (K ALL_TAC) >>
  qpat_x_assum `scratch = Var xd` SUBST_ALL_TAC >>
  `not_fresh_at after_alloc xd /\ not_fresh_at after_read xd /\ not_fresh_at after_read lv /\
   not_fresh_at before_loop sdv /\ not_fresh_at before_loop ddv` by
    (`emit_op DALLOCA [count_op] before_alloc = (Var xd,after_alloc)` by
       (qpat_assum `compile_alloc_dynamic _ _ = _`
          (ACCEPT_TAC o REWRITE_RULE [compile_alloc_dynamic_def])) >>
     `not_fresh_at after_alloc xd` by
       (qpat_assum `emit_op DALLOCA _ _ = _` (mp_then Any mp_tac typed_copy_emit_op_fresh) >> simp[]) >>
     simp[] >> rpt conj_tac
     >- metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
     >- (qpat_assum `emit_op MLOAD _ after_alloc = _` (mp_then Any mp_tac typed_copy_emit_op_fresh) >> simp[])
     >- (qpat_assum `emit_op ADD _ after_store = _` (mp_then Any mp_tac typed_copy_emit_op_fresh) >>
         simp[] >> metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh])
     >- (qpat_assum `emit_op ADD _ after_src_base = _` (mp_then Any mp_tac typed_copy_emit_op_fresh) >> simp[])) >>
  `lookup_var source p = SOME src_ref /\ ptr_covers Gp tp source p src_bytes` by
    (qpat_assum `!x. not_fresh_at before_alloc x ==> _`
       (qspec_then `source` (fn th => qpat_assum `not_fresh_at before_alloc source`
         (map_every assume_tac o CONJUNCTS o MATCH_MP th))) >>
     conj_tac >- asm_rewrite_tac[] >>
     irule ptr_covers_lookup_frame >> qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]) >>
  `ptr_covers Gp tp source p 32` by
    (qpat_assum `ptr_covers Gp tp source p src_bytes`
       (mp_then Any match_mp_tac ptr_covers_mono) >> simp[Abbr `src_bytes`]) >>
  `!m. mem_agree_outside tp.t_mem p.vs_memory m ==>
     val_in_memory (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n src_ref) m` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`mem` |-> `s.vs_memory`, `before_taint` |-> `tn.t_mem`, `a` |-> `src_ref`,
       `tv` |-> `stv`,
       `scratch_end` |-> `w2n p.vs_fmp`, `start` |-> `w2n s.vs_fmp`]
       extend_preserve_source_during_alloc) >>
     impl_tac >-
       (rpt conj_tac
        >- first_assum ACCEPT_TAC
        >- (simp[Abbr `src_bytes`] >> decide_tac)
        >- first_assum ACCEPT_TAC >>
        `tp.t_mem = tn.t_mem UNION {j | w2n s.vs_fmp <= j /\ j < w2n p.vs_fmp} /\
         p.vs_memory = s.vs_memory` by simp[] >>
        qpat_assum `tp.t_mem = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
        qpat_assum `p.vs_memory = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
        first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!m. mem_agree_outside tp.t_mem p.vs_memory m ==>
     mem_word_at (w2n src_ref) m = n2w (LENGTH vs)` by
    (rpt strip_tac >>
     qpat_assum `!m. mem_agree_outside tp.t_mem p.vs_memory m ==> val_in_memory _ _ _ _`
       (qspec_then `m` (fn th =>
         qpat_assum `mem_agree_outside tp.t_mem p.vs_memory m`
           (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [val_in_memory_dynarray] o MATCH_MP th)))) >>
  mp_tac ((Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_dyn_read_path_bounded) |> Q.INST
    [`a` |-> `after_alloc`, `b` |-> `after_read`, `xs` |-> `source`, `sw` |-> `src_ref`,
     `off` |-> `0:num`, `len` |-> `0:num`, `s` |-> `p`, `G` |-> `Gp`, `tn` |-> `tp`,
     `N` |-> `LENGTH (vs:value list)`]) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`r`,`Gr`,`tr`] (map_every assume_tac o CONJUNCTS)) >>
  `r.vs_fmp = p.vs_fmp /\ r.vs_initial_fmp = p.vs_initial_fmp /\
   allocas_from lo r /\ allocas_below_fmp r` by
    (qpat_assum `typed_copy_state_frame after_alloc 0 0 p r`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def, venom_state_component_equality]) >>
     simp[] >> metis_tac[extend_copy_frame_allocas_from, typed_copy_state_frame_allocas_below_fmp]) >>
  `ci_mono after_read before_loop` by metis_tac[ci_mono_trans] >>
  `w2n r.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 dst_bytes` by
    metis_tac[] >>
  `copy_range_below_frontiers ctx r (w2n s.vs_fmp) dst_bytes` by
    (rewrite_tac[copy_range_below_frontiers_def] >> disj2_tac >> disj2_tac >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (asm_rewrite_tac[] >> qpat_assum `allocas_below_fmp s`
           (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [allocas_below_fmp_def])) >>
     qpat_assum `w2n r.vs_fmp = _` (PURE_ONCE_REWRITE_TAC o single) >> decide_tac) >>
  `lookup_var source r = SOME src_ref /\ lookup_var xd r = SOME s.vs_fmp /\
   ptr_covers Gr tr source r src_bytes /\ ptr_covers Gr tr xd r dst_bytes` by metis_tac[] >>
  `val_wf (ArrayTV stv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) /\
   (!m. mem_agree_outside tr.t_mem r.vs_memory m ==>
      val_in_memory (ArrayTV stv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) (w2n src_ref) m)` by
    (conj_tac
     >- (rewrite_tac[typed_copy_dynarray_wf, LESS_EQ_REFL] >>
         qpat_assum `val_wf (ArrayTV stv (Dynamic cap)) _`
           (ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE [typed_copy_dynarray_wf])) >>
     rpt strip_tac >>
     `mem_agree_outside tp.t_mem p.vs_memory m` by metis_tac[] >>
     rewrite_tac[val_in_memory_dynarray] >>
     qpat_assum `!m. mem_agree_outside tp.t_mem p.vs_memory m ==> _`
       (qspec_then `m` (fn th =>
         qpat_assum `mem_agree_outside tp.t_mem p.vs_memory m`
           (ACCEPT_TAC o REWRITE_RULE [val_in_memory_dynarray] o MATCH_MP th)))) >>
  qpat_assum `type_memory_bytes cenv src_ty = type_memory_size stv`
    (fn th => qpat_x_assum `emit_op MUL _ stb = _` (assume_tac o REWRITE_RULE [th])) >>
  qpat_assum `type_memory_bytes cenv elem = type_memory_size dtv`
    (fn th => qpat_x_assum `emit_op MUL _ b1 = _` (assume_tac o REWRITE_RULE [th])) >>
  mp_tac (extend_stage_widened_data |> Q.INST
    [`dty` |-> `elem`, `sty` |-> `src_ty`, `xs` |-> `source`, `sw` |-> `src_ref`,
     `dw` |-> `s.vs_fmp`, `sa` |-> `after_read`, `sb` |-> `after_store`,
     `sc` |-> `after_src_base`, `sl` |-> `before_loop`,
     `s` |-> `r`, `G` |-> `Gr`, `tn` |-> `tr`]) >>
  impl_tac >-
    (asm_rewrite_tac[] >> simp[Abbr `src_bytes`, Abbr `dst_bytes`] >> decide_tac) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `t.vs_fmp = r.vs_fmp /\ t.vs_initial_fmp = r.vs_initial_fmp /\
   t.vs_alloca_next = r.vs_alloca_next /\ allocas_from lo t /\ allocas_below_fmp t /\
   lookup_var xd t = SOME s.vs_fmp` by
    (qpat_assum `typed_copy_state_frame after_read _ _ r t`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def, venom_state_component_equality]) >>
     simp[] >> metis_tac[extend_copy_frame_allocas_from, typed_copy_state_frame_allocas_below_fmp]) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)` by
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >> asm_rewrite_tac[] >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gp`,`p`,`tp`] >> simp[] >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gr`,`r`,`tr`] >> simp[] >>
     irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  `ptr_covers Gf tf xd t dst_bytes` by
    (irule ptr_covers_lookup_frame >> qexistsl_tac [`Gr`,`r`,`tr`] >> simp[] >> metis_tac[]) >>
  `ci_mono sa before_alloc /\ ci_mono sa after_alloc /\ ci_mono sa after_read` by
    metis_tac[ci_mono_trans] >>
  `typed_copy_state_frame sa 0 0 (s with vs_fmp := p.vs_fmp) r` by
    (irule typed_copy_state_frame_trans >> qexists_tac `p` >> reverse conj_tac
     >- (irule typed_copy_state_frame_mono >> qexists_tac `after_alloc` >> simp[]) >>
     irule typed_copy_state_frame_trans >> qexists_tac `u with vs_fmp := p.vs_fmp` >> conj_tac
     >- (irule extend_copy_frame_fmp >> simp[]) >>
     irule typed_copy_state_frame_mono >> qexists_tac `before_alloc` >> simp[]) >>
  `typed_copy_state_frame sa (w2n s.vs_fmp) dst_bytes (s with vs_fmp := p.vs_fmp) t` by
    (irule typed_copy_state_frame_trans >> qexists_tac `r` >> conj_tac
     >- (qpat_assum `typed_copy_state_frame sa 0 0 (s with vs_fmp := p.vs_fmp) r`
           (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
         simp[typed_copy_state_frame_def, typed_copy_frame_refl]) >>
     irule typed_copy_state_frame_mono >> qexists_tac `after_read` >> simp[Abbr `dst_bytes`]) >>
  `w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 dst_bytes` by metis_tac[] >>
  `!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)` by
    (gen_tac >> disch_tac >>
     `~(w2n s.vs_fmp <= i /\ i < w2n s.vs_fmp + dst_bytes)` by decide_tac >>
     `i IN tp.t_mem <=> i IN tn.t_mem` by
       (simp[] >> decide_tac) >>
     metis_tac[]) >>
  qexistsl_tac [`xd`,`t`,`Gf`,`tf`] >> simp[] >> rpt conj_tac >>
  metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]
QED

Theorem stage_extend_source_run:
  stage_extend_source cenv (Var source) src_ty elem sa = (scratch,sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  MEM func ctx.ctx_functions /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ not_fresh_at sa source /\
  lookup_var source s = SOME src_ref /\
  ptr_covers G tn source s (32 + LENGTH vs * type_memory_size stv) /\
  w2n src_ref + (32 + LENGTH vs * type_memory_size stv) <= s.vs_alloca_next /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ fmp_room ctx func s /\
  alloca_next_valid s /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!fn i u. frag_reachable ctx func s fn i u ==> dalloca_fmp_headroom i u) /\
  type_memory_bytes cenv src_ty = type_memory_size stv /\
  type_memory_bytes cenv elem = type_memory_size dtv /\
  evaluate_type tenv (ArrayT src_ty (Dynamic cap)) = SOME (ArrayTV stv (Dynamic cap)) /\
  evaluate_type tenv src_ty = SOME stv /\ evaluate_type tenv elem = SOME dtv /\
  type_memory_size (ArrayTV stv (Dynamic cap)) < 2 ** 64 /\
  type_memory_size dtv < 2 ** 64 /\
  val_wf (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) /\
  (!i. i < LENGTH vs ==>
    typed_copy_origin_ptr_entry F cenv ctx elem src_ty dtv stv (EL i vs) /\
    val_wf dtv (EL i vs)) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (ArrayTV stv (Dynamic cap)) (ArrayV (DynArrayV vs)) (w2n src_ref) m) ==>
  ?scratch_name t Gf tf.
    scratch = Var scratch_name /\ lookup_var scratch_name t = SOME s.vs_fmp /\
    ptr_covers Gf tf scratch_name t (32 + LENGTH vs * type_memory_size dtv) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    w2n t.vs_fmp = w2n s.vs_fmp + venomLayout$ceil32 (32 + LENGTH vs * type_memory_size dtv) /\
    t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_alloca_next = s.vs_alloca_next /\
    allocas_below_fmp t /\ allocas_from lo t /\
    typed_copy_state_frame sa (w2n s.vs_fmp) (32 + LENGTH vs * type_memory_size dtv)
      (s with vs_fmp := t.vs_fmp) t /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!p. not_fresh_at sa p ==>
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p)) /\
    (!dst_cap m. mem_agree_outside tf.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV dtv (Dynamic dst_cap))
         (ArrayV (DynArrayV vs)) (w2n s.vs_fmp) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca ctx` by (irule extend_stage_has_dalloca >> metis_tac[]) >>
  `w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
   s.vs_alloca_next + pending_alloca_size func s +
     CARD {g | TC (fn_directly_calls ctx) func.fn_name g} * unit_alloca_frame ctx
     <= w2n s.vs_initial_fmp` by fs[fmp_room_def] >>
  `s.vs_alloca_next <= w2n s.vs_initial_fmp` by decide_tac >>
  `allocas_below_fmp s` by
    (simp[allocas_below_fmp_def] >> rpt strip_tac >>
     drule_all (REWRITE_RULE [venomMemDefsTheory.alloca_next_valid_def]
       (ASSUME ``alloca_next_valid s``)) >>
     decide_tac) >>
  `w2n src_ref + (32 + LENGTH vs * type_memory_size stv) <= w2n s.vs_fmp` by decide_tac >>
  mp_tac (Q.INST [`stride` |-> `type_memory_size dtv`,`sty` |-> `src_ty`] extend_stage_allocation_size) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH vs < dimword (:256)` by
    (irule lt_dimword_256 >> qexists_tac `64` >>
     asm_rewrite_tac[] >> EVAL_TAC) >>
  Cases_on `src_ty = elem`
  >- (`stv = dtv` by metis_tac[optionTheory.SOME_11] >>
      qpat_x_assum `stv = dtv` SUBST_ALL_TAC >>
      qpat_x_assum `src_ty = elem` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`tv` |-> `dtv`] stage_extend_source_same_type) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  mp_tac stage_extend_source_widened >>
  impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC
QED

Theorem extend_stage_preserves_region:
  typed_copy_state_frame sa (w2n s.vs_fmp) n (s with vs_fmp := t.vs_fmp) t /\
  (!i. ~(w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp) ==> (i IN tf.t_mem <=> i IN tn.t_mem)) /\
  w2n s.vs_fmp+n <= w2n t.vs_fmp /\ addr+type_memory_size tv <= w2n s.vs_fmp /\
  val_wf tv v /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==> val_in_memory tv v addr m) ==>
  !m. mem_agree_outside tf.t_mem t.vs_memory m ==> val_in_memory tv v addr m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `typed_copy_state_frame _ _ _ _ _`
    (assume_tac o cj 3 o SIMP_RULE (srw_ss()) [typed_copy_state_frame_def]) >>
  `val_footprint tv v <= type_memory_size tv` by metis_tac[exprSimPropsTheory.val_footprint_le] >>
  qspecl_then [`tn.t_mem`,`tf.t_mem`,`s.vs_memory`,`t.vs_memory`,
    `{i | w2n s.vs_fmp <= i /\ i < w2n t.vs_fmp}`,`tv`,`v`,`addr`]
    MATCH_MP_TAC robust_val_in_memory_exterior_frame >>
  simp[] >> rpt strip_tac >>
  qpat_assum `typed_copy_frame _ _ _ _`
    (mp_tac o SIMP_RULE (srw_ss()) [typed_copy_frame_def]) >>
  disch_then (qspec_then `i` (qspec_then `1` mp_tac) o CONJUNCT1) >>
  disch_then irule >> decide_tac
QED
