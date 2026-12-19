Theory bodyFullExtendMemory
Ancestors
  robustCopyTransportPtr exprSimMemoryTransport exprSimAggregateEncoding
  exprSimProps abiDecoderArrayPrefix valueEncodingDefs valueEncodingProps valueEncodingProofs
  logStoreDataOriginPtr bodyPtrDefs venomMemProofs venomState valueCopy
  bodyFullAbiEncodeCopy bodyFullAbiEncodeStore bodyFullDynamicBuffer
  bodyPtrMakeArrayPrimitiveInstall typedCopyOriginPtrFields typedCopyOriginPtrBase
  typedCopyOriginPtrDynArray typedCopyLayoutPtr bodyFullExtendBounds
  fragGasOriginPtrDead bodyFullStoreSlotsAddresses stmtSimStoreCopy
  freshWrites exprLoweringProps fragGasOriginPtrLoop assignTuplePtrCopyLen reasonCopySourcePtr
  bodyPtrBytestringBuiltinsUintGhost fragExecPtr fragGasOriginPtr fragExec
  typedMemoryCopy venomInst venomExecSemantics context compileEnv emitHelper
  bodyFullExtendCodeCuts stmtLoweringMono
  ptrDiscipline memSafeRun instMemFrontier unitTransformDefs codegenRel contextCodegenRel
  loweringPosts words list arithmetic pred_set

Triviality robust_elems_copy_window:
  !tv vs dest src before_mem before_taint after_mem after_taint mem.
  EVERY (val_wf tv) vs /\
  mem_bytes_at dest (LENGTH vs * type_memory_size tv) after_mem =
    mem_bytes_at src (LENGTH vs * type_memory_size tv) before_mem /\
  (!i. i < LENGTH vs * type_memory_size tv ==>
       (dest+i IN after_taint <=> src+i IN before_taint)) /\
  (!m. mem_agree_outside before_taint before_mem m ==> elems_in_memory vs src tv m) /\
  mem_agree_outside after_taint after_mem mem ==>
  elems_in_memory vs dest tv mem
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all copied_window_agree_witness >>
  disch_then (qx_choose_then `mix` strip_assume_tac) >>
  `elems_in_memory vs src tv mix` by simp[] >>
  irule elems_in_memory_intro >> qx_gen_tac `j` >> strip_tac >>
  `val_wf tv (EL j vs)` by fs[EVERY_EL] >>
  qspecl_then [`tv`, `EL j vs`, `src+j*type_memory_size tv`,
    `dest+j*type_memory_size tv`, `mix`, `mem`] MATCH_MP_TAC
    val_in_memory_relocate_footprint >>
  conj_tac >- metis_tac[elems_in_memory_EL] >>
  asm_rewrite_tac[] >>
  `val_footprint tv (EL j vs) <= type_memory_size tv` by metis_tac[val_footprint_le] >>
  `(j+1) * type_memory_size tv <= LENGTH vs * type_memory_size tv` by simp[] >>
  irule LIST_EQ >> simp[EL_mem_bytes_at] >> qx_gen_tac `i` >> strip_tac >>
  `j*type_memory_size tv + i < LENGTH vs*type_memory_size tv` by
    (qpat_assum `(j+1)*_ <= _` mp_tac >> simp[RIGHT_ADD_DISTRIB] >> decide_tac) >>
  qpat_assum `mem_bytes_at src _ mix = mem_bytes_at dest _ mem`
    (mp_tac o AP_TERM (Term `EL (j*type_memory_size tv+i) : word8 list -> word8`)) >>
  simp[EL_mem_bytes_at, AC ADD_ASSOC ADD_COMM]
QED

Theorem extend_memory_robust_contents:
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside before_taint before_mem m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) dest m) /\
  (!m. mem_agree_outside before_taint before_mem m ==>
       val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) src m) /\
  (!m. mem_agree_outside after_taint after_mem m ==>
       mem_word_at dest m = n2w (LENGTH xs + LENGTH ys)) /\
  mem_bytes_at (dest+32) (LENGTH xs * type_memory_size tv) after_mem =
    mem_bytes_at (dest+32) (LENGTH xs * type_memory_size tv) before_mem /\
  mem_bytes_at (dest+32+LENGTH xs*type_memory_size tv) (LENGTH ys * type_memory_size tv) after_mem =
    mem_bytes_at (src+32) (LENGTH ys * type_memory_size tv) before_mem /\
  (!i. i < LENGTH xs * type_memory_size tv ==>
       (dest+32+i IN after_taint <=> dest+32+i IN before_taint)) /\
  (!i. i < LENGTH ys * type_memory_size tv ==>
       (dest+32+LENGTH xs*type_memory_size tv+i IN after_taint <=> src+32+i IN before_taint)) ==>
  !m. mem_agree_outside after_taint after_mem m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) dest m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt strip_tac >>
  fs[val_in_memory_dynarray, LENGTH_APPEND, elems_in_memory_append] >>
  conj_tac
  >- (qspecl_then [`tv`, `xs`, `dest+32`, `dest+32`, `before_mem`, `before_taint`,
        `after_mem`, `after_taint`, `m`] mp_tac robust_elems_copy_window >>
      simp[] >> metis_tac[]) >>
  qspecl_then [`tv`, `ys`, `dest+32+LENGTH xs*type_memory_size tv`, `src+32`,
    `before_mem`, `before_taint`, `after_mem`, `after_taint`, `m`] mp_tac robust_elems_copy_window >>
  simp[] >> metis_tac[]
QED

Theorem extend_mcopy_store_robust:
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside before_taint s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) dest m) /\
  (!m. mem_agree_outside before_taint s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) src m) /\
  dest_data = dest+32+LENGTH xs*type_memory_size tv /\
  n = LENGTH ys*type_memory_size tv /\
  copied = mcopy dest_data (src+32) n s /\
  after_taint =
    ((before_taint DIFF {i | dest_data <= i /\ i < dest_data+n}) UNION
     {dest_data+i | i < n /\ src+32+i IN before_taint}) DIFF
    {i | dest <= i /\ i < dest+32} ==>
  !m. mem_agree_outside after_taint
    (mstore dest (n2w (LENGTH xs+LENGTH ys)) copied).vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) dest m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `new_mem = (mstore dest (n2w (LENGTH xs+LENGTH ys)) copied).vs_memory` >>
  rpt strip_tac >> irule extend_memory_robust_contents >> asm_rewrite_tac[] >>
  qexistsl_tac [`new_mem`, `after_taint`, `s.vs_memory`, `before_taint`, `source_cap`, `src`] >>
  asm_rewrite_tac[] >>
  rpt conj_tac
  >- (qx_gen_tac `final_mem` >> strip_tac >>
      `mem_bytes_at dest 32 final_mem = mem_bytes_at dest 32 new_mem` by
        (sym_tac >> irule mem_agree_outside_window >> qexists_tac `after_taint` >> fs[] >>
         qpat_assum `after_taint = _` (REWRITE_TAC o single) >> simp[]) >>
      `mem_word_at dest new_mem = n2w (LENGTH xs+LENGTH ys)` by
        simp[Abbr `new_mem`, mstore_mem_word_at_same] >>
      fs[mem_word_at_def, GSYM mem_bytes_at_def])
  >- (qx_gen_tac `i` >> strip_tac >>
      `dest+32+i < dest_data` by decide_tac >>
      qpat_assum `after_taint = _` (REWRITE_TAC o single) >>
      simp[PULL_EXISTS] >> decide_tac)
  >- (qx_gen_tac `i` >> strip_tac >>
      `dest+32 <= dest_data+i /\ dest_data+i < dest_data+n` by decide_tac >>
      qpat_assum `after_taint = _` (REWRITE_TAC o single) >>
      qpat_assum `dest_data = _` (REWRITE_TAC o single o SYM) >>
      simp[PULL_EXISTS])
  >- (simp[Abbr `new_mem`, mstore_mem_bytes_at_disjoint] >>
      qpat_assum `copied = _` (REWRITE_TAC o single) >>
      irule mem_bytes_at_mcopy_disjoint >> simp[]) >>
  simp[Abbr `new_mem`, mstore_mem_bytes_at_disjoint] >>
  qpat_assum `copied = _` (REWRITE_TAC o single) >>
  simp[mcopy_mem_bytes_at_same]
QED

Theorem extend_write_memory_payload:
  compile_copy_memory_dynamic (Var suffix) (Var scratch) count_op sa = ((),sb) /\
  compile_ptr_store ctor imm LocMemory (Var target) len_op sb = ((),sf) /\
  fn_has_code sa sb func /\ fn_has_code sb sf func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var target s = SOME dw /\ lookup_var scratch s = SOME sw /\
  lookup_var suffix s = SOME tw /\
  w2n tw = w2n dw+32+LENGTH xs*type_memory_size tv /\
  eval_operand count_op s = SOME nw /\ op_taint tn count_op = {} /\
  w2n nw = LENGTH ys*type_memory_size tv /\
  eval_operand len_op s = SOME (n2w (LENGTH xs+LENGTH ys)) /\ op_taint tn len_op = {} /\
  ptr_covers G tn target s 32 /\
  ptr_covers G tn suffix s (w2n nw) /\ ptr_covers G tn scratch s (w2n nw) /\
  w2n dw + 32 <= s.vs_alloca_next /\ w2n tw + w2n nw <= s.vs_alloca_next /\
  32 <= w2n sw /\ w2n s.vs_initial_fmp <= w2n sw /\ w2n sw + w2n nw <= w2n s.vs_fmp /\
  allocas_from lo s /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n dw) m) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) (w2n sw-32) m) ==>
  ?t tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts /\ t.vs_vars = s.vs_vars /\
    typed_copy_state_frame sa (w2n dw) (32+(LENGTH xs+LENGTH ys)*type_memory_size tv) s t /\
    tf.t_var = tn.t_var /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + 32 + (LENGTH xs+LENGTH ys)*type_memory_size tv) ==>
      (i IN tf.t_mem <=> i IN tn.t_mem)) /\
    (!m. mem_agree_outside tf.t_mem t.vs_memory m ==>
         val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) (w2n dw) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `compile_copy_memory_dynamic _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [compile_copy_memory_dynamic_def]) >>
  qpat_assum `compile_ptr_store _ _ LocMemory _ _ _ = _`
    (assume_tac o REWRITE_RULE [compile_ptr_store_def]) >>
  qpat_assum `emit_void MCOPY _ _ = _` (mp_then Any mp_tac emit_void_fetch_boundary) >>
  disch_then (qspec_then `func` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `copy_bb` strip_assume_tac) >>
  qpat_assum `emit_void MSTORE _ _ = _` (mp_then Any mp_tac emit_void_fetch_boundary) >>
  disch_then (qspec_then `func` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `store_bb` strip_assume_tac) >>
  qabbrev_tac `i = mk_inst sa.cs_next_id MCOPY [Var suffix;Var scratch;count_op] []` >>
  qabbrev_tac `copy = mcopy (w2n tw) (w2n sw) (w2n nw) s` >>
  qabbrev_tac `u = copy with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  qabbrev_tac `tu = step_taint i s copy tn` >>
  `mem_safe_step 0 ctx i s` by
    simp[Abbr `i`, mk_inst_def, mem_safe_step_non_invoke,
         inst_mem_below_frontiers_def, inst_dload_in_section_def,
         source_memory_read_ranges_def, source_memory_write_ranges_def,
         sized_source_write_range_def, eval_operand_def] >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G,tu)` by
    (qspecl_then [`s`, `ctx`, `func`, `copy_bb`, `sa.cs_next_id`, `suffix`,
      `scratch`, `count_op`, `sw`, `tw`, `nw`, `D`, `lo`, `explicit`, `PG`, `G`, `tn`]
      mp_tac mcopy_origin_ptr_path >> simp[Abbr `i`, Abbr `copy`, Abbr `u`, Abbr `tu`]) >>
  `tu.t_var = tn.t_var /\ tu.t_stor = tn.t_stor /\ tu.t_trans = tn.t_trans /\
   tu.t_mem = (tn.t_mem DIFF {j | w2n tw <= j /\ j < w2n tw+w2n nw}) UNION
     {w2n tw+j | j < w2n nw /\ w2n sw+j IN tn.t_mem}` by
    (qspecl_then [`PG`, `G`, `tn`, `s`, `sa.cs_next_id`, `Var suffix`, `Var scratch`,
      `count_op`, `sw`, `tw`, `nw`] mp_tac mcopy_operand_ghost_frame >>
     simp[Abbr `i`, Abbr `copy`, Abbr `tu`, eval_operand_def]) >>
  `tu.t_imm = tn.t_imm` by
    simp[Abbr `tu`, Abbr `i`, step_taint_def, set_var_taint_def, adopt_reset_def,
         imm_taint_def, mk_inst_def] >>
  `u.vs_vars = s.vs_vars /\ u.vs_labels = s.vs_labels /\ ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
   u.vs_inst_idx = LENGTH sb.cs_current_insts /\ u.vs_alloca_next = s.vs_alloca_next /\
   u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp /\
   u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_memory = copy.vs_memory` by
    simp[Abbr `u`, Abbr `copy`, mcopy_def, write_memory_with_expansion_def] >>
  `lookup_var target u = SOME dw /\ eval_operand len_op u = SOME (n2w (LENGTH xs+LENGTH ys)) /\
   op_taint tu len_op = {} /\ ptr_covers G tu target u 32` by
    (Cases_on `len_op` >> gvs[lookup_var_def, eval_operand_def, op_taint_def, ptr_covers_def]) >>
  `allocas_from lo u /\ allocas_below_fmp u` by (fs[allocas_from_def, allocas_below_fmp_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `stored = mstore (w2n dw) (n2w (LENGTH xs+LENGTH ys)) u` >>
  qabbrev_tac `t = stored with vs_inst_idx := LENGTH sf.cs_current_insts` >>
  qabbrev_tac `tf = step_taint (mk_inst sb.cs_next_id MSTORE [Var target;len_op] []) u stored tu` >>
  `inst_mem_below_frontier (mk_inst sb.cs_next_id MSTORE [Var target;len_op] []) u /\
   inst_dload_in_section (mk_inst sb.cs_next_id MSTORE [Var target;len_op] []) u` by
    simp[mk_inst_def, inst_mem_below_frontier_def, inst_dload_in_section_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def,
      fixed_source_write_range_def, eval_operand_def] >>
  `copy_bb = store_bb` by
    (qpat_assum `lookup_block sb.cs_current_bb _ = SOME store_bb` mp_tac >>
     qpat_assum `sb.cs_current_bb = sa.cs_current_bb` (REWRITE_TAC o single) >>
     qpat_assum `lookup_block sa.cs_current_bb _ = SOME copy_bb` (REWRITE_TAC o single) >> simp[]) >>
  `get_instruction store_bb (SUC (LENGTH sa.cs_current_insts)) =
   SOME (mk_inst sb.cs_next_id MSTORE [Var target;len_op] [])` by
    (qpat_assum `LENGTH sb.cs_current_insts = _` (REWRITE_TAC o single o SYM) >>
     qpat_assum `get_instruction store_bb _ = SOME (mk_inst _ MSTORE _ [])` ACCEPT_TAC) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (u,G,tu) [] (OK t,G,tf)` by
    (qspecl_then [`u`, `ctx`, `func`, `store_bb`, `sb.cs_next_id`, `target`, `len_op`,
      `dw`, `n2w (LENGTH xs+LENGTH ys)`, `D`, `lo`, `explicit`, `PG`, `G`, `tu`]
      mp_tac abi_encode_mstore_origin_path >> fs[Abbr `stored`, Abbr `t`, Abbr `tf`]) >>
  `tf = tu with t_mem := tu.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw+32}` by
    (qspecl_then [`tu`, `u`, `sb.cs_next_id`, `target`, `len_op`, `dw`, `n2w (LENGTH xs+LENGTH ys)`]
      mp_tac clean_mstore_taint_state >> simp[Abbr `stored`, Abbr `tf`]) >>
  `typed_copy_state_frame sa (w2n tw) (w2n nw) s u` by
    simp[Abbr `u`, Abbr `copy`, typed_copy_mcopy_state_frame] >>
  `typed_copy_state_frame sa (w2n dw) 32 u t` by
    simp[Abbr `t`, Abbr `stored`, typed_copy_mstore_state_frame] >>
  `w2n tw+w2n nw = w2n dw+32+(LENGTH xs+LENGTH ys)*type_memory_size tv` by
    (PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB] >> decide_tac) >>
  qexistsl_tac [`t`, `tf`] >>
  conj_tac
  >- (qpat_assum `gas_origin_ptr_path F _ (s,G,tn) [] (OK u,G,tu)`
        (mp_then Any (qspecl_then [`u`, `G`, `tu`, `[]`, `OK t`, `G`, `tf`] mp_tac)
          gas_origin_ptr_path_append) >>
      asm_rewrite_tac[APPEND]) >>
  `~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\ t.vs_inst_idx = LENGTH sf.cs_current_insts /\
   t.vs_vars = s.vs_vars` by
    simp[Abbr `t`, Abbr `stored`, mstore_def, write_memory_with_expansion_def] >>
  simp[] >>
  rpt conj_tac
  >- (irule typed_copy_state_frame_trans >> qexists_tac `u` >> conj_tac >>
      irule typed_copy_state_frame_subinterval >> goal_assum (drule_at Any) >> decide_tac)
  >- (qx_gen_tac `k` >> strip_tac >>
      `!offset. offset < LENGTH ys*type_memory_size tv ==>
         k <> offset + (w2n dw + (LENGTH xs*type_memory_size tv+32))` by
        (pop_assum mp_tac >> PURE_REWRITE_TAC[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> decide_tac) >>
      simp[PULL_EXISTS] >> metis_tac[]) >>
  `t.vs_memory = (mstore (w2n dw) (n2w (LENGTH xs+LENGTH ys)) copy).vs_memory` by
    simp[Abbr `t`, Abbr `stored`, Abbr `u`, mstore_def, write_memory_with_expansion_def] >>
  mp_tac (Q.INST [`dest` |-> `w2n (dw:bytes32)`, `src` |-> `w2n (sw:bytes32)-32`, `source_cap` |-> `source_cap:num`,
    `before_taint` |-> `tn.t_mem`, `copied` |-> `copy`, `n` |-> `w2n (nw:bytes32)`,
    `dest_data` |-> `w2n (tw:bytes32)`, `after_taint` |-> `tf.t_mem`] extend_mcopy_store_robust) >>
  simp[Abbr `copy`]
QED

Theorem extend_restore_staged_fmp:
  emit_void SETFMP [Var scratch] sa = ((),sb) /\ fn_has_code sa sb func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var scratch s = SOME old /\ op_taint tn (Var scratch) = {} /\
  allocas_from lo s /\ allocas_below_fmp s /\
  w2n s.vs_initial_fmp <= w2n old /\ w2n old <= w2n s.vs_fmp ==>
  allocas_below_fmp (s with vs_fmp := old) /\
  sb.cs_current_bb = sa.cs_current_bb /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (s with <|vs_fmp := old; vs_inst_idx := LENGTH sb.cs_current_insts|>),G,tn)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all emit_void_fetch_boundary >> strip_tac >>
  qabbrev_tac `i = mk_inst sa.cs_next_id SETFMP [Var scratch] []` >>
  `get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode = SETFMP /\
   i.inst_operands = [Var scratch] /\ i.inst_outputs = []` by
    simp[Abbr `i`, mk_inst_def] >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  mp_tac (Q.INST [`s` |-> `s`, `bb` |-> `bb`, `inst` |-> `i`,
    `v` |-> `scratch`, `old` |-> `old:bytes32`] restore_fmp_origin_path) >>
  simp[]
QED

Theorem extend_payload_base:
  emit_op ADD [Var root;Lit 32w] sa = (op,sb) /\ fn_has_code sa sb func /\
  fn_inst_ids_distinct func /\ not_fresh_at sa root /\
  lookup_var root s = SOME w /\ ptr_covers G tn root s (32+n) /\
  w2n w+32 < dimword (:256) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  allocas_below_fmp s /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?p t Gf tf.
    op = Var p /\ not_fresh_at sb p /\ lookup_var p t = SOME (n2w (w2n w+32)) /\
    ptr_covers Gf tf p t n /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    typed_copy_state_frame sa 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_below_fmp t /\ allocas_from lo t /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`root`, `32`, `n`, `32+n`, `sa`, `op`, `sb`, `w:bytes32`,
    `lo`, `explicit`, `ctx`, `func`, `PG`, `s`, `G`, `tn`, `0`, `0`]
    mp_tac (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_add_path) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`p`,`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`p`,`t`,`Gf`,`tf`] >> simp[] >> conj_tac
  >- (irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  metis_tac[typed_copy_state_frame_allocas_below_fmp]
QED

Theorem extend_payload_suffix:
  emit_op ADD [Var target;Lit 32w] sa = (base_op,sm) /\
  emit_op MUL [Var old_len;Lit (n2w stride)] sm = (off_op,sn) /\
  emit_op ADD [base_op;off_op] sn = (dest_op,sb) /\
  fn_has_code sa sm func /\ fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  not_fresh_at sa target /\ not_fresh_at sa old_len /\
  lookup_var target s = SOME dw /\ lookup_var old_len s = SOME (n2w i) /\
  op_taint tn (Var old_len) = {} /\ ptr_covers G tn target s (32+i*stride+n) /\
  w2n dw+32+i*stride < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?p t Gf tf.
    dest_op = Var p /\ not_fresh_at sb p /\
    lookup_var p t = SOME (n2w (w2n dw+32+i*stride)) /\ ptr_covers Gf tf p t n /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    typed_copy_state_frame sa 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_below_fmp t /\ allocas_from lo t /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`root` |-> `target`, `op` |-> `base_op`, `sb` |-> `sm`,
    `w` |-> `dw:bytes32`, `n` |-> `i*stride+n`] extend_payload_base) >>
  impl_tac >-
    (simp[] >>
     `32+i*stride+n = n+(i*stride+32)` by decide_tac >>
     qpat_assum `ptr_covers G tn target s _` (ACCEPT_TAC o ONCE_REWRITE_RULE [ASSUME ``32+i*stride+n = n+(i*stride+32)``])) >>
  disch_then (qx_choosel_then [`b`,`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `ci_mono sa sm` by metis_tac[ci_mono_emit_op, pairTheory.SND] >>
  `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
    metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `not_fresh_at sm old_len /\ lookup_var old_len u = SOME (n2w i) /\ op_taint tu (Var old_len) = {}` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `old_len` mp_tac) >> simp[]) >>
  `eval_operand base_op u = SOME (n2w (w2n dw+32)) /\ op_taint tu base_op = {}` by
    (qpat_assum `ptr_covers Gu tu b u _`
       (assume_tac o cj 1 o REWRITE_RULE [ptr_covers_def]) >> simp[eval_operand_def]) >>
  mp_tac (Q.INST [`a` |-> `sm`, `b` |-> `sn`, `c` |-> `sb`, `off` |-> `off_op`, `counter` |-> `old_len`,
    `s` |-> `u`, `G` |-> `Gu`, `tn` |-> `tu`, `addr` |-> `dest_op`, `bop` |-> `base_op`,
    `w` |-> `n2w (w2n (dw:bytes32)+32):bytes32`] store_scaled_address_uniform) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`p`,`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `lookup_var p t = SOME (n2w (w2n dw+32+i*stride))` by
    (qpat_assum `eval_operand dest_op t = _` mp_tac >>
     PURE_REWRITE_TAC[ASSUME ``dest_op = Var p``, eval_operand_def, word_add_n2w] >> simp[]) >>
  `w2n (n2w (w2n (dw:bytes32)+32):bytes32) = w2n dw+32` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `ptr_covers Gf tf p t n` by
    (qpat_assum `!root total n. _ ==> ptr_covers Gf tf p t n`
       (qspecl_then [`b`,`i*stride+n`,`n`] mp_tac) >> simp[]) >>
  `typed_copy_state_frame sm 0 0 u t` by
    (qpat_assum `store_copy_normalize u t = u`
       (mp_tac o REWRITE_RULE [store_copy_normalize_def, venom_state_component_equality]) >>
     simp[typed_copy_state_frame_def, venom_state_component_equality] >> metis_tac[]) >>
  `typed_copy_state_frame sa 0 0 u t` by metis_tac[typed_copy_state_frame_mono] >>
  qexistsl_tac [`p`,`t`,`Gf`,`tf`] >> simp[] >> rpt conj_tac
  >- (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >> simp[])
  >- metis_tac[typed_copy_state_frame_trans]
  >- metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`x`] strip_assume_tac) >>
  metis_tac[]
QED

Theorem extend_memory_setup:
  emit_op ADD [Var scratch;Lit 32w] sa = (src_data,sp) /\
  emit_op ADD [Var target;Lit 32w] sp = (dst_data,sq) /\
  emit_op MUL [Var old_len;Lit (n2w stride)] sq = (off_op,sr) /\
  emit_op ADD [dst_data;off_op] sr = (dest,su) /\
  emit_op MUL [Var new_len;Lit (n2w stride)] su = (count_op,sb) /\
  fn_has_code sa sp func /\ fn_has_code sp su func /\ fn_has_code su sb func /\
  fn_inst_ids_distinct func /\
  not_fresh_at sa scratch /\ not_fresh_at sa target /\
  not_fresh_at sa old_len /\ not_fresh_at sa new_len /\
  lookup_var scratch s = SOME sw /\ ptr_covers G tn scratch s (32+j*stride) /\
  lookup_var target s = SOME dw /\ ptr_covers G tn target s (32+i*stride+j*stride) /\
  lookup_var old_len s = SOME (n2w i) /\ op_taint tn (Var old_len) = {} /\
  lookup_var new_len s = SOME (n2w j) /\ op_taint tn (Var new_len) = {} /\
  w2n sw+32 < dimword (:256) /\ w2n dw+32+i*stride < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?src_ptr dst_ptr t Gf tf.
    src_data = Var src_ptr /\ dest = Var dst_ptr /\
    lookup_var src_ptr t = SOME (n2w (w2n sw+32)) /\
    lookup_var dst_ptr t = SOME (n2w (w2n dw+32+i*stride)) /\
    eval_operand count_op t = SOME (n2w (j*stride)) /\ op_taint tf count_op = {} /\
    ptr_covers Gf tf src_ptr t (j*stride) /\ ptr_covers Gf tf dst_ptr t (j*stride) /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    typed_copy_state_frame sa 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_below_fmp t /\ allocas_from lo t /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`root` |-> `scratch`, `op` |-> `src_data`, `sb` |-> `sp`,
    `w` |-> `sw:bytes32`, `n` |-> `j*stride`] extend_payload_base) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`src_ptr`,`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `ci_mono sa sp /\ ci_mono sp sq /\ ci_mono sq sr /\ ci_mono sr su` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
  `ci_mono sq su /\ ci_mono sp su /\ ci_mono sa su` by metis_tac[ci_mono_trans] >>
  `fn_has_code sp sq func /\ fn_has_code sq su func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `!x. (not_fresh_at sa x ==> not_fresh_at sp x /\ not_fresh_at su x) /\
    (not_fresh_at sp x ==> not_fresh_at su x)` by
    metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `lookup_var target u = SOME dw /\ lookup_var old_len u = SOME (n2w i) /\
   op_taint tu (Var old_len) = {} /\ ptr_covers Gu tu target u (32+i*stride+j*stride)` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (fn th => map_every (fn v =>
         qpat_assum (`not_fresh_at sa ^v`)
           (map_every assume_tac o CONJUNCTS o MATCH_MP (SPEC v th)))
         [``old_len:string``, ``target:string``]) >>
     asm_rewrite_tac[] >> irule ptr_covers_lookup_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> asm_rewrite_tac[]) >>
  `lo <= u.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame sa 0 0 s u`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def, venom_state_component_equality]) >> simp[]) >>
  mp_tac (Q.INST [`sa` |-> `sp`, `sm` |-> `sq`, `sn` |-> `sr`, `sb` |-> `su`,
    `base_op` |-> `dst_data`, `dest_op` |-> `dest`, `s` |-> `u`,
    `G` |-> `Gu`, `tn` |-> `tu`, `n` |-> `j*stride`] extend_payload_suffix) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`dst_ptr`,`v`,`Gv`,`tv`] (map_every assume_tac o CONJUNCTS)) >>
  `!x. not_fresh_at sa x ==> lookup_var x v = lookup_var x s /\
    FLOOKUP Gv x = FLOOKUP G x /\ op_taint tv (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> first_x_assum (qspec_then `x` mp_tac) >> metis_tac[]) >>
  `lookup_var new_len v = SOME (n2w j) /\ op_taint tv (Var new_len) = {}` by metis_tac[] >>
  mp_tac (Q.INST [`a` |-> `su`, `b` |-> `sb`, `op` |-> `count_op`,
    `opc` |-> `MUL`, `left` |-> `Var new_len`, `right` |-> `Lit (n2w stride)`,
    `x` |-> `n2w j:bytes32`, `y` |-> `n2w stride:bytes32`,
    `w` |-> `n2w (j*stride):bytes32`, `s` |-> `v`, `G` |-> `Gv`,
    `tn` |-> `tv`] store_address_binop_uniform) >>
  impl_tac >- simp[eval_operand_def,op_taint_def,word_mul_n2w] >>
  disch_then (qx_choosel_then [`bytes_ptr`,`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `typed_copy_state_frame su 0 0 v t` by
    (simp[typed_copy_state_frame_def, update_var_def, venom_state_component_equality] >> metis_tac[]) >>
  `typed_copy_state_frame sa 0 0 s t` by
    metis_tac[typed_copy_state_frame_mono, typed_copy_state_frame_trans] >>
  `lookup_var src_ptr v = lookup_var src_ptr u /\ FLOOKUP Gv src_ptr = FLOOKUP Gu src_ptr /\
   op_taint tv (Var src_ptr) = op_taint tu (Var src_ptr)` by metis_tac[] >>
  `lookup_var src_ptr t = lookup_var src_ptr v /\ FLOOKUP Gf src_ptr = FLOOKUP Gv src_ptr /\
   op_taint tf (Var src_ptr) = op_taint tv (Var src_ptr)` by metis_tac[] >>
  `lookup_var dst_ptr t = lookup_var dst_ptr v /\ FLOOKUP Gf dst_ptr = FLOOKUP Gv dst_ptr /\
   op_taint tf (Var dst_ptr) = op_taint tv (Var dst_ptr)` by metis_tac[] >>
  `ptr_covers Gf tf src_ptr t (j*stride)` by
    (irule ptr_covers_lookup_frame >> qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]) >>
  `ptr_covers Gf tf dst_ptr t (j*stride)` by
    (irule ptr_covers_lookup_frame >> qexistsl_tac [`Gv`,`v`,`tv`] >> simp[]) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)` by
    (qpat_assum `!D. gas_origin_ptr_path F _ (v,Gv,tv) _ _` (assume_tac o Q.SPEC `D`) >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gv`,`v`,`tv`] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `allocas_below_fmp t` by metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  qexistsl_tac [`src_ptr`,`dst_ptr`,`t`,`Gf`,`tf`] >> asm_rewrite_tac[] >> metis_tac[]
QED

Theorem extend_execute_memory_tail:
  emit_op ADD [Var scratch;Lit 32w] sa = (src_data,sp) /\
  emit_op ADD [Var target;Lit 32w] sp = (dst_data,sq) /\
  emit_op MUL [Var old_len;Lit (n2w stride)] sq = (off_op,sr) /\
  emit_op ADD [dst_data;off_op] sr = (dest,su) /\
  emit_op MUL [Var new_len;Lit (n2w stride)] su = (count_op,sv) /\
  compile_copy_memory_dynamic dest src_data count_op sv = ((),after_copy) /\
  compile_ptr_store ctor imm LocMemory (Var target) (Var sum_len) after_copy = ((),sx) /\
  emit_void SETFMP [Var scratch] sx = ((),sb) /\
  fn_has_code sa sp func /\ fn_has_code sp su func /\ fn_has_code su sv func /\
  fn_has_code sv after_copy func /\ fn_has_code after_copy sx func /\ fn_has_code sx sb func /\
  fn_inst_ids_distinct func /\
  not_fresh_at sa scratch /\ not_fresh_at sa target /\
  not_fresh_at sa old_len /\ not_fresh_at sa new_len /\ not_fresh_at sa sum_len /\
  stride = type_memory_size tv /\
  lookup_var old_len s = SOME (n2w (LENGTH xs)) /\ op_taint tn (Var old_len) = {} /\
  lookup_var new_len s = SOME (n2w (LENGTH ys)) /\ op_taint tn (Var new_len) = {} /\
  lookup_var sum_len s = SOME (n2w (LENGTH xs+LENGTH ys)) /\ op_taint tn (Var sum_len) = {} /\
  lookup_var scratch s = SOME old /\ ptr_covers G tn scratch s (32+LENGTH ys*stride) /\
  lookup_var target s = SOME dw /\ ptr_covers G tn target s (32+LENGTH xs*stride+LENGTH ys*stride) /\
  w2n dw+32+(LENGTH xs+LENGTH ys)*stride <= s.vs_alloca_next /\
  w2n dw+32+(LENGTH xs+LENGTH ys)*stride < dimword (:256) /\
  w2n s.vs_initial_fmp <= w2n old /\ w2n old+32+LENGTH ys*stride <= w2n s.vs_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n dw) m) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) (w2n old) m) ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t.vs_fmp = old /\ allocas_below_fmp t /\
    typed_copy_state_frame sa (w2n dw) (32+(LENGTH xs+LENGTH ys)*stride) s
      (t with vs_fmp := s.vs_fmp) /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tf (Var x) = op_taint tn (Var x)) /\
    (!k. ~(w2n dw <= k /\ k < w2n dw+32+(LENGTH xs+LENGTH ys)*stride) ==>
      (k IN tf.t_mem <=> k IN tn.t_mem)) /\
    (!m. mem_agree_outside tf.t_mem t.vs_memory m ==>
         val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) (w2n dw) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >>
  `w2n old+32 < dimword (:256)` by decide_tac >>
  `w2n dw+32+LENGTH xs*stride < dimword (:256)` by
    (qpat_assum `w2n dw+32+_ < _` mp_tac >> PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB] >> decide_tac) >>
  mp_tac (Q.INST [`sb` |-> `sv`, `sw` |-> `old:bytes32`,
    `i` |-> `LENGTH (xs:value list)`, `j` |-> `LENGTH (ys:value list)`] extend_memory_setup) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`src_ptr`,`dst_ptr`,`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `u.vs_fmp = s.vs_fmp /\ u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_alloca_next = s.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame sa 0 0 s u`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def, venom_state_component_equality]) >> simp[]) >>
  `lookup_var target u = SOME dw /\ ptr_covers Gu tu target u 32 /\
   eval_operand (Var sum_len) u = SOME (n2w (LENGTH xs+LENGTH ys)) /\
   op_taint tu (Var sum_len) = {}` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (fn th => map_every (fn v =>
         qpat_assum (`not_fresh_at sa ^v`)
           (map_every assume_tac o CONJUNCTS o MATCH_MP (SPEC v th)))
         [``target:string``, ``sum_len:string``]) >>
     asm_rewrite_tac[eval_operand_def] >> irule ptr_covers_lookup_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> asm_rewrite_tac[] >>
     irule ptr_covers_mono >> qexists_tac `32+LENGTH (xs:value list)*stride+LENGTH (ys:value list)*stride` >>
     asm_rewrite_tac[] >> decide_tac) >>
  `LENGTH ys*stride < dimword (:256)` by decide_tac >>
  `w2n (n2w (LENGTH ys * stride):bytes32) = LENGTH ys*stride /\
   w2n (n2w (w2n old + 32):bytes32) = w2n old+32 /\
   w2n (n2w (w2n dw + 32 + LENGTH xs*stride):bytes32) = w2n dw+32+LENGTH xs*stride` by
    (PURE_REWRITE_TAC[w2n_n2w] >> rpt conj_tac >> irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `src_data = Var src_ptr` SUBST_ALL_TAC >>
  qpat_x_assum `dest = Var dst_ptr` SUBST_ALL_TAC >>
  qpat_x_assum `stride = type_memory_size tv` (fn size_eq =>
  mp_tac (ONCE_REWRITE_RULE [SYM size_eq] (Q.INST [`sa` |-> `sv`, `sb` |-> `after_copy`, `sf` |-> `sx`, `suffix` |-> `dst_ptr`,
    `scratch` |-> `src_ptr`, `s` |-> `u`, `G` |-> `Gu`, `tn` |-> `tu`,
    `sw` |-> `n2w (w2n (old:bytes32)+32):bytes32`,
    `tw` |-> `n2w (w2n (dw:bytes32)+32+LENGTH (xs:value list)*stride):bytes32`,
    `nw` |-> `n2w (LENGTH (ys:value list)*stride):bytes32`, `len_op` |-> `Var sum_len`]
    extend_write_memory_payload))) >>
  impl_tac >-
    (`w2n (old:bytes32)+32-32 = w2n old` by decide_tac >>
     asm_rewrite_tac[] >> PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB] >> decide_tac) >>
  disch_then (qx_choosel_then [`v`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `v.vs_fmp = s.vs_fmp /\ v.vs_initial_fmp = s.vs_initial_fmp /\
   v.vs_alloca_next = s.vs_alloca_next /\ v.vs_allocas = u.vs_allocas` by
    (qpat_assum `typed_copy_state_frame sv _ _ u v`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def, venom_state_component_equality]) >> simp[]) >>
  `lookup_var scratch v = SOME old /\ op_taint tf (Var scratch) = {} /\
   allocas_from lo v /\ allocas_below_fmp v` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (fn th => qpat_assum `not_fresh_at sa scratch`
         (map_every assume_tac o CONJUNCTS o MATCH_MP (Q.SPEC `scratch` th))) >>
     qpat_assum `ptr_covers G tn scratch s _`
       (assume_tac o cj 1 o REWRITE_RULE [ptr_covers_def]) >>
     `lookup_var scratch v = lookup_var scratch u` by
       (PURE_REWRITE_TAC[lookup_var_def] >>
        qpat_assum `v.vs_vars = u.vs_vars` (fn th => REWRITE_TAC[th])) >>
     `op_taint tf (Var scratch) = op_taint tu (Var scratch)` by
       (PURE_REWRITE_TAC[op_taint_def] >>
        qpat_assum `tf.t_var = tu.t_var` (fn th => REWRITE_TAC[th])) >>
     `allocas_from lo v` by
       (qpat_assum `allocas_from lo u` mp_tac >> PURE_REWRITE_TAC[allocas_from_def] >>
        qpat_assum `v.vs_allocas = u.vs_allocas` (fn th => REWRITE_TAC[th])) >>
     `allocas_below_fmp v` by
       (qpat_assum `typed_copy_state_frame sv _ _ u v`
          (assume_tac o MATCH_MP typed_copy_state_frame_allocas_below_fmp) >>
        asm_rewrite_tac[]) >>
     rpt conj_tac
     >- (qpat_assum `lookup_var scratch v = lookup_var scratch u`
           (fn th => PURE_REWRITE_TAC[th]) >> asm_rewrite_tac[])
     >- (qpat_assum `op_taint tf (Var scratch) = op_taint tu (Var scratch)`
           (fn th => PURE_REWRITE_TAC[th]) >> asm_rewrite_tac[])
     >- first_assum ACCEPT_TAC >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`sa` |-> `sx`, `s` |-> `v`, `tn` |-> `tf`, `G` |-> `Gu`]
    extend_restore_staged_fmp) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >> strip_tac >>
  qabbrev_tac `t = v with <|vs_fmp := old; vs_inst_idx := LENGTH sb.cs_current_insts|>` >>
  `typed_copy_state_frame sa (w2n dw) (32+(LENGTH xs+LENGTH ys)*stride) s
      (t with vs_fmp := s.vs_fmp)` by
    (irule typed_copy_state_frame_trans >> qexists_tac `u` >> conj_tac
     >- (qpat_assum `typed_copy_state_frame sa 0 0 s u`
           (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
         simp[typed_copy_state_frame_def, typed_copy_frame_def]) >>
     `ci_mono sa sp /\ ci_mono sp sq /\ ci_mono sq sr /\
      ci_mono sr su /\ ci_mono su sv` by
       (rpt conj_tac >> metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
     `ci_mono sa sv` by metis_tac[ci_mono_trans] >>
     irule typed_copy_state_frame_mono >> qexists_tac `sv` >> asm_rewrite_tac[] >>
     qpat_assum `typed_copy_state_frame sv _ _ u v`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[Abbr `t`, typed_copy_state_frame_def, venom_state_component_equality, lookup_var_def]) >>
  qexistsl_tac [`t`,`Gu`,`tf`] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`v`,`tf`] >>
      conj_tac >> first_assum ACCEPT_TAC)
  >- simp[Abbr `t`]
  >- simp[Abbr `t`]
  >- simp[Abbr `t`]
  >- simp[Abbr `t`]
  >- (qpat_assum `allocas_below_fmp (v with vs_fmp := old)` mp_tac >>
      simp_tac (srw_ss()) [Abbr `t`, allocas_below_fmp_def] >>
      disch_then (ACCEPT_TAC o CONJUNCT2))
  >- (rpt strip_tac >>
      `op_taint tf (Var x) = op_taint tu (Var x)` by
        (PURE_REWRITE_TAC[op_taint_def] >>
         qpat_assum `tf.t_var = tu.t_var` (fn th => REWRITE_TAC[th])) >>
      qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
        (fn th => qpat_assum `not_fresh_at sa x`
          (map_every assume_tac o CONJUNCTS o MATCH_MP (Q.SPEC `x` th))) >>
      asm_rewrite_tac[]) >>
  simp[Abbr `t`] >> metis_tac[]
QED

Theorem extend_memory_check_capacity:
  emit_op MLOAD [Var target] sa = (Var old_len,sp) /\
  emit_op MLOAD [Var scratch] sp = (Var new_len,sq) /\
  emit_op ADD [Var old_len;Var new_len] sq = (Var sum_len,sr) /\
  emit_op LT [Var sum_len;Lit (n2w (SUC cap))] sr = (fits,su) /\
  emit_void ASSERT [fits] su = ((),sb) /\
  fn_has_code sa sp func /\ fn_has_code sp sq func /\ fn_has_code sq sr func /\
  fn_has_code sr su func /\ fn_has_code su sb func /\ fn_inst_ids_distinct func /\
  not_fresh_at sa target /\ not_fresh_at sa scratch /\
  lookup_var target s = SOME dw /\ ptr_covers G tn target s 32 /\
  lookup_var scratch s = SOME sw /\ ptr_covers G tn scratch s 32 /\
  w2n dw+32 < dimword (:256) /\ w2n dw+32 <= s.vs_alloca_next /\
  w2n sw+32 < dimword (:256) /\ w2n sw+32 <= w2n s.vs_fmp /\
  w2n s.vs_initial_fmp <= w2n sw /\ ctx_has_dalloca ctx /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       mem_word_at (w2n dw) m = n2w n /\ mem_word_at (w2n sw) m = n2w mlen) /\
  n+mlen < dimword (:256) /\ SUC cap < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      ((if n+mlen <= cap then OK (t with vs_inst_idx := LENGTH sb.cs_current_insts)
        else Abort Revert_abort (revert_state (set_returndata [] t))),Gf,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    lookup_var old_len t = SOME (n2w n) /\ lookup_var new_len t = SOME (n2w mlen) /\
    lookup_var sum_len t = SOME (n2w (n+mlen)) /\
    op_taint tf (Var old_len) = {} /\ op_taint tf (Var new_len) = {} /\
    op_taint tf (Var sum_len) = {} /\
    not_fresh_at sb old_len /\ not_fresh_at sb new_len /\ not_fresh_at sb sum_len /\
    typed_copy_state_frame sa 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_from lo t /\ allocas_below_fmp t /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    (!x k. not_fresh_at sa x /\ ptr_covers G tn x s k ==> ptr_covers Gf tf x t k)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`a` |-> `sa`, `b` |-> `sp`, `xs` |-> `target`,
    `sw` |-> `dw`, `lv` |-> `old_len`, `N` |-> `n`, `off` |-> `0`, `len` |-> `0`]
    (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_dyn_read_path_bounded)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `u.vs_fmp = s.vs_fmp /\ u.vs_initial_fmp = s.vs_initial_fmp /\
   u.vs_allocas = s.vs_allocas` by
    fs[typed_copy_state_frame_def, venom_state_component_equality] >>
  `allocas_from lo u /\ allocas_below_fmp u` by
    (fs[allocas_from_def, allocas_below_fmp_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `ci_mono sa sp` by metis_tac[ci_mono_emit_op, pairTheory.SND] >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x` by
    metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `not_fresh_at sp old_len` by metis_tac[typed_copy_emit_op_fresh] >>
  `lookup_var old_len u = SOME (n2w n)` by fs[eval_operand_def] >>
  `lookup_var scratch u = SOME sw /\ ptr_covers Gu tu scratch u 32` by metis_tac[] >>
  mp_tac (Q.INST [`s` |-> `u`, `G` |-> `Gu`, `tn` |-> `tu`]
    extend_read_staged_check_capacity) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `typed_copy_state_frame sa 0 0 s t` by
    (irule typed_copy_state_frame_trans >> qexists_tac `u` >> asm_rewrite_tac[] >>
     irule typed_copy_state_frame_mono >> qexists_tac `sp` >> asm_rewrite_tac[]) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    ((if n+mlen <= cap then OK (t with vs_inst_idx := LENGTH sb.cs_current_insts)
      else Abort Revert_abort (revert_state (set_returndata [] t))),Gf,tf)` by
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >>
     conj_tac >- (irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> asm_rewrite_tac[] >> conj_tac
  >- (qx_gen_tac `x` >> strip_tac >>
      `not_fresh_at sp x` by metis_tac[] >>
      qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
        (drule_then (map_every assume_tac o CONJUNCTS) o Q.SPEC `x`) >>
      qpat_assum `!x. not_fresh_at sp x ==> lookup_var x t = _ /\ _`
        (drule_then (map_every assume_tac o CONJUNCTS) o Q.SPEC `x`) >>
      asm_rewrite_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem extend_execute_memory_after_stage:
  compile_ptr_load ctor imm LocMemory (Var target) sa = (Var old_len,s1) /\
  emit_op MLOAD [Var scratch] s1 = (Var new_len,s2) /\
  emit_op ADD [Var old_len;Var new_len] s2 = (Var sum_len,s3) /\
  emit_op LT [Var sum_len;Lit (n2w (SUC cap))] s3 = (fits,s4) /\
  emit_void ASSERT [fits] s4 = ((),s5) /\
  emit_op ADD [Var scratch;Lit 32w] s5 = (src_data,sp) /\
  emit_op ADD [Var target;Lit 32w] sp = (dst_data,sq) /\
  emit_op MUL [Var old_len;Lit (n2w stride)] sq = (off_op,sr) /\
  emit_op ADD [dst_data;off_op] sr = (dest,su) /\
  emit_op MUL [Var new_len;Lit (n2w stride)] su = (count_op,sv) /\
  compile_copy_memory_dynamic dest src_data count_op sv = ((),after_copy) /\
  compile_ptr_store ctor imm LocMemory (Var target) (Var sum_len) after_copy = ((),sx) /\
  emit_void SETFMP [Var scratch] sx = ((),sb) /\
  fn_has_code sa s1 func /\ fn_has_code s1 s2 func /\ fn_has_code s2 s3 func /\
  fn_has_code s3 s4 func /\ fn_has_code s4 s5 func /\ fn_has_code s5 sp func /\
  fn_has_code sp su func /\ fn_has_code su sv func /\ fn_has_code sv after_copy func /\
  fn_has_code after_copy sx func /\ fn_has_code sx sb func /\ fn_inst_ids_distinct func /\
  lookup_var target s = SOME dw /\ ptr_covers G tn target s (32+cap*stride) /\
  lookup_var scratch s = SOME old /\ ptr_covers G tn scratch s (32+LENGTH ys*stride) /\
  not_fresh_at sa target /\ not_fresh_at sa scratch /\ stride = type_memory_size tv /\
  w2n dw+32+cap*stride <= s.vs_alloca_next /\ w2n dw+32+cap*stride < dimword (:256) /\
  w2n s.vs_initial_fmp <= w2n old /\ w2n old+32+LENGTH ys*stride <= w2n s.vs_fmp /\
  LENGTH xs+LENGTH ys < dimword (:256) /\ SUC cap < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n dw) m) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) (w2n old) m)
  ==>
  ?r Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (r,Gf,tf) /\
    (if LENGTH xs + LENGTH ys <= cap then
       ?t. r = OK t /\ ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
           t.vs_inst_idx = LENGTH sb.cs_current_insts /\
           t.vs_fmp = old /\ allocas_below_fmp t /\
           typed_copy_state_frame sa (w2n dw) (32+(LENGTH xs+LENGTH ys)*stride) s
             (t with vs_fmp := s.vs_fmp) /\
           tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
           (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
             op_taint tf (Var x) = op_taint tn (Var x)) /\
           (!k. ~(w2n dw <= k /\ k < w2n dw+32+(LENGTH xs+LENGTH ys)*stride) ==>
             (k IN tf.t_mem <=> k IN tn.t_mem)) /\
           (!m. mem_agree_outside tf.t_mem t.vs_memory m ==>
             val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) (w2n dw) m)
     else ?q. r = Abort Revert_abort (revert_state (set_returndata [] q)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `emit_op MLOAD [Var target] sa = (Var old_len,s1)` by
    fs[compile_ptr_load_def] >>
  `!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      mem_word_at (w2n dw) m = n2w (LENGTH xs) /\
      mem_word_at (w2n old) m = n2w (LENGTH ys)` by
    metis_tac[dynarray_in_memory_robust_length] >>
  `ptr_covers G tn target s 32 /\ ptr_covers G tn scratch s 32` by
    (conj_tac >> irule ptr_covers_mono >> goal_assum (drule_at Any) >> decide_tac) >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >>
  mp_tac (Q.INST [`sp` |-> `s1`, `sq` |-> `s2`, `sr` |-> `s3`, `su` |-> `s4`,
    `sb` |-> `s5`, `sw` |-> `old:bytes32`, `n` |-> `LENGTH (xs:value list)`,
    `mlen` |-> `LENGTH (ys:value list)`] extend_memory_check_capacity) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  disch_then (qx_choosel_then [`z`,`Gz`,`tz`] (map_every assume_tac o CONJUNCTS)) >>
  reverse (Cases_on `LENGTH xs + LENGTH ys <= cap`)
  >- (qexistsl_tac [`Abort Revert_abort (revert_state (set_returndata [] z))`,`Gz`,`tz`] >>
      asm_rewrite_tac[] >> conj_tac >- fs[] >> qexists_tac `z` >> REFL_TAC) >>
  qabbrev_tac `u = z with vs_inst_idx := LENGTH s5.cs_current_insts` >>
  `typed_copy_state_frame sa 0 0 s u` by
    fs[Abbr `u`, typed_copy_state_frame_def, lookup_var_def, venom_state_component_equality] >>
  `(LENGTH xs+LENGTH ys)*stride <= cap*stride` by simp[LE_MULT_RCANCEL] >>
  `ptr_covers G tn target s (32+LENGTH xs*stride+LENGTH ys*stride)` by
    (irule ptr_covers_mono >> qexists_tac `32+cap*stride` >>
     asm_rewrite_tac[] >>
     qpat_assum `stride = type_memory_size tv` (fn th => PURE_REWRITE_TAC[SYM th]) >>
     qpat_assum `(LENGTH xs+LENGTH ys)*stride <= cap*stride` mp_tac >>
     PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB] >> decide_tac) >>
  `ci_mono sa s1 /\ ci_mono s1 s2 /\ ci_mono s2 s3 /\ ci_mono s3 s4 /\ ci_mono s4 s5` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, ci_mono_emit_void, pairTheory.SND]) >>
  `ci_mono sa s5` by metis_tac[ci_mono_trans] >>
  `!x. not_fresh_at sa x ==> not_fresh_at s5 x` by
    metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
     FLOOKUP Gz x = FLOOKUP G x /\ op_taint tz (Var x) = op_taint tn (Var x)` by
    fs[Abbr `u`, lookup_var_def] >>
  `lookup_var scratch u = SOME old /\ lookup_var target u = SOME dw` by
    (conj_tac >> metis_tac[]) >>
  `!x k. not_fresh_at sa x /\ ptr_covers G tn x s k ==> ptr_covers Gz tz x u k` by
    (qpat_assum `!x k. _ ==> ptr_covers Gz tz x z k` mp_tac >>
     simp[Abbr `u`, ptr_covers_def, lookup_var_def]) >>
  `ptr_covers Gz tz scratch u (32+LENGTH ys*stride) /\
   ptr_covers Gz tz target u (32+LENGTH xs*stride+LENGTH ys*stride)` by
    (conj_tac >> first_assum match_mp_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `u.vs_fmp = s.vs_fmp /\ u.vs_initial_fmp = s.vs_initial_fmp /\
   u.vs_alloca_next = s.vs_alloca_next` by
    fs[typed_copy_state_frame_def, venom_state_component_equality] >>
  `allocas_from lo u /\ allocas_below_fmp u` by
    (fs[Abbr `u`, allocas_from_def, allocas_below_fmp_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `~u.vs_halted /\ u.vs_current_bb = s5.cs_current_bb /\
   u.vs_inst_idx = LENGTH s5.cs_current_insts /\ u.vs_memory = s.vs_memory /\
   lookup_var old_len u = SOME (n2w (LENGTH xs)) /\
   lookup_var new_len u = SOME (n2w (LENGTH ys)) /\
   lookup_var sum_len u = SOME (n2w (LENGTH xs+LENGTH ys))` by
    fs[Abbr `u`, lookup_var_def] >>
  `not_fresh_at s5 scratch /\ not_fresh_at s5 target` by metis_tac[] >>
  `w2n dw+32+(LENGTH xs+LENGTH ys)*stride <= s.vs_alloca_next /\
   w2n dw+32+(LENGTH xs+LENGTH ys)*stride < dimword (:256)` by
    (qpat_assum `(LENGTH xs+LENGTH ys)*stride <= cap*stride` mp_tac >> decide_tac) >>
  mp_tac (Q.INST [`sa` |-> `s5`, `s` |-> `u`, `G` |-> `Gz`, `tn` |-> `tz`]
    extend_execute_memory_tail) >>
  impl_tac >-
    (asm_rewrite_tac[] >> conj_tac >>
     qpat_assum `stride = type_memory_size tv` (fn th => PURE_REWRITE_TAC[SYM th]) >>
     first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `typed_copy_state_frame sa (w2n dw) (32+(LENGTH xs+LENGTH ys)*stride) s
    (t with vs_fmp := s.vs_fmp)` by
    (irule typed_copy_state_frame_trans >> qexists_tac `u` >> conj_tac
     >- (qpat_assum `typed_copy_state_frame sa 0 0 s u`
           (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
         asm_rewrite_tac[typed_copy_state_frame_def, typed_copy_frame_refl]) >>
     irule typed_copy_state_frame_mono >> qexists_tac `s5` >> conj_tac
     >- first_assum ACCEPT_TAC >>
     qpat_assum `u.vs_fmp = s.vs_fmp` (fn eq =>
       qpat_assum `typed_copy_state_frame s5 _ _ u _` (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  qexistsl_tac [`OK t`,`Gf`,`tf`] >> asm_rewrite_tac[] >> conj_tac
  >- (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gz`,`u`,`tz`] >>
      conj_tac >- fs[Abbr `u`] >> first_assum ACCEPT_TAC) >>
  qexists_tac `t` >> asm_rewrite_tac[] >> metis_tac[]
QED

Triviality extend_memory_emit_var:
  emit_op opc ops sa = (op,sb) ==> ?x. op = Var x
Proof
  rw[emit_op_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
       fresh_var_def,fresh_id_def,emit_def]
QED

Theorem extend_execute_compiled_memory:
  compile_extend_array cenv (Var target) LocMemory elem cap src_ty vv sa = ((),sb) /\
  unwrap_value cenv vv sa = (src,su) /\
  stage_extend_source cenv src src_ty elem su = (Var scratch,ss) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  lookup_var target s = SOME dw /\ ptr_covers G tn target s (32+cap*stride) /\
  lookup_var scratch s = SOME old /\ ptr_covers G tn scratch s (32+LENGTH ys*stride) /\
  not_fresh_at ss target /\ not_fresh_at ss scratch /\
  stride = type_memory_size tv /\ type_memory_bytes cenv elem = stride /\
  w2n dw+32+cap*stride <= s.vs_alloca_next /\ w2n dw+32+cap*stride < dimword (:256) /\
  w2n s.vs_initial_fmp <= w2n old /\ w2n old+32+LENGTH ys*stride <= w2n s.vs_fmp /\
  LENGTH xs+LENGTH ys < dimword (:256) /\ SUC cap < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = ss.cs_current_bb /\ s.vs_inst_idx = LENGTH ss.cs_current_insts /\
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n dw) m) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) (w2n old) m)
  ==>
  ?r Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (r,Gf,tf) /\
    (if LENGTH xs + LENGTH ys <= cap then
       ?t. r = OK t /\ ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
           t.vs_inst_idx = LENGTH sb.cs_current_insts /\
           t.vs_fmp = old /\ allocas_below_fmp t /\
           typed_copy_state_frame ss (w2n dw) (32+(LENGTH xs+LENGTH ys)*stride) s
             (t with vs_fmp := s.vs_fmp) /\
           tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
           (!x. not_fresh_at ss x ==> FLOOKUP Gf x = FLOOKUP G x /\
             op_taint tf (Var x) = op_taint tn (Var x)) /\
           (!k. ~(w2n dw <= k /\ k < w2n dw+32+(LENGTH xs+LENGTH ys)*stride) ==>
             (k IN tf.t_mem <=> k IN tn.t_mem)) /\
           (!m. mem_agree_outside tf.t_mem t.vs_memory m ==>
             val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) (w2n dw) m)
     else ?q. r = Abort Revert_abort (revert_state (set_returndata [] q)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then
    (qx_choosel_then [`read_op`,`staged`,`dst_len`,`src_len`,`sum_op`,`fits`,
      `src_data`,`dst_data`,`off`,`dst_start`,`after_unwrap`,`after_stage`,
      `after_dst_len`,`after_src_len`,`after_add`,`after_lt`,`after_assert`,
      `after_src_data`,`after_dst_data`,`after_mul`,`after_dst_start`,`after_copy`,
      `after_store`] (map_every assume_tac o CONJUNCTS))
    extend_array_code_cuts >>
  `(read_op,after_unwrap) = (src,su)` by metis_tac[] >>
  pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
  `(staged,after_stage) = (Var scratch,ss)` by metis_tac[] >>
  pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
  qpat_x_assum `compile_ptr_load _ _ LocMemory _ ss = _`
    (assume_tac o PURE_REWRITE_RULE [compile_ptr_load_def]) >>
  qpat_assum `type_memory_bytes cenv elem = stride` (fn th =>
    RULE_ASSUM_TAC
      (SIMP_RULE std_ss [word_scale_def,elem_size_in_location_def,is_slot_addressed_def,
        th,compileEnvTheory.data_location_case_def])) >>
  qpat_x_assum `(do bytes <- emit_op MUL _; _ od) after_dst_start = _` mp_tac >>
  simp[comp_bind_def,comp_ignore_bind_def] >> pairarg_tac >> simp[] >> disch_tac >>
  rename1 `emit_op MUL [src_len;_] after_dst_start = (count_op,after_count)` >>
  `?old_len. dst_len = Var old_len` by metis_tac[extend_memory_emit_var] >>
  qpat_x_assum `dst_len = Var old_len` SUBST_ALL_TAC >>
  `?new_len. src_len = Var new_len` by metis_tac[extend_memory_emit_var] >>
  qpat_x_assum `src_len = Var new_len` SUBST_ALL_TAC >>
  `?sum_len. sum_op = Var sum_len` by metis_tac[extend_memory_emit_var] >>
  qpat_x_assum `sum_op = Var sum_len` SUBST_ALL_TAC >>
  `ci_mono sa su /\ ci_mono su ss` by
    metis_tac[ci_mono_unwrap_value,ci_mono_stage_extend_source,pairTheory.SND] >>
  `ci_mono ss after_dst_len /\ ci_mono after_dst_len after_src_len /\
   ci_mono after_src_len after_add /\ ci_mono after_add after_lt /\
   ci_mono after_lt after_assert /\ ci_mono after_assert after_src_data /\
   ci_mono after_src_data after_dst_data /\ ci_mono after_dst_data after_mul /\
   ci_mono after_mul after_dst_start /\ ci_mono after_dst_start after_count /\
   ci_mono after_count after_copy /\ ci_mono after_copy after_store /\
   ci_mono after_store sb` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op,ci_mono_emit_void,compile_ptr_store_def,
       ci_mono_compile_copy_memory_dynamic,pairTheory.SND]) >>
  `cs_extends sa after_src_data /\ cs_extends after_src_data after_dst_start /\
   cs_extends after_dst_start after_count /\ cs_extends after_count after_copy /\
   cs_extends after_copy sb` by
    (fs[ci_mono_def] >>
     (let
        val cuts = [(`sa`,`su`),(`su`,`ss`),(`ss`,`after_dst_len`),
          (`after_dst_len`,`after_src_len`),(`after_src_len`,`after_add`),
          (`after_add`,`after_lt`),(`after_lt`,`after_assert`)]
        fun cut (a,b) =
          qspecl_then [a,b,`after_src_data`] mp_tac cs_extends_trans >>
          asm_rewrite_tac[] >> disch_tac
      in map_every cut (rev cuts) end) >>
     simp[] >> metis_tac[cs_extends_trans]) >>
  `fn_has_code after_src_data after_dst_start func /\
   fn_has_code after_dst_start after_count func /\ fn_has_code after_count after_copy func` by
    (qspecl_then [`sa`,`after_src_data`,`sb`,`func`] mp_tac fn_has_code_split >>
     impl_tac >- metis_tac[cs_extends_trans] >> strip_tac >>
     qspecl_then [`after_src_data`,`after_dst_start`,`sb`,`func`] mp_tac fn_has_code_split >>
     impl_tac >- metis_tac[cs_extends_trans] >> strip_tac >>
     qspecl_then [`after_dst_start`,`after_count`,`after_copy`,`func`]
       mp_tac fn_has_code_split >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`sa` |-> `ss`,`s1` |-> `after_dst_len`,`s2` |-> `after_src_len`,
    `s3` |-> `after_add`,`s4` |-> `after_lt`,`s5` |-> `after_assert`,
    `sp` |-> `after_src_data`,`sq` |-> `after_dst_data`,`sr` |-> `after_mul`,
    `su` |-> `after_dst_start`,`sv` |-> `after_count`,`sx` |-> `after_store`,
    `ctor` |-> `cenv.ce_is_ctor`,`imm` |-> `cenv.ce_imm_alloca`,`off_op` |-> `off`,
    `dest` |-> `dst_start`] extend_execute_memory_after_stage) >>
  impl_tac >- asm_rewrite_tac[compile_ptr_load_def] >> simp[]
QED
