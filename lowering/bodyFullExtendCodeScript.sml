Theory bodyFullExtendCode
Ancestors
  bodyFullExtendMemory immutableBytestringPath immutableDeployAssignTransfer
  immutableWordStorePath exprSimAggregateLayout exprSimCopy
  logStoreDataOriginPtr valueEncodingDefs valueEncodingProps ptrDiscipline bodyPtrDefs fragGasOriginPtrDead
  stmtSimStoreCopy bodyFullStoreSlotsAddresses typedCopyOriginPtrBase
  fragExec exprLoweringProps freshWrites
  context venomState venomInst venomExecSemantics emitHelperProps words arithmetic finite_map

Triviality extend_immutable_store_contents:
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside before_taint s.vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) dest m) /\
  (!m. mem_agree_outside before_taint s.vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) src m) /\
  b = dest+32+LENGTH xs*type_memory_size tv /\
  32*n = LENGTH ys*type_memory_size tv /\
  b+32*n <= src+32 /\ src+32+32*n < dimword (:256) /\
  copied = immutable_transfers T T (n2w (src+32)) (n2w b) n 0 s /\
  (!k. k < 32*n ==> (b+k IN copied_taint <=> src+32+k IN before_taint)) /\
  (!k. k < b ==> (k IN copied_taint <=> k IN before_taint)) ==>
  !m. mem_agree_outside (copied_taint DIFF {j | dest <= j /\ j < dest+32})
        (istore dest (n2w (LENGTH xs+LENGTH ys)) copied).vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) dest m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `b = _` (assume_tac o SYM) >>
  `b+32*n < dimword (:256)` by decide_tac >>
  qabbrev_tac `dirty = copied_taint DIFF {j | dest <= j /\ j < dest+32}` >>
  qabbrev_tac `final_mem = (mstore dest (n2w (LENGTH xs+LENGTH ys)) copied).vs_memory` >>
  simp[istore_memory] >> rpt strip_tac >>
  irule extend_memory_robust_contents >> asm_rewrite_tac[] >>
  qexistsl_tac [`final_mem`,`dirty`,`s.vs_memory`,`before_taint`,`source_cap`,`src`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (qx_gen_tac `m'` >> strip_tac >>
      `mem_bytes_at dest 32 m' = mem_bytes_at dest 32 final_mem` by
        (sym_tac >> irule mem_agree_outside_window >> qexists_tac `dirty` >>
         fs[Abbr `dirty`]) >>
      `mem_word_at dest final_mem = n2w (LENGTH xs+LENGTH ys)` by
        simp[Abbr `final_mem`, mstore_mem_word_at_same] >>
      fs[mem_word_at_def, GSYM mem_bytes_at_def])
  >- (qx_gen_tac `k` >> strip_tac >>
      `dest+32+k < b` by decide_tac >> simp[Abbr `dirty`])
  >- (qx_gen_tac `k` >> strip_tac >>
      `k < 32*n /\ dest+32 <= b+k` by decide_tac >>
      simp[Abbr `dirty`])
  >- (simp[Abbr `final_mem`, mstore_mem_bytes_at_disjoint] >>
      qpat_assum `copied = _` (REWRITE_TAC o single) >>
      irule immutable_transfers_memory_frame >> simp[] >> decide_tac) >>
  `dest+32 <= b` by decide_tac >>
  simp[Abbr `final_mem`, mstore_mem_bytes_at_disjoint] >>
  qpat_assum `copied = _` (REWRITE_TAC o single) >>
  irule immutable_transfers_memory_prefix >> simp[] >> decide_tac
QED

Triviality extend_code_clean_binop:
  emit_op opc [left;right] a = (op,b) /\ fn_has_code a b func /\
  (opc = MUL /\ w = x*y \/ opc = ADD /\ w = x+y) /\
  eval_operand left s = SOME x /\ eval_operand right s = SOME y /\
  op_taint tn left = {} /\ op_taint tn right = {} /\
  (opc = ADD ==> op_prov G left = NONE /\ op_prov G right = NONE) /\
  allocas_from lo s /\ allocas_below_fmp s /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\ s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    copy_old_operand b op /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand op t = SOME w /\ op_taint tf op = {} /\ op_prov Gf op = NONE /\
    store_copy_normalize s t = s /\ allocas_below_fmp t /\ allocas_from lo t /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!p. not_fresh_at a p ==> lookup_var p t = lookup_var p s /\
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all store_address_binop_uniform >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`] strip_assume_tac) >>
  `op_prov Gf op = NONE` by
    (qpat_assum `Gf = _` (fn th => PURE_REWRITE_TAC[th]) >>
     qpat_assum `op = Var out` (fn th => PURE_REWRITE_TAC[th]) >>
     irule step_prov_out_none >> simp[mk_inst_def] >>
     Cases_on `opc = MUL` >> fs[out_prov_other_none, out_prov_arith_none, mk_inst_def]) >>
  `store_copy_normalize s t = s /\ allocas_below_fmp t` by
    (qpat_assum `t = _` (fn th => PURE_REWRITE_TAC[th]) >>
     fs[store_copy_normalize_def, update_var_def, allocas_below_fmp_def,
        venom_state_component_equality] >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[copy_old_operand_def]
QED

Triviality extend_code_operand_frame:
  (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  t.vs_labels = s.vs_labels /\ copy_old_operand a op ==>
  eval_operand op t = eval_operand op s /\ op_taint tf op = op_taint tn op /\
  op_prov Gf op = op_prov G op
Proof
  Cases_on `op` >> simp[copy_old_operand_def, eval_operand_def, op_prov_def, op_taint_def] >>
  rpt strip_tac >> res_tac >> fs[op_taint_def]
QED

Triviality extend_code_normalize_comp:
  store_copy_normalize s (store_copy_normalize p q) = store_copy_normalize s q
Proof
  simp[store_copy_normalize_def, venom_state_component_equality]
QED

Triviality extend_code_transfers_labels:
  !n off s. (immutable_transfers T T a b n off s).vs_labels = s.vs_labels
Proof
  Induct >> simp[immutableCopyExecutionTheory.immutable_transfers_def,
    immutableCopyExecutionTheory.immutable_word_transfer_def, istore_def, mstore_def]
QED

Triviality extend_code_covers_cursor[simp]:
  ptr_covers G tn p (s with vs_inst_idx := i) n <=> ptr_covers G tn p s n
Proof
  simp[ptr_covers_def, lookup_var_def]
QED

Theorem extend_execute_code_tail:
  emit_op ADD [Var scratch;Lit 32w] sa = (src_data,sp) /\
  emit_op ADD [target;Lit 32w] sp = (dst_data,sq) /\
  emit_op MUL [Var old_len;Lit (n2w stride)] sq = (off_op,sr) /\
  emit_op ADD [dst_data;off_op] sr = (dest,su) /\
  emit_op MUL [Var new_len;Lit (n2w (stride DIV 32))] su = (count_op,sv) /\
  compile_word_copy_loop_base src_data dest count_op LocMemory LocCode T imm sv =
    (u,after_copy) /\
  compile_ptr_store T imm LocCode target (Var sum_len) after_copy = ((),sx) /\
  emit_void SETFMP [Var scratch] sx = ((),sb) /\
  fn_has_code sa sp func /\ fn_has_code sp su func /\ fn_has_code su sv func /\
  fn_has_code sv after_copy func /\ fn_has_code after_copy sx func /\
  fn_has_code sx sb func /\ fn_inst_ids_distinct func /\
  not_fresh_at sa scratch /\ copy_old_operand sa target /\
  not_fresh_at sa old_len /\ not_fresh_at sa new_len /\ not_fresh_at sa sum_len /\
  (!region. imm = SOME region ==> copy_old_operand sa region /\
    eval_operand region s = SOME 0w /\ op_taint tn region = {} /\ op_prov G region = NONE) /\
  stride = type_memory_size tv /\
  lookup_var old_len s = SOME (n2w (LENGTH xs)) /\ op_taint tn (Var old_len) = {} /\
  lookup_var new_len s = SOME (n2w (LENGTH ys)) /\ op_taint tn (Var new_len) = {} /\
  op_prov G (Var new_len) = NONE /\
  lookup_var sum_len s = SOME (n2w (LENGTH xs+LENGTH ys)) /\ op_taint tn (Var sum_len) = {} /\
  lookup_var scratch s = SOME old /\ ptr_covers G tn scratch s (32+LENGTH ys*stride) /\
  eval_operand target s = SOME dw /\ op_taint tn target = {} /\ op_prov G target = NONE /\
  cap < dimword (:256) /\ LENGTH xs + LENGTH ys <= cap /\
  w2n dw+32+(LENGTH xs+LENGTH ys)*stride <= lo /\
  lo <= s.vs_alloca_next /\ s.vs_alloca_next <= w2n s.vs_initial_fmp /\
  w2n s.vs_initial_fmp <= w2n old /\ w2n old+32+LENGTH ys*stride <= w2n s.vs_fmp /\
  allocas_from lo s /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  EVERY (val_wf tv) xs /\ EVERY (val_wf tv) ys /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n dw) m) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) (w2n old) m)
  ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t.vs_fmp = old /\ allocas_below_fmp t /\
    store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
      istore (w2n dw) (n2w (LENGTH xs+LENGTH ys))
        (immutable_transfers T T (n2w (w2n old+32)) (n2w (w2n dw+32+LENGTH xs*stride))
          (LENGTH ys*(stride DIV 32)) 0 s) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
    (!k. ~(w2n dw <= k /\ k < w2n dw+32+(LENGTH xs+LENGTH ys)*stride) ==>
      (k IN tf.t_mem <=> k IN tn.t_mem)) /\
    (!k. ~(w2n dw <= k /\ k < w2n dw+32+(LENGTH xs+LENGTH ys)*stride) ==>
      key_taint tf.t_imm k = key_taint tn.t_imm k) /\
    (!m. mem_agree_outside tf.t_mem t.vs_memory m ==>
      val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) (w2n dw) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >>
  `w2n old+32+LENGTH ys*stride < dimword (:256)` by decide_tac >>
  qabbrev_tac `aa = w2n old + 32` >>
  qabbrev_tac `bb = w2n dw + 32 + LENGTH xs*stride` >>
  qabbrev_tac `nn = LENGTH ys*(stride DIV 32)` >>
  qabbrev_tac `ee = w2n dw + 32 + (LENGTH xs+LENGTH ys)*stride` >>
  `stride MOD 32 = 0` by simp[type_memory_size_aligned] >>
  `32 * (stride DIV 32) = stride` by
    (mp_tac (Q.SPEC `32` DIVISION) >> simp[] >>
     disch_then (qspec_then `stride` mp_tac) >> simp[MULT_COMM]) >>
  `32*nn = LENGTH ys*(32*(stride DIV 32))` by simp[] >>
  `32*nn = LENGTH ys*stride` by metis_tac[] >>
  qpat_x_assum `32 * (stride DIV 32) = stride` kall_tac >>
  qpat_x_assum `32*nn = LENGTH ys*(32*(stride DIV 32))` kall_tac >>
  `bb+32*nn = ee` by
    (qunabbrev_tac `bb` >> qunabbrev_tac `ee` >>
     qpat_assum `32*nn = LENGTH ys*stride` (PURE_REWRITE_TAC o single) >>
     PURE_REWRITE_TAC[RIGHT_ADD_DISTRIB, ADD_ASSOC] >> REFL_TAC) >>
  `w2n dw+32 <= bb /\ lo <= aa /\ bb+32*nn <= lo /\ bb+32*nn <= aa /\
   aa+32*nn < dimword (:256) /\ aa+32*nn <= w2n s.vs_fmp /\ nn < dimword (:256)` by
    (qunabbrev_tac `aa` >> qunabbrev_tac `bb` >> decide_tac) >>
  `w2n (n2w aa:bytes32) = aa /\ w2n (n2w bb:bytes32) = bb` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `ci_mono sa sp /\ ci_mono sp sq /\ ci_mono sq sr /\ ci_mono sr su /\ ci_mono su sv` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
  `ci_mono sq su` by metis_tac[ci_mono_trans] >>
  `fn_has_code sp sq func /\ fn_has_code sq su func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `fn_has_code sq sr func /\ fn_has_code sr su func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `ci_mono sv after_copy /\ ci_mono after_copy sx` by
    metis_tac[ci_mono_word_copy, ci_mono_compile_ptr_store, pairTheory.SND] >>
  `sp.cs_next_var <= sq.cs_next_var /\ sq.cs_next_var <= sr.cs_next_var /\
   sr.cs_next_var <= su.cs_next_var /\ su.cs_next_var <= sv.cs_next_var /\
   sv.cs_next_var <= after_copy.cs_next_var /\ after_copy.cs_next_var <= sx.cs_next_var /\
   sa.cs_next_var <= sp.cs_next_var` by fs[ci_mono_def] >>
  `op_taint tn (Var scratch) = {}` by fs[ptr_covers_def] >>
  suspend "source"
QED

Resume extend_execute_code_tail[source]:
  `eval_operand (Var scratch) s = SOME old /\
   eval_operand (Lit 32w) s = SOME 32w /\ op_taint tn (Lit 32w) = {} /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp s)` by simp[eval_operand_def, op_taint_def] >>
  drule_all (SIMP_RULE bool_ss []
    (Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`] store_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`]
    (qx_choose_then `src_ptr` (map_every assume_tac o CONJUNCTS))) >>
  qmatch_asmsub_abbrev_tac `gas_origin_ptr_path F _ _ [] (OK p1,G1,t1)` >>
  `store_copy_normalize s p1 = s /\ allocas_below_fmp p1 /\
   p1.vs_labels = s.vs_labels` by
    (qunabbrev_tac `p1` >>
     qpat_assum `allocas_below_fmp s` mp_tac >>
     simp[store_copy_normalize_def, update_var_def, allocas_below_fmp_def,
          venom_state_component_equality]) >>
  `old + 32w = n2w aa` by
    (simp[Abbr `aa`, GSYM word_add_n2w]) >>
  `ptr_covers G1 t1 src_ptr p1 (32*nn)` by
    (`scratch <> src_ptr` by metis_tac[] >>
     qunabbrev_tac `p1` >> qunabbrev_tac `G1` >> qunabbrev_tac `t1` >>
     pure_rewrite_tac[extend_code_covers_cursor] >>
     irule typed_copy_origin_ptr_offset_covers >>
     `w2n old + 32 < dimword (:256)` by (qunabbrev_tac `aa` >> decide_tac) >>
     asm_rewrite_tac[] >> qexists_tac `32+LENGTH ys*stride` >> simp[]) >>
  `eval_operand src_data p1 = SOME (n2w aa) /\ copy_old_operand sp src_data` by
    simp[copy_old_operand_def] >>
  `lookup_var src_ptr p1 = SOME (n2w aa) /\ op_taint t1 (Var src_ptr) = {}` by
    (conj_tac >-
      (qunabbrev_tac `p1` >> simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
     metis_tac[]) >>
  qpat_x_assum `Abbrev (p1 = _)` kall_tac >> qpat_x_assum `Abbrev (G1 = _)` kall_tac >>
  qpat_x_assum `Abbrev (t1 = _)` kall_tac >>
  suspend "destination"
QED

Resume extend_execute_code_tail[destination]:
  `!x. not_fresh_at sa x ==> lookup_var x p1 = lookup_var x s /\
    FLOOKUP G1 x = FLOOKUP G x /\ op_taint t1 (Var x) = op_taint tn (Var x)` by
    (qpat_assum `!x. not_fresh_at sa x ==> x <> _ /\ _` mp_tac >> metis_tac[]) >>
  `eval_operand target p1 = SOME dw /\ op_taint t1 target = {} /\ op_prov G1 target = NONE` by
    (drule_all extend_code_operand_frame >> simp[]) >>
  `eval_operand (Lit 32w) p1 = SOME 32w /\
   op_taint t1 (Lit 32w) = {} /\ op_prov G1 (Lit 32w) = NONE` by
    simp[eval_operand_def, op_taint_def, op_prov_def] >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`a` |-> `sp`, `opc` |-> `ADD`,
    `s` |-> `p1`, `tn` |-> `t1`, `w` |-> `x+y`] extend_code_clean_binop)) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`]
    (qx_choosel_then [`p2`,`G2`,`t2`] (map_every assume_tac o CONJUNCTS))) >>
  `eval_operand dst_data p2 = SOME (n2w (w2n dw+32))` by
    (qpat_assum `eval_operand dst_data p2 = _` mp_tac >> simp[GSYM word_add_n2w]) >>
  suspend "offset"
QED

Resume extend_execute_code_tail[offset]:
  `!x. not_fresh_at sa x ==> not_fresh_at sp x /\ not_fresh_at sq x /\
    not_fresh_at sr x /\ not_fresh_at su x /\ not_fresh_at sv x /\
    not_fresh_at after_copy x /\ not_fresh_at sx x` by
    (gen_tac >> strip_tac >> rpt conj_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[] >> decide_tac) >>
  `eval_operand (Var old_len) p2 = SOME (n2w (LENGTH xs)) /\
   op_taint t2 (Var old_len) = {}` by simp[eval_operand_def] >>
  `eval_operand (Lit (n2w stride)) p2 = SOME (n2w stride) /\
   op_taint t2 (Lit (n2w stride)) = {}` by simp[eval_operand_def, op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`a` |-> `sq`, `opc` |-> `MUL`,
    `s` |-> `p2`, `tn` |-> `t2`, `w` |-> `x*y`] extend_code_clean_binop)) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,`G2`]
    (qx_choosel_then [`p3`,`G3`,`t3`] (map_every assume_tac o CONJUNCTS))) >>
  `eval_operand off_op p3 = SOME (n2w (LENGTH xs*stride))` by
    (qpat_assum `eval_operand off_op p3 = _` mp_tac >> simp[word_mul_n2w]) >>
  `p3.vs_labels = p2.vs_labels` by
    (qpat_x_assum `store_copy_normalize p2 p3 = _` mp_tac >>
     simp[store_copy_normalize_def, venom_state_component_equality]) >>
  `eval_operand dst_data p3 = SOME (n2w (w2n dw+32)) /\
   op_taint t3 dst_data = {} /\ op_prov G3 dst_data = NONE` by
    (drule_all extend_code_operand_frame >> simp[]) >>
  drule_all (SIMP_RULE bool_ss [] (Q.INST [`a` |-> `sr`, `opc` |-> `ADD`,
    `s` |-> `p3`, `tn` |-> `t3`, `w` |-> `x+y`] extend_code_clean_binop)) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`]
    (qx_choosel_then [`p4`,`G4`,`t4`] (map_every assume_tac o CONJUNCTS))) >>
  `eval_operand dest p4 = SOME (n2w bb)` by
    (qunabbrev_tac `bb` >> qpat_assum `eval_operand dest p4 = _` mp_tac >> simp[word_add_n2w]) >>
  suspend "count"
QED

Resume extend_execute_code_tail[count]:
  `eval_operand (Var new_len) p4 = SOME (n2w (LENGTH ys)) /\
   op_taint t4 (Var new_len) = {}` by simp[eval_operand_def] >>
  `eval_operand (Lit (n2w (stride DIV 32))) p4 = SOME (n2w (stride DIV 32)) /\
   op_taint t4 (Lit (n2w (stride DIV 32))) = {}` by simp[eval_operand_def, op_taint_def] >>
  drule_all (SRULE [] (Q.INST [`a` |-> `su`, `opc` |-> `MUL`,
    `s` |-> `p4`, `tn` |-> `t4`, `w` |-> `x*y`] extend_code_clean_binop)) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,`G4`]
    (qx_choosel_then [`p`,`Gp`,`tp`] (map_every assume_tac o CONJUNCTS))) >>
  `eval_operand count_op p = SOME (n2w nn)` by
    (qunabbrev_tac `nn` >> qpat_assum `eval_operand count_op p = _` mp_tac >> simp[word_mul_n2w]) >>
  `store_copy_normalize s p = s` by
    (qpat_assum `store_copy_normalize p4 p = _` mp_tac >>
     qpat_assum `store_copy_normalize p3 p4 = _` mp_tac >>
     qpat_assum `store_copy_normalize p2 p3 = _` mp_tac >>
     qpat_assum `store_copy_normalize p1 p2 = _` mp_tac >>
     qpat_assum `store_copy_normalize s p1 = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[extend_code_normalize_comp]) >>
  `p.vs_labels = s.vs_labels /\ p.vs_fmp = s.vs_fmp /\ p.vs_initial_fmp = s.vs_initial_fmp /\
   p.vs_alloca_next = s.vs_alloca_next` by
    (qpat_x_assum `store_copy_normalize s p = _` mp_tac >>
     simp[store_copy_normalize_def, venom_state_component_equality]) >>
  `!x. not_fresh_at sa x ==> lookup_var x p = lookup_var x s /\
    FLOOKUP Gp x = FLOOKUP G x /\ op_taint tp (Var x) = op_taint tn (Var x)` by
    (gen_tac >> strip_tac >> simp[]) >>
  `tp.t_mem = tn.t_mem /\ tp.t_imm = tn.t_imm /\ tp.t_stor = tn.t_stor /\ tp.t_trans = tn.t_trans` by simp[] >>
  `not_fresh_at sq src_ptr /\ not_fresh_at sr src_ptr /\
   not_fresh_at su src_ptr /\ not_fresh_at sv src_ptr` by
    (rpt conj_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sp` >> simp[] >> decide_tac) >>
  `lookup_var src_ptr p = lookup_var src_ptr p1 /\ FLOOKUP Gp src_ptr = FLOOKUP G1 src_ptr /\
   op_taint tp (Var src_ptr) = op_taint t1 (Var src_ptr)` by simp[] >>
  `eval_operand src_data p = SOME (n2w aa) /\ op_taint tp src_data = {}` by
    simp[eval_operand_def] >>
  `copy_old_operand sv src_data` by simp[copy_old_operand_def] >>
  `ptr_covers Gp tp src_ptr p (32*nn)` by
    (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qexistsl_tac [`G1`,`p1`,`t1`] >> asm_rewrite_tac[]) >>
  `p.vs_labels = p4.vs_labels` by
    (qpat_x_assum `store_copy_normalize p4 p = _` mp_tac >>
     simp[store_copy_normalize_def, venom_state_component_equality]) >>
  `eval_operand dest p = SOME (n2w bb) /\ op_taint tp dest = {} /\ op_prov Gp dest = NONE` by
    (`eval_operand dest p = eval_operand dest p4 /\ op_taint tp dest = op_taint t4 dest /\
      op_prov Gp dest = op_prov G4 dest` suffices_by simp[] >>
     irule extend_code_operand_frame >> asm_rewrite_tac[] >>
     qexists_tac `su` >> asm_rewrite_tac[]) >>
  `copy_old_operand sv dest /\ copy_old_operand sv target` by
    (rpt conj_tac >> irule copy_old_operand_mono
     >- (qexists_tac `su` >> simp[]) >> qexists_tac `sa` >> simp[] >> decide_tac) >>
  suspend "copy"
QED

Resume extend_execute_code_tail[copy]:
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK p,Gp,tp)` by
    (gen_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >> qexistsl_tac [`G4`,`p4`,`t4`] >> simp[] >>
     irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >> qexistsl_tac [`G3`,`p3`,`t3`] >> simp[] >>
     irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >> qexistsl_tac [`G2`,`p2`,`t2`] >> simp[] >>
     irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >> qexistsl_tac [`G1`,`p1`,`t1`] >> simp[]) >>
  `(case imm of NONE => T | SOME region => copy_old_operand sv region /\
      eval_operand region p = SOME (0w:bytes32) /\ op_taint tp region = {} /\
      op_prov Gp region = NONE)` by
    (Cases_on `imm` >> simp[] >> qmatch_goalsub_rename_tac `copy_old_operand sv region` >>
     qpat_x_assum `!r. SOME region = SOME r ==> _` (qspec_then `region` mp_tac) >>
     simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac >- (irule copy_old_operand_mono >> qexists_tac `sa` >> simp[] >> decide_tac) >>
     (`eval_operand region p = eval_operand region s /\
       op_taint tp region = op_taint tn region /\ op_prov Gp region = op_prov G region`
        suffices_by simp[]) >>
     irule extend_code_operand_frame >> conj_tac >- metis_tac[] >>
     qexists_tac `sa` >> asm_rewrite_tac[]) >>
  `(case imm of NONE => T | SOME region => copy_old_operand sv region) /\
   (case imm of NONE => T | SOME region => eval_operand region p = SOME (0w:bytes32) /\
     op_taint tp region = {} /\ op_prov Gp region = NONE)` by (Cases_on `imm` >> fs[]) >>
  `(0 < nn ==> ?x. src_data = Var x /\ ptr_covers Gp tp x p (32*nn))` by
    (strip_tac >> qexists_tac `src_ptr` >> simp[]) >>
  `w2n s.vs_initial_fmp <= aa` by (qunabbrev_tac `aa` >> decide_tac) >>
  `lo <= w2n (n2w aa:bytes32) /\ w2n (n2w aa:bytes32)+32*nn < dimword (:256) /\
   w2n (n2w bb:bytes32)+32*nn <= lo /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp p) /\
   (0 < nn ==> lo <= p.vs_alloca_next) /\
   (0 < nn ==> w2n (n2w aa:bytes32)+32*nn <= p.vs_alloca_next \/
     ctx_has_dalloca ctx /\ w2n p.vs_initial_fmp <= w2n (n2w aa:bytes32) /\
     w2n (n2w aa:bytes32)+32*nn <= w2n p.vs_fmp)` by
    (qpat_x_assum `stride = type_memory_size tv` SUBST_ALL_TAC >>
     asm_rewrite_tac[] >> decide_tac) >>
  drule_all immutable_word_copy_loop_bounded >>
  disch_then (qspecl_then
    [`<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
     `explicit`,`PG`]
    (qx_choosel_then [`q`,`Gq`,`tq`] (map_every assume_tac o CONJUNCTS))) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (p,Gp,tp) [] (OK q,Gq,tq)` by
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  suspend "header"
QED

Resume extend_execute_code_tail[header]:
  `store_copy_normalize p q = immutable_transfers T T (n2w aa) (n2w bb) nn 0 p` by
    (qpat_x_assum `(q with <|vs_vars := _; vs_current_bb := _;
      vs_prev_bb := _; vs_inst_idx := _|>) = _` mp_tac >>
     simp[store_copy_normalize_def, venom_state_component_equality]) >>
  `q.vs_labels = s.vs_labels` by
    (qpat_x_assum `store_copy_normalize p q = _` mp_tac >>
     disch_then (mp_tac o AP_TERM ``venom_state_vs_labels``) >>
     simp[store_copy_normalize_def, extend_code_transfers_labels] >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s /\
    FLOOKUP Gq x = FLOOKUP G x /\ op_taint tq (Var x) = op_taint tn (Var x)` by
    (gen_tac >> strip_tac >> simp[]) >>
  `eval_operand target q = SOME dw /\ op_taint tq target = {} /\ op_prov Gq target = NONE` by
    (`eval_operand target q = eval_operand target s /\ op_taint tq target = op_taint tn target /\
      op_prov Gq target = op_prov G target` suffices_by simp[] >>
     irule extend_code_operand_frame >> simp[] >> qexists_tac `sa` >> asm_rewrite_tac[]) >>
  `eval_operand (Var sum_len) q = SOME (n2w (LENGTH xs+LENGTH ys)) /\
   op_taint tq (Var sum_len) = {} /\
   (!x. Var sum_len = Var x ==> not_fresh_at after_copy x)` by simp[eval_operand_def] >>
  `!region. imm = SOME region ==> eval_operand region q = SOME 0w /\
    op_taint tq region = {} /\ op_prov Gq region = NONE` by
    (qx_gen_tac `region` >> strip_tac >>
     qpat_x_assum `(case imm of NONE => T | SOME r => eval_operand r q = _ /\ _)` mp_tac >>
     simp[]) >>
  `w2n dw+32 <= lo /\ lo <= q.vs_alloca_next` by decide_tac >>
  qpat_assum `compile_ptr_store T imm LocCode _ _ _ = _`
    (assume_tac o SIMP_RULE bool_ss [compile_ptr_store_def]) >>
  drule_all immutable_word_store_path_clean >>
  disch_then (qspecl_then [`explicit`,`PG`] (fn th =>
    let val (thms,ex) = Lib.front_last (CONJUNCTS th)
    in map_every assume_tac thms >>
       qx_choosel_then [`Gr`,`tr`,`r0`] (map_every assume_tac o CONJUNCTS) ex end)) >>
  qabbrev_tac `r = r0 with vs_inst_idx := LENGTH sx.cs_current_insts` >>
  suspend "restore"
QED

Resume extend_execute_code_tail[restore]:
  `~r.vs_halted /\ r.vs_current_bb = sx.cs_current_bb /\
   r.vs_inst_idx = LENGTH sx.cs_current_insts /\ r.vs_fmp = s.vs_fmp /\
   r.vs_initial_fmp = s.vs_initial_fmp /\ allocas_from lo r /\ allocas_below_fmp r` by
    (qpat_x_assum `(r0 with <|vs_vars := _; vs_memory := _; vs_immutables := _|>) = q` mp_tac >>
     qunabbrev_tac `r` >>
     simp[venom_state_component_equality, allocas_from_def, allocas_below_fmp_def] >>
     strip_tac >>
     qpat_x_assum `allocas_from lo q` mp_tac >>
     qpat_x_assum `ctx_has_dalloca ctx ==> allocas_below_fmp r0` mp_tac >>
     simp[allocas_from_def, allocas_below_fmp_def]) >>
  `!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
    FLOOKUP Gr x = FLOOKUP G x /\ op_taint tr (Var x) = op_taint tn (Var x)` by
    (gen_tac >> strip_tac >>
     `lookup_var x r = lookup_var x r0` by
       (qunabbrev_tac `r` >> REWRITE_TAC[lookup_var_def, venom_state_accfupds]) >> simp[]) >>
  `lookup_var scratch r = SOME old /\ op_taint tr (Var scratch) = {} /\
   w2n r.vs_initial_fmp <= w2n old /\ w2n old <= w2n r.vs_fmp` by
    (simp[] >> qunabbrev_tac `aa` >> decide_tac) >>
  qabbrev_tac `t = r with <|vs_fmp := old; vs_inst_idx := LENGTH sb.cs_current_insts|>` >>
  `!D. allocas_below_fmp t /\ sb.cs_current_bb = sx.cs_current_bb /\
     gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (r,Gr,tr) [] (OK t,Gr,tr)` by
    (gen_tac >> drule_all extend_restore_staged_fmp >>
     disch_then (qspecl_then [`explicit`,`ctx`,`PG`,`Gr`,`D`] mp_tac) >>
     simp[Abbr `t`, allocas_below_fmp_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  suspend "normalize"
QED

Resume extend_execute_code_tail[normalize]:
  qabbrev_tac `copied = immutable_transfers T T (n2w aa) (n2w bb) nn 0 s` >>
  `store_copy_normalize s q = copied` by
    (qpat_assum `store_copy_normalize p q = _`
       (mp_tac o AP_TERM ``store_copy_normalize s``) >>
     simp[extend_code_normalize_comp, immutableCopyExecutionTheory.immutable_transfers_normalize,
          Abbr `copied`]) >>
  `store_copy_normalize s r = istore (w2n dw) (n2w (LENGTH xs+LENGTH ys)) copied` by
    (qpat_x_assum `store_copy_normalize s q = copied` (SUBST1_TAC o SYM) >>
     qpat_x_assum `(r0 with <|vs_vars := _; vs_memory := _; vs_immutables := _|>) = q` mp_tac >>
     qunabbrev_tac `r` >>
     simp[store_copy_normalize_def, istore_def, venom_state_component_equality] >>
     strip_tac >> simp[mstore_def]) >>
  `store_copy_normalize s (t with vs_fmp := s.vs_fmp) = store_copy_normalize s r` by
    (qpat_x_assum `store_copy_normalize s r = istore _ _ copied` kall_tac >>
     qunabbrev_tac `t` >> simp[store_copy_normalize_def, venom_state_component_equality]) >>
  `t.vs_memory = (istore (w2n dw) (n2w (LENGTH xs+LENGTH ys)) copied).vs_memory` by
    (qpat_assum `store_copy_normalize s r = istore _ _ copied`
       (mp_tac o AP_TERM ``venom_state_vs_memory``) >>
     qunabbrev_tac `t` >> REWRITE_TAC[store_copy_normalize_def, venom_state_accfupds]) >>
  suspend "finish"
QED

Resume extend_execute_code_tail[finish]:
  `!k. k < 32*nn ==> (bb+k IN tq.t_mem <=> aa+k IN tn.t_mem)` by
    (qpat_x_assum `!k. k < 32*nn ==> (_ IN tq.t_mem <=> _)` mp_tac >> simp[]) >>
  `!k. ~(bb <= k /\ k < bb+32*nn) ==> (k IN tq.t_mem <=> k IN tn.t_mem)` by
    (qpat_x_assum `!k. ~(w2n _ <= k /\ k < _) ==> (k IN tq.t_mem <=> _)` mp_tac >>
     qpat_assum `w2n (n2w bb:bytes32) = bb` (PURE_REWRITE_TAC o single) >>
     qpat_assum `tp.t_mem = tn.t_mem` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `!k. ~(bb <= k /\ k < bb+32*nn) ==> key_taint tq.t_imm k = key_taint tn.t_imm k` by
    (qpat_x_assum `!k. ~(w2n _ <= k /\ k < _) ==> key_taint tq.t_imm k = _` mp_tac >>
     qpat_assum `w2n (n2w bb:bytes32) = bb` (PURE_REWRITE_TAC o single) >>
     qpat_assum `tp.t_imm = tn.t_imm` (PURE_REWRITE_TAC o single) >> simp[]) >>
  `!k. ~(w2n dw <= k /\ k < ee) ==> (k IN tr.t_mem <=> k IN tn.t_mem)` by
    (qx_gen_tac `k` >> disch_tac >>
     `~(bb <= k /\ k < bb+32*nn) /\ ~(w2n dw <= k /\ k < w2n dw+32)` by decide_tac >>
     simp[pred_setTheory.IN_DIFF]) >>
  `!k. ~(w2n dw <= k /\ k < ee) ==> key_taint tr.t_imm k = key_taint tn.t_imm k` by
    (qx_gen_tac `k` >> disch_tac >>
     `~(bb <= k /\ k < bb+32*nn) /\ k <> w2n dw` by decide_tac >>
     `key_taint tr.t_imm k = key_taint tq.t_imm k` by
       (qpat_assum `tr.t_imm = key_update _ _ _` (PURE_REWRITE_TAC o single) >>
        qpat_assum `k <> w2n dw` (fn neq =>
          simpLib.SIMP_TAC (srw_ss()) [neq, key_taint_def, key_update_def,
            pred_setTheory.EXTENSION])) >>
     qpat_assum `key_taint tr.t_imm k = key_taint tq.t_imm k`
       (PURE_REWRITE_TAC o single) >> simp[]) >>
  `!m. mem_agree_outside tr.t_mem t.vs_memory m ==>
       val_in_memory (ArrayTV tv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys))) (w2n dw) m` by
    suspend "contents" >>
  `allocas_below_fmp t /\ sb.cs_current_bb = sx.cs_current_bb` by
    (qpat_assum `!D. allocas_below_fmp t /\ _` (qspec_then `ARB` strip_assume_tac) >> simp[]) >>
  qexistsl_tac [`t`,`Gr`,`tr`] >> conj_tac
  >- (gen_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gr`,`r`,`tr`] >> simp[] >>
      irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gq`,`q`,`tq`] >> simp[] >>
      irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
      qexistsl_tac [`Gp`,`p`,`tp`] >> simp[]) >>
  `!x. lookup_var x t = lookup_var x r` by
    (qunabbrev_tac `t` >> REWRITE_TAC[lookup_var_def, venom_state_accfupds]) >>
  `~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
   t.vs_inst_idx = LENGTH sb.cs_current_insts /\ t.vs_fmp = old` by
    simp[Abbr `t`] >>
  simp[Abbr `copied`]
QED

Resume extend_execute_code_tail[contents]:
  rpt gen_tac >> strip_tac >>
  irule extend_immutable_store_contents >> asm_rewrite_tac[] >>
  qexistsl_tac [`bb`,`tn.t_mem`,`copied`,`tq.t_mem`,`nn`,`s`,`source_cap`,`w2n old`] >>
  `!k. k < bb ==> (k IN tq.t_mem <=> k IN tn.t_mem)` by
    (qx_gen_tac `k` >> disch_tac >>
     `~(bb <= k /\ k < bb+32*nn)` by decide_tac >> simp[]) >>
  qunabbrev_tac `aa` >> asm_rewrite_tac[] >>
  conj_tac >- simp[Abbr `bb`] >>
  conj_tac >- simp[Abbr `copied`] >>
  qpat_x_assum `mem_agree_outside tr.t_mem t.vs_memory _` mp_tac >>
  asm_rewrite_tac[]
QED

Finalise extend_execute_code_tail
