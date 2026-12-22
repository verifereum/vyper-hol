Theory bodyFullExtendBounds
Ancestors
  typedCopyOriginPtrBase typedCopyOriginPtrDynArray typedMemoryCopy bodyPtrBopScalarStep bodyPtrBopAssert
  ptrSafetyTransport bodyPtrMakeArrayPrimitiveInstall bodyPtrMakeArrayEmission
  fragGasEmitCtrl fragGasSeqPtr fragExec gasCount gasEvents
  fragGasOriginPtr fragGasOriginPtrLoop fragGasOriginPtrDead ptrSafeRun ptrDiscipline memSafeRun
  exprPtrUnwrapCopyEdges bodyPtrBopInLoadOutput decoderGhostFramePtr
  exprPtrCtorCodeLoad exprSimCopy exprSimStorageCopy immutableCopyExecution
  context emitHelperProps fragExecMem instMemFrontier entrySinkExtraction assignTuplePtrCopyLen
  unitTransformDefs venomExecSemantics venomInst venomState
  compileEnv loweringStateRelDefs exprLoweringProps emitHelper
  codegenRel contextCodegenRel freshWrites
  words arithmetic finite_map list pred_set

Theorem extend_length_binop[local]:
  emit_op opc [left;right] a = (result_op,b) /\ fn_has_code a b func /\
  (opc = ADD /\ w = x + y \/ opc = LT /\ w = bool_to_word (x <+ y)) /\
  eval_operand left s = SOME x /\ eval_operand right s = SOME y /\
  op_prov G left = NONE /\ op_prov G right = NONE /\
  op_taint tn left = {} /\ op_taint tn right = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?out t Gf tf.
    result_op = Var out /\ not_fresh_at b out /\
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    eval_operand result_op t = SOME w /\
    op_prov Gf result_op = NONE /\ op_taint tf result_op = {} /\
    typed_copy_state_frame a off 0 s t /\ t.vs_memory = s.vs_memory /\ allocas_from lo t /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!p. not_fresh_at a p ==>
      lookup_var p t = lookup_var p s /\
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM opc [ADD;LT]` by (simp[] >> metis_tac[]) >>
  `!out. step_inst_base (mk_inst a.cs_next_id opc [left;right] [out]) s =
    OK (update_var out w s)` by
    (Cases_on `opc = ADD` >> gvs[] >>
     simp_tac std_ss [Once step_inst_base_def, mk_inst_def,
       instruction_accessors, instruction_accfupds, opcode_case_def] >>
     simp[exec_pure2_def, WORD_LO]) >>
  `!out. ptr_inst_ok D lo 0 ctx func G tn
      (mk_inst a.cs_next_id opc [left;right] [out]) s` by
    (Cases_on `opc = ADD` >> gvs[] >>
     gen_tac >> irule ptr_inst_ok_lower_bound_transport >> asm_rewrite_tac[] >>
     qexists_tac `0` >> simp[] >>
     irule bop_scalar_ptr_inst_ok >> simp[] >>
     qexists_tac `update_var out w s` >> gvs[]) >>
  `!out. inst_mem_below_frontier (mk_inst a.cs_next_id opc [left;right] [out]) s /\
    inst_dload_in_section (mk_inst a.cs_next_id opc [left;right] [out]) s` by
    (Cases_on `opc = ADD` >> gen_tac >>
     gvs[inst_mem_below_frontier_def, inst_dload_in_section_def, mk_inst_def,
                    source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  `opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc` by
    (Cases_on `opc = ADD` >> gvs[is_terminator_def]) >>
  mp_tac (Q.INST [`args` |-> `[left;right]`, `len` |-> `0`, `op` |-> `result_op`]
    (REWRITE_RULE [mode_step_taint_false]
      (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_emit_op_path))) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`result_name`,`t`,`Gf`,`tf`]
    (map_every assume_tac o CONJUNCTS)) >>
  `not_fresh_at b result_name /\ ~not_fresh_at a result_name` by
    (drule typed_copy_emit_op_fresh >> simp[] >>
     drule_all emit_op_fetch_boundary >> strip_tac >> gvs[]) >>
  `t.vs_allocas = s.vs_allocas` by simp[update_var_def] >>
  `allocas_from lo t` by (fs[allocas_from_def] >> first_assum ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  mp_tac (Q.INST [`id` |-> `a.cs_next_id`, `ops` |-> `[left;right]`,
    `tmp` |-> `result_name`, `u` |-> `update_var result_name w s`] bop_scalar_ghost_frame) >>
  impl_tac >- (Cases_on `opc = ADD` >> gvs[update_var_def]) >>
  qpat_assum `Gf = step_prov _ _ _ _` (fn prov =>
    qpat_assum `tf = step_taint _ _ _ _` (fn taint =>
      disch_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [GSYM prov, GSYM taint]))) >>
  `!p. not_fresh_at a p ==>
      lookup_var p t = lookup_var p s /\
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p)` by
    (rpt strip_tac >>
     `p <> result_name` by metis_tac[] >>
     fs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def]) >>
  `op_prov Gf result_op = NONE /\ op_taint tf result_op = {}` by
    (qpat_assum `result_op = Var result_name` (fn th => PURE_REWRITE_TAC [th]) >>
     asm_rewrite_tac[]) >>
  qexistsl_tac [`result_name`,`t`,`Gf`,`tf`] >> simp[]
QED

Theorem extend_capacity_assert[local]:
  emit_void ASSERT [fits] a = ((),b) /\ fn_has_code a b func /\
  eval_operand fits s = SOME (bool_to_word ok) /\ op_taint tn fits = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    ((if ok then OK (s with vs_inst_idx := LENGTH b.cs_current_insts)
      else Abort Revert_abort (revert_state (set_returndata [] s))),G,tn) /\
  b.cs_current_bb = a.cs_current_bb
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all emit_void_fetch_boundary >> strip_tac >>
  qabbrev_tac `inst = mk_inst a.cs_next_id ASSERT [fits] []` >>
  `ptr_inst_ok D lo 0 ctx func G tn inst s` by
    (irule ptr_inst_ok_lower_bound_transport >> asm_rewrite_tac[] >> qexists_tac `0` >>
     simp[Abbr `inst`] >> irule bop_assert_ptr_inst_ok >> simp[]) >>
  Cases_on `ok` >> simp[]
  >- (`step_inst_base inst s = OK s` by
        simp[Abbr `inst`, step_inst_base_opcode_eqs, mk_inst_def, bool_to_word_def] >>
      mp_tac (Q.INST [`i` |-> `inst`, `u` |-> `s`] straight_line_origin_ptr_edge) >>
      impl_tac >-
        simp[Abbr `inst`, mk_inst_def, inst_mem_below_frontier_def,
             inst_dload_in_section_def, is_terminator_def,
             source_memory_read_ranges_def, source_memory_write_ranges_def] >>
      simp[Abbr `inst`, bop_assert_ghost] >> strip_tac >>
      `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s with vs_inst_idx := SUC (LENGTH a.cs_current_insts),G,tn) []
        (OK (s with vs_inst_idx := SUC (LENGTH a.cs_current_insts)),G,tn)` by
        simp[gas_origin_ptr_path_rules] >>
      drule_all (cj 2 gas_origin_ptr_path_rules) >> simp[]) >>
  irule exit_inst_origin_ptr >> simp[exit_result_def] >>
  gvs[Abbr `inst`, step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def,
      bool_to_word_def, gas_events_step_def, gas_count_step_def,
      Once mem_safe_step_non_invoke, inst_mem_below_frontier_def, inst_dload_in_section_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def]
QED

Theorem extend_check_capacity:
  emit_op ADD [dst_len;src_len] a = (sum_op,b) /\
  emit_op LT [sum_op;Lit (n2w (SUC cap))] b = (fits,c) /\
  emit_void ASSERT [fits] c = ((),d) /\
  fn_has_code a b func /\ fn_has_code b c func /\ fn_has_code c d func /\
  eval_operand dst_len s = SOME (n2w n) /\ eval_operand src_len s = SOME (n2w m) /\
  op_prov G dst_len = NONE /\ op_prov G src_len = NONE /\
  op_taint tn dst_len = {} /\ op_taint tn src_len = {} /\
  n + m < dimword (:256) /\ SUC cap < dimword (:256) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      ((if n + m <= cap then OK (t with vs_inst_idx := LENGTH d.cs_current_insts)
        else Abort Revert_abort (revert_state (set_returndata [] t))),Gf,tf) /\
    eval_operand sum_op t = SOME (n2w (n + m)) /\
    op_prov Gf sum_op = NONE /\ op_taint tf sum_op = {} /\
    ~t.vs_halted /\ t.vs_current_bb = d.cs_current_bb /\
    typed_copy_state_frame a off 0 s t /\ t.vs_memory = s.vs_memory /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!p. not_fresh_at a p ==>
      lookup_var p t = lookup_var p s /\
      FLOOKUP Gf p = FLOOKUP G p /\ op_taint tf (Var p) = op_taint tn (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(n2w n:bytes32) + n2w m = n2w (n + m)` by simp[word_add_n2w] >>
  mp_tac (Q.INST [`opc` |-> `ADD`, `left` |-> `dst_len`,
    `right` |-> `src_len`, `result_op` |-> `sum_op`,
    `x` |-> `n2w n:bytes32`, `y` |-> `n2w m:bytes32`, `w` |-> `n2w (n + m):bytes32`]
    extend_length_binop) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`total_name`,`u`,`Gu`,`tu`]
    (map_every assume_tac o CONJUNCTS)) >>
  `(n2w (n + m):bytes32) <+ n2w (SUC cap) <=> n + m <= cap` by
    (simp[WORD_LO, w2n_n2w] >>
     `(n + m) MOD dimword (:256) = n + m /\
       SUC cap MOD dimword (:256) = SUC cap` by metis_tac[LESS_MOD] >>
     simp[LESS_EQ_IFF_LESS_SUC]) >>
  mp_tac (Q.INST [`opc` |-> `LT`, `left` |-> `sum_op`,
    `right` |-> `Lit (n2w (SUC cap))`, `result_op` |-> `fits`,
    `a` |-> `b`, `b` |-> `c`, `s` |-> `u`, `G` |-> `Gu`,
    `tn` |-> `tu`, `x` |-> `n2w (n + m):bytes32`,
    `y` |-> `n2w (SUC cap):bytes32`, `w` |-> `bool_to_word (n + m <= cap)`]
    extend_length_binop) >>
  impl_tac >- simp[eval_operand_def, op_prov_def, op_taint_def] >>
  disch_then (qx_choosel_then [`fits_name`,`t`,`Gf`,`tf`]
    (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`a` |-> `c`, `b` |-> `d`, `s` |-> `t`,
    `G` |-> `Gf`, `tn` |-> `tf`, `ok` |-> `n + m <= cap`] extend_capacity_assert) >>
  impl_tac >- simp[] >> strip_tac >>
  `ci_mono a b` by
    (qspecl_then [`ADD`,`[dst_len;src_len]`,`a`] mp_tac ci_mono_emit_op >> simp[]) >>
  `!p. not_fresh_at a p ==> not_fresh_at b p` by
    metis_tac[ci_mono_def, not_fresh_at_mono] >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> asm_rewrite_tac[] >>
  conj_tac >-
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >> asm_rewrite_tac[] >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gf`,`t`,`tf`] >> asm_rewrite_tac[]) >>
  qpat_assum `!p. not_fresh_at b p ==> _`
    (qspec_then `total_name` (fn th =>
      qpat_assum `not_fresh_at b total_name` (strip_assume_tac o MATCH_MP th))) >>
  qpat_x_assum `sum_op = Var total_name` SUBST_ALL_TAC >>
  fs[eval_operand_def,op_prov_def] >>
  irule typed_copy_state_frame_trans >> qexists_tac `u` >> simp[] >>
  irule typed_copy_state_frame_mono >> qexists_tac `b` >> simp[]
QED

Theorem extend_read_slots_length:
  compile_ptr_load ctor imm (if tr then LocTransient else LocStorage) arg a =
    (Var out,b) /\ fn_has_code a b func /\
  eval_operand arg s = SOME key /\
  (if tr then tload key s else sload key s) = n2w n /\
  op_taint tn arg = {} /\ key_taint (if tr then tn.t_trans else tn.t_stor) key = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts /\
    lookup_var out t = SOME (n2w n) /\ not_fresh_at b out /\
    FLOOKUP Gf out = NONE /\ op_taint tf (Var out) = {} /\
    t.vs_memory = s.vs_memory /\ typed_copy_state_frame a 0 0 s t /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `opc = if tr then TLOAD else SLOAD` >>
  `emit_op opc [arg] a = (Var out,b)` by
    (Cases_on `tr` >> fs[Abbr `opc`, contextTheory.compile_ptr_load_def]) >>
  `MEM opc [SLOAD;TLOAD]` by (Cases_on `tr` >> simp[Abbr `opc`]) >>
  `!v. step_inst_base (mk_inst a.cs_next_id opc [arg] [v]) s =
       OK (update_var v (n2w n) s)` by
    (Cases_on `tr` >> fs[Abbr `opc`, mk_inst_def, step_inst_base_opcode_eqs, exec_read1_def]) >>
  `!v. ptr_inst_ok D lo 0 ctx func G tn (mk_inst a.cs_next_id opc [arg] [v]) s` by
    (gen_tac >> irule ptr_inst_ok_slot_load >> fs[] >> qexists_tac `key` >> asm_rewrite_tac[]) >>
  `!v. inst_mem_below_frontier (mk_inst a.cs_next_id opc [arg] [v]) s /\
       inst_dload_in_section (mk_inst a.cs_next_id opc [arg] [v]) s` by
    (Cases_on `tr` >>
     simp[Abbr `opc`, inst_mem_below_frontier_def, inst_dload_in_section_def, mk_inst_def,
          source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  `opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc` by
    (Cases_on `tr` >> simp[Abbr `opc`, is_terminator_def]) >>
  mp_tac (Q.INST [`args` |-> `[arg]`, `op` |-> `Var out`, `off` |-> `0`, `len` |-> `0`,
    `w` |-> `n2w n:bytes32`]
    (REWRITE_RULE [mode_step_taint_false] (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_emit_op_path))) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`v`,`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `v = out` by fs[] >> qpat_x_assum `v = out` SUBST_ALL_TAC >>
  `not_fresh_at b out /\ ~not_fresh_at a out` by
    (drule typed_copy_emit_op_fresh >> simp[] >>
     drule_all emit_op_fetch_boundary >> strip_tac >> gvs[]) >>
  `t.vs_allocas = s.vs_allocas` by simp[update_var_def] >>
  `allocas_from lo t` by
    (qpat_assum `allocas_from lo s` mp_tac >> PURE_REWRITE_TAC[allocas_from_def] >>
     qpat_assum `t.vs_allocas = s.vs_allocas` (fn th => REWRITE_TAC[th])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `lookup_var out t = SOME (n2w n)` by fs[eval_operand_def] >>
  `FLOOKUP Gf out = NONE` by
    (qpat_assum `Gf = step_prov _ _ _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `tr` >> simp[Abbr `opc`, scalar_load_output_prov]) >>
  `op_taint tf (Var out) = {}` by
    (qpat_assum `tf = step_taint _ _ _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `tr` >> fs[Abbr `opc`] >> irule scalar_load_output_clean >>
     simp[] >> qexists_tac `key` >> simp[]) >>
  `tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm` by
    (qpat_assum `tf = step_taint _ _ _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `tr` >> simp[Abbr `opc`, slot_load_ghost_frame]) >>
  `!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `x` >> strip_tac >> `x <> out` by metis_tac[] >> rpt conj_tac
     >- (qpat_assum `t = update_var _ _ _ with vs_inst_idx := _` (fn th => PURE_REWRITE_TAC[th]) >>
         simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE])
     >- (qpat_assum `Gf = step_prov _ _ _ _` (fn th => PURE_REWRITE_TAC[th]) >>
         irule step_prov_other_output >> simp[mk_inst_def]) >>
     qpat_assum `tf = step_taint _ _ _ _` (fn th => PURE_REWRITE_TAC[th]) >>
     irule step_taint_other_output >> simp[mk_inst_def]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality ctor_length_read_mem_ok:
  compile_imm_load_word T imm arg a = (op,b) /\ eval_operand arg s = SOME w /\
  w2n w+32 <= s.vs_alloca_next /\
  (!region. imm = SOME region ==> eval_operand region s = SOME 0w) ==>
  run_inst_seq_mem_ok (emitted_insts a b) s
Proof
  Cases_on `imm` >> strip_tac
  >- (fs[compile_imm_load_word_def] >> drule emitted_insts_emit_op >> strip_tac >>
      simp[run_inst_seq_mem_ok_last, below_frontier_ILOAD] >>
      simp[inst_dload_in_section_def, mk_inst_def]) >>
  drule compile_imm_load_word_ctor_result >> strip_tac >>
  simp[emitted_insts_def, DROP_APPEND, run_inst_seq_mem_ok_cons, run_inst_seq_mem_ok_last] >>
  simp[inst_mem_below_frontier_def, inst_dload_in_section_def, mk_inst_def,
       source_memory_read_ranges_def, source_memory_write_ranges_def,
       step_inst_base_opcode_eqs, exec_pure2_def, update_var_def, eval_operand_def,
       lookup_var_def, FLOOKUP_UPDATE, wordsTheory.WORD_ADD_0]
QED

Theorem extend_read_code_length:
  compile_ptr_load T imm LocCode arg a = (Var out,b) /\ fn_has_code a b func /\
  copy_old_operand a arg /\ eval_operand arg s = SOME w /\
  op_taint tn arg = {} /\ op_prov G arg = NONE /\
  w2n w+32 <= lo /\ lo <= s.vs_alloca_next /\
  mload (w2n w) s = n2w n /\ mem_word_taint tn.t_mem (w2n w) = {} /\
  (!region. imm = SOME region ==> eval_operand region s = SOME 0w /\
    copy_old_operand a region /\ op_taint tn region = {} /\ op_prov G region = NONE) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts /\
    lookup_var out t = SOME (n2w n) /\ not_fresh_at b out /\
    FLOOKUP Gf out = NONE /\ op_taint tf (Var out) = {} /\
    t.vs_memory = s.vs_memory /\ typed_copy_state_frame a 0 0 s t /\
    allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `compile_imm_load_word T imm arg a = (Var out,b)` by
    fs[compile_ptr_load_def] >>
  qspecl_then [`imm`, `arg`, `a`, `Var out`, `b`, `D`, `lo`, `ctx`, `func`,
    `PG`, `G`, `tn`, `s`, `w`] mp_tac
    (Q.GENL [`imm`, `arg`, `sa`, `op`, `sb`, `D`, `lo`, `ctx`, `fn`,
      `PG`, `G`, `tn`, `s`, `a`] code_copy_ctor_load) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`Gf`,`tf`,`u`] (map_every assume_tac o CONJUNCTS)) >>
  qspecl_then [`imm`, `arg`, `a`, `Var out`, `b`, `s`, `w`] mp_tac
    (Q.GENL [`imm`, `op`, `st`, `r`, `st'`, `ss`, `a`] copy_ctor_load) >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `u'` strip_assume_tac) >>
  `u.vs_memory = s.vs_memory` by gvs[copy_runtime_frame_def] >>
  `run_inst_seq (emitted_insts a b) s = OK u /\
   b.cs_current_insts = a.cs_current_insts ++ emitted_insts a b /\
   b.cs_current_bb = a.cs_current_bb /\ copy_static u = copy_static s /\
   (!x. not_fresh_at a x ==> lookup_var x u = lookup_var x s)` by
    fs[copy_runtime_frame_def, same_blocks_def] >>
  `inst_extends a b` by simp[inst_extends_def] >>
  `EVERY (\i. MEM i.inst_opcode [ADD;ILOAD;MSTORE]) (emitted_insts a b)` by
    (drule copy_ctor_load_shape >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
        i.inst_opcode <> GAS) (emitted_insts a b)` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!i. MEM i _ ==> _` (drule_then strip_assume_tac) >>
     gvs[is_terminator_def]) >>
  `ctx_has_dalloca ctx ==> !pre i post z. emitted_insts a b = pre ++ i::post /\
      run_inst_seq pre s = OK z ==> unitTransformDefs$dalloca_no_wrap i z /\
      (LENGTH z.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i z)` by
    (rpt strip_tac >> qsuff_tac `i.inst_opcode <> DALLOCA` >- simp[] >>
     qpat_assum `EVERY (\i. MEM i.inst_opcode _) _` mp_tac >> simp[EVERY_APPEND] >> strip_tac >> gvs[]) >>
  `run_inst_seq_mem_ok (emitted_insts a b) s` by
    (irule ctor_length_read_mem_ok >> qexistsl_tac [`arg`,`imm`,`Var out`,`w`] >>
     simp[] >> decide_tac) >>
  `inst_seq_ptr F D lo ctx func PG G tn (emitted_insts a b) s Gf tf` by
    (`s with vs_inst_idx := s.vs_inst_idx = s` by
       simp[venom_state_component_equality] >>
     qpat_assum `!k. inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _`
       (qspec_then `s.vs_inst_idx` assume_tac) >> fs[]) >>
  qabbrev_tac `t = u with vs_inst_idx := LENGTH b.cs_current_insts` >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)` by
    (simp_tac (srw_ss()) [Abbr `t`] >> irule emitted_origin_ptr_path >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `a` >> asm_rewrite_tac[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts a b)` by fs[EVERY_MEM] >>
  drule_all run_inst_seq_preserves_entry_control >> strip_tac >>
  `typed_copy_state_frame a 0 0 s t /\ ~t.vs_halted /\
   t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts` by
    fs[Abbr `t`, typed_copy_state_frame_def, copy_static_def, venom_state_component_equality,
       lookup_var_def] >>
  `lookup_var out t = SOME (n2w n) /\ not_fresh_at b out /\ FLOOKUP Gf out = NONE` by
    fs[Abbr `t`, copy_old_operand_def, immutable_copy_read_def, eval_operand_def,
       lookup_var_def, op_prov_def] >>
  `!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> fs[Abbr `t`, lookup_var_def]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[Abbr `t`, immutable_copy_read_def,
    lookup_var_def, allocas_from_def, allocas_below_fmp_def]
QED

Theorem extend_guard_code_length:
  compile_ptr_load T imm LocCode arg a = (lop,b) /\
  fn_has_code a b func /\ eval_operand arg s = SOME w /\ copy_old_operand a arg /\
  op_taint tn arg = {} /\ op_prov G arg = NONE /\
  w2n w+32 <= lo /\ lo <= s.vs_alloca_next /\
  mload (w2n w) s = n2w n /\ mem_word_taint tn.t_mem (w2n w) = {} /\
  (!region. imm = SOME region ==> eval_operand region s = SOME 0w /\
    copy_old_operand a region /\ op_taint tn region = {} /\ op_prov G region = NONE) /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?t Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,Gf,tf)) /\
    eval_operand lop t = SOME (n2w n) /\ op_taint tf lop = {} /\ op_prov Gf lop = NONE /\
    typed_copy_state_frame a 0 0 s t /\ t.vs_memory = s.vs_memory /\
    ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> FLOOKUP Gf x = FLOOKUP G x /\
                               op_taint tf (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?out. lop = Var out` by
    (qpat_assum `compile_ptr_load T imm LocCode arg a = _`
       (mp_tac o PURE_REWRITE_RULE [compile_ptr_load_def]) >>
     Cases_on `imm` >> simp[compile_imm_load_word_no_base]
     >- rw[emit_op_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
           fresh_var_def,fresh_id_def,emit_def] >>
     metis_tac[compile_imm_load_word_ctor_result]) >>
  qpat_x_assum `lop = Var out` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`D` |-> `<|d_stor := K (K {}); d_trans := K (K {});
    d_imm := K {}; d_ret := K {}|>`] extend_read_code_length) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> simp[eval_operand_def,op_prov_def] >>
  gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC
QED

Theorem extend_read_staged_check_capacity:
  emit_op MLOAD [Var scratch] sp = (Var new_len,sq) /\
  emit_op ADD [Var old_len;Var new_len] sq = (Var sum_len,sr) /\
  emit_op LT [Var sum_len;Lit (n2w (SUC cap))] sr = (fits,su) /\
  emit_void ASSERT [fits] su = ((),sb) /\
  fn_has_code sp sq func /\ fn_has_code sq sr func /\
  fn_has_code sr su func /\ fn_has_code su sb func /\ fn_inst_ids_distinct func /\
  not_fresh_at sp old_len /\ lookup_var old_len s = SOME (n2w n) /\
  FLOOKUP G old_len = NONE /\ op_taint tn (Var old_len) = {} /\
  not_fresh_at sp scratch /\ lookup_var scratch s = SOME sw /\ ptr_covers G tn scratch s 32 /\
  w2n sw+32 < dimword (:256) /\ w2n sw+32 <= w2n s.vs_fmp /\
  w2n s.vs_initial_fmp <= w2n sw /\ ctx_has_dalloca ctx /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
       mem_word_at (w2n sw) m = n2w mlen) /\
  n+mlen < dimword (:256) /\ SUC cap < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  ~s.vs_halted /\ s.vs_current_bb = sp.cs_current_bb /\
  s.vs_inst_idx = LENGTH sp.cs_current_insts ==>
  ?t Gf tf.
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      ((if n+mlen <= cap then OK (t with vs_inst_idx := LENGTH sb.cs_current_insts)
        else Abort Revert_abort (revert_state (set_returndata [] t))),Gf,tf) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    lookup_var old_len t = SOME (n2w n) /\ lookup_var new_len t = SOME (n2w mlen) /\
    lookup_var sum_len t = SOME (n2w (n+mlen)) /\
    op_taint tf (Var old_len) = {} /\ op_taint tf (Var new_len) = {} /\
    op_taint tf (Var sum_len) = {} /\
    FLOOKUP Gf new_len = NONE /\
    not_fresh_at sb old_len /\ not_fresh_at sb new_len /\ not_fresh_at sb sum_len /\
    typed_copy_state_frame sp 0 0 s t /\ t.vs_memory = s.vs_memory /\
    allocas_from lo t /\ allocas_below_fmp t /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sp x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    (!x k. not_fresh_at sp x /\ ptr_covers G tn x s k ==> ptr_covers Gf tf x t k)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`a` |-> `sp`, `b` |-> `sq`, `xs` |-> `scratch`,
    `lv` |-> `new_len`, `N` |-> `mlen`, `off` |-> `0`, `len` |-> `0`]
    (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_dyn_read_path_bounded)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `ci_mono sp sq` by metis_tac[ci_mono_emit_op, pairTheory.SND] >>
  `not_fresh_at sq old_len` by metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `not_fresh_at sq new_len` by metis_tac[typed_copy_emit_op_fresh] >>
  `lookup_var old_len u = SOME (n2w n) /\
    FLOOKUP Gu old_len = NONE /\ op_taint tu (Var old_len) = {}` by
    (qpat_assum `!x. not_fresh_at sp x ==> lookup_var x u = _ /\ _`
       (fn th => qpat_assum `not_fresh_at sp old_len`
          (map_every assume_tac o CONJUNCTS o MATCH_MP (Q.SPEC `old_len` th))) >>
     asm_rewrite_tac[]) >>
  `allocas_from lo u /\ allocas_below_fmp u` by
    (fs[typed_copy_state_frame_def, venom_state_component_equality,
        allocas_from_def, allocas_below_fmp_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`a` |-> `sq`, `b` |-> `sr`, `c` |-> `su`, `d` |-> `sb`, `s` |-> `u`,
    `G` |-> `Gu`, `tn` |-> `tu`, `dst_len` |-> `Var old_len`, `src_len` |-> `Var new_len`,
    `sum_op` |-> `Var sum_len`, `m` |-> `mlen`, `off` |-> `0`] extend_check_capacity) >>
  impl_tac >- simp[eval_operand_def,op_prov_def] >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `ci_mono sp sq /\ ci_mono sq sr /\ ci_mono sr su /\ ci_mono su sb` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, ci_mono_emit_void, pairTheory.SND]) >>
  `ci_mono sp sq /\ ci_mono sq sb /\ ci_mono sr sb` by metis_tac[ci_mono_trans] >>
  `not_fresh_at sr sum_len` by metis_tac[typed_copy_emit_op_fresh] >>
  `!x. not_fresh_at sp x ==> not_fresh_at sq x` by metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `not_fresh_at sb old_len /\ not_fresh_at sb new_len /\ not_fresh_at sb sum_len` by
    metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `typed_copy_state_frame sp 0 0 s t` by
    (irule typed_copy_state_frame_trans >> qexists_tac `u` >> asm_rewrite_tac[] >>
     irule typed_copy_state_frame_mono >> qexists_tac `sq` >> asm_rewrite_tac[]) >>
  `t.vs_allocas = s.vs_allocas` by
    (qpat_assum `typed_copy_state_frame sp 0 0 s t`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def, venom_state_component_equality]) >> simp[]) >>
  `allocas_from lo t` by
    (qpat_assum `allocas_from lo s` mp_tac >> PURE_REWRITE_TAC[allocas_from_def] >>
     qpat_assum `t.vs_allocas = s.vs_allocas` (fn th => REWRITE_TAC[th])) >>
  `allocas_below_fmp t` by
    (qpat_assum `typed_copy_state_frame sp 0 0 s t`
       (assume_tac o MATCH_MP typed_copy_state_frame_allocas_below_fmp) >>
     asm_rewrite_tac[]) >>
  qpat_assum `!x. not_fresh_at sq x ==> lookup_var x t = _ /\ _`
    (fn th => map_every (fn v => qpat_assum (`not_fresh_at sq ^v`)
        (map_every assume_tac o CONJUNCTS o MATCH_MP (SPEC v th)))
      [``old_len:string``, ``new_len:string``]) >>
  `lookup_var new_len u = SOME (n2w mlen) /\
    lookup_var sum_len t = SOME (n2w (n+mlen))` by fs[eval_operand_def] >>
  `!x. not_fresh_at sp x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `x` >> strip_tac >>
     `not_fresh_at sq x` by metis_tac[] >>
     qpat_assum `!x. not_fresh_at sp x ==> lookup_var x u = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS) o Q.SPEC `x`) >>
     qpat_assum `!x. not_fresh_at sq x ==> lookup_var x t = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS) o Q.SPEC `x`) >>
     asm_rewrite_tac[]) >>
  qexistsl_tac [`t`,`Gf`,`tf`] >> asm_rewrite_tac[] >> conj_tac
  >- (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >>
      conj_tac
      >- (irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  rpt strip_tac >> irule ptr_covers_lookup_frame >>
  qexistsl_tac [`G`,`s`,`tn`] >> asm_rewrite_tac[] >>
  qpat_assum `!x. not_fresh_at sp x ==> lookup_var x t = _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS) o Q.SPEC `x`) >>
  asm_rewrite_tac[]
QED
