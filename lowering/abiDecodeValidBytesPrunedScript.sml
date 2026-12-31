(* Join the successful bounded MLOAD bytes phases before variable replay. *)
Theory abiDecodeValidBytesPruned
Ancestors
  abiDecodeValidArrayHeader abiDecodeValidBytesTail abiDecoderValidBytes
  abiDecoderBytesLoadFirstPrefix abiDecoderBytesMemoryTailShape
  abiDecoderBytesPrefix abiDecoderBytesPhases assignTuplePtrCopyLen abiDecoderContract
  abiDecodePtrMemberFrame assignTuplePtrLocalBytesCopy fragExecMem fragGasSeqPtr
  bodyPtrDefs ptrDiscipline loweringStateRelDefs valueCopy
  emitHelperProps exprLoweringProps compileEnv freshWrites
  venomState venomExecSemantics venomInst vyperTypeABI contractABI
  words list rich_list pred_set finite_map arithmetic
  abiDecodePtrBytesMember abiDecoderGuard bodyPtrBopScalarSeq bodyPtrBopScalarOutcome
  logInstSeqPtr loweringShapeRules bodyFullAbiDecodeClampMemory
  memSafeRun instMemFrontier fragExec instIdxIndep decoderGhostFramePtr
  abiDecodePtrRead abiDecoderBytesBound abiDecoderReentry bodyLiteralBufferMemory
  abiDecoderDynarrayMemoryPrefix abiDecoderDynarrayBound abiDecoderRange
  abiDecoderDynarrayPrefix abiDecoderGuards emitHelper
  bodyPtrBopScalarCompile fragGasOriginPtrLoop fragGasOriginPtrDead fragGasCopySeqLiftProps
  abiDecodePtrReentry abiDecodePtrReentryObservations abiDecodeMemReentry
  abiDecoderVarSequence abiDecoderVarExtend abiDecoderArrayInitReentry

(* The source is already a pointer. The length load and scalar clamp keep
   the incoming site, and the count itself is a clean scalar. *)
Theorem allocated_bytes_le_guard_vars[local]:
  abi_decode_le_guard a b sa = ((),sb) ==> sa.cs_next_var <= sb.cs_next_var
Proof
  simp[abi_decode_le_guard_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac emitted_insts_emit_op >> imp_res_tac emitted_insts_emit_void >>
  decide_tac
QED

Theorem allocated_bytes_absolute_count[local]:
  abi_decode_count_guard MLOAD (Var src) maxn sa = (cnt,sb) /\
  abi_decode_ptr_window G tn s src (n2w a) k /\
  32 <= k /\ a+k < dimword (:256) /\ a+32 <= s.vs_alloca_next /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  mload a s = n2w c /\ c <= maxn /\ maxn < dimword (:256) /\
  fresh_vars_wrt sa s ==>
  ?cv u H th.
    cnt = Var cv /\ not_fresh_at sb cv /\
    inst_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    run_inst_seq (emitted_insts sa sb) s = OK u /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s H th /\
    u = s with vs_vars := u.vs_vars /\ fresh_vars_wrt sb u /\
    eval_operand cnt u = SOME (n2w c) /\ op_prov H cnt = NONE /\ op_taint th cnt = {} /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
         FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `abi_decode_count_guard _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_count_guard_trace] >>
  disch_then (qx_choose_then `mid` strip_assume_tac) >>
  drule loweringShapeRulesTheory.emit_op_facts >> strip_tac >>
  rename1 `cnt = Var cv` >>
  qpat_x_assum `cnt = Var cv` SUBST_ALL_TAC >>
  `a < dimword (:256)` by decide_tac >>
  `lookup_var src s = SOME (n2w a) /\ ptr_covers G tn src s 32 /\
   (!i. w2n (n2w a:bytes32) <= i /\ i < w2n (n2w a:bytes32)+32 ==> i NOTIN tn.t_mem)` by
    (fs[abi_decode_ptr_window_def] >>
     irule reasonCopySourcePtrTheory.ptr_covers_mono >> qexists_tac `k` >> simp[]) >>
  drule_all logInstSeqPtrTheory.emit_mload_clean_seq_ptr >>
  disch_then (qspecl_then [`fn`,`PG`,`D`] (qx_choosel_then [`G1`,`tn1`,`r`]
    (map_every assume_tac o CONJUNCTS))) >>
  `emitted_insts sa mid = [mk_inst sa.cs_next_id MLOAD [Var src] [cv]]` by
    simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  `r = update_var cv (n2w c) s` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa mid) s = OK r` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
          exec_read1_def, eval_operand_def, w2n_n2w, LESS_MOD]) >>
  `tn1.t_imm = tn.t_imm` by
    (qpat_x_assum `inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa mid) s G1 tn1` mp_tac >>
     simp[inst_seq_ptr_def, step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def,
          eval_operand_def, decoderGhostFramePtrTheory.step_taint_nonmemory_frame,
          w2n_n2w, LESS_MOD]) >>
  qabbrev_tac `r1 = r with vs_inst_idx := LENGTH mid.cs_current_insts` >>
  `cv = STRING #"%" (toString sa.cs_next_var)` by
    (drule emitted_insts_emit_op >> simp[]) >>
  `fresh_vars_wrt mid (update_var cv (n2w c) s)` by
    (irule fresh_vars_wrt_advance >>
     qexistsl_tac [`sa.cs_next_var`,`sa`] >> simp[]) >>
  `fresh_vars_wrt mid r1` by
    (simp_tac (srw_ss()) [Abbr `r1`, fresh_vars_wrt_def] >>
     qpat_assum `r = update_var _ _ s` SUBST1_TAC >>
     qpat_assum `fresh_vars_wrt mid (update_var cv (n2w c) s)`
       (ACCEPT_TAC o PURE_REWRITE_RULE [fresh_vars_wrt_def])) >>
  `r1.vs_inst_idx = s.vs_inst_idx + LENGTH (emitted_insts sa mid) /\
   eval_operand (Var cv) r1 = SOME (n2w c) /\
   eval_operand (Lit (n2w maxn)) r1 = SOME (n2w maxn)` by
    fs[Abbr `r1`, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `allocas_below_fmp r1 = allocas_below_fmp s` by
    (simp_tac bool_ss [Abbr `r1`] >>
     qpat_assum `r = update_var _ _ s` SUBST1_TAC >>
     simp[NoAsms, allocas_below_fmp_def, update_var_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r1` by metis_tac[] >>
  `w2n (n2w c:bytes32) <= w2n (n2w maxn:bytes32)` by
    (`c < dimword (:256)` by decide_tac >> simp[w2n_n2w, LESS_MOD]) >>
  drule_all abiDecoderGuardTheory.abi_decode_le_guard_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts mid sb) r1 = OK t` >>
  qabbrev_tac `A = {Var cv; Lit (n2w maxn):operand}` >>
  qabbrev_tac `R = {x | not_fresh_at mid x}` >>
  drule abiDecodePtrBytesMemberTheory.abi_decode_le_guard_scalar >>
  disch_then (qspecl_then [`R`,`A`] mp_tac) >>
  impl_tac >- simp[Abbr `A`, Abbr `R`] >> strip_tac >>
  `!op. op IN A ==> op_prov G1 op = NONE /\ op_taint tn1 op = {}` by
    (`op_prov G1 (Lit (n2w maxn)) = NONE /\ op_taint tn1 (Lit (n2w maxn)) = {}` by
       simp[op_prov_def,op_taint_def] >>
     simp_tac bool_ss [Abbr `A`, IN_INSERT, NOT_IN_EMPTY] >>
     gen_tac >> disch_then (DISJ_CASES_THEN SUBST1_TAC) >>
     asm_simp_tac bool_ss []) >>
  drule_all bop_scalar_seq_run >>
  disch_then (qspecl_then [`fn`,`PG`,`D`] (qx_choosel_then [`H`,`th`]
    (map_every assume_tac o CONJUNCTS))) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  drule bop_scalar_seq_opcodes >> simp_tac bool_ss [EVERY_CONJ] >> strip_tac >>
  `inst_extends sa mid /\ inst_extends mid sb` by
    metis_tac[inst_extends_emit_op, abi_decode_le_guard_shape] >>
  `emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `run_inst_seq_mem_ok (emitted_insts sa mid) s` by
    (asm_simp_tac bool_ss [run_inst_seq_mem_ok_def, below_frontier_MLOAD] >>
     simp[inst_dload_in_section_other, step_inst_base_opcode_eqs, exec_read1_def,
          mk_inst_def, eval_operand_def, w2n_n2w, LESS_MOD]) >>
  `run_inst_seq_mem_ok (emitted_insts mid sb) r1` by
    (irule bodyFullAbiDecodeClampMemoryTheory.abi_decode_scalar_seq_mem_ok >> metis_tac[]) >>
  qabbrev_tac `u = t with vs_inst_idx := s.vs_inst_idx` >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
       (emitted_insts sa mid)` by simp[mk_inst_def, is_terminator_def] >>
  `r1 = r with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa mid)` by
    (qpat_assum `r1.vs_inst_idx = _` (fn th => once_rewrite_tac [GSYM th]) >>
     simp[Abbr `r1`]) >>
  `r.vs_inst_idx = s.vs_inst_idx` by simp[update_var_def] >>
  `run_inst_seq (emitted_insts sa sb) s = OK u /\
   inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s H th` by
    (qpat_assum `r1 = r with vs_inst_idx := _` SUBST_ALL_TAC >>
     drule_all logInstSeqPtrTheory.successful_seq_ptr_append >>
     asm_simp_tac bool_ss [Abbr `u`]) >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (`run_inst_seq_mem_ok (emitted_insts mid sb) r` by
       (qpat_assum `run_inst_seq_mem_ok (emitted_insts mid sb) r1` mp_tac >>
        qpat_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts mid sb)`
          (fn th => simp_tac bool_ss [Abbr `r1`, MATCH_MP run_inst_seq_mem_ok_inst_idx th])) >>
     qpat_assum `emitted_insts sa sb = _` SUBST1_TAC >>
     irule run_inst_seq_mem_ok_append >> reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `run_inst_seq (emitted_insts sa mid) s = OK r` SUBST1_TAC >>
     simp_tac bool_ss [exec_result_11] >>
     rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `not_fresh_at sb cv` by
    (qpat_assum `!op w. eval_operand op r1 = SOME w ==> _`
       (qspecl_then [`Var cv`, `n2w c`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     drule abiDecoderReentryTheory.abi_decoder_operand_live_fresh >>
     disch_then (drule_then mp_tac) >>
     simp[abiDecoderReentryTheory.abi_decoder_operand_live_def,
          abiDecoderReentryTheory.abi_decoder_older_vars_def,
          GSYM loweringStateRelDefsTheory.not_fresh_at_def]) >>
  `op_prov H (Var cv) = NONE /\ op_taint th (Var cv) = {}` by
    (qpat_assum `!op. op IN B ==> _` irule >>
     fs[Abbr `A`, SUBSET_DEF]) >>
  qexistsl_tac [`cv`,`u`,`H`,`th`] >> simp[] >>
  conj_tac >- metis_tac[inst_extends_trans] >>
  conj_tac >- (drule allocated_bytes_le_guard_vars >> decide_tac) >>
  conj_tac >- simp[mk_inst_def, is_terminator_def] >>
  conj_tac >-
    (simp_tac bool_ss [Abbr `u`, Abbr `r1`] >>
     map_every (fn pat => qpat_assum pat (fn th => once_rewrite_tac [th]))
      [`t = r1 with vs_vars := _`,`r = update_var _ _ s`] >>
     simp[update_var_def, venom_state_component_equality]) >>
  conj_tac >- fs[Abbr `u`, fresh_vars_wrt_def] >>
  conj_tac >-
    (qpat_assum `!op w. eval_operand op r1 = SOME w ==> _`
       (qspecl_then [`Var cv`,`n2w c`] (drule_then mp_tac)) >>
     simp_tac bool_ss [Abbr `u`, instIdxIndepTheory.eval_op_inst_idx] >>
     qpat_assum `cv = STRING _ _` (fn th => REWRITE_TAC [th])) >>
  rpt strip_tac >>
  `not_fresh_at mid x` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  fs[Abbr `R`, Abbr `u`, lookup_var_def, op_taint_def]
QED

Theorem allocated_bytes_add:
  emit_op ADD [Var src;off] sa = (op,sb) /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  eval_operand (Var src) s = SOME x /\ eval_operand off s = SOME y /\
  op_taint tn (Var src) = {} /\ op_taint tn off = {} /\ op_prov G off = NONE /\
  not_fresh_at sa src ==>
  !fn PG D. ?out t H th.
    op = Var out /\ inst_extends sa sb /\
    run_inst_seq (emitted_insts sa sb) s = OK (t with vs_inst_idx := s.vs_inst_idx) /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s H th /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t = (s with vs_vars := t.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (fresh_vars_wrt sa s ==> fresh_vars_wrt sb t) /\ not_fresh_at sb out /\
    eval_operand op t = SOME (x+y) /\ op_taint th op = {} /\
    FLOOKUP H out = FLOOKUP G src /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
    (!p. not_fresh_at sa p ==> not_fresh_at sb p /\ lookup_var p t = lookup_var p s /\
       FLOOKUP H p = FLOOKUP G p /\ op_taint th (Var p) = op_taint tn (Var p))
Proof
  strip_tac >> rpt gen_tac >>
  drule loweringShapeRulesTheory.emit_op_facts >> strip_tac >>
  rename1 `op = Var out` >>
  qpat_x_assum `op = Var out` SUBST_ALL_TAC >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `f` |-> `word_add`]
    emit_copy_len_binop_normalized_ptr)) >>
  disch_then (qspecl_then [`fn`,`PG`,`G`,`D`]
    (qx_choosel_then [`H`,`th`,`t`] strip_assume_tac)) >>
  `emitted_insts sa sb = [mk_inst sa.cs_next_id ADD [Var src;off] [out]]` by
    simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  `run_inst_seq (emitted_insts sa sb) s = OK (update_var out (x+y) s)` by
    (qpat_assum `emitted_insts sa sb = _` SUBST1_TAC >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def]) >>
  `t = (s with vs_vars := t.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts` by
    (qpat_assum `run_inst_seq (emitted_insts sa sb) s = OK (t with vs_inst_idx := _)`
       mp_tac >>
     qpat_assum `run_inst_seq (emitted_insts sa sb) s = OK (update_var _ _ _)`
       (fn th => PURE_REWRITE_TAC [th, exec_result_11]) >>
     simp[NoAsms, update_var_def, venom_state_component_equality] >> simp[]) >>
  `fresh_vars_wrt sa s ==> fresh_vars_wrt sb t` by
    (disch_tac >> drule_all abi_decode_add_sequence >> strip_tac >>
     qpat_assum `run_inst_seq (emitted_insts sa sb) s = OK (t with vs_inst_idx := _)` (fn th =>
       qpat_assum `run_inst_seq (emitted_insts sa sb) s = OK t'`
         (assume_tac o PURE_REWRITE_RULE [th, exec_result_11])) >>
     qpat_assum `fresh_vars_wrt sb t'` mp_tac >>
     qpat_assum `(t with vs_inst_idx := _) = t'` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     simp[NoAsms, fresh_vars_wrt_def]) >>
  `FLOOKUP H out = FLOOKUP G src` by
    (`FLOOKUP H src = FLOOKUP G src` by
       (qpat_assum `!p. not_fresh_at sa p ==> _` (qspec_then `src` mp_tac) >> simp[]) >>
     drule_all abi_decode_end_operand_add >>
     simp[abi_decode_end_operand_def, op_prov_def]) >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (qpat_assum `emitted_insts sa sb = _` SUBST1_TAC >>
     simp[run_inst_seq_mem_ok_def, mk_inst_def, unitTransformDefsTheory.inst_mem_below_frontier_def,
          contextCodegenRelTheory.source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def,
          inst_dload_in_section_def, step_inst_base_opcode_eqs, exec_pure2_def]) >>
  `inst_extends sa sb` by metis_tac[inst_extends_emit_op] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb)` by
    simp[mk_inst_def, is_terminator_def] >>
  `eval_operand (Var out) t = SOME (x+y)` by simp[eval_operand_def] >>
  qexistsl_tac [`out`,`t`,`H`,`th`] >>
  simp_tac bool_ss [] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `s.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `!p. not_fresh_at sa p ==> _` (drule_then strip_assume_tac) >>
  asm_simp_tac bool_ss [] >>
  irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]
QED

Theorem allocated_bytes_guard:
  abi_decode_le_guard (Var ep) (Var hi) sa = ((),sb) /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  eval_operand (Var ep) s = SOME q /\ eval_operand (Var hi) s = SOME h /\
  FLOOKUP G ep = SOME (b,sz) /\ abi_decode_end_operand G tn (Var ep) (Var hi) /\
  0 < sz /\ b <= w2n q /\ w2n q <= w2n h /\ w2n h <= b+sz /\
  op_taint tn (Var ep) = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  !fn PG D. ?u H th.
    inst_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    run_inst_seq (emitted_insts sa sb) s = OK (u with vs_inst_idx := s.vs_inst_idx) /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s H th /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (fresh_vars_wrt sa s ==> fresh_vars_wrt sb u) /\
    u = (s with vs_vars := u.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
         FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x))
Proof
  strip_tac >> rpt gen_tac >>
  `compile_abi_decode_end_check (Var ep) (Var hi) sa = ((),sb)` by
    fs[abi_decode_le_guard_def, abiEncoderTheory.compile_abi_decode_end_check_def] >>
  `lookup_var ep s = SOME q /\ lookup_var hi s = SOME h` by fs[eval_operand_def] >>
  drule_all abi_decode_end_check_pass_ptr >>
  disch_then (qspecl_then [`fn`,`PG`,`D`] (qx_choosel_then [`v`,`H`,`th`] strip_assume_tac)) >>
  `fresh_vars_wrt sa s ==> fresh_vars_wrt sb v` by
    (disch_tac >> drule_all abi_decode_le_guard_sequence >> strip_tac >>
     metis_tac[exec_result_11]) >>
  qpat_assum `abi_decode_le_guard _ _ _ = _`
    (mp_then Any (qspecl_then [`{}:string set`,`{Var ep;Var hi}`] mp_tac)
      abi_decode_le_guard_scalar) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  drule bop_scalar_seq_opcodes >> simp_tac bool_ss [EVERY_CONJ] >> strip_tac >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (irule bodyFullAbiDecodeClampMemoryTheory.abi_decode_scalar_seq_mem_ok >> metis_tac[]) >>
  `inst_extends sa sb` by metis_tac[abi_decode_le_guard_shape] >>
  drule allocated_bytes_le_guard_vars >> strip_tac >>
  `v with vs_inst_idx := s.vs_inst_idx = v` by
    (qpat_assum `v = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  qexistsl_tac [`v with vs_inst_idx := LENGTH sb.cs_current_insts`,`H`,`th`] >>
  simp_tac (srw_ss())
    [venom_state_fupdfupds, combinTheory.o_DEF, lookup_var_def, fresh_vars_wrt_def] >>
  asm_simp_tac bool_ss [] >>
  fs[lookup_var_def, fresh_vars_wrt_def, venom_state_component_equality]
QED

Theorem allocated_bytes_prefix_append:
  inst_extends sa sm /\ inst_extends sm sb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
  EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sm) /\
  EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sm sb) /\
  run_inst_seq (emitted_insts sa sm) s = OK (t with vs_inst_idx := s.vs_inst_idx) /\
  run_inst_seq (emitted_insts sm sb) t = OK (u with vs_inst_idx := t.vs_inst_idx) /\
  run_inst_seq_mem_ok (emitted_insts sa sm) s /\
  run_inst_seq_mem_ok (emitted_insts sm sb) t /\
  inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sm) s H th /\
  inst_seq_ptr F D 0 ctx fn PG H th (emitted_insts sm sb) t Gout tk ==>
  inst_extends sa sb /\
  EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK (u with vs_inst_idx := s.vs_inst_idx) /\
  run_inst_seq_mem_ok (emitted_insts sa sb) s /\
  inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gout tk
Proof
  strip_tac >>
  `inst_extends sa sb` by metis_tac[inst_extends_trans] >>
  `emitted_insts sa sb = emitted_insts sa sm ++ emitted_insts sm sb` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `t.vs_inst_idx = s.vs_inst_idx + LENGTH (emitted_insts sa sm) /\
   u.vs_inst_idx = t.vs_inst_idx + LENGTH (emitted_insts sm sb)` by
    (fs[inst_extends_def] >>
     qpat_assum `sa.cs_current_insts ++ emitted_insts sa sm = sm.cs_current_insts`
       (mp_tac o AP_TERM (Term `LENGTH:instruction list -> num`)) >>
     simp_tac (srw_ss()) [LENGTH_APPEND] >> decide_tac) >>
  drule_all inst_seq_ptr_append_normalized >> strip_tac >>
  simp[] >>
  irule run_inst_seq_mem_ok_append_run >> conj_tac >- simp[] >>
  qexists_tac `t with vs_inst_idx := s.vs_inst_idx` >> simp[]
QED

Theorem allocated_bytes_end:
  abi_decode_bytes_end_guard (Var src) (Var cv) (Var hi) sa = ((),sb) /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  eval_operand (Var src) s = SOME (n2w a) /\
  eval_operand (Var cv) s = SOME (n2w c) /\
  eval_operand (Var hi) s = SOME (n2w (a+k)) /\
  FLOOKUP G src = SOME (b,sz) /\ abi_decode_end_operand G tn (Var src) (Var hi) /\
  0 < sz /\ b <= a /\ a+k <= b+sz /\ a+k < dimword (:256) /\ 32+c <= k /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var cv) = {} /\ op_prov G (Var cv) = NONE /\
  not_fresh_at sa src /\ not_fresh_at sa cv /\ not_fresh_at sa hi ==>
  !fn PG D. ?u H th.
    inst_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    run_inst_seq (emitted_insts sa sb) s = OK (u with vs_inst_idx := s.vs_inst_idx) /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s H th /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (fresh_vars_wrt sa s ==> fresh_vars_wrt sb u) /\
    u = (s with vs_vars := u.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
         FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  qpat_x_assum `abi_decode_bytes_end_guard _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [abi_decode_bytes_end_guard_def, abi_decode_bytes_end_def, comp_bind_def] >>
  Cases_on `emit_op ADD [Var src;Lit 32w] sa` >>
  rename1 `emit_op ADD [Var src;Lit 32w] sa = (data,c1)` >>
  Cases_on `emit_op ADD [data;Var cv] c1` >>
  asm_simp_tac (srw_ss()) [LET_THM, pairTheory.UNCURRY_DEF] >> disch_then assume_tac >>
  rename1 `emit_op ADD [Var src;Lit 32w] sa = (data,c1)` >>
  rename1 `emit_op ADD [data;Var cv] c1 = (endp,c2)` >>
  `eval_operand (Lit 32w) s = SOME 32w /\ op_taint tn (Lit 32w) = {} /\
   op_prov G (Lit 32w) = NONE` by simp[eval_operand_def,op_taint_def,op_prov_def] >>
  qpat_assum `emit_op ADD [Var src;Lit 32w] sa = _`
    (mp_then Any mp_tac allocated_bytes_add) >>
  disch_then drule_all >>
  disch_then (qspecl_then [`fn`,`PG`,`D`]
    (qx_choosel_then [`dv`,`t1`,`G1`,`tn1`] strip_assume_tac)) >>
  qpat_x_assum `data = Var dv` SUBST_ALL_TAC >>
  `eval_operand (Var dv) t1 = SOME (n2w (a+32)) /\
   eval_operand (Var cv) t1 = SOME (n2w c) /\
   op_taint tn1 (Var cv) = {} /\ op_prov G1 (Var cv) = NONE` by
    (qpat_assum `!p. not_fresh_at sa p ==> _` (qspec_then `cv` mp_tac) >>
     fs[eval_operand_def, op_prov_def, word_add_n2w]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t1` by
    (qpat_assum `t1 = _ with vs_inst_idx := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  qpat_assum `emit_op ADD [Var dv;Var cv] c1 = _`
    (mp_then Any mp_tac allocated_bytes_add) >>
  disch_then drule_all >>
  disch_then (qspecl_then [`fn`,`PG`,`D`]
    (qx_choosel_then [`ev`,`t2`,`G2`,`tn2`] strip_assume_tac)) >>
  qpat_x_assum `endp = Var ev` SUBST_ALL_TAC >>
  `eval_operand (Var ev) t2 = SOME (n2w (a+32+c)) /\
   FLOOKUP G2 ev = SOME (b,sz)` by simp[word_add_n2w] >>
  `not_fresh_at c1 hi` by
    (qpat_assum `!p. not_fresh_at sa p ==> _` (qspec_then `hi` mp_tac) >> simp[]) >>
  `eval_operand (Var hi) t2 = SOME (n2w (a+k)) /\
   abi_decode_end_operand G2 tn2 (Var ev) (Var hi)` by
    (qpat_assum `!p. not_fresh_at sa p ==> _` (qspec_then `hi` mp_tac) >>
     qpat_assum `!p. not_fresh_at c1 p ==> _` (qspec_then `hi` mp_tac) >>
     simp[eval_operand_def, abi_decode_end_operand_def, op_prov_def] >>
     fs[abi_decode_end_operand_def, op_prov_def, eval_operand_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t2` by
    (qpat_assum `t2 = _ with vs_inst_idx := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp t1` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  `b <= w2n (n2w (a+32+c):bytes32) /\
   w2n (n2w (a+32+c):bytes32) <= w2n (n2w (a+k):bytes32) /\
   w2n (n2w (a+k):bytes32) <= b+sz` by
    (`a+32+c < dimword (:256)` by decide_tac >> simp[w2n_n2w,LESS_MOD] >> decide_tac) >>
  drule_all allocated_bytes_guard >>
  disch_then (qspecl_then [`fn`,`PG`,`D`] (qx_choosel_then [`u`,`H`,`th`] strip_assume_tac)) >>
  `sa.cs_next_var <= sb.cs_next_var` by
    (imp_res_tac emitted_insts_emit_op >> decide_tac) >>
  mp_tac (Q.INST [`sa` |-> `c1`, `sm` |-> `c2`, `s` |-> `t1`, `t` |-> `t2`,
    `G` |-> `G1`, `H` |-> `G2`, `Gout` |-> `H`,
    `tn` |-> `tn1`, `th` |-> `tn2`, `tk` |-> `th`]
    allocated_bytes_prefix_append) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (Q.INST [`sm` |-> `c1`, `t` |-> `t1`, `H` |-> `G1`, `Gout` |-> `H`,
    `th` |-> `tn1`, `tk` |-> `th`] allocated_bytes_prefix_append) >>
  impl_tac >- simp[] >> strip_tac >>
  `u = (s with vs_vars := u.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts` by
    (map_every (fn eq => qpat_assum eq (fn th => once_rewrite_tac [th]))
       [`u = _ with vs_inst_idx := _`, `t2 = _ with vs_inst_idx := _`, `t1 = _ with vs_inst_idx := _`] >>
     simp[venom_state_fupdfupds, combinTheory.o_DEF]) >>
  `fresh_vars_wrt sa s ==> fresh_vars_wrt sb u` by
    (disch_tac >>
     qpat_assum `fresh_vars_wrt sa s ==> fresh_vars_wrt c1 t1` (drule_then assume_tac) >>
     qpat_assum `fresh_vars_wrt c1 t1 ==> fresh_vars_wrt c2 t2` (drule_then assume_tac) >>
     qpat_assum `fresh_vars_wrt c2 t2 ==> fresh_vars_wrt sb u` (drule_then ACCEPT_TAC)) >>
  qexistsl_tac [`u`,`H`,`th`] >>
  simp[venom_state_fupdfupds, combinTheory.o_DEF] >>
  fs[venom_state_component_equality]
QED

Theorem abi_decode_valid_bytes_pruned_certificate:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) hi
    (DecBytestring n) sa = ((),en) /\
  abi_decoder_valid_bytes_pre n at bs payload sa (Var src) (Var dst)
    MLOAD (Lit 0w) hi 0 a d s /\
  run_inst_seq (emitted_insts sa en) s = OK raw /\
  hi <> Lit 0w /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ not_fresh_at sa src /\ not_fresh_at sa dst /\
  (!x. hi = Var x ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s src (n2w a) k /\
  ptr_covers G tn dst s cap /\ eval_operand hi s = SOME (n2w (a+k)) /\
  abi_decode_end_operand G tn (Var src) hi /\
  32+contractABI$ceil32 n <= cap /\
  a+k < dimword(:256) /\ d+cap < dimword(:256) /\
  a+k <= s.vs_alloca_next /\ d+cap <= s.vs_alloca_next /\
  regions_disjoint a k d cap ==>
  ?Gf tf.
    run_inst_seq_mem_ok (emitted_insts sa en) s /\
    inst_seq_ptr F
      <| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>
      0 ctx fn PG G tn (emitted_insts sa en) s Gf tf /\
    abi_decode_ptr_window Gf tf raw src (n2w a) k /\
    ptr_covers Gf tf dst raw cap /\
    abi_decode_ptr_window Gf tf raw dst (n2w d) (32+contractABI$ceil32 (LENGTH payload)) /\
    (!x. not_fresh_at sa x ==> lookup_var x raw = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    mem_agree_outside {i | d <= i /\ i < d+(32+contractABI$ceil32 (LENGTH payload))}
      raw.vs_memory s.vs_memory /\
    (!i. ~(d <= i /\ i < d+(32+contractABI$ceil32 (LENGTH payload))) ==>
          (i IN tf.t_mem <=> i IN tn.t_mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule abi_decoder_valid_bytes_facts >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `32+LENGTH payload <= k` by
    (qpat_x_assum `hi = Lit 0w \/ ?h. _` mp_tac >> simp[n2w_11] >>
     rpt strip_tac >> gvs[] >> decide_tac) >>
  qpat_x_assum `hi = Lit 0w \/ ?h. _` (K ALL_TAC) >>
  qhdtm_assum `abi_decoder_valid_bytes_pre`
    ((fn th => map_every (fn n => assume_tac (cj n th)) [4,6,11,12,14]) o
      PURE_REWRITE_RULE [abi_decoder_valid_bytes_pre_def]) >>
  `lookup_var dst s = SOME (n2w d)` by
    (qpat_assum `eval_operand (Var dst) _ = _` (ACCEPT_TAC o REWRITE_RULE [eval_operand_def])) >>
  `32+contractABI$ceil32 (LENGTH payload) <= cap` by
    (drule ceil32_mono >> decide_tac) >>
  `mload a s = n2w (LENGTH payload)` by fs[abi_decode_load_def, w2n_n2w, LESS_MOD] >>
  `?b sz. FLOOKUP G src = SOME (b,sz) /\ 0 < sz /\ b <= a /\ a+k <= b+sz /\
          op_taint tn (Var src) = {}` by
    (qpat_assum `abi_decode_ptr_window G tn s src _ k` mp_tac >>
     simp_tac (srw_ss()) [abi_decode_ptr_window_def, ptr_covers_def] >> strip_tac >>
     qexistsl_tac [`b`, `sz'`] >> simp[] >>
     `w = n2w a` by metis_tac[optionTheory.SOME_11] >>
     gvs[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `?hv. hi = Var hv` by
    (Cases_on `hi` >> simp[] >>
     qpat_assum `abi_decode_end_operand G tn _ _`
       (mp_tac o REWRITE_RULE [abi_decode_end_operand_def, op_prov_def]) >> simp[]) >>
  qpat_x_assum `hi = Var hv` SUBST_ALL_TAC >>
  drule_all abi_decode_bytes_member_phases >>
  simp_tac (srw_ss()) [abiDecoderRangeTheory.compile_abi_dec_addr_zero] >>
  disch_then (qx_choosel_then [`cnt`,`c2`,`c3`,`cm`] strip_assume_tac) >>
  `abi_decode_count_guard MLOAD (Var src) n sa = (cnt,c3)` by
    (simp_tac bool_ss [abi_decode_count_guard_trace] >> qexists_tac `c2` >> simp[]) >>
  `32 <= k /\ a+32 <= s.vs_alloca_next` by decide_tac >>
  qabbrev_tac `D0 = <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
  drule_all allocated_bytes_absolute_count >>
  disch_then (qspecl_then [`fn`,`PG`,`D0`]
    (qx_choosel_then [`cv`,`count_raw`,`Gc`,`tc`] strip_assume_tac)) >>
  qpat_x_assum `cnt = Var cv` SUBST_ALL_TAC >>
  qabbrev_tac `r = count_raw with vs_inst_idx := LENGTH c3.cs_current_insts` >>
  `r.vs_inst_idx = LENGTH c3.cs_current_insts /\ fresh_vars_wrt c3 r /\
   eval_operand (Var cv) r = SOME (n2w (LENGTH payload)) /\
   run_inst_seq (emitted_insts sa c3) s = OK (r with vs_inst_idx := s.vs_inst_idx)` by
    (simp[Abbr `r`, fresh_vars_wrt_def, eval_operand_def, lookup_var_def,
          venom_state_fupdfupds, combinTheory.o_DEF] >>
     qpat_assum `count_raw = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     fs[fresh_vars_wrt_def, eval_operand_def, lookup_var_def,
        venom_state_component_equality]) >>
  `r = (s with vs_vars := r.vs_vars) with vs_inst_idx := LENGTH c3.cs_current_insts` by
    (simp[Abbr `r`] >>
     qpat_assum `count_raw = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at c3 x /\ lookup_var x r = lookup_var x s /\
    FLOOKUP Gc x = FLOOKUP G x /\ op_taint tc (Var x) = op_taint tn (Var x)` by
    (simp[Abbr `r`, lookup_var_def] >> fs[lookup_var_def] >>
     metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by
    (qpat_assum `r = _ with vs_inst_idx := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  `eval_operand (Var src) r = SOME (n2w a) /\
   eval_operand (Var hv) r = SOME (n2w (a+k)) /\
   FLOOKUP Gc src = SOME (b,sz) /\ abi_decode_end_operand Gc tc (Var src) (Var hv) /\
   op_taint tc (Var src) = {} /\ not_fresh_at c3 src /\ not_fresh_at c3 hv` by
    (qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at c3 x /\ _`
       (fn th => map_every (fn x => qspec_then x mp_tac th) [`src`, `hv`]) >>
     fs[eval_operand_def, abi_decode_end_operand_def, op_prov_def]) >>
  drule_all allocated_bytes_end >>
  disch_then (qspecl_then [`fn`,`PG`,`D0`]
    (qx_choosel_then [`m`,`H`,`th`] (map_every assume_tac o CONJUNCTS))) >>
  `m.vs_memory = s.vs_memory /\ m.vs_alloca_next = s.vs_alloca_next /\
   m.vs_allocas = s.vs_allocas /\ m.vs_fmp = s.vs_fmp /\ m.vs_initial_fmp = s.vs_initial_fmp` by
    (map_every (fn eq => qpat_assum eq (fn th => once_rewrite_tac [th]))
       [`m = _ with vs_inst_idx := _`, `r = _ with vs_inst_idx := _`] >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x m = lookup_var x s /\
    FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at c3 x /\ _` (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at c3 x ==> _` (drule_then strip_assume_tac) >> simp[]) >>
  `abi_decode_ptr_window H th m src (n2w a) k` by
    (irule abi_decode_ptr_window_frame >> simp[] >> metis_tac[]) >>
  `abi_decode_ptr_window H th m src (n2w a) (32+LENGTH payload)` by
    (fs[abi_decode_ptr_window_def] >> rpt conj_tac
     >- (irule reasonCopySourcePtrTheory.ptr_covers_mono >> qexists_tac `k` >> simp[]) >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `lookup_var dst m = SOME (n2w d) /\ ptr_covers H th dst m cap` by
    (conj_tac >- simp[] >>
     irule ptr_covers_lookup_frame >> qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp m` by
    (fs[allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  `a+k <= m.vs_alloca_next /\ d+cap <= m.vs_alloca_next /\
   mload a m = n2w (LENGTH payload)` by fs[mload_def] >>
  `not_fresh_at cm dst /\ not_fresh_at cm src` by
    (qpat_assum `abi_decode_ptr_window H th m src (n2w a) k`
       (assume_tac o CONJUNCT1 o PURE_REWRITE_RULE [abi_decode_ptr_window_def]) >>
     fs[fresh_vars_wrt_def, not_fresh_at_def, lookup_var_def] >>
     metis_tac[optionTheory.NOT_SOME_NONE, GREATER_EQ, TO_FLOOKUP]) >>
  mp_tac (Q.INST [`B` |-> `a`, `p` |-> `0`, `L` |-> `k`, `c` |-> `LENGTH (payload:word8 list)`,
    `s` |-> `m`, `G` |-> `H`, `tn` |-> `th`, `ar` |-> `src`, `srcvar` |-> `src`, `D` |-> `D0`]
    abi_decode_valid_bytes_memory_tail_certificate) >>
  impl_tac >- fs[AC ADD_COMM ADD_ASSOC] >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `inst_extends sa cm /\ EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa cm) /\
   run_inst_seq (emitted_insts sa cm) s = OK (m with vs_inst_idx := s.vs_inst_idx) /\
   run_inst_seq_mem_ok (emitted_insts sa cm) s /\
   inst_seq_ptr F D0 0 ctx fn PG G tn (emitted_insts sa cm) s H th` by
    (irule allocated_bytes_prefix_append >> simp[] >>
     qexistsl_tac [`Gc`,`c3`,`r`,`tc`] >> simp[]) >>
  `inst_extends sa en /\ EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa en) /\
   run_inst_seq (emitted_insts sa en) s = OK (t with vs_inst_idx := s.vs_inst_idx) /\
   run_inst_seq_mem_ok (emitted_insts sa en) s /\
   inst_seq_ptr F D0 0 ctx fn PG G tn (emitted_insts sa en) s Gf tf` by
    (irule allocated_bytes_prefix_append >> simp[] >>
     qexistsl_tac [`H`,`cm`,`m`,`th`] >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (rpt gen_tac >> strip_tac >>
     `not_fresh_at cm x` by
       (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[] >> decide_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x m = _ /\ _`
       (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at cm x ==> _` (drule_then strip_assume_tac) >> simp[]) >>
  `raw = t with vs_inst_idx := s.vs_inst_idx` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa en) s = OK raw` mp_tac >> simp[]) >>
  `!x. lookup_var x raw = lookup_var x t` by simp[lookup_var_def] >>
  `!x n. ptr_covers Gf tf x raw n <=> ptr_covers Gf tf x t n` by
    simp[ptr_covers_def, lookup_var_def] >>
  `!x b n. abi_decode_ptr_window Gf tf raw x b n <=>
           abi_decode_ptr_window Gf tf t x b n` by
    simp[abi_decode_ptr_window_def, ptr_covers_def, lookup_var_def] >>
  qexistsl_tac [`Gf`,`tf`] >> simp[Abbr `D0`, IgnAsm `raw = _`] >>
  qpat_assum `m.vs_memory = s.vs_memory` (SUBST1_TAC o SYM) >>
  fs[AC ADD_COMM ADD_ASSOC, IgnAsm `m.vs_memory = s.vs_memory`]
QED

Theorem allocated_dynarray_size[local]:
  emit_op MUL [Var cv; Lit (n2w stride)] sc = (payload,sm) /\
  emit_op ADD [payload; Lit 32w] sm = (off,se) /\
  fresh_vars_wrt sc s /\ eval_operand (Var cv) s = SOME (n2w n) /\
  op_prov G (Var cv) = NONE /\ op_taint tn (Var cv) = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?t H th.
    inst_extends sc se /\ sc.cs_next_var <= se.cs_next_var /\
    run_inst_seq (emitted_insts sc se) s = OK t /\
    run_inst_seq_mem_ok (emitted_insts sc se) s /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sc se) /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sc se) s H th /\
    t = s with vs_vars := t.vs_vars /\ fresh_vars_wrt se t /\
    eval_operand off t = SOME (n2w (n*stride+32)) /\
    op_prov H off = NONE /\ op_taint th off = {} /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm /\
    (!x. not_fresh_at sc x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand (Lit (n2w stride)) s = SOME (n2w stride)` by simp[eval_operand_def] >>
  drule_all abi_decode_mul_sequence >>
  disch_then (qx_choose_then `m` (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand (Lit 32w) m = SOME 32w` by simp[eval_operand_def] >>
  drule_all abi_decode_add_sequence >>
  disch_then (qx_choose_then `t` (map_every assume_tac o CONJUNCTS)) >>
  `run_inst_seq (emitted_insts sc se) s = OK t /\ inst_extends sc se` by
    (irule abiDecoderRangeTheory.abi_decode_sequence_chain >>
     qexistsl_tac [`m`, `sm`] >> simp[]) >>
  qabbrev_tac `A = {Var cv} UNION IMAGE Lit UNIV` >>
  qabbrev_tac `R = {x | not_fresh_at sc x}` >>
  `sm.cs_next_var = sc.cs_next_var + 1 /\ se.cs_next_var = sm.cs_next_var + 1` by
    (imp_res_tac emitted_insts_emit_op >> simp[]) >>
  `bop_scalar_seq R A (emitted_insts sc sm) (payload INSERT A)` by
    (irule bodyPtrBopScalarCompileTheory.bop_scalar_seq_emit_op >>
     simp[Abbr `R`] >> qexistsl_tac [`MUL`, `[Var cv; Lit (n2w stride)]`] >>
     simp[Abbr `A`]) >>
  `bop_scalar_seq R (payload INSERT A) (emitted_insts sm se) (off INSERT payload INSERT A)` by
    (irule bodyPtrBopScalarCompileTheory.bop_scalar_seq_emit_op >>
     conj_tac >- (rw[Abbr `R`] >> irule freshWritesTheory.not_fresh_at_mono >>
       qexists_tac `sc` >> simp[]) >>
     qexistsl_tac [`ADD`, `[payload; Lit 32w]`] >>
     simp[Abbr `A`]) >>
  `bop_scalar_seq R A (emitted_insts sc se) (off INSERT payload INSERT A)` by
    (`emitted_insts sc se = emitted_insts sc sm ++ emitted_insts sm se` by
       (irule emitted_insts_append >> fs[inst_extends_def]) >>
     metis_tac[bop_scalar_seq_append]) >>
  `!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}` by
    (simp[Abbr `A`, DISJ_IMP_THM, PULL_EXISTS, op_prov_def, op_taint_def] >>
     fs[op_prov_def, op_taint_def]) >>
  qpat_assum `bop_scalar_seq R A (emitted_insts sc se) _` (mp_then Any mp_tac bop_scalar_seq_run) >>
  disch_then drule_all >>
  disch_then (qspecl_then [`fn`, `PG`, `D`]
    (qx_choosel_then [`H`, `th`] (map_every assume_tac o CONJUNCTS))) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  qpat_assum `bop_scalar_seq R A (emitted_insts sc se) _`
    (mp_then Any mp_tac bop_scalar_seq_opcodes) >>
  simp_tac bool_ss [EVERY_CONJ] >> strip_tac >>
  `run_inst_seq_mem_ok (emitted_insts sc se) s` by
    (irule bodyFullAbiDecodeClampMemoryTheory.abi_decode_scalar_seq_mem_ok >> metis_tac[]) >>
  `op_prov H off = NONE /\ op_taint th off = {}` by
    (qpat_assum `!op. op IN off INSERT payload INSERT A ==> _` (qspec_then `off` mp_tac) >> simp[]) >>
  qexistsl_tac [`t`, `H`, `th`] >>
  fs[Abbr `R`, lookup_var_def, op_taint_def, word_mul_n2w, word_add_n2w]
QED

Theorem allocated_dynarray_prefix_opcodes:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi) maxn stride sa = (addr,sb) ==>
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> GAS /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA /\
    abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sa sb)
Proof
  simp[abi_decode_dynarray_memory_prefix_def, abi_decode_dynarray_memory_end_guard_def,
       abiDecoderRangeTheory.compile_abi_dec_addr_zero, abi_decode_count_guard_def,
       abi_decode_le_guard_def, abiEncoderTheory.compile_abi_decode_end_check_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  simp[DROP_LENGTH_APPEND, mk_inst_def, is_terminator_def, abi_decoder_reentry_opcode_def]
QED

Theorem allocated_dynarray_prefix_fresh[local]:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride sa = (addr,sb) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  fresh_vars_wrt sa s /\
  not_fresh_at sa source /\ (!x. hi = Var x ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  n = w2n (mload (B+p) s) /\ n <= maxn /\ maxn < dimword (:256) /\
  p+32+n*stride <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?u G' tn'.
    addr = Var source /\ not_fresh_at sb source /\
    run_inst_seq (emitted_insts sa sb) s = OK u /\
    run_inst_seq_mem_ok (emitted_insts sa sb) s /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn' /\
    u = s with vs_vars := u.vs_vars /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `B+p < dimword (:256) /\ B+p+(L-p) = B+L /\ 32 <= L-p /\ B+p+32 <= s.vs_alloca_next` by
    decide_tac >>
  `mload (B+p) s = n2w n` by simp[] >>
  qpat_x_assum `n = w2n (mload _ s)` (K ALL_TAC) >>
  `lookup_var source s = SOME (n2w (B+p)) /\
   ?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz /\ b <= B+p /\
          B+L <= b+sz /\ op_taint tn (Var source) = {}` by
    (qpat_assum `abi_decode_ptr_window G tn s source _ _` mp_tac >>
     simp_tac (srw_ss()) [abi_decode_ptr_window_def, ptr_covers_def] >> strip_tac >>
     `w = n2w (B+p)` by metis_tac[optionTheory.SOME_11] >>
     qexistsl_tac [`b`,`sz'`] >> gvs[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `?hv. hi = Var hv` by
    (Cases_on `hi` >> simp[] >>
     qpat_assum `abi_decode_end_operand G tn _ _`
       (mp_tac o REWRITE_RULE [abi_decode_end_operand_def, op_prov_def]) >> simp[]) >>
  qpat_x_assum `hi = Var hv` SUBST_ALL_TAC >>
  `addr = Var source /\
   ?cnt sc. abi_decode_count_guard MLOAD (Var source) maxn sa = (cnt,sc) /\
     abi_decode_dynarray_end_guard (Var source) cnt stride (Var hv) sc = ((),sb)` by
    (qpat_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _` mp_tac >>
     simp[abi_decode_dynarray_memory_prefix_trace, abi_decode_dynarray_memory_end_guard_eq,
          abiDecoderRangeTheory.compile_abi_dec_addr_zero] >> strip_tac >> gvs[] >> metis_tac[]) >>
  qpat_x_assum `addr = Var source` SUBST_ALL_TAC >>
  `not_fresh_at sa hv` by simp[] >>
  mp_tac (Q.INST [`a` |-> `B+p`, `k` |-> `L-p`, `c` |-> `n:num`,
    `src` |-> `source`, `sb` |-> `sc`, `D` |-> `D`, `fn` |-> `func`]
    allocated_bytes_absolute_count) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`cv`,`count_raw`,`Gc`,`tc`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `cnt = Var cv` SUBST_ALL_TAC >>
  qpat_x_assum `abi_decode_dynarray_end_guard _ _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [abi_decode_dynarray_end_guard_def, abi_decode_dynarray_end_def, comp_bind_def] >>
  Cases_on `emit_op MUL [Var cv;Lit (n2w stride)] sc` >>
  rename1 `emit_op MUL [Var cv;Lit (n2w stride)] sc = (payload,c1)` >>
  Cases_on `emit_op ADD [payload;Lit 32w] c1` >>
  rename1 `emit_op ADD [payload;Lit 32w] c1 = (off,c2)` >>
  Cases_on `emit_op ADD [Var source;off] c2` >>
  rename1 `emit_op ADD [Var source;off] c2 = (endp,c3)` >>
  asm_simp_tac (srw_ss()) [LET_THM, pairTheory.UNCURRY_DEF] >>
  disch_then assume_tac >>
  qabbrev_tac `r = count_raw with vs_inst_idx := LENGTH sc.cs_current_insts` >>
  `r = (s with vs_vars := r.vs_vars) with vs_inst_idx := LENGTH sc.cs_current_insts` by
    (simp[Abbr `r`] >>
     qpat_assum `count_raw = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  `r.vs_inst_idx = LENGTH sc.cs_current_insts /\ fresh_vars_wrt sc r /\
   eval_operand (Var cv) r = SOME (n2w n) /\ count_raw = r with vs_inst_idx := s.vs_inst_idx` by
    (simp[Abbr `r`, fresh_vars_wrt_def, instIdxIndepTheory.eval_op_inst_idx] >>
     qpat_assum `count_raw = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     simp[venom_state_fupdfupds, combinTheory.o_DEF, venom_state_component_equality] >> fs[fresh_vars_wrt_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sc x /\ lookup_var x r = lookup_var x s /\
    FLOOKUP Gc x = FLOOKUP G x /\ op_taint tc (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then strip_assume_tac) >>
     simp[Abbr `r`, lookup_var_def] >> fs[lookup_var_def] >>
     metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by
    (qpat_assum `r = _ with vs_inst_idx := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  mp_tac (Q.INST [`D` |-> `D`, `fn` |-> `func`, `s` |-> `r`, `G` |-> `Gc`, `tn` |-> `tc`,
    `sm` |-> `c1`, `se` |-> `c2`] allocated_dynarray_size) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`t0`,`Gd`,`td`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `t = t0 with vs_inst_idx := LENGTH c2.cs_current_insts` >>
  `t = (s with vs_vars := t.vs_vars) with vs_inst_idx := LENGTH c2.cs_current_insts` by
    (simp[Abbr `t`] >>
     map_every (fn pat => qpat_assum pat (fn th => once_rewrite_tac [th]))
       [`t0 = r with vs_vars := _`, `r = _ with vs_inst_idx := _`] >>
     simp[venom_state_fupdfupds, combinTheory.o_DEF]) >>
  `t.vs_inst_idx = LENGTH c2.cs_current_insts /\ fresh_vars_wrt c2 t /\
   eval_operand off t = SOME (n2w (n*stride+32)) /\ t0 = t with vs_inst_idx := r.vs_inst_idx` by
    (simp[Abbr `t`, fresh_vars_wrt_def, instIdxIndepTheory.eval_op_inst_idx] >>
     qpat_assum `t0 = r with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     simp[venom_state_fupdfupds, combinTheory.o_DEF, venom_state_component_equality] >> fs[fresh_vars_wrt_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at c2 x /\ lookup_var x t = lookup_var x s /\
    FLOOKUP Gd x = FLOOKUP G x /\ op_taint td (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at sc x ==> _` (drule_then strip_assume_tac) >>
     simp[Abbr `t`, lookup_var_def] >> fs[lookup_var_def] >>
     metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `eval_operand (Var source) t = SOME (n2w (B+p)) /\ op_taint td (Var source) = {} /\
   not_fresh_at c2 source /\ FLOOKUP Gd source = SOME (b,sz)` by
    (qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at c2 x /\ _`
       (qspec_then `source` mp_tac) >> fs[eval_operand_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (qpat_assum `t = _ with vs_inst_idx := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  qpat_assum `emit_op ADD [Var source;off] c2 = _` (mp_then Any mp_tac allocated_bytes_add) >>
  disch_then drule_all >>
  disch_then (qspecl_then [`func`,`PG`,`D`]
    (qx_choosel_then [`ev`,`e`,`Ge`,`te`] (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `endp = Var ev` SUBST_ALL_TAC >>
  `eval_operand (Var hv) e = SOME (n2w (B+L)) /\
   abi_decode_end_operand Ge te (Var ev) (Var hv)` by
    (qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at c2 x /\ _`
       (qspec_then `hv` mp_tac) >>
     qpat_assum `!x. not_fresh_at c2 x ==> _` (qspec_then `hv` mp_tac) >>
     fs[abi_decode_end_operand_def, op_prov_def, eval_operand_def]) >>
  `eval_operand (Var ev) e = SOME (n2w (B+p+32+n*stride)) /\
   FLOOKUP Ge ev = SOME (b,sz)` by simp[word_add_n2w, AC ADD_COMM ADD_ASSOC] >>
  `b <= w2n (n2w (B+p+32+n*stride):bytes32) /\
   w2n (n2w (B+p+32+n*stride):bytes32) <= w2n (n2w (B+L):bytes32) /\
   w2n (n2w (B+L):bytes32) <= b+sz` by
    (`B+p+32+n*stride < dimword (:256)` by decide_tac >> simp[w2n_n2w,LESS_MOD] >> decide_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp e` by
    (qpat_assum `e = _ with vs_inst_idx := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp t` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  qpat_assum `abi_decode_le_guard (Var ev) _ _ = _`
    (mp_then Any mp_tac allocated_bytes_guard) >>
  disch_then (mp_tac o Q.INST [`q` |-> `n2w(B+p+32+n*stride):bytes32`]) >>
  disch_then drule_all >>
  disch_then (qspecl_then [`func`,`PG`,`D`]
    (qx_choosel_then [`v`,`H`,`th`] (map_every assume_tac o CONJUNCTS))) >>
  `inst_extends sa c2 /\ EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa c2) /\
   run_inst_seq (emitted_insts sa c2) s = OK (t with vs_inst_idx := s.vs_inst_idx) /\
   run_inst_seq_mem_ok (emitted_insts sa c2) s /\
   inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa c2) s Gd td` by
    (irule allocated_bytes_prefix_append >> simp[] >> qexistsl_tac [`Gc`,`sc`,`r`,`tc`] >> simp[]) >>
  `inst_extends sa c3 /\ EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa c3) /\
   run_inst_seq (emitted_insts sa c3) s = OK (e with vs_inst_idx := s.vs_inst_idx) /\
   run_inst_seq_mem_ok (emitted_insts sa c3) s /\
   inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa c3) s Ge te` by
    (irule allocated_bytes_prefix_append >> simp[] >> qexistsl_tac [`Gd`,`c2`,`t`,`td`] >> simp[]) >>
  `inst_extends sa sb /\ EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
   run_inst_seq (emitted_insts sa sb) s = OK (v with vs_inst_idx := s.vs_inst_idx) /\
   run_inst_seq_mem_ok (emitted_insts sa sb) s /\
   inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s H th` by
    (irule allocated_bytes_prefix_append >> simp[] >> qexistsl_tac [`Ge`,`c3`,`e`,`te`] >> simp[]) >>
  qabbrev_tac `u = v with vs_inst_idx := s.vs_inst_idx` >>
  `u = s with vs_vars := u.vs_vars` by
    (simp_tac bool_ss [Abbr `u`] >>
     map_every (fn pat => qpat_assum pat (fn th => once_rewrite_tac [th]))
       [`v = _ with vs_inst_idx := _`, `e = _ with vs_inst_idx := _`, `t = _ with vs_inst_idx := _`] >>
     simp[venom_state_fupdfupds, combinTheory.o_DEF, venom_state_component_equality]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at c2 x /\ _`
       (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at c2 x ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `!x. not_fresh_at c3 x ==> _` (drule_then strip_assume_tac) >>
     fs[Abbr `u`, lookup_var_def]) >>
  `th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\ th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm` by simp[] >>
  `abi_decode_ptr_window H th u source (n2w (B+p)) (L-p)` by
    (irule abi_decode_ptr_window_frame >> simp[] >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `source` strip_assume_tac) >> metis_tac[]) >>
  `not_fresh_at sb source` by
    (irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[] >> imp_res_tac emitted_insts_emit_op >> decide_tac) >>
  qexistsl_tac [`u`,`H`,`th`] >> simp[Abbr `u`]
QED

Theorem abi_decode_dynarray_absolute_prefix_run_mode:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride sa = (addr,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ~s.vs_halted /\ allocas_from lo s /\
  not_fresh_at sa source /\ (!x. hi = Var x ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  n = w2n (mload (B+p) s) /\ n <= maxn /\ maxn < dimword (:256) /\
  p+32+n*stride <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?u G' tn'.
    run_inst_seq (emitted_insts sa sb) s = OK u /\
    addr = Var source /\ not_fresh_at sb source /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    u = s with vs_vars := u.vs_vars /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\ allocas_from lo u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?hv. hi = Var hv` by
    (Cases_on `hi` >> simp[] >> qpat_assum `?base sz. FLOOKUP G source = _ /\ _` strip_assume_tac >>
     qpat_assum `abi_decode_end_operand G tn _ _`
       (mp_tac o REWRITE_RULE [abi_decode_end_operand_def, op_prov_def]) >> simp[]) >>
  qpat_x_assum `hi = Var hv` SUBST_ALL_TAC >>
  drule abi_decode_dynarray_memory_prefix_shape >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule allocated_dynarray_prefix_opcodes >>
  simp_tac bool_ss [EVERY_CONJ] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `pruned = abi_decoder_prune_vars sa.cs_next_var s` >>
  `abi_decoder_operand_live sa.cs_next_var (Var source) /\
   abi_decoder_operand_live sa.cs_next_var (Var hv)` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def] >>
  `abi_decode_ptr_window G tn pruned source (n2w (B+p)) (L-p) /\
   eval_operand (Var hv) pruned = SOME (n2w (B+L))` by
    simp[Abbr `pruned`, abi_decode_ptr_window_prune, abi_decoder_prune_eval] >>
  `pruned.vs_inst_idx = LENGTH sa.cs_current_insts /\ pruned.vs_current_bb = sa.cs_current_bb /\
   B+L <= pruned.vs_alloca_next /\
   mload (B+p) pruned = mload (B+p) s /\ fresh_vars_wrt sa pruned /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp pruned)` by
    (simp[Abbr `pruned`, abi_decoder_prune_fresh, abi_decoder_prune_load] >>
     simp[abi_decoder_prune_vars_def, allocas_below_fmp_def] >>
     fs[allocas_below_fmp_def]) >>
  qabbrev_tac `D0 = <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
  mp_tac (Q.INST [`s` |-> `pruned`, `D` |-> `D0`, `hi` |-> `Var hv`]
    allocated_dynarray_prefix_fresh) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`clean`,`H`,`th`] (map_every assume_tac o CONJUNCTS)) >>
  `abi_decoder_vars_extend s.vs_vars pruned s` by simp[Abbr `pruned`, abi_decoder_prune_extension] >>
  drule_all abi_decoder_sequence_vars_extend >>
  disch_then (qx_choose_then `u` (map_every assume_tac o CONJUNCTS)) >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (irule abi_decode_sequence_mem_reentry_result >> metis_tac[]) >>
  `inst_seq_ptr F D0 0 ctx func PG G tn (emitted_insts sa sb) s H th` by
    (irule abi_decode_ptr_sequence_reentry_result >> simp[EVERY_CONJ] >> metis_tac[]) >>
  `u = s with vs_vars := u.vs_vars` by
    (qpat_assum `abi_decoder_vars_extend _ clean u` (mp_tac o MATCH_MP abi_decoder_vars_extend_restore) >>
     qpat_assum `clean = pruned with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     simp[Abbr `pruned`, abi_decoder_prune_vars_def, venom_state_component_equality]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x clean = _ /\ _`
       (drule_then strip_assume_tac) >>
     `lookup_var x pruned = lookup_var x s` by
       (`abi_decoder_operand_live sa.cs_next_var (Var x)` by
          fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
        drule abi_decoder_prune_eval >>
        disch_then (qspec_then `s` mp_tac) >> simp[Abbr `pruned`, eval_operand_def]) >>
     `FLOOKUP clean.vs_vars x = FLOOKUP s.vs_vars x` by
       metis_tac[lookup_var_def] >>
     simp[lookup_var_def] >>
     qpat_assum `abi_decoder_vars_extend _ clean u` mp_tac >>
     simp_tac (srw_ss()) [abi_decoder_vars_extend_def, abi_decoder_var_map_def,
       SUBMAP_FLOOKUP_EQN, Excl "vsr_complete_mask_equality"] >> strip_tac >>
     Cases_on `FLOOKUP u.vs_vars x`
     >- (Cases_on `FLOOKUP s.vs_vars x` >> simp[] >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
     qpat_assum `FLOOKUP u.vs_vars x = SOME _` (fn at_x =>
       qpat_assum `!x y. FLOOKUP u.vs_vars x = _ ==> _`
         (fn th => assume_tac (MATCH_MP (SPEC_ALL th) at_x))) >>
     Cases_on `FLOOKUP s.vs_vars x` >> gvs[FLOOKUP_FUNION]) >>
  `abi_decode_ptr_window H th u source (n2w (B+p)) (L-p)` by
    (irule abi_decode_ptr_window_frame >> simp[] >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `source` strip_assume_tac) >> metis_tac[]) >>
  `allocas_from lo u` by
    (qpat_assum `u = s with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `allocas_from lo s` mp_tac >> simp[NoAsms, allocas_from_def]) >>
  `inst_seq_ptr F D0 lo ctx func PG G tn (emitted_insts sa sb) s H th` by
    (irule (fragGasCopySeqLiftPropsTheory.inst_seq_ptr_lower_bound_transport
       |> Q.INST [`lo0` |-> `0`]) >> simp[EVERY_CONJ]) >>
  `inst_seq_ptr retaint D0 lo ctx func PG G tn (emitted_insts sa sb) s H th` by
    simp[inst_seq_ptr_non_alloca] >>
  `!explicit. gas_origin_ptr_path retaint (D0,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),H,th)` by
    (gen_tac >> irule fragGasOriginPtrLoopTheory.emitted_origin_ptr_path >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `sa` >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     simp[EVERY_CONJ] >> rpt strip_tac >>
     `i.inst_opcode <> DALLOCA` suffices_by simp[] >>
     qpat_assum `EVERY (\i. i.inst_opcode <> DALLOCA) _` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  qexistsl_tac [`u`,`H`,`th`] >> asm_simp_tac bool_ss [] >>
  qunabbrev_tac `D0` >> metis_tac[gas_origin_ptr_path_from_no_dead]
QED

Theorem abi_decode_dynarray_absolute_prefix_run:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride sa = (addr,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ~s.vs_halted /\ allocas_from lo s /\
  not_fresh_at sa source /\ (!x. hi = Var x ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  n = w2n (mload (B+p) s) /\ n <= maxn /\ maxn < dimword (:256) /\
  p+32+n*stride <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?u G' tn'.
    run_inst_seq (emitted_insts sa sb) s = OK u /\
    addr = Var source /\ not_fresh_at sb source /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    u = s with vs_vars := u.vs_vars /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\ allocas_from lo u
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_dynarray_absolute_prefix_run_mode)
QED

Theorem abi_decode_dynarray_absolute_prefix_success_mode:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride sa = (addr,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK u /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ~s.vs_halted /\ allocas_from lo s /\
  not_fresh_at sa source /\ (!x. hi = Var x ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  n = w2n (mload (B+p) s) /\ n <= maxn /\ maxn < dimword (:256) /\
  p+32+n*stride <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?G' tn'.
    addr = Var source /\ not_fresh_at sb source /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    u = s with vs_vars := u.vs_vars /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\ allocas_from lo u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_dynarray_absolute_prefix_run_mode >>
  disch_then (qspecl_then [`retaint`, `PG`] (qx_choosel_then [`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS))) >>
  `t = u` by metis_tac[exec_result_11] >>
  qpat_x_assum `t = u` SUBST_ALL_TAC >>
  qexistsl_tac [`Gf`,`tnf`] >> simp[]
QED

Theorem abi_decode_dynarray_absolute_prefix_success:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride sa = (addr,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK u /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ~s.vs_halted /\ allocas_from lo s /\
  not_fresh_at sa source /\ (!x. hi = Var x ==> not_fresh_at sa x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  n = w2n (mload (B+p) s) /\ n <= maxn /\ maxn < dimword (:256) /\
  p+32+n*stride <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?G' tn'.
    addr = Var source /\ not_fresh_at sb source /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    u = s with vs_vars := u.vs_vars /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\ allocas_from lo u
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_dynarray_absolute_prefix_success_mode)
QED
