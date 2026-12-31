(* Paired memory and pointer certificates for successful primitive decoding. *)
Theory abiDecodePtrWordJoint
Ancestors
  abiEncoder abiDecoderClampedWord calldataClampPtr calldataWordLeaf entryHaltMem
  instSeqComposePtr decoderGhostFramePtr freshWrites fragGasCopyLoop fragGasCopySeqLiftProps
  bodyPtrBytestringBuiltinsUintGhost stmtReasonMemory fragExecPtr
  logAbiPrefixPtr assignTuplePtrLocalBytesCopy bodyPtrPrecompileBuiltinsRecoveryInput
  abiDecodePtrMemberFrame allocaFootprint abiDecoderReentry
  fragExec fragExecMem instIdxIndep exprLoweringProps emitHelperProps compileEnv
  venomInst venomState venomExecSemantics words list rich_list loweringStateRelDefs
  decoderSetupStepPtr reasonCopySourcePtr typedCopyPtr wordLoadStorePtr
  fragGasSeqPtr logInstSeqPtr ptrDiscipline bodyPtrDefs ghostPcTransportPtr
  finite_map string pred_set context venomInstProofs unitTransformDefs
  ptrSafeRun contextCodegenRel codegenRel memSafeRun arithmetic

Theorem allocated_word_decode_phases:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) hi
    (DecPrimWord clamp) sa = ((),sb) ==>
  ?value c2 c3.
    emit_op MLOAD [Var src] sa = (Var value,c2) /\
    compile_abi_clamp_basetype (Var value) clamp c2 = ((),c3) /\
    emit_void MSTORE [Var dst;Var value] c3 = ((),sb) /\
    cs_extends sa c2 /\
    cs_extends c2 c3 /\ cs_extends c3 sb /\
    sa.cs_next_var <= c2.cs_next_var /\
    c2.cs_next_var <= c3.cs_next_var /\
    not_fresh_at c2 value /\
    emitted_insts sa sb = emitted_insts sa c2 ++
      emitted_insts c2 c3 ++ emitted_insts c3 sb
Proof
  strip_tac >>
  Cases_on `emit_op MLOAD [Var src] sa` >>
  rename1 `emit_op MLOAD [Var src] sa = (value,c2)` >>
  Cases_on `compile_abi_clamp_basetype value clamp c2` >>
  rename1 `compile_abi_clamp_basetype value clamp c2 = (u,c3)` >>
  Cases_on `u` >>
  `emit_void MSTORE [Var dst;value] c3 = ((),sb)` by
    (qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
     simp[Once compile_abi_decode_to_buf_def, compile_abi_dec_addr_def,
          compile_abi_decode_static_def, comp_bind_def, comp_ignore_bind_def, comp_return_def]) >>
  qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  `cs_extends sa c2` by
    metis_tac[exprSimAccountsTheory.emit_op_extends_next_var] >>
  drule calldata_clamp_instructions >> strip_tac >>
  drule emit_void_extends >> strip_tac >>
  `cs_extends c2 c3 /\ cs_extends c3 sb` by
    (conj_tac >> irule cs_extends_same_block >>
     fs[same_blocks_def, IS_PREFIX_APPEND]) >>
  `c2.cs_next_var <= c3.cs_next_var` by
    (qpat_assum `compile_abi_clamp_basetype _ _ _ = _`
       (mp_then Any (qspecl_then [`{}`,`UNIV`] mp_tac) abi_decode_clamp_scalar) >>
     simp[]) >>
  `emitted_insts sa sb = emitted_insts sa c2 ++
      emitted_insts c2 c3 ++ emitted_insts c3 sb` by
    (`emitted_insts c2 sb = emitted_insts c2 c3 ++ emitted_insts c3 sb` by
       (irule emitted_insts_append >> simp[]) >>
     `emitted_insts sa sb = emitted_insts sa c2 ++ emitted_insts c2 sb` by
       (irule emitted_insts_append >> simp[APPEND_ASSOC]) >> simp[]) >>
  gvs[not_fresh_at_def]
QED

Theorem allocated_word_load[local]:
  emit_op MLOAD [Var src] sa = (Var value,c2) /\
  abi_decode_ptr_window G tn s src a n /\
  32 <= n /\ w2n a+n <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?r G2 tn2.
    run_inst_seq (emitted_insts sa c2) s = OK r /\
    run_inst_seq_mem_ok (emitted_insts sa c2) s /\
    (!D. inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa c2) s G2 tn2) /\
    r.vs_inst_idx = s.vs_inst_idx /\ r.vs_halted = s.vs_halted /\
    r.vs_current_bb = s.vs_current_bb /\ c2.cs_current_bb = sa.cs_current_bb /\
    LENGTH c2.cs_current_insts = s.vs_inst_idx + LENGTH (emitted_insts sa c2) /\
    r.vs_memory = s.vs_memory /\ r.vs_allocas = s.vs_allocas /\
    r.vs_alloca_next = s.vs_alloca_next /\
    lookup_var value r = SOME (mload (w2n a) s) /\
    op_taint tn2 (Var value) = {} /\ op_prov G2 (Var value) = NONE /\
    tn2.t_mem = tn.t_mem /\ tn2.t_stor = tn.t_stor /\
    tn2.t_trans = tn.t_trans /\ tn2.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
      FLOOKUP G2 x = FLOOKUP G x /\ op_taint tn2 (Var x) = op_taint tn (Var x)) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp r)
Proof
  strip_tac >> fs[abi_decode_ptr_window_def] >>
  `ptr_covers G tn src s 32 /\
   (!i. w2n a <= i /\ i < w2n a+32 ==> i NOTIN tn.t_mem)` by
    (conj_tac >- metis_tac[ptr_covers_mono] >>
     rpt strip_tac >> qpat_assum `!i. _ ==> i NOTIN tn.t_mem` (qspec_then `i` mp_tac) >>
     impl_tac >- decide_tac >> simp[]) >>
  drule_all (Q.INST [`D` |-> `<|d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {}|>`] logInstSeqPtrTheory.emit_mload_clean_seq_ptr) >>
  disch_then (qspecl_then [`fn`, `PG`]
    (qx_choosel_then [`G2`, `tn2`, `r`] strip_assume_tac)) >>
  drule emit_op_same_blocks >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  qabbrev_tac `i = mk_inst sa.cs_next_id MLOAD [Var src] [value]` >>
  `step_inst_base i s = OK (update_var value (mload (w2n a) s) s)` by
    simp[Abbr `i`, mk_inst_def, step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def] >>
  `emitted_insts sa c2 = [i]` by fs[Abbr `i`] >>
  `r = update_var value (mload (w2n a) s) s` by
    (qpat_assum `step_inst_base i s = _` (fn step =>
       qpat_assum `emitted_insts sa c2 = [i]` (fn code =>
         qpat_assum `run_inst_seq (emitted_insts sa c2) s = OK r`
           (mp_tac o REWRITE_RULE [code, run_inst_seq_def, step]))) >>
     simp[]) >>
  `!D. inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa c2) s G2 tn2` by
    (gen_tac >> irule instSeqPtrLoTheory.inst_seq_ptr_zero_to_lo >>
     simp[allocas_from_def, IgnAsm `emitted_insts sa c2 = _`] >>
     qexists_tac `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
     asm_rewrite_tac [] >> simp[]) >>
  `tn2.t_imm = tn.t_imm` by
    (qpat_assum `step_inst_base i s = _` (fn step =>
       qpat_assum `emitted_insts sa c2 = [i]` (fn code =>
         qpat_assum `inst_seq_ptr F _ 0 _ _ _ _ _ _ _ _ _`
           (mp_tac o REWRITE_RULE [code, inst_seq_ptr_def, step]))) >>
     simp[Abbr `i`, mk_inst_def, step_taint_def, imm_taint_def,
          adopt_reset_def, update_var_def]) >>
  `c2.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  `run_inst_seq_mem_ok (emitted_insts sa c2) s` by
    (qpat_assum `step_inst_base i s = _` (fn step =>
       qpat_assum `emitted_insts sa c2 = [i]` (fn code =>
         REWRITE_TAC [code, run_inst_seq_mem_ok_def, step])) >>
     simp[Abbr `i`, mk_inst_def, inst_mem_below_frontier_def,
          source_memory_read_ranges_def, source_memory_write_ranges_def,
          inst_dload_in_section_other, eval_operand_def] >> decide_tac) >>
  qexistsl_tac [`r`,`G2`,`tn2`] >>
  asm_rewrite_tac [] >>
  fs[update_var_def, allocas_below_fmp_def] >>
  strip_tac >>
  qpat_assum `ctx_has_dalloca ctx ==> _` (mp_tac o UNDISCH) >> simp[]
QED

Theorem allocated_word_clamp_cut[local]:
  compile_abi_clamp_basetype (Var value) clamp c2 = ((),c3) /\
  lookup_var value r = SOME w /\ op_taint tn2 (Var value) = {} /\
  op_prov G2 (Var value) = NONE /\ not_fresh_at c2 value /\
  run_inst_seq (emitted_insts c2 c3) r = OK u /\
  fn_has_code c2 c3 fn /\ fn_inst_ids_distinct fn /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp r) /\ ~r.vs_halted /\ r.vs_current_bb = c2.cs_current_bb ==>
  ?G3 tn3.
    (!D. inst_seq_ptr F D 0 ctx fn PG G2 tn2 (emitted_insts c2 c3)
      (r with vs_inst_idx := LENGTH c2.cs_current_insts) G3 tn3) /\
    run_inst_seq_mem_ok (emitted_insts c2 c3) r /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
                i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts c2 c3) /\
    c3.cs_current_bb = c2.cs_current_bb /\
    LENGTH c3.cs_current_insts = LENGTH c2.cs_current_insts + LENGTH (emitted_insts c2 c3) /\
    u.vs_allocas = r.vs_allocas /\ u.vs_alloca_next = r.vs_alloca_next /\
    u.vs_memory = r.vs_memory /\ u.vs_current_bb = r.vs_current_bb /\ ~u.vs_halted /\
    (!x z. not_fresh_at c2 x /\ lookup_var x r = SOME z ==> lookup_var x u = SOME z) /\
    (!x. not_fresh_at c2 x ==>
      FLOOKUP G3 x = FLOOKUP G2 x /\ op_taint tn3 (Var x) = op_taint tn2 (Var x)) /\
    tn3.t_mem = tn2.t_mem /\ tn3.t_stor = tn2.t_stor /\
    tn3.t_trans = tn2.t_trans /\ tn3.t_imm = tn2.t_imm /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp u)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
              i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts c2 c3) /\
   c3.cs_current_bb = c2.cs_current_bb /\
   LENGTH c3.cs_current_insts = LENGTH c2.cs_current_insts + LENGTH (emitted_insts c2 c3)` by
    (drule calldata_clamp_instructions >> rpt strip_tac >>
     gvs[mk_inst_def, is_terminator_def] >> Cases_on `signed` >> gvs[mk_inst_def, is_terminator_def]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 c3)` by fs[EVERY_MEM] >>
  qabbrev_tac `r' = r with vs_inst_idx := LENGTH c2.cs_current_insts` >>
  `run_inst_seq (emitted_insts c2 c3) r' =
    OK (u with vs_inst_idx := LENGTH c2.cs_current_insts)` by
    simp[Abbr `r'`, run_inst_seq_inst_idx, exec_result_map_def] >>
  `eval_operand (Var value) r' = SOME w /\ allocas_from 0 r' /\
   ~r'.vs_halted /\ r'.vs_current_bb = c2.cs_current_bb /\
   r'.vs_inst_idx = LENGTH c2.cs_current_insts` by
    gvs[Abbr `r'`, allocas_from_def, eval_operand_def, lookup_var_def] >>
  `!x. Var value = Var x ==> not_fresh_at c2 x` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r'` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp r` mp_tac >>
     simp[Abbr `r'`, allocas_below_fmp_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (strip_tac >>
     irule fragGasSeqPtrContextTheory.run_inst_seq_allocas_below_fmp >>
     qexistsl [`emitted_insts c2 c3`, `r`] >> simp[] >>
     drule calldata_clamp_instructions >> rpt strip_tac >>
     gvs[mk_inst_def, is_alloca_op_def, is_terminator_def] >>
     Cases_on `signed` >> gvs[mk_inst_def, is_alloca_op_def, is_terminator_def]) >>
  drule_all calldata_clamp_overwrite_prefix_uniform_origin_joint >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl [`G'`,`tn'`] >>
  gvs[Abbr `r'`] >>
  conj_tac >- (irule compile_abi_clamp_basetype_mem_ok >> goal_assum (drule_at Any)) >>
  rpt strip_tac >>
  qpat_x_assum `!a v. _ ==> eval_operand a u = SOME v`
    (qspecl_then [`Var x`,`z`] mp_tac) >>
  gvs[eval_operand_def, lookup_var_def]
QED

Theorem allocated_word_store_cut[local]:
  emit_void MSTORE [Var dst;Var value] c3 = ((),sb) /\
  lookup_var dst u = SOME dw /\ lookup_var value u = SOME w /\
  ptr_covers G3 tn3 dst u 32 /\ op_taint tn3 (Var value) = {} /\
  w2n dw + 32 <= u.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  run_inst_seq (emitted_insts c3 sb) u = OK v ==>
  v = mstore (w2n dw) w u /\
  run_inst_seq_mem_ok (emitted_insts c3 sb) u /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
              i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts c3 sb) /\
  !D. inst_seq_ptr F D 0 ctx fn PG G3 tn3 (emitted_insts c3 sb)
    (u with vs_inst_idx := LENGTH c3.cs_current_insts) G3
    (tn3 with t_mem := tn3.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32})
Proof
  strip_tac >>
  `eval_operand (Var dst) u = SOME dw /\ eval_operand (Var value) u = SOME w` by
    simp[eval_operand_def] >>
  conj_tac >-
    (drule emitted_insts_emit_void >> strip_tac >>
     gvs[run_inst_seq_def, AllCaseEqs(), step_mstore_eq]) >>
  conj_tac >-
    (irule emit_mstore_mem_ok >>
     goal_assum (drule_at (Pat `emit_void _ _ _ = _`)) >> qexists `dw` >> simp[]) >>
  drule emitted_insts_emit_void >> strip_tac >>
  conj_tac >- simp[mk_inst_def, is_terminator_def] >>
  gen_tac >> qabbrev_tac `u' = u with vs_inst_idx := LENGTH c3.cs_current_insts` >>
  qabbrev_tac `i = mk_inst c3.cs_next_id MSTORE [Var dst;Var value] []` >>
  `lookup_var dst u' = SOME dw /\ eval_operand (Var value) u' = SOME w /\
   ptr_covers G3 tn3 dst u' 32` by
    gvs[Abbr `u'`, eval_operand_def, lookup_var_def] >>
  `step_inst_base i u' = OK (mstore (w2n dw) w u')` by
    simp[Abbr `i`, step_mstore_eq, eval_operand_def] >>
  `step_prov PG G3 i (mstore (w2n dw) w u') = G3` by
    metis_tac[Abbr `i`, cj 1 mstore_ghost_frame] >>
  `step_taint i u' (mstore (w2n dw) w u') tn3 =
     tn3 with t_mem := tn3.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32}` by
    (simp[Abbr `i`] >> irule clean_mstore_taint_state >> simp[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u'` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp u` mp_tac >>
     simp[Abbr `u'`, allocas_below_fmp_def]) >>
  gvs[Abbr `i`, inst_seq_ptr_def] >>
  irule ptr_inst_ok_mstore >> simp[]
QED

Theorem abi_decode_allocated_word_success_joint_mode:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) hi
    (DecPrimWord clamp) sa = ((),sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  abi_decode_ptr_window G tn s src a n /\
  32 <= n /\ w2n a+n <= s.vs_alloca_next /\
  lookup_var dst s = SOME dw /\ ptr_covers G tn dst s 32 /\
  w2n dw+32 <= s.vs_alloca_next /\ not_fresh_at sa dst /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ fn_has_code sa sb fn /\
  fn_inst_ids_distinct fn /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?H tf.
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
       (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,tf)) /\
    tf.t_mem = tn.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32} /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP H x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  strip_tac >> drule allocated_word_decode_phases >> strip_tac >>
  drule_all allocated_word_load >>
  disch_then (qspecl_then [`fn`,`PG`] strip_assume_tac) >>
  qabbrev_tac `pre = emitted_insts sa c2` >>
  qabbrev_tac `cl = emitted_insts c2 c3` >>
  qabbrev_tac `post = emitted_insts c3 sb` >>
  `emitted_insts sa sb = pre ++ (cl ++ post)` by simp[Abbr `pre`,Abbr `cl`,Abbr `post`,APPEND_ASSOC] >>
  `run_inst_seq (cl ++ post) r = OK t` by
    ((qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK t` mp_tac >>
     simp[] >> drule run_inst_seq_append >> simp[] >> (metis_tac[run_inst_seq_append]))) >>
  drule instSeqComposePtrTheory.run_inst_seq_append_ok_split >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  `fn_has_code c2 c3 fn` by
    (irule fn_has_code_mid >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`sb`,`sa`] >> simp[] >> metis_tac[cs_extends_trans]) >>
  `run_inst_seq (emitted_insts c2 c3) r = OK u` by
    (qpat_x_assum `run_inst_seq cl r = OK u` mp_tac >> simp[Abbr `cl`]) >>
  `~r.vs_halted /\ r.vs_current_bb = c2.cs_current_bb` by simp[] >>
  drule_all allocated_word_clamp_cut >> disch_then (qspec_then `PG` strip_assume_tac) >>
  `!x. not_fresh_at sa x ==> not_fresh_at c2 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono, LESS_EQ_TRANS] >>
  `lookup_var dst u = SOME dw /\ lookup_var value u = SOME (mload (w2n a) s)` by
    (conj_tac >> first_x_assum irule >> metis_tac[]) >>
  `ptr_covers G3 tn3 dst u 32` by
    (irule ptr_covers_frame >> qexistsl [`G`,`s`,`tn`] >> simp[] >> metis_tac[]) >>
  `op_taint tn3 (Var value) = {}` by
    (qpat_assum `!x. not_fresh_at c2 x ==> _` (qspec_then `value` mp_tac) >> simp[]) >>
  `w2n dw + 32 <= u.vs_alloca_next` by simp[] >>
  unabbrev_all_tac >>
  drule_all allocated_word_store_cut >> disch_then (qspecl_then [`fn`,`PG`] strip_assume_tac) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
                i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS)
     (emitted_insts sa c2)` by
     (qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     simp[mk_inst_def, is_terminator_def]) >>
  qabbrev_tac `pre = emitted_insts sa c2` >>
  qabbrev_tac `cl = emitted_insts c2 c3` >>
  qabbrev_tac `post = emitted_insts c3 sb` >>
  qabbrev_tac `tf = tn3 with t_mem := tn3.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32}` >>
  `run_inst_seq_mem_ok (cl ++ post) r` by
    (irule bodyLiteralBufferMemoryTheory.run_inst_seq_mem_ok_append_run >>
     conj_tac >- first_assum ACCEPT_TAC >> qexists `u` >> simp[]) >>
  `run_inst_seq_mem_ok (pre ++ (cl ++ post)) s` by
    (irule bodyLiteralBufferMemoryTheory.run_inst_seq_mem_ok_append_run >>
     conj_tac >- first_assum ACCEPT_TAC >> qexists `r` >> simp[]) >>
  `!D. inst_seq_ptr F D 0 ctx fn PG G2 tn2 (cl ++ post)
         (r with vs_inst_idx := LENGTH c2.cs_current_insts) G3 tf` by
    ((`EVERY (\i. ~is_terminator i.inst_opcode) cl` by fs[EVERY_MEM] >>
     gen_tac >> irule inst_seq_ptr_append_run >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`G3`,`u with vs_inst_idx := LENGTH c2.cs_current_insts`,`tn3`] >>
     simp[run_inst_seq_inst_idx, exec_result_map_def] >> (gvs[EVERY_MEM, run_inst_seq_inst_idx, exec_result_map_def, inst_seq_ptr_append_run]))) >>
  `!D. inst_seq_ptr F D 0 ctx fn PG G tn (pre ++ (cl ++ post)) s G3 tf` by
    ((`EVERY (\i. ~is_terminator i.inst_opcode) pre` by fs[EVERY_MEM] >>
     gen_tac >> irule inst_seq_ptr_append_run >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`G2`,`r`,`tn2`] >> simp[] >> (gvs[EVERY_MEM, inst_seq_ptr_append_run]))) >>
  qexistsl [`G3`,`tf`] >>
  reverse conj_tac >-
    (simp[Abbr `tf`, op_taint_def] >> rpt strip_tac >>
     rpt (first_x_assum drule >> strip_tac) >> fs[op_taint_def]) >>
  `sb.cs_current_bb = sa.cs_current_bb /\
   sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb` by
    (drule emitted_insts_emit_void >> strip_tac >>
     drule emit_void_same_blocks >> strip_tac >>
     drule calldata_clamp_instructions >> strip_tac >>
     qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     fs[same_blocks_def, Abbr `pre`, Abbr `cl`, Abbr `post`, APPEND_ASSOC]) >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (fs[fn_has_code_def, IS_PREFIX_APPEND, APPEND_ASSOC] >>
     qexists `l` >> pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> REFL_TAC) >>
  `LENGTH sb.cs_current_insts = s.vs_inst_idx + LENGTH (emitted_insts sa sb)` by simp[] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
               i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts sa sb)` by simp[] >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (pre ++ (cl ++ post))` by
    (simp[EVERY_APPEND] >> conj_tac >-
        (qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
        simp[Abbr `pre`, mk_inst_def]) >>
     conj_tac >-
       (simp[Abbr `cl`] >> drule calldata_clamp_instructions >> rpt strip_tac >>
        gvs[mk_inst_def] >> Cases_on `signed` >> gvs[]) >>
     drule emitted_insts_emit_void >> strip_tac >> simp[Abbr `post`, mk_inst_def]) >>
  `(ctx_has_dalloca ctx ==>
    !px i sx u'. pre ++ (cl ++ post) = px ++ i::sx /\
      run_inst_seq px s = OK u' ==> dalloca_no_wrap i u' /\
      (LENGTH u'.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u'))` by
    (strip_tac >> rpt gen_tac >>
     disch_then (CONJUNCTS_THEN2
       (fn eq => qpat_assum `EVERY (\i. i.inst_opcode <> DALLOCA) _`
         (mp_tac o ONCE_REWRITE_RULE [eq])) kall_tac) >>
     simp[EVERY_APPEND, dalloca_no_wrap_non_dalloca]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (pre ++ (cl ++ post))` by
    (simp[] >> fs[EVERY_MEM]) >>
  `!D. inst_seq_ptr retaint D 0 ctx fn PG G tn (pre ++ (cl ++ post)) s G3 tf` by
    simp[inst_seq_ptr_non_alloca] >>
  rpt gen_tac >>
  qpat_assum `LENGTH sb.cs_current_insts = _` (once_rewrite_tac o single) >>
  irule (cj 1 run_inst_seq_origin_ptr_lift) >> gvs[] >> first_assum ACCEPT_TAC
QED

Theorem abi_decode_allocated_word_success_joint:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) hi
    (DecPrimWord clamp) sa = ((),sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  abi_decode_ptr_window G tn s src a n /\
  32 <= n /\ w2n a+n <= s.vs_alloca_next /\
  lookup_var dst s = SOME dw /\ ptr_covers G tn dst s 32 /\
  w2n dw+32 <= s.vs_alloca_next /\ not_fresh_at sa dst /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ fn_has_code sa sb fn /\
  fn_inst_ids_distinct fn /\ ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?H tf.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
       (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,tf)) /\
    tf.t_mem = tn.t_mem DIFF {i | w2n dw <= i /\ i < w2n dw + 32} /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP H x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_allocated_word_success_joint_mode)
QED
