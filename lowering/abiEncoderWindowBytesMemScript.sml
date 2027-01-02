(* Memory checks for the exact straight-line bytes encoder trace. *)
Theory abiEncoderWindowBytesMem
Ancestors
  fragGasSeqPtr memSafeRun ptrDiscipline unitTransformDefs abiBytestringCode
  abiEncoderWindowBytes abiEncoderWindowLeaves windowSequenceMem allocaFootprint
  abiEncoderBytesCode abiEncoderWindowSequence fragExecMem instMemFrontier
  abiEncoderRounding abiEncoderMemory emitHelperProps exprLoweringProps
  compileEnv loweringStateRelDefs emitHelper freshWrites venomState venomExecSemantics venomInst
  words list rich_list arithmetic

Theorem window_seq_mem_checks_chain[local]:
  window_seq st mid s t /\ window_seq mid fin t u /\
  run_inst_seq_mem_ok (emitted_insts st mid) s /\
  run_inst_seq_mem_ok (emitted_insts mid fin) t ==>
  run_inst_seq_mem_ok (emitted_insts st fin) s
Proof
  simp_tac bool_ss [window_seq_def] >> strip_tac >>
  `emitted_insts st fin = emitted_insts st mid ++ emitted_insts mid fin` by
    metis_tac[emitted_insts_append, inst_extends_def] >>
  simp[] >> irule run_inst_seq_mem_ok_append >> simp[]
QED


Theorem window_bytes_suffix_mem_checks[local]:
  abi_encode_bytes_suffix len st = (out,fin) ==>
  run_inst_seq_mem_ok (emitted_insts st fin) s
Proof
  simp[abi_encode_bytes_suffix_def, abi_encode_ceil32_def, comp_bind_def,
    emit_op_def, fresh_var_def, fresh_id_def, emit_def, comp_return_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  gvs[] >> simp[emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[DROP_LENGTH_APPEND] >>
  irule run_inst_seq_mem_ok_every >> simp[] >> rpt strip_tac >>
  irule below_frontier_no_ranges >> simp[mk_inst_def]
QED

Theorem window_bytes_prefix_mem_checks[local]:
  abi_encode_bytes_prefix dst src st = (ops,fin) /\
  eval_operand src s = SOME (n2w sb) /\ sb < dimword (:256) /\
  sb + 32 <= s.vs_alloca_next ==>
  run_inst_seq_mem_ok (emitted_insts st fin) s
Proof
  strip_tac >>
  qpat_x_assum `abi_encode_bytes_prefix _ _ _ = _` mp_tac >>
  simp[abi_encode_bytes_prefix_def, abi_encode_round_def, comp_bind_def,
    emit_op_def, fresh_var_def, fresh_id_def, emit_def, comp_return_def,
    comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  simp[emitted_insts_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, Once run_inst_seq_mem_ok_cons,
    below_frontier_MLOAD] >>
  Cases_on `step_inst_base (mk_inst st.cs_next_id MLOAD [src]
    [STRING #"%" (toString st.cs_next_var)]) s` >> simp[] >>
  irule run_inst_seq_mem_ok_every >> simp[] >> rpt strip_tac >>
  irule below_frontier_no_ranges >> simp[mk_inst_def]
QED

Theorem window_bytes_copy_mem_checks[local]:
  abi_encode_bytes_copy dst src len lastptr st = ((),fin) /\
  eval_operand dst s = SOME (n2w db) /\ eval_operand src s = SOME (n2w sb) /\
  eval_operand len s = SOME (n2w cnt) /\
  eval_operand lastptr s = SOME (n2w (db+rounded)) /\
  db+rounded < dimword (:256) /\ sb < dimword (:256) /\
  32+cnt < dimword (:256) /\ cnt <= rounded /\
  db+32+rounded < dimword (:256) /\
  sb+32+cnt <= s.vs_alloca_next /\ (db+32+rounded <= s.vs_alloca_next \/
    (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= db)) /\
  (!x. dst = Var x \/ src = Var x ==> not_fresh_at st x) ==>
  (db+32+rounded <= s.vs_alloca_next ==>
     run_inst_seq_mem_ok (emitted_insts st fin) s) /\
  (!pre i post u. emitted_insts st fin = pre ++ i::post /\
     run_inst_seq pre s = OK u ==> mem_safe_step 0 ctx i u)
Proof
  simp_tac bool_ss [abi_encode_bytes_copy_def, comp_bind_def,
    comp_ignore_bind_def, LET_THM] >>
  pairarg_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rename1 `emit_void MSTORE [lastptr;Lit 0w] st = ((),c1)` >>
  rename1 `emit_op ADD [Lit 32w;len] c1 = (copylen,c2)` >>
  rename1 `emit_void MCOPY [dst;src;copylen] c2 = ((),fin)` >>
  drule window_emit_store_run >>
  disch_then (qspecl_then [`0w`, `s`, `db+rounded`] mp_tac) >>
  simp[eval_operand_def] >> strip_tac >>
  drule window_emit_add_pure >>
  disch_then (qspec_then `mstore (db+rounded) 0w s` mp_tac) >>
  simp[eval_operand_mstore, eval_operand_def, word_add_n2w] >> strip_tac >>
  `c1.cs_next_var = st.cs_next_var` by
    gvs[emit_void_def, fresh_id_def, emit_def, comp_bind_def, comp_return_def] >>
  `eval_operand dst t = SOME (n2w db) /\
   eval_operand src t = SOME (n2w sb)` by
    (fs[window_pure_seq_def] >> conj_tac >>
     drule window_seq_eval >> disch_then irule >>
     simp[eval_operand_mstore, not_fresh_at_def] >>
     fs[not_fresh_at_def]) >>
  `t.vs_alloca_next = s.vs_alloca_next` by
    fs[window_pure_seq_def, mstore_def, write_memory_with_expansion_def] >>
  drule inst_extends_emit_op >> strip_tac >>
  drule inst_extends_emit_void >> strip_tac >>
  `emitted_insts st fin = emitted_insts st c1 ++
    (emitted_insts c1 c2 ++ emitted_insts c2 fin)` by
    metis_tac[emitted_insts_append, inst_extends_def, inst_extends_trans] >>
  `run_inst_seq_mem_ok (emitted_insts c1 c2) (mstore (db+rounded) 0w s)` by
    (drule emit_op_mem_ok >> disch_then irule >>
     simp[] >> irule below_frontier_no_ranges >> simp[mk_inst_def]) >>
  `run_inst_seq (emitted_insts st c1 ++ emitted_insts c1 c2) s = OK t` by
    (qpat_assum `run_inst_seq (emitted_insts st c1) s = _`
       (mp_then Any mp_tac run_inst_seq_append) >>
     disch_then (qspec_then `emitted_insts c1 c2` assume_tac) >>
     fs[window_pure_seq_def, window_seq_def]) >>
  (conj_tac
  >- (rpt disch_tac >>
      `run_inst_seq_mem_ok (emitted_insts c2 fin) t` by
        (drule emit_mcopy_mem_ok >> disch_then irule >>
         simp[] >> decide_tac) >>
      `run_inst_seq_mem_ok (emitted_insts st c1) s` by
        (drule emit_mstore_mem_ok >> disch_then irule >> simp[]) >>
      asm_rewrite_tac[APPEND_ASSOC] >>
      irule run_inst_seq_mem_ok_append >> simp[] >>
      irule run_inst_seq_mem_ok_append >> simp[]) >>
  drule emitted_insts_emit_op >> disch_then (assume_tac o CONJUNCT1) >>
  qpat_assum `emit_void MSTORE _ st = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_void) >>
  qpat_assum `emit_void MCOPY _ c2 = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_void) >>
  `db < dimword (:256)` by decide_tac >>
  `t.vs_initial_fmp = s.vs_initial_fmp` by
    (drule run_inst_seq_initial_fmp >> metis_tac[]) >>
  `!id. mem_safe_step 0 ctx (mk_inst id MSTORE [lastptr;Lit 0w] []) s` by
    (simp[mem_safe_step_non_invoke, mk_inst_def, inst_dload_in_section_def,
       dalloca_no_wrap_def, inst_mem_below_frontier_def, inst_mem_below_frontiers_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.fixed_source_write_range_def, eval_operand_def,
       w2n_n2w, LESS_MOD] >> decide_tac) >>
  `!id. mem_safe_step 0 ctx (mk_inst id MCOPY [dst;src;copylen] []) t` by
    (simp[mem_safe_step_non_invoke, mk_inst_def, inst_dload_in_section_def,
       dalloca_no_wrap_def, inst_mem_below_frontier_def, inst_mem_below_frontiers_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def,
       codegenRelTheory.sized_source_write_range_def, w2n_n2w, LESS_MOD] >>
     decide_tac) >>
  mp_tac (Q.INST [`xs` |-> `emitted_insts st c1 ++ emitted_insts c1 c2`,
    `ys` |-> `emitted_insts c2 fin`, `s` |-> `s:venom_state`, `t` |-> `t:venom_state`,
    `ctx` |-> `ctx:venom_context`] run_inst_seq_mem_safe_append) >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[APPEND_EQ_CONS, run_inst_seq_def] >>
      rpt strip_tac >> gvs[run_inst_seq_def] >>
      simp[mem_safe_step_non_invoke, inst_dload_in_section_def, dalloca_no_wrap_def,
           below_frontier_no_ranges, mk_inst_def]) >>
  simp[APPEND_ASSOC])
QED

Theorem window_bytes_body_mem_checks[local]:
  abi_encode_bytes_prefix dst src st = (ops,ready) /\
  abi_encode_bytes_copy dst src (FST ops) (SND ops) ready = ((),copied) /\
  eval_operand src s = SOME (n2w sb) /\ mload sb s = n2w cnt /\
  eval_operand dst s = SOME (n2w db) /\
  (!x. dst = Var x \/ src = Var x ==> not_fresh_at st x) /\
  sb < dimword (:256) /\ cnt+31 < dimword (:256) /\
  db+contractABI$ceil32 cnt < dimword (:256) /\ 32+cnt < dimword (:256) /\
  db+32+contractABI$ceil32 cnt < dimword (:256) /\
  sb+32+cnt <= s.vs_alloca_next /\
  (db+32+contractABI$ceil32 cnt <= s.vs_alloca_next \/
    (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= db)) ==>
  (db+32+contractABI$ceil32 cnt <= s.vs_alloca_next ==>
     run_inst_seq_mem_ok (emitted_insts st copied) s) /\
  (!pre i post u. emitted_insts st copied = pre ++ i::post /\
     run_inst_seq pre s = OK u ==> mem_safe_step 0 ctx i u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!x. dst = Var x ==> not_fresh_at st x` by metis_tac[] >>
  drule_all window_bytes_prefix_sequence >> strip_tac >>
  rename1 `window_pure_seq st ready s prepared` >>
  `eval_operand dst prepared = SOME (n2w db) /\
   eval_operand src prepared = SOME (n2w sb)` by
    metis_tac[window_seq_eval, window_pure_seq_def] >>
  `!x. dst = Var x \/ src = Var x ==> not_fresh_at ready x` by
    metis_tac[not_fresh_at_mono, window_seq_mono, window_pure_seq_def] >>
  drule_all window_bytes_copy_sequence >> strip_tac >>
  `run_inst_seq_mem_ok (emitted_insts st ready) s` by
    (drule window_bytes_prefix_mem_checks >> disch_then irule >>
     qexists_tac `sb` >> simp[] >> decide_tac) >>
  `prepared.vs_initial_fmp = s.vs_initial_fmp` by
    metis_tac[run_inst_seq_initial_fmp, window_pure_seq_def, window_seq_def] >>
  `cnt <= contractABI$ceil32 cnt` by metis_tac[abi_encoder_ceil32_bounds] >>
  `prepared.vs_alloca_next = s.vs_alloca_next` by fs[window_pure_seq_def] >>
  drule window_bytes_copy_mem_checks >>
  disch_then (qspecl_then [`sb`, `prepared`, `contractABI$ceil32 cnt`, `db`, `ctx`, `cnt`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> decide_tac)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- (disch_tac >> irule window_seq_mem_checks_chain >>
      fs[window_pure_seq_def] >> goal_assum (drule_at Any) >> simp[] >>
      goal_assum (drule_at Any) >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
    (emitted_insts st ready)` by
    (qpat_x_assum `abi_encode_bytes_prefix _ _ _ = _` mp_tac >>
     simp[abi_encode_bytes_prefix_def, abi_encode_round_def, comp_bind_def,
       emit_op_def, fresh_var_def, fresh_id_def, emit_def, comp_return_def,
       comp_ignore_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
     simp[emitted_insts_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[DROP_LENGTH_APPEND, mk_inst_def]) >>
  qpat_assum `window_pure_seq st ready _ _`
    (strip_assume_tac o REWRITE_RULE [window_pure_seq_def, window_seq_def]) >>
  qpat_assum `window_seq ready copied _ _`
    (strip_assume_tac o REWRITE_RULE [window_seq_def]) >>
  `emitted_insts st copied = emitted_insts st ready ++ emitted_insts ready copied` by
    metis_tac[emitted_insts_append, inst_extends_def] >>
  mp_tac (Q.INST [`code` |-> `emitted_insts st ready`, `ctx` |-> `ctx:venom_context`,
    `s` |-> `s:venom_state`] run_inst_seq_mem_ok_mem_safe) >>
  impl_tac >- simp[] >> disch_tac >>
  mp_tac (Q.INST [`xs` |-> `emitted_insts st ready`, `ys` |-> `emitted_insts ready copied`,
    `s` |-> `s:venom_state`, `t` |-> `prepared:venom_state`,
    `ctx` |-> `ctx:venom_context`] run_inst_seq_mem_safe_append) >>
  impl_tac >- (simp[] >> rpt strip_tac >> metis_tac[APPEND, APPEND_ASSOC]) >>
  simp[]
QED

Theorem window_bytes_mem_checks:
  compile_abi_encode_to_buf dst src (AbiBytestring maxlen) st = (out,final) /\
  eval_operand src s = SOME (n2w sb) /\ mload sb s = n2w cnt /\
  eval_operand dst s = SOME (n2w db) /\
  (!x. dst = Var x \/ src = Var x ==> not_fresh_at st x) /\
  sb < dimword (:256) /\ cnt+31 < dimword (:256) /\
  db+contractABI$ceil32 cnt < dimword (:256) /\ 32+cnt < dimword (:256) /\
  sb+32+cnt <= s.vs_alloca_next /\
  (db+32+contractABI$ceil32 cnt <= s.vs_alloca_next \/
    (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= db)) /\
  sb+32+cnt < dimword (:256) /\
  db+32+contractABI$ceil32 cnt < dimword (:256) ==>
  (db+32+contractABI$ceil32 cnt <= s.vs_alloca_next ==>
     run_inst_seq_mem_ok (emitted_insts st final) s) /\
  (!pre i post u. emitted_insts st final = pre ++ i::post /\
     run_inst_seq pre s = OK u ==> mem_safe_step 0 ctx i u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule abi_encode_bytes_trace >> strip_tac >>
  drule_all window_bytes_body_sequence >> strip_tac >>
  rename1 `window_seq st copied s prepared` >>
  drule_all window_bytes_suffix_sequence >> strip_tac >>
  drule_all window_bytes_body_mem_checks >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule window_bytes_suffix_mem_checks >>
  disch_then (qspec_then `prepared` assume_tac) >>
  conj_tac
  >- (disch_tac >> irule window_seq_mem_checks_chain >>
      fs[window_pure_seq_def] >> goal_assum (drule_at Any) >> simp[] >>
      goal_assum (drule_at Any) >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
    (emitted_insts copied final)` by
    (qpat_x_assum `abi_encode_bytes_suffix _ _ = _` mp_tac >>
     simp[abi_encode_bytes_suffix_def, abi_encode_ceil32_def, comp_bind_def,
       emit_op_def, fresh_var_def, fresh_id_def, emit_def, comp_return_def, comp_ignore_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
     simp[emitted_insts_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[DROP_LENGTH_APPEND, mk_inst_def]) >>
  qpat_assum `window_pure_seq copied final _ _`
    (strip_assume_tac o REWRITE_RULE [window_pure_seq_def, window_seq_def]) >>
  qpat_assum `window_seq st copied _ _`
    (strip_assume_tac o REWRITE_RULE [window_seq_def]) >>
  `emitted_insts st final = emitted_insts st copied ++ emitted_insts copied final` by
    metis_tac[emitted_insts_append, inst_extends_def] >>
  mp_tac (Q.INST [`code` |-> `emitted_insts copied final`, `ctx` |-> `ctx:venom_context`,
    `s` |-> `prepared:venom_state`] run_inst_seq_mem_ok_mem_safe) >>
  impl_tac >- simp[] >> disch_tac >>
  mp_tac (Q.INST [`xs` |-> `emitted_insts st copied`, `ys` |-> `emitted_insts copied final`,
    `s` |-> `s:venom_state`, `t` |-> `prepared:venom_state`,
    `ctx` |-> `ctx:venom_context`] run_inst_seq_mem_safe_append) >>
  impl_tac >- (simp[] >> rpt strip_tac >> metis_tac[APPEND, APPEND_ASSOC]) >>
  simp[]
QED

Theorem window_bytes_sequence_mem:
  compile_abi_encode_to_buf dst src (AbiBytestring maxlen) st = (out,final) /\
  eval_operand src s = SOME (n2w sb) /\ mload sb s = n2w cnt /\
  eval_operand dst s = SOME (n2w db) /\
  (!x. dst = Var x \/ src = Var x ==> not_fresh_at st x) /\
  sb < dimword (:256) /\ cnt+31 < dimword (:256) /\
  db+contractABI$ceil32 cnt < dimword (:256) /\ 32+cnt < dimword (:256) /\
  sb+32+cnt <= s.vs_alloca_next /\
  db+32+contractABI$ceil32 cnt <= s.vs_alloca_next /\
  sb+32+cnt < dimword (:256) /\
  db+32+contractABI$ceil32 cnt < dimword (:256) /\
  fn_has_code st final func /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t. window_seq st final s t /\
    mem_cont_sim ctx func s (t with vs_inst_idx := LENGTH final.cs_current_insts) /\
    eval_operand out t = SOME (n2w (32+contractABI$ceil32 cnt)) /\
    t.vs_memory = (mcopy db sb (32+cnt)
      (mstore (db+contractABI$ceil32 cnt) 0w s)).vs_memory /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
    t.vs_call_ctx = s.vs_call_ctx /\ t.vs_data_section = s.vs_data_section /\
    t.vs_halted = s.vs_halted /\ t.vs_current_bb = s.vs_current_bb /\
    t.vs_inst_idx = s.vs_inst_idx /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_logs = s.vs_logs /\ t.vs_requests = s.vs_requests /\
    t.vs_pending_deletions = s.vs_pending_deletions
Proof
  strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `ctx:venom_context`] (SPEC_ALL window_bytes_mem_checks)) >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then (mp_tac o CONJUNCT1) >>
  asm_rewrite_tac[] >> disch_tac >>
  drule_all window_bytes_sequence >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (emitted_insts st final)` by
    (drule abiBytestringCodeTheory.compile_abi_bytestring_code >>
     simp[abiBytestringCodeTheory.bytestring_encoder_insts_def, mk_inst_def]) >>
  qexists_tac `t` >> simp[] >> irule window_seq_mem_cont >>
  (conj_tac >- first_assum ACCEPT_TAC) >> qexists_tac `st` >> simp[] >>
  rpt strip_tac >> fs[EVERY_APPEND]
QED

(* Zero payload still copies its header and writes a complete zero word. *)
Theorem window_bytes_empty_mem_checks:
  compile_abi_encode_to_buf dst src (AbiBytestring maxlen) st = (out,final) /\
  eval_operand src s = SOME (n2w sb) /\ mload sb s = 0w /\
  eval_operand dst s = SOME (n2w db) /\
  (!x. dst = Var x \/ src = Var x ==> not_fresh_at st x) /\
  sb+32 <= s.vs_alloca_next /\ db+32 <= s.vs_alloca_next /\
  sb+32 < dimword (:256) /\ db+32 < dimword (:256) ==>
  run_inst_seq_mem_ok (emitted_insts st final) s
Proof
  strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `ctx:venom_context`, `cnt` |-> `0`]
    (SPEC_ALL window_bytes_mem_checks)) >>
  simp[contractABITheory.ceil32_def] >> metis_tac[]
QED
