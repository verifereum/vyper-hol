(* Execution and fragment shape of the count-first dynamic-array prefix. *)
Theory abiDecoderDynarrayMemoryPrefix
Ancestors
  abiDecoderDynarrayPrefix abiDecoderDynarrayBound abiDecoderComposition
  abiDecoderGuards abiDecoderGuard abiDecoderRange abiDecoderContract
  abiEncoder compileEnv emitHelper emitHelperProps exprLoweringProps
  venomInst venomState words arithmetic

Theorem abi_decode_dynarray_memory_end_guard_eq[local]:
  abi_decode_dynarray_memory_end_guard src cnt abi_sz hi =
  abi_decode_dynarray_end_guard src cnt abi_sz hi
Proof
  Cases_on `hi = Lit 0w` >>
  simp[abi_decode_dynarray_memory_end_guard_def, abi_decode_dynarray_end_guard_def,
       abi_decode_dynarray_end_def, abi_decode_le_guard_def, compile_abi_decode_end_check_def,
       FUN_EQ_THM, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt gen_tac >> rpt (pairarg_tac >> gvs[])
QED

Theorem compile_abi_dec_addr_fragment_shape[local]:
  compile_abi_dec_addr base_op src st = (addr,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st') /\ inst_extends st st'
Proof
  Cases_on `base_op = Lit 0w`
  >- simp[compile_abi_dec_addr_zero, emitted_insts_refl, inst_extends_refl] >>
  simp[compile_abi_dec_addr_def] >> strip_tac >>
  drule inst_extends_emit_op >> strip_tac >>
  gvs[emit_op_def, emit_def, fresh_id_def, fresh_var_def, comp_bind_def,
      comp_ignore_bind_def, comp_return_def, emitted_insts_def,
      rich_listTheory.DROP_LENGTH_APPEND, mk_inst_def, is_terminator_def]
QED

Theorem abi_decode_dynarray_memory_prefix_trace[local]:
  abi_decode_dynarray_memory_prefix src base_op hi maxn abi_sz st = (addr,st') <=>
  ?cnt addr_st count_st.
    compile_abi_dec_addr base_op src st = (addr,addr_st) /\
    abi_decode_count_guard MLOAD addr maxn addr_st = (cnt,count_st) /\
    abi_decode_dynarray_memory_end_guard src cnt abi_sz hi count_st = ((),st')
Proof
  simp[abi_decode_dynarray_memory_prefix_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> eq_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[pairTheory.PAIR, pairTheory.pair_CASES, oneTheory.one]
QED

Theorem abi_decode_dynarray_memory_prefix_sequence:
  abi_decode_dynarray_memory_prefix src base_op hi maxn abi_sz st = (addr,st') /\
  eval_operand src s = SOME (n2w p) /\ eval_operand base_op s = SOME (n2w b) /\
  abi_decode_load MLOAD (n2w (b+p) : bytes32) s = n2w n /\
  n <= maxn /\ maxn < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
                     p + 32 + n * abi_sz <= h /\ h < dimword (:256)) /\
  fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    eval_operand addr t = SOME (n2w (b+p)) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section /\ inst_extends st st'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _` mp_tac >>
  rewrite_tac[abi_decode_dynarray_memory_prefix_trace, abi_decode_dynarray_memory_end_guard_eq] >>
  strip_tac >>
  rename1 `compile_abi_dec_addr base_op src st = (addr,addr_st)` >>
  rename1 `abi_decode_count_guard MLOAD addr maxn addr_st = (cnt,count_st)` >>
  rename1 `abi_decode_dynarray_end_guard src cnt abi_sz hi count_st = ((),st')` >>
  drule_all compile_abi_dec_addr_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st addr_st) s = OK s1` >>
  `abi_decode_load MLOAD (n2w (b+p) : bytes32) s1 = n2w n` by
    gvs[abi_decode_load_def, mload_def] >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_count_guard_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts addr_st count_st) s1 = OK s2` >>
  `!op w. eval_operand op s = SOME w ==> eval_operand op s2 = SOME w` by
    (rpt strip_tac >> qpat_assum `!op w. _ ==> eval_operand op s2 = _` irule >>
     qpat_assum `!op w. _ ==> eval_operand op s1 = _` irule >> simp[]) >>
  `eval_operand src s2 = SOME (n2w p)` by simp[] >>
  drule abi_decode_dynarray_end_guard_sequence >>
  disch_then (qspecl_then [`p`, `s2`, `n`] mp_tac) >>
  (impl_tac >-
    (simp[] >> qpat_assum `hi = Lit 0w \/ _` strip_assume_tac >> simp[] >>
     disj2_tac >> goal_assum (drule_at Any) >> simp[])) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts count_st st') s2 = OK t` >>
  drule compile_abi_dec_addr_fragment_shape >> strip_tac >>
  drule abi_decode_count_guard_shape >> strip_tac >>
  `run_inst_seq (emitted_insts st count_st) s = OK s2 /\ inst_extends st count_st` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s1`, `addr_st`] >> simp[]) >>
  drule_all abi_decode_sequence_chain >> strip_tac >>
  qexists_tac `t` >> simp[] >> metis_tac[]
QED

Theorem abi_decode_dynarray_memory_end_guard_fragment_shape[local]:
  abi_decode_dynarray_memory_end_guard src cnt abi_sz hi st = ((),st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st') /\ inst_extends st st'
Proof
  Cases_on `hi = Lit 0w`
  >- simp[abi_decode_dynarray_memory_end_guard_def, comp_return_def,
          inst_extends_refl, emitted_insts_refl] >>
  simp[abi_decode_dynarray_memory_end_guard_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  rename1 `compile_abi_decode_end_check item_end hi arith_st = ((),st')` >>
  drule compile_abi_decode_end_check_fragment_shape >> strip_tac >>
  `arith_st.cs_blocks = st.cs_blocks /\ arith_st.cs_current_bb = st.cs_current_bb /\
   EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts st arith_st) /\ inst_extends st arith_st` by
    (gvs[emit_op_def, emit_def, fresh_id_def, fresh_var_def, comp_bind_def,
         comp_ignore_bind_def, comp_return_def, emitted_insts_def, inst_extends_def] >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
     simp[rich_listTheory.DROP_LENGTH_APPEND, mk_inst_def, is_terminator_def]) >>
  metis_tac[abi_decode_fragment_shape_trans]
QED

Theorem abi_decode_dynarray_memory_prefix_shape:
  abi_decode_dynarray_memory_prefix src base_op hi maxn abi_sz st = (addr,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st') /\ inst_extends st st'
Proof
  rw[abi_decode_dynarray_memory_prefix_trace] >>
  rename1 `compile_abi_dec_addr base_op src st = (addr,addr_st)` >>
  rename1 `abi_decode_count_guard MLOAD addr maxn addr_st = (cnt,count_st)` >>
  drule compile_abi_dec_addr_fragment_shape >> strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_count_guard_fragment_shape >> strip_tac >>
  drule abi_decode_dynarray_memory_end_guard_fragment_shape >> strip_tac >>
  `count_st.cs_blocks = st.cs_blocks /\ count_st.cs_current_bb = st.cs_current_bb /\
   EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts st count_st) /\ inst_extends st count_st` by
    metis_tac[abi_decode_fragment_shape_trans] >>
  metis_tac[abi_decode_fragment_shape_trans]
QED
