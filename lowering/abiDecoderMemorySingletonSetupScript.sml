(* Sequence and code shape for the actual MLOAD singleton setup. *)
Theory abiDecoderMemorySingletonSetup
Ancestors
  abiDecoderSingletonSetup abiDecoderEmpty abiDecoderComplexHead abiDecoderContract
  abiDecoderMemberBound abiDecoderBytesBound abiDecoderRange abiDecoderReservation
  abiValidSingletonSetup
  exprSimAbiDecodeCompositePrefix emitHelperProps exprLoweringProps compileEnv
  emitHelper abiEncoder venomExecSemantics venomState venomInst words arithmetic list rich_list

Theorem abi_decode_memory_singleton_setup_sequence:
  abi_decode_memory_singleton_setup dst src base_op hi st = ((child_src,child_dst),st') /\
  abi_valid_singleton_setup_pre st src dst MLOAD base_op hi src_base sb d offset s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    eval_operand child_src t = SOME (n2w (sb + offset)) /\
    eval_operand child_dst t = SOME (n2w d) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section /\ inst_extends st st'
Proof
  simp_tac bool_ss [abi_decode_memory_singleton_setup_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  rename1 `abi_decode_complex_end_guard src hi 32 st = (guard_result,c1)` >>
  rename1 `compile_getelemptr_abi src T 0 MLOAD base_op hi c1 = (child_src,c2)` >>
  rename1 `emit_op ADD [dst; Lit 0w] c2 = (child_dst,st')` >>
  Cases_on `guard_result` >> gvs[] >>
  qhdtm_x_assum `abi_valid_singleton_setup_pre`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_singleton_setup_pre_def]) >>
  `?s1. run_inst_seq (emitted_insts st c1) s = OK s1 /\
    fresh_vars_wrt c1 s1 /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op s1 = SOME w) /\
    s1.vs_memory = s.vs_memory /\ s1.vs_call_ctx = s.vs_call_ctx /\
    s1.vs_data_section = s.vs_data_section /\ inst_extends st c1` by
    (qpat_x_assum `hi = Lit 0w \/ _` strip_assume_tac
     >- (gvs[abi_decode_complex_end_guard_def, comp_return_def] >>
         qexists_tac `s` >> simp[emitted_insts_def, run_inst_seq_def, inst_extends_refl]) >>
     drule_all abi_decode_complex_end_guard_bounded_sequence >> simp[]) >>
  `eval_operand src s1 = SOME (n2w sb)` by metis_tac[] >>
  `eval_operand base_op s1 = SOME (n2w src_base)` by metis_tac[] >>
  `abi_decode_load MLOAD (n2w (src_base + (sb + 0)) : bytes32) s1 = n2w offset` by
    gvs[abi_decode_load_def, mload_def] >>
  SUBGOAL_THEN ``hi = Lit 0w \/ ?h. eval_operand hi s1 = SOME (n2w h) /\
    sb + offset <= h /\ h < dimword (:256)`` assume_tac
  >- metis_tac[] >>
  mp_tac (Q.INST [`opc` |-> `MLOAD`, `off` |-> `0`, `payload_off` |-> `offset`,
    `member_op` |-> `child_src`, `st` |-> `c1`, `st'` |-> `c2`, `s` |-> `s1`]
    abi_decode_dynamic_member_pointer) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qx_choose_then `s2` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `eval_operand dst s2 = SOME (n2w d)` by metis_tac[] >>
  `eval_operand (Lit 0w) s2 = SOME 0w` by simp[eval_operand_def] >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c2 st') s2 = OK t` >>
  `run_inst_seq (emitted_insts c1 st') s1 = OK t /\ inst_extends c1 st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s2`,`c2`] >> simp[]) >>
  `run_inst_seq (emitted_insts st st') s = OK t /\ inst_extends st st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`s1`,`c1`] >> simp[]) >>
  qexists_tac `t` >> gvs[] >> metis_tac[]
QED

Theorem abi_decode_memory_singleton_setup_shape:
  abi_decode_memory_singleton_setup dst src base_op hi st = (ops,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  isPREFIX st.cs_current_insts st'.cs_current_insts /\
  st.cs_next_id <= st'.cs_next_id /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    ~is_alloca_op i.inst_opcode) (emitted_insts st st')
Proof
  simp_tac bool_ss [abi_decode_memory_singleton_setup_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rename1 `abi_decode_complex_end_guard src hi 32 st = ((),c1)` >>
  rename1 `compile_getelemptr_abi src T 0 MLOAD base_op hi c1 = (child_src,c2)` >>
  rename1 `emit_op ADD [dst; Lit 0w] c2 = (child_dst,st')` >>
  drule abi_decoder_complex_end_guard_code >> strip_tac >>
  drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  drule abi_decode_member_pointer_allocation_shape >> simp[abi_decode_source_opcode_def] >>
  strip_tac >>
  drule_then (strip_assume_tac o REWRITE_RULE [same_blocks_def]) emit_op_extends >>
  drule emitted_insts_emit_op >> strip_tac >>
  `c1.cs_current_insts = st.cs_current_insts ++ emitted_insts st c1` by
    fs[emitted_insts_def, IS_PREFIX_EQ_TAKE, TAKE_DROP] >>
  `emitted_insts c1 st' = emitted_insts c1 c2 ++ emitted_insts c2 st'` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `st'.cs_current_insts = c1.cs_current_insts ++ emitted_insts c1 st'` by
    fs[inst_extends_def, APPEND_ASSOC] >>
  `emitted_insts st st' = emitted_insts st c1 ++ emitted_insts c1 st'` by
    (irule emitted_insts_append >> simp[]) >>
  `st.cs_current_insts ≼ st'.cs_current_insts` by
    (qpat_assum `st'.cs_current_insts = c1.cs_current_insts ++ _` SUBST1_TAC >>
     qpat_assum `c1.cs_current_insts = st.cs_current_insts ++ _` SUBST1_TAC >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[]) >>
  `st.cs_next_id <= st'.cs_next_id` by decide_tac >>
  rpt conj_tac
  >- simp[]
  >- simp[]
  >- first_assum ACCEPT_TAC
  >- simp[] >>
  fs[EVERY_APPEND, EVERY_CONJ, mk_inst_def, is_terminator_def, is_alloca_op_def]
QED
