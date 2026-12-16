Theory abiDecoderEmpty
Ancestors
  abiDecoderCoherence abiDecoderOffset abiDecoderComplexHead abiDecoderTypedContract
  abiDecoderContract abiEncoder compileEnv emitHelper emitHelperProps exprLoweringProps
  abiDecoderGuard abiDecoderBytesBound abiDecoderRange valueEncoding valueEncodingDefs vyperABI vyperValue
  contractABI venomState venomExecSemantics words list abiDecoderComplexGuard abiDecoderReentry
  abiDecoderLoop abiDecoderVarSequence abiDecoderReentryPointer abiDecoderVarExtend
  abiDecoderReservation abiDecoderDynamicLoopSetup loweringStateRelDefs instIdxIndep
  rich_list venomInst fragExec arithmetic

(* ===== Decoder Empty ===== *)

(* TOP-LEVEL: empty complex decoding checks only the inline head position;
   an evaluated zero-length fixed array has its value in every memory. *)

Theorem abi_decode_empty_complex_phases:
  compile_abi_decode_to_buf dst src opc base_op hi (DecComplex dynamic []) =
    (if (opc = MLOAD) /\ (hi <> Lit 0w) then
       abi_decode_complex_end_guard src hi 0
     else
       abi_decode_complex_head_guard src hi 0)
Proof
  rewrite_tac [abiDecoderComplexGuardTheory.abi_decode_complex_phases] >>
  Cases_on `hi = Lit 0w` >>
  simp[abi_decode_complex_end_guard_def, abi_decode_complex_head_guard_def,
    compile_abi_decode_to_buf_def, compile_abi_decode_end_check_def,
    compile_abi_decode_range_check_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, emit_op_def, emit_void_def] >>
  Cases_on `opc = MLOAD` >>
  CONV_TAC FUN_EQ_CONV >>
  simp[abi_decode_complex_end_guard_def, abi_decode_complex_head_guard_def,
    compile_abi_decode_to_buf_def, compile_abi_decode_end_check_def,
    compile_abi_decode_range_check_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, emit_op_def, emit_void_def] >>
  rpt gen_tac >> rpt (pairarg_tac >> gvs[])
QED

Theorem abi_decode_complex_end_guard_bounded_sequence:
  abi_decode_complex_end_guard src hi head_sz st = ((),st') /\
  eval_operand src s = SOME (n2w sb) /\
  eval_operand hi s = SOME (n2w hb) /\
  sb + head_sz <= hb /\ hb < dimword (:256) /\
  fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section /\ inst_extends st st'
Proof
  Cases_on `hi = Lit 0w`
  >- (simp[abi_decode_complex_end_guard_def, comp_return_def] >> strip_tac >>
      gvs[] >> qexists_tac `s` >> simp[emitted_insts_def, run_inst_seq_def,
        inst_extends_refl]) >>
  simp[abi_decode_complex_end_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  rename1 `emit_op ADD [src; Lit (n2w head_sz)] st = (end_op,c1)` >>
  `eval_operand (Lit (n2w head_sz)) s = SOME (n2w head_sz)` by
    simp[eval_operand_def] >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  gvs[word_add_n2w, ADD_COMM] >>
  `eval_operand hi s1 = SOME (n2w hb)` by metis_tac[] >>
  `eval_operand end_op s1 = SOME (n2w (sb + head_sz))` by
    metis_tac[ADD_COMM] >>
  `sb + head_sz < dimword (:256)` by decide_tac >>
  `w2n (n2w (sb + head_sz) : bytes32) <= w2n (n2w hb : bytes32)` by
    simp[w2n_n2w] >>
  drule_all compile_abi_decode_end_check_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 st') s1 = OK t` >>
  drule compile_abi_decode_end_check_shape >> strip_tac >>
  drule_all abi_decode_sequence_chain >> strip_tac >>
  qexists_tac `t` >> gvs[] >> metis_tac[]
QED

Theorem abi_decode_empty_complex_sequence:
  compile_abi_decode_to_buf dst src opc base_op hi (DecComplex dynamic []) st = ((),st') /\
  eval_operand src s = SOME (n2w sb) /\
  (hi = Lit 0w \/ ?hb. eval_operand hi s = SOME (n2w hb) /\
                      sb <= hb /\ hb < dimword (:256)) /\
  fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section /\ inst_extends st st'
Proof
  Cases_on `opc = MLOAD` >> Cases_on `hi = Lit 0w` >>
  simp_tac bool_ss [abi_decode_empty_complex_phases] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gvs[]
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`, `hi` |-> `Lit 0w`] abi_decode_complex_head_guard_sequence) >>
      impl_tac >- simp[] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`] abi_decode_complex_end_guard_bounded_sequence) >>
      impl_tac >- asm_simp_tac (srw_ss()) [] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`, `hi` |-> `Lit 0w`] abi_decode_complex_head_guard_sequence) >>
      impl_tac >- simp[] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`] abi_decode_complex_head_guard_sequence) >>
      impl_tac >- (asm_simp_tac (srw_ss()) [] >>
        qexists_tac `hb` >> simp[]) >> simp[])
QED

Theorem abi_decoder_empty_fixed_array_value:
  abi_decoder_coherent ce env sf (ArrayT ty (Fixed 0)) (ArrayTV tv (Fixed 0)) ==>
  type_memory_bytes ce (ArrayT ty (Fixed 0)) = 0 /\
  (!bs. abi_to_vyper env (ArrayT ty (Fixed 0))
    (dec (vyper_to_abi_type env (ArrayT ty (Fixed 0))) bs) =
      SOME (ArrayV (SArrayV []))) /\
  (!d mem. val_in_memory (ArrayTV tv (Fixed 0)) (ArrayV (SArrayV [])) d mem)
Proof
  strip_tac >>
  `abi_decoder_coherent ce env sf ty tv` by fs[abi_decoder_coherent_array_iff] >>
  `evaluate_type env ty = SOME tv` by
    metis_tac[abi_decoder_coherent_header, abi_decoder_header_def] >>
  simp[type_memory_bytes_def, vyper_to_abi_type_def, dec_def, abi_to_vyper_def,
    compatible_bound_def, make_array_value_def, enumerate_static_array_def,
    val_in_memory_def]
QED

Theorem abi_decoder_empty_descriptor_value:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecComplex T [] /\
  abi_to_vyper env ty (dec (vyper_to_abi_type env ty) bs) = SOME v ==>
  type_memory_bytes ce ty = 0 /\ (!d mem. val_in_memory tv v d mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[abi_decoder_empty_dynamic_translation] >>
  qpat_assum `abi_decoder_coherent _ _ _ _ _`
    (mp_tac o PURE_REWRITE_RULE [abi_decoder_coherent_array_iff]) >>
  strip_tac >> gvs[] >>
  drule abi_decoder_empty_fixed_array_value >> strip_tac >>
  gvs[]
QED

Theorem abi_decoder_empty_metadata_value:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecComplex T [] /\
  abi_decoder_metadata ce env ty tv parent_di av v ==>
  type_memory_bytes ce ty = 0 /\ (!d mem. val_in_memory tv v d mem)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[abi_decoder_empty_dynamic_translation, abi_decoder_coherent_array_iff] >>
  rename1 `abi_decoder_coherent ce env sf elem elem_tv` >>
  `evaluate_type env elem = SOME elem_tv` by
    metis_tac[abi_decoder_coherent_header, abi_decoder_header_def] >>
  qpat_x_assum `abi_decoder_metadata _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_decoder_metadata_def]) >>
  Cases_on `av` >> gvs[vyper_to_abi_type_def, has_type_def, valid_length_def] >>
  gvs[abi_to_vyper_def, compatible_bound_def, make_array_value_def,
    enumerate_static_array_def, type_memory_bytes_def, val_in_memory_def]
QED

(* ===== Reach ===== *)

(* TOP-LEVEL: execute an empty child at an inline head pointer, including
   repeated execution and continuation simulation of the actual code. *)

Theorem abi_decoder_complex_end_guard_code:
  abi_decode_complex_end_guard src hi head_sz st = ((),st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  isPREFIX st.cs_current_insts st'.cs_current_insts /\
  st'.cs_next_var = st.cs_next_var + (if hi = Lit 0w then 0 else 3) /\
  st.cs_next_id <= st'.cs_next_id /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode)
    (emitted_insts st st') /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode /\ i.inst_opcode <> INVOKE)
    (emitted_insts st st')
Proof
  Cases_on `hi = Lit 0w` >>
  simp[abi_decode_complex_end_guard_def, compile_abi_decode_end_check_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def,
    emit_void_def, fresh_var_def, fresh_id_def, emit_def, emitted_insts_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  pure_rewrite_tac [GSYM APPEND_ASSOC] >>
  gvs[DROP_LENGTH_APPEND, IS_PREFIX_APPEND, abi_decoder_reentry_opcode_def, mk_inst_def,
    is_terminator_def, is_alloca_op_def]
QED

Theorem abi_decode_complex_end_revert:
  abi_decode_complex_end_guard src hi k st = ((),st') /\ hi <> Lit 0w /\
  eval_operand src s = SOME(n2w p) /\ eval_operand hi s = SOME(n2w H) /\
  H < p+k /\ p+k < dimword(:256) /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_complex_end_guard _ _ _ _ = _` mp_tac >>
  asm_simp_tac bool_ss [abi_decode_complex_end_guard_def, comp_bind_def,
    GSYM abi_decode_le_guard_def, compile_abi_decode_end_check_def, LET_THM] >>
  pairarg_tac >> asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> strip_tac >>
  `eval_operand (Lit (n2w k)) s = SOME (n2w k)` by simp[eval_operand_def] >>
  drule_all emit_op_ADD_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st mid_st) s = OK mid` >>
  `eval_operand hi mid = SOME(n2w H)` by metis_tac[] >>
  `w2n(n2w H:bytes32) < w2n((n2w p+n2w k):bytes32)` by
    (simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac) >>
  drule_all abi_decode_le_guard_revert >> strip_tac >>
  drule abi_decode_le_guard_shape >> strip_tac >>
  imp_res_tac inst_extends_emit_op >>
  drule_all run_inst_seq_emit_extend >> simp[]
QED

Theorem abi_decode_complex_end_guard_reentry:
  abi_decode_complex_end_guard src hi head_sz st = ((),st') /\
  eval_operand src initial = SOME (n2w sb) /\
  eval_operand hi initial = SOME (n2w hb) /\
  sb + head_sz <= hb /\ hb < dimword (:256) /\
  abi_decoder_operand_live st.cs_next_var src /\
  abi_decoder_operand_live st.cs_next_var hi /\
  st'.cs_next_var <= limit_st.cs_next_var /\
  fresh_vars_wrt limit_st initial ==>
  ?actual. run_inst_seq (emitted_insts st st') initial = OK actual /\
    fresh_vars_wrt limit_st actual /\
    abi_decoder_address_frame st.cs_next_var initial actual /\
    inst_extends st st'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `eval_operand src (abi_decoder_prune_vars st.cs_next_var initial) = SOME (n2w sb)`
    by asm_simp_tac bool_ss [abi_decoder_prune_eval] >>
  `eval_operand hi (abi_decoder_prune_vars st.cs_next_var initial) = SOME (n2w hb)`
    by asm_simp_tac bool_ss [abi_decoder_prune_eval] >>
  `fresh_vars_wrt st (abi_decoder_prune_vars st.cs_next_var initial)`
    by irule abi_decoder_prune_fresh >>
  mp_tac (Q.INST [`s` |-> `abi_decoder_prune_vars st.cs_next_var initial`]
    abi_decode_complex_end_guard_bounded_sequence) >>
  impl_tac >- asm_simp_tac bool_ss [abi_decoder_prune_eval] >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st st') (abi_decoder_prune_vars st.cs_next_var initial) = OK clean` >>
  drule abi_decoder_complex_end_guard_code >> strip_tac >>
  `EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode)
    (emitted_insts st st')` by fs[EVERY_CONJ] >>
  drule_all abi_decoder_sequence_reentry_prefix >> strip_tac >>
  rename1 `abi_decoder_vars_extend initial.vs_vars clean actual` >>
  drule_all abi_decoder_vars_extend_observations >> strip_tac >>
  drule_all abi_decode_sequence_allocation_frame >> strip_tac >>
  qexists_tac `actual` >> gvs[abi_decoder_address_frame_def, abi_decoder_prune_vars_def]
QED


Theorem abi_decode_empty_complex_reentry:
  compile_abi_decode_to_buf dst src opc base_op hi (DecComplex dynamic []) st = ((),st') /\
  eval_operand src initial = SOME (n2w sb) /\
  (hi = Lit 0w \/ ?hb. eval_operand hi initial = SOME (n2w hb) /\
    sb <= hb /\ hb < dimword (:256)) /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var hi /\
  st'.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  ?actual. run_inst_seq (emitted_insts st st') initial = OK actual /\
    fresh_vars_wrt limit_st actual /\ abi_decoder_address_frame st.cs_next_var initial actual /\
    inst_extends st st'
Proof
  Cases_on `opc = MLOAD` >> Cases_on `hi = Lit 0w` >>
  simp_tac bool_ss [abi_decode_empty_complex_phases] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gvs[]
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`, `hi` |-> `Lit 0w`] abi_decoder_complex_guard_reentry) >>
      impl_tac >- simp[] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`] abi_decode_complex_end_guard_reentry) >>
      impl_tac >- asm_simp_tac (srw_ss()) [] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`, `hi` |-> `Lit 0w`] abi_decoder_complex_guard_reentry) >>
      impl_tac >- simp[] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`] abi_decoder_complex_guard_reentry) >>
      impl_tac >- (asm_simp_tac (srw_ss()) [] >> qexists_tac `hb` >> simp[]) >> simp[])
QED

Theorem abi_decode_complex_end_guard_from_state:
  abi_decode_complex_end_guard src hi head_sz st = ((),st') /\
  eval_operand src initial = SOME (n2w sb) /\
  eval_operand hi initial = SOME (n2w hb) /\
  sb + head_sz <= hb /\ hb < dimword (:256) /\
  abi_decoder_operand_live st.cs_next_var src /\
  abi_decoder_operand_live st.cs_next_var hi /\
  st'.cs_next_var <= limit_st.cs_next_var /\
  fresh_vars_wrt limit_st initial ==>
  frag_exec ctx st st' (\s. s = initial)
    (\t. fresh_vars_wrt limit_st t /\ abi_decoder_address_frame st.cs_next_var initial t) (K F)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule abi_decoder_complex_end_guard_code >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st')` by fs[EVERY_CONJ] >>
  irule frag_exec_run_inst_seq >> simp[] >>
  drule_all abi_decode_complex_end_guard_reentry >> strip_tac >>
  qexists_tac `actual` >> gvs[abi_decoder_address_frame_def, fresh_vars_wrt_def,
    eval_op_inst_idx]
QED

Theorem abi_decode_complex_end_guard_reach:
  abi_decode_complex_end_guard src hi head_sz st = ((),st') /\ fn_has_code st st' func /\
  eval_operand src initial = SOME (n2w sb) /\
  eval_operand hi initial = SOME (n2w hb) /\
  sb + head_sz <= hb /\ hb < dimword (:256) /\
  abi_decoder_operand_live st.cs_next_var src /\
  abi_decoder_operand_live st.cs_next_var hi /\
  st'.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial /\
  ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
  initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t. fresh_vars_wrt limit_st t /\
    abi_decoder_address_frame st.cs_next_var initial t /\
    t.vs_current_bb = st'.cs_current_bb /\
    t.vs_inst_idx = LENGTH st'.cs_current_insts /\ ~t.vs_halted /\
    abi_decode_sim ctx func initial t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all abi_decode_complex_end_guard_from_state >>
  disch_then (qspec_then `ctx` assume_tac) >>
  drule abi_decode_sim_from_fragment >> disch_then drule >> simp[] >> strip_tac >>
  rename1 `abi_decode_sim ctx func initial t` >>
  `~t.vs_halted` by fs[abi_decoder_address_frame_def] >>
  qexists_tac `t` >> asm_simp_tac bool_ss []
QED

Theorem abi_decode_empty_complex_reach:
  compile_abi_decode_to_buf dst src opc base_op hi (DecComplex dynamic []) st = ((),st') /\
  fn_has_code st st' func /\ eval_operand src initial = SOME (n2w sb) /\
  (hi = Lit 0w \/ ?hb. eval_operand hi initial = SOME (n2w hb) /\
    sb <= hb /\ hb < dimword (:256)) /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var hi /\
  st'.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial /\
  ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
  initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?actual. fresh_vars_wrt limit_st actual /\
    abi_decoder_address_frame st.cs_next_var initial actual /\
    actual.vs_current_bb = st'.cs_current_bb /\
    actual.vs_inst_idx = LENGTH st'.cs_current_insts /\ ~actual.vs_halted /\
    abi_decode_sim ctx func initial actual
Proof
  Cases_on `opc = MLOAD` >> Cases_on `hi = Lit 0w` >>
  simp_tac bool_ss [abi_decode_empty_complex_phases] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gvs[]
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`, `hi` |-> `Lit 0w`] abi_decode_complex_head_guard_reach) >>
      impl_tac >- simp[] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`] abi_decode_complex_end_guard_reach) >>
      impl_tac >- asm_simp_tac (srw_ss()) [] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`, `hi` |-> `Lit 0w`] abi_decode_complex_head_guard_reach) >>
      impl_tac >- simp[] >> simp[])
  >- (mp_tac (Q.INST [`head_sz` |-> `0:num`] abi_decode_complex_head_guard_reach) >>
      impl_tac >- (asm_simp_tac (srw_ss()) [] >> qexists_tac `hb` >> simp[]) >> simp[])
QED
