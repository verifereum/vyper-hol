(* Arbitrary-position execution of the composite decoder head guard. *)
Theory exprSimAbiDecodeCompositePrefix
Ancestors
  loweringStateRelDefs
  abiDecoderComplexGuard abiDecoderSequenceReach abiDecoderReservation
  abiDecoderDynamicLoopSetup abiDecoderMemberBound abiDecoderContract
  abiEncoder emitHelper venomInst
  abiDecoderBytesBound abiDecoderGuard abiDecoderRange instIdxIndep
  abiDecoderComplexHead compileEnv venomState emitHelperProps exprLoweringProps
  venomExecSemantics venomExecProofs venomInstProofs words arithmetic rich_list list

Theorem abi_decode_complex_head_guard_revert:
  abi_decode_complex_head_guard src hi k st = ((),st') /\
  hi <> Lit 0w /\ eval_operand src s = SOME (n2w p) /\
  eval_operand hi s = SOME (n2w H) /\
  p < dimword(:256) /\ k < dimword(:256) /\ H < dimword(:256) /\
  H < p+k /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t
Proof
  Cases_on `hi = Lit 0w` >- simp[] >>
  simp[abi_decode_complex_head_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  rename1 `emit_op ADD [src; Lit (n2w k)] st = (e,c1)` >>
  `eval_operand (Lit (n2w k)) s = SOME (n2w k)` by simp[eval_operand_def] >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  `eval_operand src s1 = SOME (n2w p) /\
   eval_operand hi s1 = SOME (n2w H)` by metis_tac[] >>
  `w2n (n2w (p+k) : bytes32) < w2n (n2w p : bytes32) \/
   w2n (n2w H : bytes32) < w2n (n2w (p+k) : bytes32)` by
    (Cases_on `p+k < dimword(:256)` >> simp[w2n_n2w] >>
     `p+k < 2 * dimword(:256)` by decide_tac >>
     ` (k+p) MOD dimword(:256) = k+p-dimword(:256)` by
       (irule MOD_UNIQUE >> qexists_tac `1` >> decide_tac) >>
     simp[Once ADD_COMM] >> decide_tac) >>
  rule_assum_tac (REWRITE_RULE [word_add_n2w]) >>
  `?t. run_inst_seq (emitted_insts c1 st') s1 = Abort Revert_abort t` by
    (irule abi_decode_range_check_revert >>
     simp[] >> qexistsl_tac [`e`, `n2w H`, `hi`, `n2w p`, `n2w (p+k)`, `src`] >> simp[]) >>
  drule compile_abi_decode_range_check_shape >> strip_tac >>
  drule_all run_inst_seq_emit_extend >> simp[]
QED

Theorem abi_decode_complex_head_guard_prefix_shape:
  abi_decode_complex_head_guard src hi k st = ((),st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  inst_extends st st' /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st')
Proof
  strip_tac >> drule abi_decoder_complex_guard_code >> strip_tac >>
  drule abi_decode_complex_head_guard_shape >> strip_tac >>
  `inst_extends st st'` by
    (gvs[inst_extends_def, IS_PREFIX_APPEND, emitted_insts_def, DROP_LENGTH_APPEND]) >>
  simp[] >> fs[EVERY_MEM]
QED

Theorem composite_prefix_halted[local]:
  !is s t. EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) is /\
  run_inst_seq is s = OK t ==> t.vs_halted = s.vs_halted
Proof
  Induct >> simp[run_inst_seq_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `step_inst_base h s` >> gvs[] >>
  metis_tac[step_preserves_halted, step_inst_non_invoke]
QED

Theorem abi_decode_complex_head_guard_fetched_outcome:
  abi_decode_complex_head_guard src hi k st = ((),st') /\
  hi <> Lit 0w /\ eval_operand src s = SOME (n2w p) /\
  eval_operand hi s = SOME (n2w H) /\
  p < dimword(:256) /\ k < dimword(:256) /\ H < dimword(:256) /\
  fresh_vars_wrt st s /\ fn_has_code st st' func /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  (p+k <= H /\ ?t. decoder_straight_prefix func s t /\
    t.vs_current_bb = st'.cs_current_bb /\ t.vs_inst_idx = LENGTH st'.cs_current_insts /\
    fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    abi_decoder_address_frame st.cs_next_var s t) \/
  (H < p+k /\ ?encoded ix.
    run_inst_seq (emitted_insts st st') s = Abort Revert_abort encoded /\
    run_from 0 ctx func s = Abort Revert_abort (encoded with vs_inst_idx := ix))
Proof
  strip_tac >> drule abi_decode_complex_head_guard_prefix_shape >> strip_tac >>
  Cases_on `p+k <= H`
  >- (disj1_tac >> simp[] >>
      `?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
        (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
        t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
        t.vs_data_section = s.vs_data_section /\ inst_extends st st'` by
        (irule abi_decode_complex_head_guard_sequence >>
         simp[] >> qexistsl_tac [`k`, `hi`, `p`, `src`] >> simp[] >>
         qexists_tac `H` >> simp[]) >>
      drule abi_decode_complex_head_guard_shape >> strip_tac >>
      drule_all abi_decode_sequence_allocation_frame >> strip_tac >>
      drule_all composite_prefix_halted >> strip_tac >>
      drule_all abi_decoder_run_sequence_prefix >> strip_tac >>
      qexists_tac `t'` >>
      gvs[abi_decoder_address_frame_def, fresh_vars_wrt_def, eval_op_inst_idx]) >>
  disj2_tac >> `H < p+k` by decide_tac >> simp[] >>
  drule_all abi_decode_complex_head_guard_revert >> strip_tac >>
  drule_all abi_decoder_run_sequence_abort >> strip_tac >>
  metis_tac[]
QED

Theorem abi_decode_ptr_bound_revert:
  compile_abi_decode_ptr_bound ptr_op parent hi st = ((),st') /\
  eval_operand ptr_op s = SOME q /\ eval_operand parent s = SOME p /\
  eval_operand hi s = SOME h /\ fresh_vars_wrt st s /\
  (w2n q < w2n p \/ w2n h < w2n q) ==>
  ?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
  pairarg_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rename1 `emit_op LT [ptr_op;parent] st = (underflow,c1)` >>
  rename1 `emit_op GT [ptr_op;hi] c1 = (above,c2)` >>
  rename1 `emit_op OR [underflow;above] c2 = (bad,c3)` >>
  rename1 `emit_op ISZERO [bad] c3 = (ok,c4)` >>
  drule_all emit_op_LT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  `eval_operand ptr_op s1 = SOME q /\ eval_operand hi s1 = SOME h` by metis_tac[] >>
  drule_all emit_op_GT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  `eval_operand underflow s2 = SOME (bool_to_word (w2n q < w2n p))` by metis_tac[] >>
  drule_all emit_op_OR_correct >> strip_tac >>
  `bool_to_word (w2n q < w2n p) || bool_to_word (w2n h < w2n q) = (1w:bytes32)` by
    (Cases_on `w2n q < w2n p` >> Cases_on `w2n h < w2n q` >>
     gvs[bool_to_word_def, WORD_OR_CLAUSES, WORD_OR_IDEM]) >>
  gvs[GREATER_DEF] >>
  rename1 `run_inst_seq (emitted_insts c2 c3) s2 = OK s3` >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c3 c4) s3 = OK s4` >>
  gvs[bool_to_word_def] >>
  drule_all emit_void_ASSERT_revert_full >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  ntac 3 (drule_all abi_decode_sequence_chain >> strip_tac) >>
  drule_all run_inst_seq_emit_extend >> simp[]
QED

Theorem abi_decode_ptr_bound_extends:
  compile_abi_decode_ptr_bound ptr_op parent hi st = ((),st') ==> inst_extends st st'
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  metis_tac[inst_extends_trans]
QED

Theorem abi_decode_dynamic_member_pointer_revert:
  compile_getelemptr_abi src T off opc base_op hi st = (member_op,st') /\
  hi <> Lit 0w /\ abi_decode_source_opcode opc /\
  eval_operand src s = SOME (n2w p) /\ eval_operand base_op s = SOME (n2w B) /\
  abi_decode_load opc (n2w (B+(p+off)):bytes32) s = n2w delta /\
  p < dimword(:256) /\ delta < dimword(:256) /\ w2n h < p+delta /\
  eval_operand hi s = SOME h /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t
Proof
  strip_tac >>
  qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
  asm_simp_tac bool_ss [abi_decode_bounded_member_phases, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `compile_getelemptr_abi src T off opc base_op (Lit 0w) st = (member_op,c1)` >>
  rename1 `compile_abi_decode_ptr_bound member_op src hi c1 = (u,st')` >>
  Cases_on `u` >> gvs[] >>
  mp_tac (Q.INST [`st'` |-> `c1`, `sb` |-> `p`, `src_base` |-> `B`,
    `payload_off` |-> `delta`] abi_decode_dynamic_member_pointer_sentinel) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  `eval_operand src s1 = SOME (n2w p)` by metis_tac[] >>
  `w2n (n2w (p+delta):bytes32) < w2n (n2w p:bytes32) \/
    w2n h < w2n (n2w (p+delta):bytes32)` by
    (Cases_on `p+delta < dimword (:256)`
     >- simp[w2n_n2w] >>
     `p+delta < 2*dimword(:256)` by decide_tac >>
     `(delta+p) MOD dimword(:256) = delta+p-dimword(:256)` by
       (irule MOD_UNIQUE >> qexists_tac `1` >> decide_tac) >>
     simp[w2n_n2w] >> decide_tac) >>
  `eval_operand hi s1 = SOME h` by metis_tac[] >>
  `?t. run_inst_seq (emitted_insts c1 st') s1 = Abort Revert_abort t` by
    (irule abi_decode_ptr_bound_revert >> simp[] >>
     qexistsl_tac [`h`, `hi`, `n2w p`, `src`, `member_op`, `n2w (p+delta)`] >> simp[]) >>
  `inst_extends c1 st'` by
    (qpat_x_assum `compile_abi_decode_ptr_bound _ _ _ _ = _` mp_tac >>
     simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
     imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
     metis_tac[inst_extends_trans]) >>
  drule_all run_inst_seq_emit_extend >> simp[]
QED

Theorem abi_decode_member_pointer_prefix_shape:
  compile_getelemptr_abi src dyn off MLOAD base_op hi st = (member_op,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  inst_extends st st' /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    ~is_alloca_op i.inst_opcode) (emitted_insts st st')
Proof
  Cases_on `dyn` >> Cases_on `hi = Lit 0w` >> Cases_on `base_op = Lit 0w` >>
  simp[compile_getelemptr_abi_def, compile_abi_dec_addr_def,
    compile_abi_decode_ptr_bound_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def,
    emit_void_def, fresh_var_def, fresh_id_def, emit_def, emitted_insts_def,
    inst_extends_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, is_terminator_def, is_alloca_op_def, mk_inst_def]
QED

Theorem composite_pointer_sequence_fetched[local]:
  compile_getelemptr_abi src dyn off MLOAD base_op hi st = (member_op,st') /\
  run_inst_seq (emitted_insts st st') s = OK t /\
  eval_operand member_op t = SOME w /\ fresh_vars_wrt st' t /\
  (!op v. eval_operand op s = SOME v ==> eval_operand op t = SOME v) /\
  t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_data_section = s.vs_data_section /\ fn_has_code st st' func /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?u. decoder_straight_prefix func s u /\
    u.vs_current_bb = st'.cs_current_bb /\ u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    eval_operand member_op u = SOME w /\ fresh_vars_wrt st' u /\
    (!op v. eval_operand op s = SOME v ==> eval_operand op u = SOME v) /\
    abi_decoder_address_frame st.cs_next_var s u
Proof
  strip_tac >> drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st') /\
   EVERY (\i. ~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode)
    (emitted_insts st st')` by fs[EVERY_MEM] >>
  drule_all abi_decode_sequence_allocation_frame >> strip_tac >>
  drule_all composite_prefix_halted >> strip_tac >>
  drule_all abi_decoder_run_sequence_prefix >> strip_tac >>
  qexists_tac `t'` >>
  gvs[abi_decoder_address_frame_def, fresh_vars_wrt_def, eval_op_inst_idx]
QED

Theorem abi_decode_complex_static_child_pointer_fetched:
  compile_getelemptr_abi src F off MLOAD base_op hi st = (member_op,st') /\
  eval_operand src s = SOME (n2w p) /\ p+off < dimword(:256) /\
  fresh_vars_wrt st s /\ fn_has_code st st' func /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t. decoder_straight_prefix func s t /\
    t.vs_current_bb = st'.cs_current_bb /\ t.vs_inst_idx = LENGTH st'.cs_current_insts /\
    eval_operand member_op t = SOME (n2w (p+off)) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    abi_decoder_address_frame st.cs_next_var s t
Proof
  strip_tac >> drule_all abi_decode_static_member_pointer >> strip_tac >>
  drule_all composite_pointer_sequence_fetched >> simp[]
QED

Theorem abi_decode_complex_dynamic_child_pointer_fetched:
  compile_getelemptr_abi src T off MLOAD base_op hi st = (member_op,st') /\
  base_op <> Lit 0w /\ hi <> Lit 0w /\
  eval_operand src s = SOME(n2w p) /\ eval_operand base_op s = SOME(n2w B) /\
  eval_operand hi s = SOME(n2w H) /\ p+off+32 <= H /\ B+H < dimword(:256) /\
  delta = w2n (abi_decode_load MLOAD (n2w (B+p+off):bytes32) s) /\
  fresh_vars_wrt st s /\ fn_has_code st st' func /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  (p+delta <= H /\ ?t. decoder_straight_prefix func s t /\
    t.vs_current_bb = st'.cs_current_bb /\ t.vs_inst_idx = LENGTH st'.cs_current_insts /\
    eval_operand member_op t = SOME(n2w (p+delta)) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    abi_decoder_address_frame st.cs_next_var s t) \/
  (H < p+delta /\ ?encoded ix.
    run_inst_seq (emitted_insts st st') s = Abort Revert_abort encoded /\
    run_from 0 ctx func s = Abort Revert_abort (encoded with vs_inst_idx := ix))
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  `abi_decode_load MLOAD (n2w (B+(p+off)):bytes32) s = n2w delta` by
    asm_simp_tac bool_ss [ADD_ASSOC, n2w_w2n] >>
  `p < dimword(:256) /\ delta < dimword(:256)` by
    (conj_tac >- decide_tac >> asm_simp_tac bool_ss [w2n_lt]) >>
  `H < dimword(:256)` by decide_tac >>
  `w2n (n2w H:bytes32) = H` by simp[w2n_n2w] >>
  Cases_on `p+delta <= H`
  >- (disj1_tac >> simp[] >>
      mp_tac (Q.INST [`sb` |-> `p`, `src_base` |-> `B`, `payload_off` |-> `delta`,
        `opc` |-> `MLOAD`]
        abi_decode_dynamic_member_pointer) >>
      (impl_tac >-
        (asm_simp_tac bool_ss [] >> qexists_tac `H` >>
         qpat_assum `delta = _` (fn th => once_rewrite_tac [GSYM th]) >>
         asm_simp_tac bool_ss [])) >> strip_tac >>
      drule_all composite_pointer_sequence_fetched >> simp[]) >>
  disj2_tac >> `H < p+delta` by decide_tac >> simp[] >>
  `w2n (n2w H:bytes32) < p+delta` by
    (qpat_assum `w2n _ = H` (fn th => pure_rewrite_tac [th]) >>
     first_assum ACCEPT_TAC) >>
  drule_all abi_decode_dynamic_member_pointer_revert >> strip_tac >>
  drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st')` by fs[EVERY_MEM] >>
  drule_all abi_decoder_run_sequence_abort >> strip_tac >> metis_tac[]
QED

Theorem abi_decode_complex_child_pointer_fetched_outcome:
  compile_getelemptr_abi src dyn off MLOAD base_op hi st = (member_op,st') /\
  base_op <> Lit 0w /\ hi <> Lit 0w /\
  eval_operand src s = SOME(n2w p) /\ eval_operand base_op s = SOME(n2w B) /\
  eval_operand hi s = SOME(n2w H) /\ p+off+32 <= H /\ B+H < dimword(:256) /\
  fresh_vars_wrt st s /\ fn_has_code st st' func /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ((~dyn \/ p+w2n(abi_decode_load MLOAD (n2w(B+p+off):bytes32) s) <= H) /\ ?t. decoder_straight_prefix func s t /\
    t.vs_current_bb = st'.cs_current_bb /\ t.vs_inst_idx = LENGTH st'.cs_current_insts /\
    eval_operand member_op t =
      SOME(n2w (if dyn then p+w2n(abi_decode_load MLOAD (n2w(B+p+off):bytes32) s)
                else p+off)) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    abi_decoder_address_frame st.cs_next_var s t) \/
  (dyn /\ H < p+w2n(abi_decode_load MLOAD (n2w(B+p+off):bytes32) s) /\ ?encoded ix.
    run_inst_seq (emitted_insts st st') s = Abort Revert_abort encoded /\
    run_from 0 ctx func s = Abort Revert_abort (encoded with vs_inst_idx := ix))
Proof
  strip_tac >> Cases_on `dyn`
  >- (asm_simp_tac bool_ss [] >>
      irule abi_decode_complex_dynamic_child_pointer_fetched >>
      simp[] >> qexistsl_tac [`B`, `base_op`, `hi`, `off`, `src`] >> simp[]) >>
  asm_simp_tac bool_ss [] >>
  irule abi_decode_complex_static_child_pointer_fetched >>
  `p+off < dimword(:256)` by decide_tac >> simp[] >>
  qexistsl_tac [`base_op`, `hi`, `src`] >> simp[]
QED
