Theory abiDecoderRange
Ancestors
  abiEncoder emitHelperProps exprLoweringProps compileEnv emitHelper
  venomExecSemantics venomExecProofs venomInst venomState words arithmetic list rich_list
  ptrDiscipline finite_map venomLayout decodeAbortDefs unitShapeDefs
  contextCodegenRel codegenRel loweringStateRelDefs

Theorem abi_decode_ptr_bound_pass:
  compile_abi_decode_ptr_bound checked_op parent hi st = ((),en) /\
  eval_operand checked_op s = SOME q /\ eval_operand parent s = SOME p /\
  eval_operand hi s = SOME h /\
  (!x. checked_op = Var x \/ parent = Var x \/ hi = Var x ==> not_fresh_at st x) /\
  run_inst_seq (emitted_insts st en) s = OK t ==>
  w2n p <= w2n q /\ w2n q <= w2n h
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  gvs[emitted_insts_def] >>
  `!i. not_fresh_at st (STRING #"%"
       (toString (st.cs_next_var+i))) ==> F` by simp[not_fresh_at_def] >>
  `!i. checked_op <> Var (STRING #"%" (toString (st.cs_next_var+i))) /\
       parent <> Var (STRING #"%" (toString (st.cs_next_var+i))) /\
       hi <> Var (STRING #"%" (toString (st.cs_next_var+i)))` by
    metis_tac[] >>
  qpat_assum `!i. checked_op <> Var _ /\ _`
    (qspec_then `0` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  Cases_on `w2n q < w2n p` >> Cases_on `w2n q > w2n h` >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, APPEND] >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
    [Once run_inst_seq_def, DROP_LENGTH_APPEND, mk_inst_def, step_inst_base_opcode_eqs,
     exec_pure1_def, exec_pure2_def, bool_to_word_def, slot_copy_operand_update,
     WORD_OR_IDEM, WORD_OR_CLAUSES])) >>
  strip_tac >> decide_tac
QED

Theorem abi_decode_pure_emit_frame:
  emit_op opc ops st = (v,st') /\
  (opc = ADD \/ opc = MUL \/ opc = GT \/ opc = LT \/ opc = ISZERO) /\
  run_inst_seq (emitted_insts st st') s = OK t ==>
  t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  qpat_x_assum `emit_op _ _ _ = _` kall_tac >>
  qpat_x_assum `st'.cs_current_insts = _` kall_tac >>
  rpt (qpat_x_assum `emitted_insts _ _ = _` SUBST1_TAC) >>
  simp[run_inst_seq_def, mk_inst_def]
  >- (simp[Once step_inst_base_def] >>
      simp[exec_pure2_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[])
  >- (simp[Once step_inst_base_def] >>
      simp[exec_pure2_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[])
  >- (simp[Once step_inst_base_def] >>
      simp[exec_pure2_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[])
  >- (simp[Once step_inst_base_def] >>
      simp[exec_pure2_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[])
  >> simp[Once step_inst_base_def] >>
  simp[exec_pure1_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[]
QED

Theorem abi_decode_AND_emit_frame:
  emit_op AND ops st = (v,st') /\
  run_inst_seq (emitted_insts st st') s = OK t ==>
  t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  qpat_x_assum `emit_op _ _ _ = _` kall_tac >>
  qpat_x_assum `st'.cs_current_insts = _` kall_tac >>
  rpt (qpat_x_assum `emitted_insts _ _ = _` SUBST1_TAC) >>
  simp[run_inst_seq_def, mk_inst_def, Once step_inst_base_def] >>
  simp[exec_pure2_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[]
QED

Theorem abi_decode_OR_emit_frame[local]:
  emit_op OR ops st = (v,st') /\
  run_inst_seq (emitted_insts st st') s = OK t ==>
  t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
  t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  qpat_x_assum `emit_op _ _ _ = _` kall_tac >>
  qpat_x_assum `st'.cs_current_insts = _` kall_tac >>
  rpt (qpat_x_assum `emitted_insts _ _ = _` SUBST1_TAC) >>
  simp[run_inst_seq_def, mk_inst_def, Once step_inst_base_def] >>
  simp[exec_pure2_def, AllCaseEqs(), update_var_def] >> rw[] >> simp[]
QED

Theorem abi_decode_sequence_chain:
  inst_extends st st1 /\ inst_extends st1 st2 /\
  run_inst_seq (emitted_insts st st1) s = OK s1 /\
  run_inst_seq (emitted_insts st1 st2) s1 = OK s2 ==>
  run_inst_seq (emitted_insts st st2) s = OK s2 /\ inst_extends st st2
Proof
  strip_tac >> conj_tac
  >- (irule run_inst_seq_compose_ok >> qexistsl_tac [`s1`, `st1`] >> simp[]) >>
  metis_tac[inst_extends_trans]
QED

Theorem compile_abi_decode_range_check_shape:
  compile_abi_decode_range_check src e hi st = ((),st') ==> inst_extends st st'
Proof
  simp[compile_abi_decode_range_check_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  metis_tac[inst_extends_trans]
QED

Theorem compile_abi_decode_range_check_sequence:
  compile_abi_decode_range_check src e hi st = ((),st') /\
  fresh_vars_wrt st s /\ eval_operand src s = SOME p /\
  eval_operand e s = SOME q /\ eval_operand hi s = SOME h /\
  w2n p <= w2n q /\ w2n q <= w2n h ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section
Proof
  simp[compile_abi_decode_range_check_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rename1 `emit_op LT [e;src] st = (wrapped,c1)` >>
  rename1 `emit_op ISZERO [wrapped] c1 = (no_wrap,c2)` >>
  rename1 `emit_op GT [e;hi] c2 = (oob,c3)` >>
  rename1 `emit_op ISZERO [oob] c3 = (in_bounds,c4)` >>
  rename1 `emit_op AND [no_wrap;in_bounds] c4 = (ok,c5)` >>
  drule_all emit_op_LT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  gvs[bool_to_word_def] >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  gvs[bool_to_word_def] >>
  `eval_operand e s2 = SOME q /\ eval_operand hi s2 = SOME h` by metis_tac[] >>
  drule_all emit_op_GT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c2 c3) s2 = OK s3` >>
  gvs[bool_to_word_def] >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c3 c4) s3 = OK s4` >>
  gvs[bool_to_word_def] >>
  `eval_operand no_wrap s4 = SOME 1w` by metis_tac[] >>
  drule_all emit_op_AND_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c4 c5) s4 = OK s5` >>
  gvs[WORD_AND_IDEM] >> `(1w:bytes32) <> 0w` by simp[] >>
  drule_all emit_void_ASSERT_ok_full >> simp[] >> strip_tac >> gvs[] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `LT`] abi_decode_pure_emit_frame)) >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `GT`] abi_decode_pure_emit_frame)) >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `ISZERO`, `st` |-> `c1`] abi_decode_pure_emit_frame)) >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `ISZERO`, `st` |-> `c3`] abi_decode_pure_emit_frame)) >> strip_tac >>
  `s2.vs_data_section = s1.vs_data_section` by
    (irule (cj 3 abi_decode_pure_emit_frame) >>
     goal_assum (drule_at Any) >> simp[] >>
     goal_assum (drule_at Any) >> simp[]) >>
  drule_all abi_decode_AND_emit_frame >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  ntac 5 (drule_all abi_decode_sequence_chain >> strip_tac) >>
  qexists_tac `s5` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!x v. eval_operand x s4 = SOME v ==> _` irule >>
  qpat_x_assum `!x v. eval_operand x s3 = SOME v ==> _` irule >>
  qpat_x_assum `!x v. eval_operand x s2 = SOME v ==> _` irule >>
  qpat_x_assum `!x v. eval_operand x s1 = SOME v ==> _` irule >>
  metis_tac[]
QED

Theorem compile_abi_decode_end_check_shape:
  compile_abi_decode_end_check e hi st = ((),st') ==> inst_extends st st'
Proof
  simp[compile_abi_decode_end_check_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  metis_tac[inst_extends_trans]
QED

Theorem compile_abi_decode_end_check_sequence:
  compile_abi_decode_end_check e hi st = ((),st') /\
  fresh_vars_wrt st s /\ eval_operand e s = SOME q /\
  eval_operand hi s = SOME h /\ w2n q <= w2n h ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section
Proof
  simp[compile_abi_decode_end_check_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rename1 `emit_op GT [e;hi] st = (oob,c1)` >>
  rename1 `emit_op ISZERO [oob] c1 = (in_bounds,c2)` >>
  drule_all emit_op_GT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  gvs[bool_to_word_def] >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  gvs[bool_to_word_def] >> `(1w:bytes32) <> 0w` by simp[] >>
  drule_all emit_void_ASSERT_ok_full >> simp[] >> strip_tac >> gvs[] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `GT`] abi_decode_pure_emit_frame)) >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `ISZERO`, `st` |-> `c1`] abi_decode_pure_emit_frame)) >>
  strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  ntac 2 (drule_all abi_decode_sequence_chain >> strip_tac) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem compile_abi_decode_ptr_bound_sequence:
  compile_abi_decode_ptr_bound ptr_op parent hi st = ((),st') /\
  fresh_vars_wrt st s /\ eval_operand ptr_op s = SOME q /\
  eval_operand parent s = SOME p /\ eval_operand hi s = SOME h /\
  w2n p <= w2n q /\ w2n q <= w2n h ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section /\ inst_extends st st'
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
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
  gvs[bool_to_word_def] >>
  `eval_operand underflow s2 = SOME 0w` by metis_tac[] >>
  drule_all emit_op_OR_correct >> strip_tac >>
  gvs[WORD_OR_CLAUSES] >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  gvs[bool_to_word_def] >> `(1w:bytes32) <> 0w` by simp[] >>
  drule_all emit_void_ASSERT_ok_full >> simp[] >> strip_tac >> gvs[] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `LT`] abi_decode_pure_emit_frame)) >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `GT`] abi_decode_pure_emit_frame)) >> strip_tac >>
  drule_all abi_decode_OR_emit_frame >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `ISZERO`] abi_decode_pure_emit_frame)) >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  ntac 4 (drule_all abi_decode_sequence_chain >> strip_tac) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem compile_abi_decode_range_check_fragment_shape:
  compile_abi_decode_range_check src e hi st = ((),st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st') /\ inst_extends st st'
Proof
  strip_tac >> drule compile_abi_decode_range_check_shape >> strip_tac >>
  gvs[compile_abi_decode_range_check_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, emit_op_def, emit_void_def, fresh_var_def,
      fresh_id_def, emit_def, emitted_insts_def,
      rich_listTheory.DROP_LENGTH_APPEND, is_terminator_def] >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
  simp[rich_listTheory.DROP_LENGTH_APPEND, is_terminator_def, mk_inst_def]
QED

Theorem compile_abi_decode_end_check_fragment_shape:
  compile_abi_decode_end_check e hi st = ((),st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st st') /\ inst_extends st st'
Proof
  strip_tac >> drule compile_abi_decode_end_check_shape >> strip_tac >>
  gvs[compile_abi_decode_end_check_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, emit_op_def, emit_void_def, fresh_var_def,
      fresh_id_def, emit_def, emitted_insts_def,
      rich_listTheory.DROP_LENGTH_APPEND, is_terminator_def] >>
  pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
  simp[rich_listTheory.DROP_LENGTH_APPEND, is_terminator_def, mk_inst_def]
QED

(* Position guards precede this address formation; word addition itself is
   valid independently of the nonwrapping interval facts used by consumers. *)
Theorem compile_abi_dec_addr_zero:
  compile_abi_dec_addr (Lit 0w) pos st = (pos,st)
Proof
  simp[compile_abi_dec_addr_def, comp_return_def]
QED

Theorem compile_abi_dec_addr_sequence:
  compile_abi_dec_addr base_op pos st = (out,st') /\
  fresh_vars_wrt st s /\ eval_operand base_op s = SOME (n2w B) /\
  eval_operand pos s = SOME (n2w q) ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    eval_operand out t = SOME (n2w (B+q)) /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
    t.vs_data_section = s.vs_data_section
Proof
  Cases_on `base_op = Lit 0w`
  >- (strip_tac >> gvs[compile_abi_dec_addr_zero] >>
      `n2w B = (0w:bytes32)` by metis_tac[eval_operand_def, optionTheory.SOME_11] >>
      qexists_tac `s` >>
      rewrite_tac[GSYM word_add_n2w] >>
      asm_simp_tac (srw_ss()) [WORD_ADD_0, emitted_insts_def, run_inst_seq_def]) >>
  simp[compile_abi_dec_addr_def] >> strip_tac >>
  drule_all emit_op_ADD_correct >> strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`opc` |-> `ADD`] abi_decode_pure_emit_frame)) >> strip_tac >>
  goal_assum (drule_at Any) >> simp[word_add_n2w]
QED


Triviality reloc_var_val_offset:
  FLOOKUP G v = SOME (b,cap) ==>
  (reloc_var_val G reloc v (n2w (b+off)):bytes32) = n2w (reloc v+off)
Proof
  strip_tac >> simp[reloc_var_val_def] >>
  REWRITE_TAC [WORD_EQ_SUB_RADD, word_add_n2w] >> AP_TERM_TAC >> decide_tac
QED

Theorem abi_decode_end_reloc:
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\
  0 < cap /\ src_off <= cap /\ hi_off <= cap /\
  b+cap < 2 ** 254 /\ len <= max_len /\ max_len < 2 ** 254 /\
  (!v. FLOOKUP G v = SOME (b,cap) ==> reloc v+cap < 2 ** 254) /\
  (!u v. FLOOKUP G u = SOME (b,cap) /\ FLOOKUP G v = SOME (b,cap) ==>
         reloc u = reloc v) ==>
  w2n (n2w (b+src_off) + 32w + n2w len : bytes32) = b+src_off+32+len /\
  w2n (reloc_var_val G reloc src (n2w (b+src_off)) + 32w + n2w len) =
    reloc src+src_off+32+len /\
  (w2n (reloc_var_val G reloc src (n2w (b+src_off)) + 32w + n2w len) >
   w2n (reloc_var_val G reloc hi (n2w (b+hi_off))) <=>
   b+src_off+32+len > b+hi_off)
Proof
  strip_tac >>
  `reloc src+cap < 2 ** 254 /\ reloc src = reloc hi` by simp[] >>
  `b+src_off+32+len < dimword(:256) /\
   reloc src+src_off+32+len < dimword(:256) /\
   reloc hi+hi_off < dimword(:256)` by
    (fs[dimword_def, dimindex_256] >> decide_tac) >>
  `reloc_var_val G reloc src (n2w (b+src_off)) = n2w (reloc src+src_off)` by
    (irule reloc_var_val_offset >> simp[]) >>
  `reloc_var_val G reloc hi (n2w (b+hi_off)) = n2w (reloc hi+hi_off)` by
    (irule reloc_var_val_offset >> simp[]) >>
  qpat_x_assum `reloc src = reloc hi` SUBST_ALL_TAC >>
  simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac
QED

(* The first bytestring length read is followed by this bounded suffix. *)
val bytes_bound_suffix = ``
  [mk_inst id0 GT [Var len_var; Lit (n2w max_len)] [over];
   mk_inst id1 ISZERO [Var over] [len_ok];
   mk_inst id2 ASSERT [Var len_ok] [];
   mk_inst id3 ADD [Var src; Lit 32w] [data];
   mk_inst id4 ADD [Var data; Var len_var] [endp];
   mk_inst id5 GT [Var endp; Var hi] [past];
   mk_inst id6 ISZERO [Var past] [end_ok];
   mk_inst id7 ASSERT [Var end_ok] []]``;

val bytes_bound_names = ``[(src:string); hi; len_var; over; len_ok; data; endp; past; end_ok]``;

val bound_steps =
  [Once pure_decode_run_def, Once run_inst_seq_def, mk_inst_def,
   decode_fault_at_def, pure_decode_opcode_def, operand_only_opcode_def,
   step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def, bool_to_word_def,
   eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE];

Triviality bytes_bound_fail:
  code = ^bytes_bound_suffix /\ ALL_DISTINCT ^bytes_bound_names /\
  lookup_var len_var s = SOME w /\ lookup_var src s = SOME start /\
  lookup_var hi s = SOME limit /\
  w2n w <= w2n (n2w max_len : bytes32) /\
  w2n (start+32w+w) > w2n limit ==>
  pure_decode_run (code ++ rest) s
Proof
  simp[ALL_DISTINCT, lookup_var_def] >> strip_tac >> gvs[] >>
  `~(w2n w > max_len MOD dimword(:256))` by decide_tac >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss()) bound_steps))
QED

Triviality bytes_bound_pass:
  code = ^bytes_bound_suffix /\ ALL_DISTINCT ^bytes_bound_names /\
  lookup_var len_var s = SOME w /\ lookup_var src s = SOME start /\
  lookup_var hi s = SOME limit /\
  w2n w <= w2n (n2w max_len : bytes32) /\
  w2n (start+32w+w) <= w2n limit ==>
  (?u. run_inst_seq code s = OK u) /\
  (?t. run_inst_seq (TAKE 5 code) s = OK t /\
       lookup_var endp t = SOME (start+32w+w) /\
       lookup_var hi t = SOME limit)
Proof
  simp[ALL_DISTINCT, lookup_var_def] >> strip_tac >> gvs[] >>
  `~(w2n w > max_len MOD dimword(:256))` by decide_tac >>
  `~(w2n (start+32w+w) > w2n limit)` by decide_tac >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss()) bound_steps))
QED

Theorem abi_decode_bytes_bound_or_stop:
  code = ^bytes_bound_suffix /\ ALL_DISTINCT ^bytes_bound_names /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
  DROP s.vs_inst_idx bb.bb_instructions = code ++ rest /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\
  FLOOKUP G len_var = NONE /\ 0 < cap /\
  src_off <= cap /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  len <= max_len /\ max_len < 2 ** 254 /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\
  lookup_var len_var s = SOME (n2w len) /\
  (~retpc_var func src /\ op_taint tn (Var src) = {}) /\
  (~retpc_var func hi /\ op_taint tn (Var hi) = {}) /\
  (~retpc_var func len_var /\ op_taint tn (Var len_var) = {}) ==>
  (if src_off+32+len <= hi_off then
     (?u. run_inst_seq code s = OK u) /\
     (?t. run_inst_seq (TAKE 5 code) s = OK t /\
          eval_operand (Var endp) t = SOME (n2w (b+src_off+32+len)) /\
          access_ok lo (G |+ (endp,(b,cap))) func (EL 5 code) t)
   else decode_stop G tn func s)
Proof
  strip_tac >>
  `b+src_off+32+len < dimword(:256) /\
   b+hi_off < dimword(:256) /\ len < dimword(:256) /\ max_len < dimword(:256)` by
    (fs[dimword_def, dimindex_256] >> decide_tac) >>
  `w2n (n2w len:bytes32) <= w2n (n2w max_len:bytes32)` by
    simp[w2n_n2w, LESS_MOD] >>
  Cases_on `src_off+32+len <= hi_off` >> simp[]
  >- suspend "pass" >>
  suspend "fail"
QED

Resume abi_decode_bytes_bound_or_stop[pass]:
  `w2n (n2w (b+src_off)+32w+n2w len:bytes32) <= w2n (n2w (b+hi_off):bytes32)` by
    (simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac) >>
  drule_all bytes_bound_pass >> strip_tac >>
  qpat_x_assum `code = _` SUBST_ALL_TAC >>
  conj_tac >- (qexists_tac `u` >> fs[]) >>
  qexists_tac `t` >>
  fs[word_add_n2w, eval_operand_def] >>
  fs[access_ok_def, mk_inst_def, FLOOKUP_UPDATE, eval_operand_def,
     contextCodegenRelTheory.source_memory_read_ranges_def,
     codegenRelTheory.source_memory_write_ranges_def, ALL_DISTINCT] >>
  qexistsl_tac [`b`, `cap`] >>
  simp[w2n_n2w, LESS_MOD] >> decide_tac
QED

Resume abi_decode_bytes_bound_or_stop[fail]:
  `w2n (n2w (b+src_off)+32w+n2w len:bytes32) > w2n (n2w (b+hi_off):bytes32)` by
    (simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac) >>
  `pure_decode_run (code ++ rest) s` by
    (drule_all bytes_bound_fail >> simp[]) >>
  `decode_abort_prefix_at bb s` by
    (irule pure_decode_run_abort_prefix_at >>
     qpat_assum `DROP _ _ = _ ++ _` (pure_once_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  simp[decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def] >>
  map_every qx_gen_tac [`reloc`, `t`] >> strip_tac >>
  `w2n (reloc_var_val G reloc src (n2w (b+src_off)) + 32w + n2w len) >
   w2n (reloc_var_val G reloc hi (n2w (b+hi_off)))` by
    (mp_tac (Q.INST [`G` |-> `G`, `reloc` |-> `reloc`, `src` |-> `src`,
       `hi` |-> `hi`, `max_len` |-> `max_len`, `len` |-> `len`,
       `src_off` |-> `src_off`, `hi_off` |-> `hi_off`,
       `cap` |-> `cap`, `b` |-> `b`] abi_decode_end_reloc) >>
     simp[] >> impl_tac
     >- (rpt strip_tac >>
         qpat_x_assum `!v b sz. FLOOKUP G v = SOME (b,sz) ==> _`
           (qspecl_then [`v`, `b`, `cap`] mp_tac) >> fs[]) >>
     simp[]) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])` by
    (strip_tac >>
     `EL s.vs_inst_idx bb.bb_instructions =
        mk_inst id0 GT [Var len_var; Lit (n2w max_len)] [over]` by
       (qpat_x_assum `DROP _ _ = _ ++ _` mp_tac >>
        simp[Once rich_listTheory.DROP_CONS_EL]) >>
     fs[mk_inst_def]) >>
  `lookup_var src t = SOME (reloc_var_val G reloc src (n2w (b+src_off))) /\
   lookup_var hi t = SOME (reloc_var_val G reloc hi (n2w (b+hi_off))) /\
   lookup_var len_var t = SOME (n2w len)` by
    (qpat_assum `!v. ~retpc_var func v /\ _ ==> _` (fn lookup =>
       map_every (fn name => mp_tac (Q.SPEC name lookup)) [`src`, `hi`, `len_var`]) >>
     simp[] >> simp[Once reloc_var_val_def]) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      ((EL s.vs_inst_idx bb.bb_instructions).inst_opcode = MLOAD \/
       (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = ILOAD \/
       (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SHA3))` by fs[] >>
  simp[] >>
  drule_all (Q.INST [`s` |-> `t`] bytes_bound_fail) >> simp[]
QED

Finalise abi_decode_bytes_bound_or_stop

Triviality member_offset_outside:
  (w2n (p+d:bytes32) < w2n p \/ w2n (h:bytes32) < w2n (p+d)) <=>
  w2n h < w2n p + w2n d
Proof
  `w2n p < dimword (:256) /\ w2n d < dimword (:256) /\ w2n h < dimword (:256)` by
    simp[w2n_lt] >>
  `w2n (p+d) = (w2n p + w2n d) MOD dimword (:256)` by simp[word_add_def, w2n_n2w] >>
  Cases_on `w2n p + w2n d < dimword (:256)` >- (simp[LESS_MOD] >> decide_tac) >>
  `(w2n p + w2n d) MOD dimword (:256) = w2n p + w2n d - dimword (:256)` by
    (irule MOD_UNIQUE >> qexists_tac `1` >> decide_tac) >>
  simp[] >> decide_tac
QED

val member_bound_suffix = ``
  [mk_inst id0 ADD [Var parent; Var offset] [child];
   mk_inst id1 LT [Var child; Var parent] [under];
   mk_inst id2 GT [Var child; Var hi] [over];
   mk_inst id3 OR [Var under; Var over] [bad];
   mk_inst id4 ISZERO [Var bad] [ok];
   mk_inst id5 ASSERT [Var ok] []]``;

val member_bound_names = ``[(parent:string); hi; offset; child; under; over; bad; ok]``;

Triviality member_bound_fail:
  code = ^member_bound_suffix /\ ALL_DISTINCT ^member_bound_names /\
  lookup_var parent s = SOME p /\ lookup_var hi s = SOME h /\
  lookup_var offset s = SOME d /\ w2n h < w2n p + w2n d ==>
  pure_decode_run (code ++ rest) s
Proof
  simp[ALL_DISTINCT, lookup_var_def] >> strip_tac >> gvs[] >>
  `w2n (p+d:bytes32) < w2n p \/ w2n h < w2n (p+d)` by simp[member_offset_outside] >>
  Cases_on `w2n (p+d:bytes32) < w2n p` >> Cases_on `w2n h < w2n (p+d:bytes32)` >>
  gvs[] >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss()) (GREATER_DEF :: WORD_OR_CLAUSES :: WORD_OR_IDEM :: bound_steps)))
QED

Theorem abi_decode_member_bound_stop:
  code = ^member_bound_suffix /\ ALL_DISTINCT ^member_bound_names /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
  DROP s.vs_inst_idx bb.bb_instructions = code ++ rest /\
  FLOOKUP G parent = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\
  FLOOKUP G offset = NONE /\ 0 < cap /\
  p_off <= cap /\ h_off <= cap /\ b+cap < dimword (:256) /\
  lookup_var parent s = SOME (n2w (b+p_off)) /\
  lookup_var hi s = SOME (n2w (b+h_off)) /\
  lookup_var offset s = SOME delta /\ h_off < p_off + w2n delta /\
  (~retpc_var func parent /\ op_taint tn (Var parent) = {}) /\
  (~retpc_var func hi /\ op_taint tn (Var hi) = {}) /\
  (~retpc_var func offset /\ op_taint tn (Var offset) = {}) ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `b+p_off < dimword (:256) /\ b+h_off < dimword (:256)` by decide_tac >>
  `w2n (n2w (b+h_off):bytes32) < w2n (n2w (b+p_off):bytes32) + w2n delta` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `pure_decode_run (code ++ rest) s` by
    (drule_all member_bound_fail >> simp[]) >>
  `decode_abort_prefix_at bb s` by
    (irule pure_decode_run_abort_prefix_at >>
     qpat_assum `DROP _ _ = _ ++ _` (pure_once_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])` by
    (strip_tac >>
     `EL s.vs_inst_idx bb.bb_instructions =
        mk_inst id0 ADD [Var parent; Var offset] [child]` by
       (qpat_x_assum `DROP _ _ = _ ++ _` mp_tac >>
        simp[Once rich_listTheory.DROP_CONS_EL]) >>
     fs[mk_inst_def]) >>
  simp[decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def] >>
  map_every qx_gen_tac [`reloc`, `t`] >> strip_tac >>
  `reloc hi + cap < dimword (:256)` by
    (qpat_x_assum `!v b sz. FLOOKUP G v = SOME (b,sz) ==> _`
       (qspecl_then [`hi`,`b`,`cap`] mp_tac) >> simp[] >> decide_tac) >>
  `reloc parent = reloc hi` by
    (qpat_x_assum `!u v b sz. FLOOKUP G u = SOME (b,sz) /\ _ ==> _`
       (qspecl_then [`parent`,`hi`,`b`,`cap`] mp_tac) >> simp[]) >>
  `reloc parent+p_off < dimword (:256) /\ reloc hi+h_off < dimword (:256)` by decide_tac >>
  `lookup_var parent t = SOME (n2w (reloc parent+p_off)) /\
   lookup_var hi t = SOME (n2w (reloc hi+h_off)) /\
   lookup_var offset t = SOME delta` by
    (qpat_assum `!v. ~retpc_var func v /\ _ ==> _` (fn lookup =>
       map_every (fn name => mp_tac (Q.SPEC name lookup)) [`parent`, `hi`, `offset`]) >>
     simp[reloc_var_val_offset] >> simp[Once reloc_var_val_def]) >>
  `w2n (n2w (reloc hi+h_off):bytes32) <
     w2n (n2w (reloc parent+p_off):bytes32) + w2n delta` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      ((EL s.vs_inst_idx bb.bb_instructions).inst_opcode = MLOAD \/
       (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = ILOAD \/
       (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SHA3))` by fs[] >>
  simp[] >>
  drule_all (Q.INST [`s` |-> `t`] member_bound_fail) >> simp[]
QED
