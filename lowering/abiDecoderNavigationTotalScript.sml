(* Total guarded navigation over arbitrary bounded ABI memory. *)
Theory abiDecoderNavigationTotal
Ancestors
  abiDecoderAbortReentry abiDecoderReentryPointer abiDecoderReentry
  abiDecoderVarExtend exprSimAbiDecodeCompositePrefix abiDecoderMemberBound
  abiDecoderGuard abiDecoderGuards abiDecoderContract abiDecoderRange
  abiEncoder emitHelper emitHelperProps exprLoweringProps compileEnv
  venomExecSemantics venomState words arithmetic

Theorem abi_decode_ge_guard_reverts:
  abi_decode_ge_guard a b st = ((),st') /\
  eval_operand a s = SOME va /\ eval_operand b s = SOME vb /\
  w2n va < w2n vb /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t
Proof
  simp[abi_decode_ge_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `emit_op LT [a;b] st = (oob,c1)` >>
  rename1 `emit_op ISZERO [oob] c1 = (ok,c2)` >>
  drule_all emit_op_LT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  gvs[bool_to_word_def] >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  gvs[bool_to_word_def] >>
  drule_all emit_void_ASSERT_revert_full >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  drule_all abi_decode_sequence_chain >> strip_tac >>
  drule_all run_inst_seq_emit_extend >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem abi_decode_ge_guard_total:
  abi_decode_ge_guard a b st = ((),st') /\
  eval_operand a s = SOME va /\ eval_operand b s = SOME vb /\
  fresh_vars_wrt st s ==>
  (?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t) \/
  (w2n vb <= w2n va /\
   ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
     (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
     t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
     t.vs_data_section = s.vs_data_section)
Proof
  strip_tac >> Cases_on `w2n vb <= w2n va`
  >- (disj2_tac >> simp[] >> drule_all abi_decode_ge_guard_sequence >> simp[]) >>
  disj1_tac >> irule abi_decode_ge_guard_reverts >>
  reverse conj_tac >- simp[] >>
  qexistsl [`a`,`b`,`va`,`vb`] >> simp[]
QED

Theorem abi_decode_dynamic_member_total:
  compile_getelemptr_abi src T off opc base_op hi st = (member_op,st') /\
  hi <> Lit 0w /\ abi_decode_source_opcode opc /\
  eval_operand hi s = SOME h /\ eval_operand src s = SOME (n2w sb) /\
  eval_operand base_op s = SOME (n2w src_base) /\
  abi_decode_load opc (n2w (src_base + (sb + off)) : bytes32) s = n2w payload_off /\
  sb < dimword (:256) /\ payload_off < dimword (:256) /\ fresh_vars_wrt st s ==>
  (?t. run_inst_seq (emitted_insts st st') s = Abort Revert_abort t) \/
  (sb + payload_off <= w2n h /\
   ?t. run_inst_seq (emitted_insts st st') s = OK t /\
     eval_operand member_op t = SOME (n2w (sb + payload_off)) /\
     fresh_vars_wrt st' t /\
     (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
     t.vs_memory = s.vs_memory /\ t.vs_call_ctx = s.vs_call_ctx /\
     t.vs_data_section = s.vs_data_section)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `sb+payload_off <= w2n h`
  >- (disj2_tac >> asm_rewrite_tac [] >>
      Q.SUBGOAL_THEN
        `hi = Lit 0w \/ ?hb. eval_operand hi s = SOME (n2w hb) /\
          sb+payload_off <= hb /\ hb < dimword (:256)` assume_tac
      >- (disj2_tac >> qexists_tac `w2n (h:bytes32)` >> simp[w2n_lt]) >>
      drule_all abi_decode_dynamic_member_pointer >> strip_tac >>
      qexists_tac `t` >> asm_rewrite_tac []) >>
  disj1_tac >>
  `w2n h < sb+payload_off` by decide_tac >>
  drule_all abi_decode_dynamic_member_pointer_revert >> simp[]
QED

Theorem abi_decode_dynamic_member_total_reentry:
  compile_getelemptr_abi src T off opc base_op hi st = (member_op,st') /\
  hi <> Lit 0w /\ abi_decode_source_opcode opc /\
  eval_operand hi initial = SOME h /\ eval_operand src initial = SOME (n2w sb) /\
  eval_operand base_op initial = SOME (n2w src_base) /\
  abi_decode_load opc (n2w (src_base + (sb + off)) : bytes32) initial = n2w payload_off /\
  sb < dimword (:256) /\ payload_off < dimword (:256) /\
  abi_decoder_operand_live st.cs_next_var hi /\ abi_decoder_operand_live st.cs_next_var src /\
  abi_decoder_operand_live st.cs_next_var base_op /\
  st'.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  (?t. run_inst_seq (emitted_insts st st') initial = Abort Revert_abort t) \/
  (sb + payload_off <= w2n h /\
   ?t. run_inst_seq (emitted_insts st st') initial = OK t /\
     eval_operand member_op t = SOME (n2w (sb + payload_off)) /\
     fresh_vars_wrt limit_st t /\
     (!op w. abi_decoder_operand_live st.cs_next_var op /\
       eval_operand op initial = SOME w ==> eval_operand op t = SOME w) /\
     t.vs_memory = initial.vs_memory /\ t.vs_call_ctx = initial.vs_call_ctx /\
     t.vs_data_section = initial.vs_data_section)
Proof
  strip_tac >>
  `eval_operand hi (abi_decoder_prune_vars st.cs_next_var initial) = SOME h /\
   eval_operand src (abi_decoder_prune_vars st.cs_next_var initial) = SOME (n2w sb)` by
    asm_simp_tac bool_ss [abi_decoder_prune_eval] >>
  `eval_operand base_op (abi_decoder_prune_vars st.cs_next_var initial) = SOME (n2w src_base)` by
    asm_simp_tac bool_ss [abi_decoder_prune_eval] >>
  `abi_decode_load opc (n2w (src_base + (sb + off)) : bytes32)
     (abi_decoder_prune_vars st.cs_next_var initial) = n2w payload_off` by
    fs[abi_decode_load_def, abi_decode_source_def, abi_decoder_prune_vars_def, mload_def] >>
  `fresh_vars_wrt st (abi_decoder_prune_vars st.cs_next_var initial)` by
    irule abi_decoder_prune_fresh >>
  drule_all abi_decoder_member_pointer_code >> strip_tac >>
  drule_all abi_decode_dynamic_member_total >> strip_tac
  >- (disj1_tac >> drule_all abi_decoder_sequence_revert_reentry >> simp[]) >>
  disj2_tac >> simp[] >>
  drule_all abi_decoder_sequence_reentry_prefix >> strip_tac >>
  drule_all abi_decoder_vars_extend_eval >> strip_tac >>
  drule_all abi_decoder_vars_extend_observations >> strip_tac >>
  goal_assum (drule_at Any) >> gvs[abi_decoder_prune_vars_def]
QED
