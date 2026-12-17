(* Total guarded navigation over arbitrary bounded ABI memory. *)
Theory abiDecoderNavigationTotal
Ancestors
  abiDecoderAbortReentry abiDecoderReentryPointer abiDecoderReentry
  abiDecoderVarExtend abiDecoderVarSequence exprSimAbiDecodeCompositePrefix abiDecoderMemberBound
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

(* Member navigation overwrites its own temporaries, so an existing value in
   one of those slots does not affect the bounded selection. *)
Theorem abi_decode_member_pointer_run:
  compile_getelemptr_abi src dyn off MLOAD (Lit 0w) hi st = (out,st') /\
  hi <> Lit 0w /\ eval_operand src s = SOME (n2w p) /\
  eval_operand hi s = SOME (n2w endpoint_n) /\
  p+off < dimword (:256) /\ endpoint_n < dimword (:256) /\
  abi_decoder_operand_live st.cs_next_var src /\
  abi_decoder_operand_live st.cs_next_var hi ==>
  ((dyn /\ endpoint_n < p + w2n (mload (p+off) s)) ==>
    ?u. run_inst_seq (emitted_insts st st') s = Abort Revert_abort u) /\
  ((~dyn \/ p + w2n (mload (p+off) s) <= endpoint_n) ==>
    ?u. run_inst_seq (emitted_insts st st') s = OK u /\
      eval_operand out u =
        SOME (n2w (p + if dyn then w2n (mload (p+off) s) else off)))
Proof
  strip_tac >>
  qabbrev_tac `clean = abi_decoder_prune_vars st.cs_next_var s` >>
  `eval_operand src clean = SOME (n2w p) /\
   eval_operand hi clean = SOME (n2w endpoint_n) /\ fresh_vars_wrt st clean` by
    simp[Abbr `clean`, abi_decoder_prune_eval, abi_decoder_prune_fresh] >>
  qabbrev_tac `delta = w2n (mload (p+off) s)` >>
  `abi_decode_load MLOAD (n2w (0+(p+off)):bytes32) clean = n2w delta` by
    simp[Abbr `clean`, Abbr `delta`, abi_decode_load_def, abi_decode_source_def,
      abi_decoder_prune_vars_def, mload_def, w2n_n2w, LESS_MOD, AC ADD_COMM ADD_ASSOC] >>
  `abi_decode_source_opcode MLOAD /\ eval_operand (Lit 0w) clean = SOME (n2w 0)` by
    simp[abi_decode_source_opcode_def, eval_operand_def] >>
  drule_all abi_decoder_member_pointer_code >> strip_tac >>
  conj_tac
  >- (strip_tac >>
      `w2n (n2w endpoint_n : bytes32) < p + delta` by simp[w2n_n2w, LESS_MOD] >>
      `delta < dimword (:256) /\ p < dimword (:256)` by
        (conj_tac >- simp[Abbr `delta`, w2n_lt] >> decide_tac) >>
      `?u. run_inst_seq (emitted_insts st st') clean = Abort Revert_abort u` by
        (mp_tac (Q.INST [`B` |-> `0`, `s` |-> `clean`,
          `h` |-> `n2w endpoint_n`, `base_op` |-> `Lit 0w`,
          `opc` |-> `MLOAD`, `member_op` |-> `out`]
          abi_decode_dynamic_member_pointer_revert) >> fs[]) >>
      qunabbrev_tac `clean` >>
      drule_all abi_decoder_sequence_revert_reentry >> simp[]) >>
  disch_tac >>
  `dyn ==> eval_operand (Lit 0w) clean = SOME (n2w 0) /\
    abi_decode_load MLOAD (n2w (0+(p+off)):bytes32) clean = n2w delta /\
    p+delta < dimword (:256) /\
    (hi = Lit 0w \/ ?hb. eval_operand hi clean = SOME (n2w hb) /\
      p+delta <= hb /\ hb < dimword (:256))` by
    (strip_tac >> fs[] >>
     qexists_tac `endpoint_n` >> simp[LESS_MOD]) >>
  mp_tac (Q.INST [`s` |-> `clean`, `src_base` |-> `0`, `sb` |-> `p`,
    `payload_off` |-> `delta`, `opc` |-> `MLOAD`, `base_op` |-> `Lit 0w`,
    `member_op` |-> `out`] abi_decoder_member_pointer_sequence) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `abi_decoder_vars_extend s.vs_vars clean s` by
    simp[Abbr `clean`, abi_decoder_prune_extension] >>
  drule_all abi_decoder_sequence_vars_extend >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st st') s = OK reached` >>
  qexists_tac `reached` >> asm_rewrite_tac[] >>
  drule_all_then ACCEPT_TAC abi_decoder_vars_extend_eval
QED
