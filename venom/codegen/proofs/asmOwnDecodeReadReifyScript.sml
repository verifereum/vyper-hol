(* Reify the selected user read while retaining all memory-label bytes. *)
Theory asmOwnDecodeReadReify
Ancestors
  asmOwnDecodeReadValue asmSymBridge asmSymForwardOwn asmOpSim asmSem
  keccak list arithmetic

Theorem own_decode_read_value_reify:
  asm_sym_rel_own lo g env own b ss /\
  b.as_pc < LENGTH g /\ EL b.as_pc g = AsmOp "MLOAD" /\
  b.as_stack = off :: rest ==>
  let mem = asm_expand_memory (w2n off + 32) b.as_memory in
  let w = word_of_bytes T (0w:bytes32) (TAKE 32 (DROP (w2n off) mem)) in
    ?loaded.
      asm_steps lo (build_offset_to_pc g) g 1 b = AsmOK loaded /\
      loaded.as_pc = b.as_pc + 1 /\ loaded.as_stack = w :: rest /\
      loaded.as_memory = mem /\ loaded.as_requests = b.as_requests /\
      loaded.as_call_ctx = b.as_call_ctx /\
      asm_sym_rel_own lo g env own loaded (own_decode_read_value off w ss) /\
      (!x. asm_sym_rel_own lo g env own (loaded with as_stack := x :: rest)
             (own_decode_read_value off x ss))
Proof
  strip_tac >> pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  qabbrev_tac `mem = asm_expand_memory (w2n off + 32) b.as_memory` >>
  qabbrev_tac `w = word_of_bytes T (0w:bytes32) (TAKE 32 (DROP (w2n off) mem))` >>
  qabbrev_tac `loaded = asm_next (b with <|as_stack := w :: rest; as_memory := mem|>)` >>
  qexists `loaded` >> conj_tac
  >- (once_rewrite_tac[arithmeticTheory.ONE] >>
      simp[Abbr `loaded`, Abbr `w`, Abbr `mem`, asm_steps_def,
           asm_step_asmop, asm_step_op_mload, asm_mload_def]) >>
  `!x. asm_sym_rel_own lo g env own (loaded with as_stack := x :: rest)
         (own_decode_read_value off x ss)` by
     (gen_tac >>
      `ss.sym_base.as_pc = b.as_pc` by (drule asm_sym_rel_own_pc >> simp[]) >>
      `LIST_REL (\sv u. sval_conc lo sv = SOME u) (TL ss.sym_stack) rest` by
        fs[asm_sym_rel_own_def, LIST_REL_CONS2] >>
      drule (Q.SPECL [`lo`, `\code. asm_data_env_lo_ok lo g env own /\ code = own`]
        asm_sym_rel_expand_core |> SIMP_RULE bool_ss [asm_sym_rel_core_own]) >>
      disch_then (qspec_then `w2n (off:bytes32) + 32` assume_tac) >>
      qpat_x_assum `asm_sym_rel_own _ _ _ _ (b with as_memory := _) _`
        mp_tac >>
      simp[Abbr `loaded`, Abbr `mem`, own_decode_read_value_def, asm_next_def,
           asm_sym_rel_own_def, sval_conc_def, asm_state_component_equality] >>
      metis_tac[]) >>
  simp[Abbr `loaded`, asm_next_def] >>
  first_x_assum (qspec_then `w` mp_tac) >> simp[asm_next_def]
QED

Theorem own_decode_sha3_value_reify[local]:
  asm_sym_rel_own lo g env own b ss /\
  b.as_pc < LENGTH g /\ EL b.as_pc g = AsmOp "SHA3" /\
  b.as_stack = off :: sz :: rest ==>
  ?w loaded.
    asm_steps lo (build_offset_to_pc g) g 1 b = AsmOK loaded /\
    loaded.as_call_ctx = b.as_call_ctx /\
    loaded.as_stack = w :: rest /\
    (!x. asm_sym_rel_own lo g env own (loaded with as_stack := x :: rest)
      (own_decode_read_result off (SOME sz) x ss))
Proof
  strip_tac >>
  qabbrev_tac `mem = if sz = 0w then b.as_memory else
    asm_expand_memory (w2n off + w2n sz) b.as_memory` >>
  qabbrev_tac `w = word_of_bytes T (0w:bytes32)
    (Keccak_256_w64 (TAKE (w2n sz) (DROP (w2n off) mem)))` >>
  qabbrev_tac `loaded = asm_next (b with <|as_stack := w :: rest; as_memory := mem|>)` >>
  qexistsl_tac [`w`, `loaded`] >> conj_tac
  >- (once_rewrite_tac[arithmeticTheory.ONE] >>
      simp[Abbr `loaded`, Abbr `w`, Abbr `mem`, asm_steps_def, asm_step_asmop,
           asm_step_op_def, asm_step_arith_def, asm_step_compare_def,
           asm_step_bitwise_def, asm_step_memory_def, asm_step_control_def,
           asm_step_extcall_def, asm_step_copy_def, asm_step_context_def,
           asm_sha3_def] >>
      Cases_on `sz = 0w` >> gvs[]) >>
  simp[Abbr `loaded`, asm_next_def] >> gen_tac >>
  `ss.sym_base.as_pc = b.as_pc` by (drule asm_sym_rel_own_pc >> simp[]) >>
  `LIST_REL (\sv u. sval_conc lo sv = SOME u) (DROP 2 ss.sym_stack) rest` by
    fs[asm_sym_rel_own_def, LIST_REL_CONS2] >>
  Cases_on `sz = 0w`
  >- (fs[Abbr `mem`, own_decode_read_result_def, asm_next_def,
         asm_sym_rel_own_def, sval_conc_def, asm_state_component_equality] >>
      metis_tac[]) >>
  drule (Q.SPECL [`lo`, `\code. asm_data_env_lo_ok lo g env own /\ code = own`]
    asm_sym_rel_expand_core |> SIMP_RULE bool_ss [asm_sym_rel_core_own]) >>
  disch_then (qspec_then `w2n (off:bytes32) + w2n (sz:bytes32)` assume_tac) >>
  fs[Abbr `mem`, own_decode_read_result_def, asm_next_def,
     asm_sym_rel_own_def, sval_conc_def, asm_state_component_equality] >>
  metis_tac[]
QED

Theorem own_decode_read_result_reify_arbitrary:
  asm_sym_rel_own lo g env own b ss /\
  b.as_pc < LENGTH g /\ EL b.as_pc g = own_decode_read_opcode read_size /\
  b.as_stack = own_decode_read_args off read_size ++ rest ==>
  ?w loaded.
    asm_steps lo (build_offset_to_pc g) g 1 b = AsmOK loaded /\
    loaded.as_call_ctx = b.as_call_ctx /\ loaded.as_stack = w :: rest /\
    (!x. asm_sym_rel_own lo g env own (loaded with as_stack := x :: rest)
      (own_decode_read_result off read_size x ss))
Proof
  Cases_on `read_size` >>
  simp[own_decode_read_opcode_def, own_decode_read_args_def, own_decode_read_result_def]
  >- (strip_tac >> drule_all own_decode_read_value_reify >>
      simp[] >> metis_tac[]) >>
  strip_tac >> drule_all own_decode_sha3_value_reify >>
  simp[own_decode_read_result_def]
QED

Theorem own_decode_read_result_reify:
  asm_sym_rel_own lo g env own b ss /\
  b.as_pc < LENGTH g /\ EL b.as_pc g = own_decode_read_opcode read_size /\
  b.as_stack = own_decode_read_args off read_size ++ rest ==>
  ?w loaded.
    asm_steps lo (build_offset_to_pc g) g 1 b = AsmOK loaded /\
    loaded.as_call_ctx = b.as_call_ctx /\
    asm_sym_rel_own lo g env own loaded (own_decode_read_result off read_size w ss)
Proof
  strip_tac >> drule_all own_decode_read_result_reify_arbitrary >>
  disch_then (qx_choosel_then [`w`, `loaded`] strip_assume_tac) >>
  qexistsl_tac [`w`, `loaded`] >> simp[] >>
  first_x_assum (qspec_then `w` mp_tac) >>
  qpat_assum `loaded.as_stack = _` (once_rewrite_tac o single o SYM) >>
  simp[asm_state_component_equality]
QED
