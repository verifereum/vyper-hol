(* Reify the selected user read while retaining all memory-label bytes. *)
Theory asmOwnDecodeReadReify
Ancestors
  asmOwnDecodeReadValue asmSymBridge asmSymForwardOwn asmOpSim asmSem
  list arithmetic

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
