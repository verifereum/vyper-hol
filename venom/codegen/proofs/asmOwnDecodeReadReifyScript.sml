(* Reify the selected user read while retaining all memory-label bytes. *)
Theory asmOwnDecodeReadReify
Ancestors
  asmOwnDecodeReadValue asmSymBridge asmSymForwardOwn asmOpSim asmSem
  asmSymSem asmIR keccak list arithmetic


Overload own_decode_read_extent = ``\(off:bytes32) (read_size:bytes32 option).
  case read_size of NONE => w2n off + 32
  | SOME sz => if sz = 0w then 0 else w2n off + w2n sz``

Triviality own_decode_mload_step:
  b.as_stack = off :: rest ==>
  asm_step lo otp (AsmOp "MLOAD") b =
  AsmOK (asm_next (b with
    <|as_memory := asm_expand_memory (w2n off + 32) b.as_memory;
      as_stack := word_of_bytes T (0w:bytes32)
        (TAKE 32 (DROP (w2n off) (asm_expand_memory (w2n off + 32) b.as_memory))) :: rest|>))
Proof
  simp[asm_step_asmop, asm_step_op_mload, asm_mload_def]
QED

Theorem own_decode_read_step:
  b.as_stack = own_decode_read_args off read_size ++ rest ==>
  ?w. asm_step lo otp (own_decode_read_opcode read_size) b =
    AsmOK (asm_next (b with
      <|as_memory := asm_expand_memory (own_decode_read_extent off read_size) b.as_memory;
        as_stack := w :: rest|>))
Proof
  Cases_on `read_size` >> strip_tac
  >- (fs[own_decode_read_opcode_def, own_decode_read_args_def] >>
      qexists_tac `word_of_bytes T (0w:bytes32) (TAKE 32
        (DROP (w2n off) (asm_expand_memory (w2n off + 32) b.as_memory)))` >>
      mp_tac (Q.INST [`off` |-> `off`, `rest` |-> `rest`] own_decode_mload_step) >>
      simp[asm_next_def, asm_state_component_equality]) >>
  simp[own_decode_read_opcode_def, own_decode_read_args_def,
       asm_step_asmop, asm_step_op_def, asm_step_arith_def,
       asm_step_compare_def, asm_step_bitwise_def, asm_step_memory_def,
       asm_step_control_def, asm_step_extcall_def, asm_step_copy_def,
       asm_step_context_def, asm_sha3_def] >>
  Cases_on `x = 0w` >> simp[asm_expand_memory_def, asm_next_def, asm_state_component_equality]
QED

Theorem own_decode_read_patched_rel:
  asm_sym_rel_own lo g env own b ss /\
  b.as_stack = own_decode_read_args off read_size ++ rest ==>
  asm_sym_rel_own lo g env own
    (asm_next (b with
      <|as_memory := asm_expand_memory (own_decode_read_extent off read_size) b.as_memory;
        as_stack := w :: rest|>))
    (own_decode_read_result off read_size w ss)
Proof
  strip_tac >>
  `LIST_REL (\sv u. sval_conc lo sv = SOME u)
      (DROP (LENGTH (own_decode_read_args off read_size)) ss.sym_stack) rest /\
    ss.sym_base.as_stack = []` by
    (Cases_on `read_size` >> fs[asm_sym_rel_own_def, own_decode_read_args_def, LIST_REL_CONS2]) >>
  mp_tac (Q.INST [
      `cs` |-> `b`, `ss` |-> `ss`, `tail` |-> `rest`,
      `k` |-> `LENGTH (own_decode_read_args off read_size)`,
      `n` |-> `own_decode_read_extent off read_size`,
      `vals` |-> `[w:bytes32]`, `events` |-> `[]`]
    (Q.SPECL [`lo`, `\code. asm_data_env_lo_ok lo g env own /\ code = own`]
       related_expanded_stack_next_core)) >>
  simp[asm_sym_rel_core_own, sym_lift_def] >>
  Cases_on `read_size`
  >- (Cases_on `ss.sym_stack` >>
      fs[own_decode_read_result_def, own_decode_read_args_def, own_decode_read_value_def,
         asm_next_def, asm_sym_rel_own_def, sval_conc_def] >> metis_tac[]) >>
  Cases_on `x = 0w` >> Cases_on `ss.sym_stack` >>
  fs[own_decode_read_result_def, own_decode_read_args_def, own_decode_read_value_def,
     asm_next_def, asm_sym_rel_own_def, asm_expand_memory_def, sval_conc_def] >>
  metis_tac[]
QED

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
  strip_tac >> simp[LET_THM] >>
  qabbrev_tac `mem = asm_expand_memory (w2n off + 32) b.as_memory` >>
  qabbrev_tac `w = word_of_bytes T (0w:bytes32) (TAKE 32 (DROP (w2n off) mem))` >>
  qexists_tac `asm_next (b with <|as_memory := mem; as_stack := w :: rest|>)` >>
  conj_tac
  >- (once_rewrite_tac[arithmeticTheory.ONE] >>
      simp[Abbr `w`, Abbr `mem`, asm_steps_def] >>
      mp_tac (Q.INST [`off` |-> `off`, `rest` |-> `rest`,
        `otp` |-> `build_offset_to_pc g`] own_decode_mload_step) >>
      simp[asm_next_def, asm_state_component_equality]) >>
  simp[asm_next_def, asm_state_component_equality] >>
  `!v. asm_sym_rel_own lo g env own
      (asm_next (b with <|as_memory := mem; as_stack := v :: rest|>))
      (own_decode_read_value off v ss)` by
    (gen_tac >>
     mp_tac (Q.INST [`read_size` |-> `NONE`, `w` |-> `v`] own_decode_read_patched_rel) >>
     simp[Abbr `mem`, own_decode_read_args_def, own_decode_read_result_def,
          asm_next_def, asm_state_component_equality]) >>
  conj_tac
  >- (first_x_assum (qspec_then `w` mp_tac) >> simp[asm_next_def]) >>
  gen_tac >> first_x_assum (qspec_then `x` mp_tac) >>
  simp[asm_next_def, asm_state_component_equality]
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
  strip_tac >>
  mp_tac (Q.INST [`otp` |-> `build_offset_to_pc g`, `b` |-> `b`] own_decode_read_step) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `w` assume_tac) >>
  qexistsl_tac [`w`, `asm_next (b with
    <|as_memory := asm_expand_memory (own_decode_read_extent off read_size) b.as_memory;
      as_stack := w :: rest|>)`] >>
  conj_tac
  >- (PURE_REWRITE_TAC [arithmeticTheory.ONE, asm_steps_def] >>
      asm_rewrite_tac[] >> simp[]) >>
  simp[asm_next_def, asm_state_component_equality] >>
  gen_tac >> drule_all own_decode_read_patched_rel >>
  disch_then (qspec_then `x` mp_tac) >> simp[asm_next_def, asm_state_component_equality]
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

Theorem own_decode_read_concrete_stack:
  asm_sym_rel_own lo p env own b ss /\
  ss.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk ==>
  ?rest. b.as_stack = own_decode_read_args off read_size ++ rest
Proof
  strip_tac >>
  `LIST_REL (\sv w. sval_conc lo sv = SOME w) ss.sym_stack b.as_stack` by
    fs[asm_sym_rel_own_def] >>
  Cases_on `read_size` >>
  gvs[own_decode_read_args_def, LIST_REL_CONS1, sval_conc_def]
QED
