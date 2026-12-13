Theory functionInlinerDecodeHeadroom
Ancestors
  decodeAbortDefs dallocaBounds venomLayout venomInst venomState
  words arithmetic list rich_list

Theorem inl_decode_span_pullback_iff:
  (!r.
    (r = c \/ r + z < dimword (:256)) /\
    (c + z < 2 ** 254 ==> r + z < 2 ** 254) ==>
    (r = b \/ r + z < dimword (:256)) /\
    (b + z < 2 ** 254 ==> r + z < 2 ** 254)) <=>
  (c = b \/ c + z < dimword (:256)) /\
  (b + z < 2 ** 254 ==> c + z < 2 ** 254)
Proof
  eq_tac >> strip_tac
  >- (first_x_assum (qspec_then `c` mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem inl_decode_effect_barrier[local]:
  !xs s.
    EVERY (\i. i.inst_opcode <> ASSERT) xs /\
    ~pure_decode_opcode effect.inst_opcode /\ effect.inst_opcode <> ASSERT ==>
    ~pure_decode_run (xs ++ effect::ys) s
Proof
  Induct >> simp[pure_decode_run_def, decode_fault_at_def] >> metis_tac[]
QED

Theorem inl_decode_no_stop_before_effect:
  DROP s.vs_inst_idx bb.bb_instructions = xs ++ effect::ys /\
  EVERY (\i. ~MEM i.inst_opcode [ASSERT; MLOAD; ILOAD; SHA3]) xs /\
  MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  ~decode_abort_prefix_at bb s
Proof
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[] >> decide_tac) >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``HD : instruction list -> instruction``) >>
     `HD (DROP s.vs_inst_idx bb.bb_instructions) =
       EL s.vs_inst_idx bb.bb_instructions` by
       metis_tac[HD_DROP] >>
     Cases_on `xs` >> simp[] >> fs[] >> metis_tac[]) >>
  simp[decode_abort_prefix_at_def] >>
  irule inl_decode_effect_barrier >>
  fs[EVERY_MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]
QED

Theorem inl_decode_no_stop_through_effect:
  DROP start bb.bb_instructions = xs ++ effect::ys /\
  s.vs_inst_idx = skipped + start /\ skipped <= LENGTH xs /\
  EVERY (\i. ~MEM i.inst_opcode [ASSERT; MLOAD; ILOAD; SHA3]) xs /\
  MEM effect.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
  ~decode_abort_prefix_at bb s
Proof
  strip_tac >>
  irule inl_decode_no_stop_before_effect >>
  qexistsl_tac [`effect`, `DROP skipped xs`, `ys`] >>
  simp[GSYM DROP_DROP_T, DROP_APPEND1, EVERY_DROP]
QED

Theorem inl_extend_scratch_ceil32_bound:
  len < 2 ** 64 /\ stride < 2 ** 64 ==>
  ceil32 (32 + len * stride) <= 2 ** 128
Proof
  strip_tac >>
  `len * stride <= (2 ** 64 - 1) * (2 ** 64 - 1)` by
    (irule LESS_MONO_MULT2 >> decide_tac) >>
  `32 + len * stride <= 2 ** 128` by
    (irule LESS_EQ_TRANS >>
     qexists_tac `32 + (2 ** 64 - 1) * (2 ** 64 - 1)` >>
     simp[EVAL ``32 + (2 ** 64 - 1) * (2 ** 64 - 1) <= 2 ** 128``]) >>
  `32 * (2 ** 123) = 2 ** 128:num` by
    (once_rewrite_tac [GSYM (DECIDE ``5 + 123 = 128:num``)] >>
     simp[EXP_ADD, EVAL ``2 ** 5:num``]) >>
  mp_tac (Q.INST [`k` |-> `2 ** 123`, `n` |-> `32 + len * stride`]
    dallocaBoundsTheory.ceil32_le_multiple) >>
  fs[] >> decide_tac
QED

Theorem inl_decode_completed_and_extend_room:
  (seed:num) + 2 ** 129 < 2 ** 254 /\
  completed <= seed + 2 ** 128 /\ scratch <= 2 ** 128 /\
  endpoint <= completed + scratch ==>
  endpoint < 2 ** 254
Proof
  simp[] >> decide_tac
QED
