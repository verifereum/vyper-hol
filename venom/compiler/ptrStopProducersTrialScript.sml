Theory ptrStopProducersTrial
Ancestors
  ptrDiscipline decodeAbortDefs unitShapeDefs venomInst venomState
  venomExecSemantics venomEffects contextCodegenRel memLocDefs venomInstructionLookup
  finite_map list words arithmetic pred_set

Definition clamp_suffix_def:
  clamp_suffix ptr hi len lim esz code <=>
    ?over fits count data end_var late ok i0 i1 i2 i3 i4 i5 i6 i7 i8 rest.
      ALL_DISTINCT [over; fits; count; data; end_var; late; ok] /\
      DISJOINT (set [over; fits; count; data; end_var; late; ok])
               (set [ptr; hi; len]) /\
      code =
        mk_inst i0 GT [Var len; Lit (n2w lim)] [over] ::
        mk_inst i1 ISZERO [Var over] [fits] ::
        mk_inst i2 ASSERT [Var fits] [] ::
        mk_inst i3 MUL [Var len; Lit (n2w esz)] [count] ::
        mk_inst i4 ADD [Var ptr; Lit 32w] [data] ::
        mk_inst i5 ADD [Var data; Var count] [end_var] ::
        mk_inst i6 GT [Var end_var; Var hi] [late] ::
        mk_inst i7 ISZERO [Var late] [ok] ::
        mk_inst i8 ASSERT [Var ok] [] :: rest
End

Definition site_var_def:
  site_var G tn func st b sz v (w:bytes32) <=>
    FLOOKUP G v = SOME (b,sz) /\ op_taint tn (Var v) = {} /\
    ~retpc_var func v /\ lookup_var v st = SOME w
End

Definition length_site_def:
  length_site G tn func st b sz ptr hi lim esz p h <=>
    site_var G tn func st b sz ptr p /\ site_var G tn func st b sz hi h /\
    0 < sz /\ b + sz < 2 ** 254 /\
    b <= w2n p /\ w2n p <= w2n h /\ w2n h <= b + sz /\
    w2n h < w2n p + 32 /\ lim < dimword (:256) /\ lim * esz < 2 ** 254
End

Definition clamp_start_def:
  clamp_start G tn func st bb inst rest b sz ptr hi len lim esz p h <=>
    lookup_block st.vs_current_bb func.fn_blocks = SOME bb /\
    DROP st.vs_inst_idx bb.bb_instructions = inst::rest /\
    clamp_suffix ptr hi len lim esz (inst::rest) /\
    op_taint tn (Var len) <> {} /\ ~retpc_var func len /\
    IS_SOME (lookup_var len st) /\
    length_site G tn func st b sz ptr hi lim esz p h
End

Theorem word_headroom[local]:
  2 ** 254 + 32 + 2 ** 254 < dimword (:256) /\
  2 ** 254 + 2 ** 255 < dimword (:256)
Proof
  REWRITE_TAC [dimword_def, venomLayoutTheory.dimindex_256] >> EVAL_TAC
QED

Theorem shifted_word[local]:
  b <= w2n (w:bytes32) ==>
  w + n2w r - n2w b = n2w (r + (w2n w - b))
Proof
  strip_tac >>
  `n2w (w2n w - b) + n2w b = w` by
    (simp[word_add_n2w] >> imp_res_tac SUB_ADD >> simp[]) >>
  `w - n2w b = n2w (w2n w - b)` by metis_tac[WORD_ADD_EQ_SUB] >>
  ONCE_REWRITE_TAC [WORD_ADD_SUB_SYM] >>
  simp[word_add_n2w, ADD_COMM]
QED

Theorem shifted_site_lookup[local]:
  site_var G tn func st b sz v w /\ b <= w2n w /\
  (!x. ~retpc_var func x /\ op_taint tn (Var x) = {} ==>
       lookup_var x t =
         OPTION_MAP (reloc_var_val G reloc x) (lookup_var x st)) ==>
  lookup_var v t = SOME (n2w (reloc v + (w2n w - b)))
Proof
  rw[site_var_def] >>
  first_x_assum (qspec_then `v` mp_tac) >>
  simp[reloc_var_val_def, shifted_word]
QED

Theorem clamp_end_past_hi[local]:
  p <= h /\ h < 2 ** 254 /\ h < p + 32 /\ len_n <= lim /\
  lim * esz < 2 ** 254 ==>
  h < w2n ((n2w p + 32w + n2w len_n * n2w esz):bytes32)
Proof
  strip_tac >>
  `len_n * esz <= lim * esz` by simp[LE_MULT_RCANCEL] >>
  strip_assume_tac word_headroom >>
  `p + 32 + len_n * esz < dimword (:256)` by DECIDE_TAC >>
  simp[word_mul_n2w, word_add_n2w, w2n_n2w, LESS_MOD] >> DECIDE_TAC
QED

val replay_simps =
  [decode_fault_at_def, decode_prefix_opcode_def,
   operand_only_opcode_def, is_terminator_def, write_effects_def, empty_effects_def,
   is_alloca_op_def, is_raw_fmp_opcode_def, is_pseudo_def,
   step_inst_base_def, exec_pure1_def, exec_pure2_def, exec_read1_def,
   bool_to_word_def, mk_inst_def, eval_operand_def, lookup_var_def,
   update_var_def, FLOOKUP_UPDATE];

val replay_one =
  ONCE_REWRITE_TAC [decode_abort_run_def] >>
  simp (replay_simps @ [w2n_n2w, LESS_MOD]);

Theorem clamp_suffix_aborts[local]:
  clamp_suffix ptr hi len lim esz code /\
  lookup_var ptr st = SOME (n2w p) /\ lookup_var hi st = SOME (n2w h) /\
  lookup_var len st = SOME n /\ p <= h /\ h < 2 ** 254 /\
  h < p + 32 /\ lim < dimword (:256) /\ lim * esz < 2 ** 254 ==>
  decode_abort_run code st
Proof
  rw[clamp_suffix_def] >>
  `h < dimword (:256)` by (mp_tac word_headroom >> simp[] >> DECIDE_TAC) >>
  fs[lookup_var_def] >>
  Cases_on `lim < w2n n` >-
    (replay_one >> replay_one >> replay_one) >>
  `h < w2n ((n2w p + 32w + n * n2w esz):bytes32)` by
    (mp_tac (Q.INST [`len_n` |-> `w2n (n:bytes32)`] clamp_end_past_hi) >> simp[]) >>
  replay_one >> replay_one >> replay_one >>
  replay_one >> replay_one >> replay_one >>
  replay_one >> replay_one >> replay_one
QED

Theorem clamp_start_breaks_ptr_state[local]:
  clamp_start G tn func st bb inst rest b sz ptr hi len lim esz p h ==>
  ~ptr_state_ok lo G tn func inst st
Proof
  rw[clamp_start_def, clamp_suffix_def, ptr_state_ok_def] >>
  spose_not_then strip_assume_tac >>
  fs[taint_ok_def, mk_inst_def] >>
  first_x_assum (qspec_then `Var len` mp_tac) >> simp[]
QED

val relocated_length_pair =
  `b <= w2n h` by DECIDE_TAC >>
  `lookup_var ptr t = SOME (n2w (reloc ptr + (w2n p - b)))` by
    (mp_tac (Q.INST [`v` |-> `ptr`, `w` |-> `p`] shifted_site_lookup) >> simp[]) >>
  `lookup_var hi t = SOME (n2w (reloc hi + (w2n h - b)))` by
    (mp_tac (Q.INST [`v` |-> `hi`, `w` |-> `h`] shifted_site_lookup) >> simp[]) >>
  `reloc hi = reloc ptr /\ reloc ptr + sz < 2 ** 254` by fs[site_var_def];

Theorem tainted_length_clamp_stop:
  clamp_start G tn func st bb inst rest b sz ptr hi len lim esz p h ==>
  ~ptr_state_ok lo G tn func inst st /\
  in_decode_abort_prefix func st /\ decode_prefix_reloc_ok G tn func st
Proof
  strip_tac >>
  conj_tac >- (drule clamp_start_breaks_ptr_state >> simp[]) >>
  gvs[clamp_start_def, length_site_def] >>
  conj_tac >-
    (simp[in_decode_abort_prefix_def] >>
     Cases_on `lookup_var len st` >> gvs[site_var_def] >>
     rename1 `lookup_var len st = SOME ln` >>
     irule clamp_suffix_aborts >>
     qexistsl_tac [`esz`, `w2n h`, `hi`, `len`, `lim`, `ln`, `w2n p`, `ptr`] >>
     simp[] >> DECIDE_TAC) >>
  simp[decode_prefix_reloc_ok_def] >>
  rpt strip_tac >>
  relocated_length_pair >>
  `IS_SOME (lookup_var len t)` by
    (qpat_x_assum `!v. _ ==> IS_SOME (lookup_var v t)`
       (qspec_then `len` mp_tac) >> simp[]) >>
  Cases_on `lookup_var len t` >> gvs[] >>
  rename1 `lookup_var len t = SOME ln` >>
  irule clamp_suffix_aborts >>
  qexistsl_tac [`esz`, `reloc ptr + (w2n h - b)`, `hi`, `len`, `lim`, `ln`,
                `reloc ptr + (w2n p - b)`, `ptr`] >>
  simp[] >> DECIDE_TAC
QED

Theorem trial_block_with_bindings[local]:
  EVERY (\i. i.inst_opcode <> RETPC_PARAM) code ==>
  ?func st bb.
    lookup_block st.vs_current_bb func.fn_blocks = SOME bb /\
    DROP st.vs_inst_idx bb.bb_instructions = code /\
    st.vs_vars = bindings /\
    !v. ~retpc_var func v
Proof
  strip_tac >>
  qabbrev_tac `bb = (ARB:basic_block) with bb_instructions := code` >>
  qexistsl_tac [`(ARB:ir_function) with fn_blocks := [bb]`,
               `(ARB:venom_state) with
                 <|vs_current_bb := bb.bb_label; vs_inst_idx := 0;
                   vs_vars := bindings|>`, `bb`] >>
  simp[lookup_block_def, FIND_thm, retpc_var_def, Abbr`bb`] >>
  gen_tac >> strip_tac >>
  drule copy_phi_var_has_seed >>
  simp[fn_insts_def, fn_insts_blocks_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

val trial_clamp_suffix = ``[
    mk_inst 1 GT [Var "len"; Lit (n2w lim)] ["over"];
    mk_inst 2 ISZERO [Var "over"] ["fits"];
    mk_inst 3 ASSERT [Var "fits"] [];
    mk_inst 4 MUL [Var "len"; Lit (n2w esz)] ["count"];
    mk_inst 5 ADD [Var "ptr"; Lit 32w] ["data"];
    mk_inst 6 ADD [Var "data"; Var "count"] ["end"];
    mk_inst 7 GT [Var "end"; Var "hi"] ["late"];
    mk_inst 8 ISZERO [Var "late"] ["ok"];
    mk_inst 9 ASSERT [Var "ok"] []]``;

val trial_clamp_shape = simp[clamp_suffix_def, mk_inst_def];

Theorem tainted_length_clamp_stop_nonvacuity:
  0 < sz /\ b + sz < 2 ** 254 /\ b <= p /\ p <= h /\ h <= b + sz /\
  h < p + 32 /\ lim < dimword (:256) /\ lim * esz < 2 ** 254 ==>
  ?G tn func st bb inst rest ptr hi len.
    clamp_start G tn func st bb inst rest b sz ptr hi len lim esz
      (n2w p) (n2w h)
Proof
  strip_tac >> fs[] >>
  `p < dimword (:256) /\ h < dimword (:256)` by
    (mp_tac word_headroom >> simp[] >> DECIDE_TAC) >>
  mp_tac (Q.INST [`code` |-> `^trial_clamp_suffix`,
                  `bindings` |->
                    `FEMPTY |+ ("ptr",n2w p) |+ ("hi",n2w h) |+ ("len",ln:bytes32)`]
                 trial_block_with_bindings) >>
  simp[mk_inst_def] >> strip_tac >>
  qexistsl_tac [`FEMPTY |+ ("ptr",(b,sz)) |+ ("hi",(b,sz))`,
               `entry_taint with t_var := FEMPTY |+ ("len",{0})`,
               `func`,`st`,`bb`,`HD ^trial_clamp_suffix`,`TL ^trial_clamp_suffix`,
               `"ptr"`,`"hi"`,`"len"`] >>
  simp[clamp_start_def, length_site_def, site_var_def, op_taint_def,
       lookup_var_def, FLOOKUP_UPDATE, entry_taint_def, w2n_n2w, LESS_MOD, mk_inst_def] >>
  trial_clamp_shape
QED

Definition load_start_def:
  load_start G tn func st bb inst rest b sz ptr hi len lim esz p h <=>
    lookup_block st.vs_current_bb func.fn_blocks = SOME bb /\
    DROP st.vs_inst_idx bb.bb_instructions = inst::rest /\
    (?iid. inst = mk_inst iid MLOAD [Var ptr] [len]) /\
    clamp_suffix ptr hi len lim esz rest /\
    len <> ptr /\ len <> hi /\
    length_site G tn func st b sz ptr hi lim esz p h /\
    b + sz < w2n p + 32
End

Theorem load_clamp_aborts[local]:
  clamp_suffix ptr hi len lim esz code /\ len <> ptr /\ len <> hi /\
  lookup_var ptr st = SOME (n2w p) /\ lookup_var hi st = SOME (n2w h) /\
  p <= h /\ h < 2 ** 254 /\ h < p + 32 /\
  lim < dimword (:256) /\ lim * esz < 2 ** 254 ==>
  decode_abort_run (mk_inst iid MLOAD [Var ptr] [len]::code) st
Proof
  strip_tac >> fs[lookup_var_def] >>
  replay_one >> gen_tac >>
  irule clamp_suffix_aborts >>
  rename1 `st.vs_vars |+ (len,ln)` >>
  qexistsl_tac [`esz`,`h`,`hi`,`len`,`lim`,`ln`,`p`,`ptr`] >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem load_breaks_ptr_state[local]:
  load_start G tn func st bb inst rest b sz ptr hi len lim esz p h ==>
  ~ptr_state_ok lo G tn func inst st
Proof
  rw[load_start_def, length_site_def, site_var_def, ptr_state_ok_def] >>
  `~in_revert_forward func st` by
    (drule get_instruction_drop >>
     simp[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def,
          mk_inst_def] >> metis_tac[]) >>
  fs[access_ok_def] >>
  spose_not_then strip_assume_tac >>
  qpat_x_assum `!off len. MEM _ (source_memory_read_ranges _ _) /\ _ ==> _`
    (qspecl_then [`w2n p`,`32`] mp_tac) >>
  simp[source_memory_read_ranges_def, mk_inst_def, eval_operand_def,
       mem_read_ops_def, op_prov_def] >> DECIDE_TAC
QED

Theorem tainted_length_load_stop:
  load_start G tn func st bb inst rest b sz ptr hi len lim esz p h ==>
  ~ptr_state_ok lo G tn func inst st /\
  in_decode_abort_prefix func st /\ decode_prefix_reloc_ok G tn func st
Proof
  strip_tac >>
  conj_tac >- (drule load_breaks_ptr_state >> simp[]) >>
  gvs[load_start_def, length_site_def] >>
  conj_tac >-
    (simp[in_decode_abort_prefix_def, site_var_def] >>
     fs[site_var_def] >>
     irule load_clamp_aborts >> simp[] >>
     qexistsl_tac [`esz`,`w2n h`,`hi`,`lim`,`w2n p`] >> simp[] >> DECIDE_TAC) >>
  simp[decode_prefix_reloc_ok_def] >> rpt strip_tac >>
  relocated_length_pair >>
  irule load_clamp_aborts >> simp[] >>
  qexistsl_tac [`esz`,`reloc ptr + (w2n h - b)`,`hi`,`lim`,
                `reloc ptr + (w2n p - b)`] >> fs[] >> DECIDE_TAC
QED

Theorem tainted_length_load_stop_nonvacuity:
  0 < sz /\ b + sz < 2 ** 254 /\ b <= p /\ p <= h /\ h <= b + sz /\
  b + sz < p + 32 /\ lim < dimword (:256) /\ lim * esz < 2 ** 254 ==>
  ?G tn func st bb inst rest ptr hi len.
    load_start G tn func st bb inst rest b sz ptr hi len lim esz
      (n2w p) (n2w h)
Proof
  strip_tac >> fs[] >>
  `p < dimword (:256) /\ h < dimword (:256) /\ h < p + 32` by
    (mp_tac word_headroom >> simp[] >> DECIDE_TAC) >>
  mp_tac (Q.INST [`code` |-> `mk_inst 0 MLOAD [Var "ptr"] ["len"]::^trial_clamp_suffix`,
                  `bindings` |-> `FEMPTY |+ ("ptr",n2w p) |+ ("hi",n2w h)`]
                 trial_block_with_bindings) >>
  simp[mk_inst_def] >> strip_tac >>
  qexistsl_tac [`FEMPTY |+ ("ptr",(b,sz)) |+ ("hi",(b,sz))`,
               `entry_taint`,`func`,`st`,`bb`,
               `mk_inst 0 MLOAD [Var "ptr"] ["len"]`,`^trial_clamp_suffix`,
               `"ptr"`,`"hi"`,`"len"`] >>
  simp[load_start_def, length_site_def, site_var_def, op_taint_def, lookup_var_def,
       FLOOKUP_UPDATE, entry_taint_def, w2n_n2w, LESS_MOD, mk_inst_def] >>
  trial_clamp_shape
QED

Theorem comparison_breaks_ptr_state[local]:
  (inst.inst_opcode = LT \/ inst.inst_opcode = GT) /\
  inst.inst_operands = [Var ptr; Var bound] /\
  FLOOKUP G ptr = SOME (b,sz) /\ lookup_var ptr st = SOME p /\
  ~(b <= w2n p /\ w2n p <= b + sz) ==>
  ~ptr_state_ok lo G tn func inst st
Proof
  strip_tac >>
  `ptr IN FDOM G` by gvs[FLOOKUP_DEF] >>
  simp[ptr_state_ok_def] >>
  disj1_tac >>
  strip_tac >>
  fs[access_ok_def] >>
  qpat_x_assum `!u w. _ ==> _` (qspecl_then [`ptr`,`bound`] mp_tac) >>
  simp[eval_operand_def] >> metis_tac[]
QED

Theorem shifted_stays_outside[local]:
  b + sz < dimword (:256) /\ ~(b <= w2n (p:bytes32) /\ w2n p <= b + sz) ==>
  ~(r <= w2n (p + n2w r - n2w b) /\ w2n (p + n2w r - n2w b) <= r + sz)
Proof
  strip_tac >>
  qabbrev_tac `moved = p + n2w r - n2w b` >>
  strip_tac >>
  `moved + n2w b - n2w r = p` by simp[Abbr`moved`, WORD_SUB_ADD, WORD_ADD_SUB] >>
  `p = n2w (b + (w2n moved - r))` by metis_tac[shifted_word] >>
  `b + (w2n moved - r) < dimword (:256)` by DECIDE_TAC >>
  `w2n p = b + (w2n moved - r)` by simp[w2n_n2w, LESS_MOD] >>
  DECIDE_TAC
QED

val replay_shape =
  simp[decode_fault_at_def, decode_prefix_opcode_def, operand_only_opcode_def,
       is_terminator_def, write_effects_def, empty_effects_def,
       is_alloca_op_def, is_raw_fmp_opcode_def, is_pseudo_def, mk_inst_def];
val comparison_steps =
  map (fn opc =>
    SIMP_CONV (srw_ss()) [Once step_inst_base_def]
      ``step_inst_base
          <|inst_id := iid; inst_opcode := ^opc;
            inst_operands := operands; inst_outputs := outputs|> st``)
    [``LT:opcode``, ``GT:opcode``, ``OR:opcode``, ``ISZERO:opcode``];
val replay_eval =
  simp(comparison_steps @ [exec_pure1_def, exec_pure2_def,
       bool_to_word_def, eval_operand_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, WORD_OR_CLAUSES, WORD_OR_IDEM]);

Definition pointer_suffix_def:
  pointer_suffix ptr parent hi code <=>
    ?below above either ok i0 i1 i2 i3 i4 rest.
      below <> ptr /\ below <> hi /\ above <> below /\
      code =
        mk_inst i0 LT [Var ptr; Var parent] [below] ::
        mk_inst i1 GT [Var ptr; Var hi] [above] ::
        mk_inst i2 OR [Var below; Var above] [either] ::
        mk_inst i3 ISZERO [Var either] [ok] ::
        mk_inst i4 ASSERT [Var ok] [] :: rest
End

Definition pointer_start_def:
  pointer_start G tn func st bb inst rest b sz ptr parent hi p a h <=>
    lookup_block st.vs_current_bb func.fn_blocks = SOME bb /\
    DROP st.vs_inst_idx bb.bb_instructions = inst::rest /\
    pointer_suffix ptr parent hi (inst::rest) /\
    site_var G tn func st b sz ptr p /\
    site_var G tn func st b sz parent a /\
    site_var G tn func st b sz hi h /\
    0 < sz /\ b + sz < 2 ** 254 /\
    b <= w2n a /\ w2n a <= w2n h /\ w2n h <= b + sz /\
    ~(b <= w2n p /\ w2n p <= b + sz)
End

Theorem pointer_suffix_aborts[local]:
  pointer_suffix ptr parent hi code /\
  lookup_var ptr st = SOME p /\ lookup_var parent st = SOME a /\
  lookup_var hi st = SOME h /\
  (w2n p < w2n a \/ w2n h < w2n p) ==>
  decode_abort_run code st
Proof
  strip_tac >> gvs[pointer_suffix_def, lookup_var_def] >>
  Cases_on `w2n p < w2n a` >> Cases_on `w2n h < w2n p` >> fs[] >>
  ONCE_REWRITE_TAC [decode_abort_run_def] >>
  replay_shape >> replay_eval >>
  ONCE_REWRITE_TAC [decode_abort_run_def] >> replay_shape >> replay_eval >>
  ONCE_REWRITE_TAC [decode_abort_run_def] >> replay_shape >> replay_eval >>
  ONCE_REWRITE_TAC [decode_abort_run_def] >> replay_shape >> replay_eval >>
  ONCE_REWRITE_TAC [decode_abort_run_def] >> replay_shape >> replay_eval
QED

Theorem pointer_start_breaks_ptr_state[local]:
  pointer_start G tn func st bb inst rest b sz ptr parent hi p a h ==>
  ~ptr_state_ok lo G tn func inst st
Proof
  rw[pointer_start_def, pointer_suffix_def, site_var_def] >>
  irule comparison_breaks_ptr_state >>
  simp[mk_inst_def] >> metis_tac[]
QED

Theorem offset_out_of_site_stop:
  pointer_start G tn func st bb inst rest b sz ptr parent hi p a h ==>
  ~ptr_state_ok lo G tn func inst st /\
  in_decode_abort_prefix func st /\ decode_prefix_reloc_ok G tn func st
Proof
  strip_tac >>
  conj_tac >- (drule pointer_start_breaks_ptr_state >> simp[]) >>
  conj_tac >-
    (fs[pointer_start_def, site_var_def] >> simp[in_decode_abort_prefix_def] >>
     `w2n p < w2n a \/ w2n h < w2n p` by DECIDE_TAC >>
     irule pointer_suffix_aborts >> metis_tac[]) >>
  fs[pointer_start_def] >> simp[decode_prefix_reloc_ok_def] >> rpt strip_tac >>
  `b <= w2n h` by DECIDE_TAC >>
  `lookup_var parent t = SOME (n2w (reloc parent + (w2n a - b)))` by
    (mp_tac (Q.INST [`v` |-> `parent`, `w` |-> `a`] shifted_site_lookup) >> simp[]) >>
  `lookup_var hi t = SOME (n2w (reloc hi + (w2n h - b)))` by
    (mp_tac (Q.INST [`v` |-> `hi`, `w` |-> `h`] shifted_site_lookup) >> simp[]) >>
  `lookup_var ptr t = SOME (p + n2w (reloc ptr) - n2w b)` by
    (fs[site_var_def] >>
     qpat_x_assum `!v. _ ==> lookup_var v t = _` (qspec_then `ptr` mp_tac) >>
     simp[reloc_var_val_def]) >>
  `reloc hi = reloc ptr /\ reloc parent = reloc ptr /\
   reloc ptr + sz < dimword (:256)` by (fs[site_var_def] >> metis_tac[]) >>
  `b + sz < dimword (:256)` by (mp_tac word_headroom >> fs[] >> DECIDE_TAC) >>
  qabbrev_tac `moved = p + n2w (reloc ptr) - n2w b` >>
  `~(reloc ptr <= w2n moved /\ w2n moved <= reloc ptr + sz)` by
    (qunabbrev_tac `moved` >> irule shifted_stays_outside >> simp[]) >>
  `reloc ptr + (w2n a - b) < dimword (:256) /\
   reloc ptr + (w2n h - b) < dimword (:256)` by DECIDE_TAC >>
  irule pointer_suffix_aborts >>
  qexistsl_tac [`(n2w (reloc ptr + (w2n a - b))):bytes32`,
                `(n2w (reloc ptr + (w2n h - b))):bytes32`,
                `hi`,`moved`,`parent`,`ptr`] >>
  simp[w2n_n2w, LESS_MOD] >> DECIDE_TAC
QED

Definition end_suffix_def:
  end_suffix end_var hi code <=>
    ?late ok i0 i1 i2 rest.
      code =
        mk_inst i0 GT [Var end_var; Var hi] [late] ::
        mk_inst i1 ISZERO [Var late] [ok] ::
        mk_inst i2 ASSERT [Var ok] [] :: rest
End

Definition end_start_def:
  end_start G tn func st bb inst rest b sz end_var hi e h <=>
    lookup_block st.vs_current_bb func.fn_blocks = SOME bb /\
    DROP st.vs_inst_idx bb.bb_instructions = inst::rest /\
    end_suffix end_var hi (inst::rest) /\
    site_var G tn func st b sz end_var e /\ site_var G tn func st b sz hi h /\
    0 < sz /\ b + sz < 2 ** 254 /\
    b <= w2n h /\ w2n h <= b + sz /\
    b + sz < w2n e /\ w2n e < b + 2 ** 255
End

Theorem end_suffix_aborts[local]:
  end_suffix end_var hi code /\
  lookup_var end_var st = SOME e /\ lookup_var hi st = SOME h /\
  w2n h < w2n e ==>
  decode_abort_run code st
Proof
  rw[end_suffix_def, lookup_var_def] >> replay_one >> replay_one >> replay_one
QED

Theorem end_past_site_stop:
  end_start G tn func st bb inst rest b sz end_var hi e h ==>
  ~ptr_state_ok lo G tn func inst st /\
  in_decode_abort_prefix func st /\ decode_prefix_reloc_ok G tn func st
Proof
  strip_tac >>
  conj_tac >-
    (gvs[end_start_def, end_suffix_def, site_var_def] >>
     irule comparison_breaks_ptr_state >>
     simp[mk_inst_def] >> metis_tac[NOT_LESS_EQUAL]) >>
  gvs[end_start_def] >>
  conj_tac >-
    (simp[in_decode_abort_prefix_def] >> fs[site_var_def] >>
     `w2n h < w2n e` by DECIDE_TAC >>
     irule end_suffix_aborts >> metis_tac[]) >>
  simp[decode_prefix_reloc_ok_def] >> rpt strip_tac >>
  `b <= w2n e` by DECIDE_TAC >>
  `lookup_var end_var t = SOME (n2w (reloc end_var + (w2n e - b)))` by
    (mp_tac (Q.INST [`v` |-> `end_var`, `w` |-> `e`] shifted_site_lookup) >> simp[]) >>
  `lookup_var hi t = SOME (n2w (reloc hi + (w2n h - b)))` by
    (mp_tac (Q.INST [`v` |-> `hi`, `w` |-> `h`] shifted_site_lookup) >> simp[]) >>
  `reloc hi = reloc end_var /\ reloc end_var + sz < 2 ** 254` by fs[site_var_def] >>
  `reloc end_var + (w2n e - b) < dimword (:256) /\
   reloc end_var + (w2n h - b) < dimword (:256)` by
    (mp_tac word_headroom >> fs[] >> DECIDE_TAC) >>
  irule end_suffix_aborts >>
  qexistsl_tac [`(n2w (reloc end_var + (w2n e - b))):bytes32`,`end_var`,
                `(n2w (reloc end_var + (w2n h - b))):bytes32`,`hi`] >>
  simp[w2n_n2w, LESS_MOD] >> DECIDE_TAC
QED

val trial_pointer_code = ``[mk_inst 0 LT [Var "ptr"; Var "parent"] ["below"];
     mk_inst 1 GT [Var "ptr"; Var "hi"] ["above"];
     mk_inst 2 OR [Var "below"; Var "above"] ["either"];
     mk_inst 3 ISZERO [Var "either"] ["ok"];
     mk_inst 4 ASSERT [Var "ok"] []]``;

Theorem offset_out_of_site_stop_nonvacuity:
  0 < sz /\ b + sz < 2 ** 254 ==>
  ?G tn func st bb inst rest ptr parent hi p a h.
    pointer_start G tn func st bb inst rest b sz ptr parent hi p a h
Proof
  strip_tac >> fs[] >>
  `b < dimword (:256) /\ b + sz < dimword (:256) /\
   b + sz + 1 < dimword (:256)` by
    (mp_tac word_headroom >> simp[] >> DECIDE_TAC) >>
  mp_tac (Q.INST [`code` |-> `^trial_pointer_code`, `bindings` |->
             `FEMPTY |+ ("ptr",n2w (b + sz + 1)) |+ ("parent",n2w b) |+ ("hi",n2w (b + sz))`]
           trial_block_with_bindings) >>
  simp[mk_inst_def] >> strip_tac >>
  qexistsl_tac [
    `FEMPTY |+ ("ptr",(b,sz)) |+ ("parent",(b,sz)) |+ ("hi",(b,sz))`,
    `entry_taint`,`func`,`st`,`bb`,`HD ^trial_pointer_code`,`TL ^trial_pointer_code`,
    `"ptr"`,`"parent"`,`"hi"`,`n2w (b + sz + 1)`,`n2w b`,`n2w (b + sz)`] >>
  simp[pointer_start_def, pointer_suffix_def, site_var_def, op_taint_def,
       lookup_var_def, entry_taint_def, FLOOKUP_UPDATE, w2n_n2w, LESS_MOD,
       mk_inst_def]
QED

val trial_end_code = ``[mk_inst 0 GT [Var "end"; Var "hi"] ["late"];
     mk_inst 1 ISZERO [Var "late"] ["ok"];
     mk_inst 2 ASSERT [Var "ok"] []]``;

Theorem end_past_site_stop_nonvacuity:
  0 < sz /\ b + sz < 2 ** 254 ==>
  ?G tn func st bb inst rest end_var hi e h.
    end_start G tn func st bb inst rest b sz end_var hi e h
Proof
  strip_tac >> fs[] >>
  `b + sz < dimword (:256) /\ b + sz + 1 < dimword (:256) /\
   b + sz + 1 < b + 2 ** 255` by
    (mp_tac word_headroom >> simp[] >> DECIDE_TAC) >>
  mp_tac (Q.INST [`code` |-> `^trial_end_code`, `bindings` |->
             `FEMPTY |+ ("end",n2w (b + sz + 1)) |+ ("hi",n2w (b + sz))`]
           trial_block_with_bindings) >>
  simp[mk_inst_def] >> strip_tac >>
  qexistsl_tac [`FEMPTY |+ ("end",(b,sz)) |+ ("hi",(b,sz))`,
                `entry_taint`,`func`,`st`,`bb`,`HD ^trial_end_code`,`TL ^trial_end_code`,
                `"end"`,`"hi"`,`n2w (b + sz + 1)`,`n2w (b + sz)`] >>
  simp[end_start_def, end_suffix_def, site_var_def, op_taint_def, lookup_var_def,
       entry_taint_def, FLOOKUP_UPDATE, w2n_n2w, LESS_MOD, mk_inst_def]
QED

Theorem stop_producer_stale_argument_tail:
  end_start G tn func st bb inst rest b sz end_var hi e h /\
  step_inst_base (mk_inst iid MLOAD [Var arg] [len]) load_st = OK loaded /\
  lookup_var arg load_st = SOME off /\
  mem_word_taint load_tn.t_mem (w2n off) = {} /\
  mload (w2n off) load_st = mload (w2n off) before_call /\
  lookup_var len st = lookup_var len loaded /\
  op_taint tn (Var len) = {} ==>
  ~ptr_state_ok lo G tn func inst st /\
  in_decode_abort_prefix func st /\ decode_prefix_reloc_ok G tn func st
Proof
  metis_tac[end_past_site_stop]
QED

Theorem stop_producer_nested_after_sibling:
  pointer_start G tn func st bb inst rest b sz ptr parent hi p a h /\
  FLOOKUP before_sibling_prov parent = SOME (b,sz) /\
  w2n before_sibling.vs_fmp < w2n st.vs_fmp ==>
  ~ptr_state_ok lo G tn func inst st /\
  in_decode_abort_prefix func st /\ decode_prefix_reloc_ok G tn func st
Proof
  metis_tac[offset_out_of_site_stop]
QED
