Theory ptrStopProducersTrial
Ancestors
  ptrDiscipline decodeAbortDefs unitShapeDefs venomInst venomState
  venomExecSemantics venomEffects contextCodegenRel memLocDefs venomInstructionLookup
  finite_map list words arithmetic pred_set

Definition clamp_suffix_def:
  clamp_suffix ptr hi len lim esz code <=>
    ?over fits count data finish late ok i0 i1 i2 i3 i4 i5 i6 i7 i8 rest.
      ALL_DISTINCT [over; fits; count; data; finish; late; ok] /\
      DISJOINT (set [over; fits; count; data; finish; late; ok])
               (set [ptr; hi; len]) /\
      code =
        mk_inst i0 GT [Var len; Lit (n2w lim)] [over] ::
        mk_inst i1 ISZERO [Var over] [fits] ::
        mk_inst i2 ASSERT [Var fits] [] ::
        mk_inst i3 MUL [Var len; Lit (n2w esz)] [count] ::
        mk_inst i4 ADD [Var ptr; Lit 32w] [data] ::
        mk_inst i5 ADD [Var data; Var count] [finish] ::
        mk_inst i6 GT [Var finish; Var hi] [late] ::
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
