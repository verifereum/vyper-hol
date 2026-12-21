Theory abiRecursiveLoopFirstRepeat
Ancestors
  abiDecoderLoopEmit abiDecoderExecution abiEncoderArrayHeader
  loweringFirstRepeatFragments loweringFirstRepeatCompose loweringReservedLoopScope runtimePeakMemoryCode
  compileEnv emitHelper emitHelperProps loweringStateRelDefs venomInst venomState
  list rich_list pred_set arithmetic

Triviality abi_loop_latch_successor:
  bb_succs <|bb_label := lbl;
    bb_instructions := code ++ abi_decode_backedge_insts id idx next ip hdr|> = [hdr]
Proof
  Cases_on `code` >>
  simp[abi_decode_backedge_insts_def, bb_succs_def, get_successors_def, get_label_def,
       mk_inst_def, is_terminator_def, nub_def, LAST_CONS_cond, LAST_APPEND]
QED

Theorem abi_decode_recursive_loop_regions:
  compile_state_ok a /\
  abi_decode_loop_prefix ip src opc base_op a = ((hdr,body_lbl,exit_lbl),b) /\
  peak_emit_step {} b c /\ abi_decode_loop_suffix ip (Var idx) hdr exit_lbl c = ((),d) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >> fs[abi_decode_loop_prefix_shape, abi_decode_loop_suffix_shape] >>
  qabbrev_tac `header = <|bb_label := hdr; bb_instructions :=
    abi_decode_position_header_insts (a.cs_next_id + 1) ip src opc base_op
      a.cs_next_var body_lbl exit_lbl|>` >>
  qabbrev_tac `preheader = <|bb_label := a.cs_current_bb; bb_instructions :=
    a.cs_current_insts ++ [mk_inst a.cs_next_id JMP [Label hdr] []]|>` >>
  qabbrev_tac `latch = <|bb_label := c.cs_current_bb; bb_instructions :=
    c.cs_current_insts ++ abi_decode_backedge_insts c.cs_next_id idx
      (STRING #"%" (toString c.cs_next_var)) ip hdr|>` >>
  `exit_lbl <> body_lbl` by
    (strip_tac >> gvs[] >> drule fresh_label_output_inj >> simp[]) >>
  `bb_succs header = [body_lbl;exit_lbl]` by
    (Cases_on `base_op = Lit 0w` >>
     gvs[Abbr `header`, abi_decode_position_header_insts_def, abi_decode_position_header_delta_def,
         bb_succs_def, get_successors_def, get_label_def, mk_inst_def, is_terminator_def, nub_def]) >>
  mp_tac (Q.INST [`hn` |-> `"dec_dyn_hdr"`, `bn` |-> `"dec_dyn_body"`,
    `en` |-> `"dec_dyn_exit"`] lowering_reserved_loop_regions) >>
  gvs[Abbr `header`, Abbr `preheader`, Abbr `latch`,
       abi_decode_loop_prefix_state_def, abi_decode_loop_suffix_state_def,
       block_successors_jmp, abi_loop_latch_successor, bb_succs_def]
QED

Theorem abi_encode_recursive_loop_regions:
  compile_state_ok a /\
  abi_encode_array_header ip count_op a = ((hdr,body_lbl,exit_lbl),b) /\
  peak_emit_step {} b c /\ abi_decode_loop_suffix ip (Var idx) hdr exit_lbl c = ((),d) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >> fs[abi_encode_array_header_shape, abi_decode_loop_suffix_shape] >>
  qabbrev_tac `header = <|bb_label := hdr; bb_instructions :=
    abi_encode_array_header_insts (a.cs_next_id + 1) ip count_op
      (STRING #"%" (toString a.cs_next_var)) (STRING #"%" (toString (a.cs_next_var + 1)))
      (STRING #"%" (toString (a.cs_next_var + 2))) body_lbl exit_lbl|>` >>
  qabbrev_tac `preheader = <|bb_label := a.cs_current_bb; bb_instructions :=
    a.cs_current_insts ++ [mk_inst a.cs_next_id JMP [Label hdr] []]|>` >>
  qabbrev_tac `latch = <|bb_label := c.cs_current_bb; bb_instructions :=
    c.cs_current_insts ++ abi_decode_backedge_insts c.cs_next_id idx
      (STRING #"%" (toString c.cs_next_var)) ip hdr|>` >>
  `exit_lbl <> body_lbl` by
    (strip_tac >> gvs[] >> drule fresh_label_output_inj >> simp[]) >>
  `bb_succs header = [body_lbl;exit_lbl]` by
    gvs[Abbr `header`, abi_encode_array_header_insts_def, bb_succs_def, get_successors_def,
        get_label_def, mk_inst_def, is_terminator_def, nub_def] >>
  mp_tac (Q.INST [`hn` |-> `"enc_dyn_hdr"`, `bn` |-> `"enc_dyn_body"`,
    `en` |-> `"enc_dyn_exit"`] lowering_reserved_loop_regions) >>
  gvs[Abbr `header`, Abbr `preheader`, Abbr `latch`, abi_decode_loop_suffix_state_def,
      block_successors_jmp, abi_loop_latch_successor, bb_succs_def]
QED

Theorem abi_decode_recursive_loop_emits:
  compile_state_ok a /\ ~is_terminator opc /\
  abi_decode_loop_prefix ip src opc base_op a = ((hdr,body_lbl,exit_lbl),b) /\
  peak_emit_step {} b c /\ abi_decode_loop_suffix ip (Var idx) hdr exit_lbl c = ((),d) ==>
  peak_emit_step {} a d
Proof
  strip_tac >> fs[abi_decode_loop_prefix_shape, abi_decode_loop_suffix_shape] >>
  mp_tac (Q.INST [`hn` |-> `"dec_dyn_hdr"`, `bn` |-> `"dec_dyn_body"`,
    `en` |-> `"dec_dyn_exit"`, `b` |-> `b`, `c` |-> `c`,
    `opening` |-> `[mk_inst a.cs_next_id JMP [Label hdr] []]`,
    `header_code` |-> `abi_decode_position_header_insts (a.cs_next_id + 1) ip src opc base_op
      a.cs_next_var body_lbl exit_lbl`,
    `closing` |-> `abi_decode_backedge_insts c.cs_next_id idx
      (STRING #"%" (toString c.cs_next_var)) ip hdr`] lowering_reserved_loop_emits) >>
  Cases_on `base_op = Lit 0w` >>
  gvs[abi_decode_loop_prefix_state_def, abi_decode_loop_suffix_state_def,
      abi_decode_position_header_insts_def, abi_decode_position_header_delta_def,
      abi_decode_backedge_insts_def, get_successors_def, get_label_def, mk_inst_def,
      is_terminator_def]
QED

Theorem abi_encode_recursive_loop_emits:
  compile_state_ok a /\
  abi_encode_array_header ip count_op a = ((hdr,body_lbl,exit_lbl),b) /\
  peak_emit_step {} b c /\ abi_decode_loop_suffix ip (Var idx) hdr exit_lbl c = ((),d) ==>
  peak_emit_step {} a d
Proof
  strip_tac >> fs[abi_encode_array_header_shape, abi_decode_loop_suffix_shape] >>
  mp_tac (Q.INST [`hn` |-> `"enc_dyn_hdr"`, `bn` |-> `"enc_dyn_body"`,
    `en` |-> `"enc_dyn_exit"`, `b` |-> `b`, `c` |-> `c`,
    `opening` |-> `[mk_inst a.cs_next_id JMP [Label hdr] []]`,
    `header_code` |-> `abi_encode_array_header_insts (a.cs_next_id + 1) ip count_op
      (STRING #"%" (toString a.cs_next_var)) (STRING #"%" (toString (a.cs_next_var + 1)))
      (STRING #"%" (toString (a.cs_next_var + 2))) body_lbl exit_lbl`,
    `closing` |-> `abi_decode_backedge_insts c.cs_next_id idx
      (STRING #"%" (toString c.cs_next_var)) ip hdr`] lowering_reserved_loop_emits) >>
  gvs[abi_decode_loop_suffix_state_def, abi_encode_array_header_insts_def,
      abi_decode_backedge_insts_def, get_successors_def, get_label_def, mk_inst_def,
      is_terminator_def]
QED
