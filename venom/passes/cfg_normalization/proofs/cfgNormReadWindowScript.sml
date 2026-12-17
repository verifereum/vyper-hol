Theory cfgNormReadWindow
Ancestors
  readWindowTransport decodeAbortDefs cfgNormDefs cfgNormSupplySim cfgNormSupplyCritical
  venomExecProofs venomInst irSupply list arithmetic relation pair pred_set

Triviality cfg_norm_window_inst_kept:
  i < LENGTH bb.bb_instructions /\
  (pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
   MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  EL i (supply_block_image pred target split repls bb).bb_instructions =
    EL i bb.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule read_window_opcode >> strip_tac >>
  simp[supply_block_image_body_index]
QED

Triviality cfg_norm_image_read_window:
  read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored (supply_block_image pred target split repls bb).bb_instructions k m
Proof
  strip_tac >> irule read_window_anchored_same_length >>
  qexists_tac `bb.bb_instructions` >> simp[] >>
  rpt strip_tac >> metis_tac[cfg_norm_window_inst_kept, supply_block_image_index, MEM]
QED

Theorem cfg_norm_image_decode_read:
  lookup_block a.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block v.vs_current_bb fn'.fn_blocks =
    SOME (supply_block_image pred target split repls bb) /\
  a.vs_inst_idx = v.vs_inst_idx /\ supply_state_agree fn a v /\
  decode_read_at fn inst a ==> decode_read_at fn' inst v
Proof
  strip_tac >>
  irule decode_read_at_transport_same_window >>
  qexistsl_tac [`bb`, `supply_block_image pred target split repls bb`, `fn`,
    `COMPL (set (irSupply$fn_ir_vars fn))`, `a`] >>
  simp[GSYM supply_state_agree_execution_equiv] >>
  conj_tac >- metis_tac[lookup_block_MEM, supply_operand_in_fn] >>
  gen_tac >> strip_tac >>
  `a.vs_inst_idx < m` by fs[read_window_anchored_def] >>
  `a.vs_inst_idx + (m - a.vs_inst_idx) = m` by decide_tac >>
  simp[] >> conj_tac >- metis_tac[cfg_norm_image_read_window] >>
  rpt strip_tac >> irule cfg_norm_window_inst_kept >>
  `v.vs_inst_idx <= j + v.vs_inst_idx /\ j + v.vs_inst_idx <= m` by decide_tac >>
  metis_tac[read_window_opcodes]
QED
