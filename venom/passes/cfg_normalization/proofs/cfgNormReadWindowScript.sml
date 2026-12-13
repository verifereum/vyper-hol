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
  `(EL i bb.bb_instructions).inst_opcode <> PHI /\
   ~is_terminator (EL i bb.bb_instructions).inst_opcode` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  simp[supply_block_image_body_index]
QED

Triviality cfg_norm_image_read_window:
  read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored (supply_block_image pred target split repls bb).bb_instructions k m
Proof
  strip_tac >>
  qabbrev_tac `xs = bb.bb_instructions` >>
  qabbrev_tac `ys = (supply_block_image pred target split repls bb).bb_instructions` >>
  mp_tac (Q.INST [
      `pos` |-> `\i:num. i`,
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`,
      `protected` |-> `FLAT (MAP inst_uses xs)`] read_window_kept_positions) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  `LENGTH ys = LENGTH xs` by simp[Abbr `xs`, Abbr `ys`] >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- simp[]
      >- simp[]
      >- (rpt strip_tac >> simp[] >>
          metis_tac[cfg_norm_window_inst_kept, markerTheory.Abbrev_def])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i xs` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> rpt strip_tac >>
      qpat_x_assum `~writes_between xs _ _ _` mp_tac >>
      fs[writes_between_def, Abbr `xs`, Abbr `ys`] >>
      metis_tac[supply_block_image_index]) >>
  disch_then ACCEPT_TAC
QED

Triviality cfg_norm_split_read_window:
  supply_norm_inv s fn /\ MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
  insert_split_supply s fn pred target = (fn',s') /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
        read_window_anchored bb'.bb_instructions k m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule supply_norm_inv_projections >> strip_tac >>
  Cases_on `build_split_block_supply s pred target` >> PairCases_on `r` >>
  rename1 `build_split_block_supply s pred target = (split,repls,sp)` >>
  `sp = s'` by gvs[insert_split_supply_def] >> gvs[] >>
  drule_all supply_split_label_not_old >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `split.bb_label <> bb.bb_label` by
    (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule_all insert_split_supply_image_lookup >> strip_tac >>
  metis_tac[cfg_norm_image_read_window]
QED

Theorem cfg_norm_function_supply_read_window_anchored:
  supply_norm_inv s fn /\ cfg_norm_function_supply s fn = SOME (fn',rels,s') /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
        read_window_anchored bb'.bb_instructions k m
Proof
  simp[cfg_norm_function_supply_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all cfg_norm_iter_supply_steps >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `\s f. supply_norm_inv s f /\
    ?b. lookup_block lbl f.fn_blocks = SOME b /\ read_window_anchored b.bb_instructions k m`]
    cfg_norm_split_steps_invariant) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac >- (rpt strip_tac >> metis_tac[insert_split_supply_norm_inv, cfg_norm_split_read_window]) >>
  disch_then (qspecl_then [`s`, `fn`, `s'`, `fn'`] mp_tac) >>
  metis_tac[]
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
