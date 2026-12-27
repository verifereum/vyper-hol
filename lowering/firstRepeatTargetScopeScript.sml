Theory firstRepeatTargetScope
Ancestors
  loweringShapeDefs runtimePeakMemoryCode loweringCallBudgetHistory
  compileEnv fragExec emitHelperProps loweringStateRelDefs
  simplifyCfgMergeExec o2UnitShapeDefs unitShapeDefs venomInst list rich_list pred_set arithmetic

Triviality emitted_block_instruction:
  cs_extends a b /\ MEM bb (emitted_blocks a b) /\ MEM i bb.bb_instructions ==>
  MEM i a.cs_current_insts \/ MEM i (added_insts a b)
Proof
  strip_tac >>
  `b.cs_blocks = emitted_blocks a b ++ a.cs_blocks` by
    (gvs[cs_extends_def] >> metis_tac[emitted_blocks_append]) >>
  drule state_insts_cs_extends >>
  simp[state_insts_def, all_blocks_def, REVERSE_APPEND, MAP_APPEND, FLAT_APPEND] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND_11] >>
  disch_then (mp_tac o Q.AP_TERM `MEM (i:instruction)`) >>
  simp[MEM_APPEND, MEM_FLAT, MEM_MAP, MEM_REVERSE] >> metis_tac[]
QED

Theorem emitted_block_successor:
  cs_extends a b /\ MEM bb (emitted_blocks a b) /\ MEM lbl (bb_succs bb) ==>
  ?i. (MEM i a.cs_current_insts \/ MEM i (added_insts a b)) /\
    MEM lbl (get_successors i)
Proof
  strip_tac >>
  Cases_on `bb.bb_instructions = []` >- gvs[bb_succs_def] >>
  qexists_tac `LAST bb.bb_instructions` >> conj_tac
  >- metis_tac[LAST_MEM, emitted_block_instruction] >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_REVERSE, MEM_nub]
QED

Theorem peak_emit_step_of_full_target_coverage:
  peak_target_emit_step allowed a b /\
  (!i lbl. MEM i (added_insts a b) /\ MEM lbl (get_successors i) ==>
    MEM lbl (extend_window_targets i)) ==>
  peak_emit_step allowed a b
Proof
  rw[peak_target_emit_step_def, peak_emit_step_def, EVERY_MEM] >> metis_tac[]
QED

Theorem emitted_block_targets_of_peak_emit_step:
  peak_emit_step allowed a b /\ MEM bb (emitted_blocks a b) /\
  MEM lbl (bb_succs bb) /\
  (!i. MEM i a.cs_current_insts ==> ~MEM lbl (get_successors i)) ==>
  lbl IN allowed UNION
    (compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label)
Proof
  rw[peak_emit_step_def, EVERY_MEM] >>
  drule_all emitted_block_successor >> metis_tac[]
QED

Theorem emitted_block_targets_for_label_scope:
  peak_target_emit_step allowed a b /\ MEM bb (emitted_blocks a b) /\
  MEM lbl (bb_succs bb) /\
  (!i. MEM i a.cs_current_insts ==> ~MEM lbl (get_successors i)) /\
  (!i. MEM i (added_insts a b) /\ MEM lbl (get_successors i) ==>
    MEM lbl (extend_window_targets i)) ==>
  lbl IN allowed UNION
    (compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label)
Proof
  rw[peak_target_emit_step_def, EVERY_MEM] >>
  drule_all emitted_block_successor >> metis_tac[]
QED

Theorem emitted_blocks_avoid_closed_label_scope:
  peak_target_emit_step allowed b c /\
  (!i. MEM i b.cs_current_insts ==> ~MEM lbl (get_successors i)) /\
  (!i. MEM i (added_insts b c) /\ MEM lbl (get_successors i) ==>
    MEM lbl (extend_window_targets i)) /\
  lbl NOTIN allowed /\ lbl NOTIN compiler_labels_future b.cs_next_label ==>
  !bb. MEM bb (emitted_blocks b c) ==> ~MEM lbl (bb_succs bb)
Proof
  rpt strip_tac >>
  drule_all emitted_block_targets_for_label_scope >> simp[]
QED

Theorem emitted_blocks_avoid_future_label_scope:
  peak_target_emit_step allowed a b /\
  (!i. MEM i a.cs_current_insts ==> ~MEM lbl (get_successors i)) /\
  (!i. MEM i (added_insts a b) /\ MEM lbl (get_successors i) ==>
    MEM lbl (extend_window_targets i)) /\
  lbl NOTIN allowed /\ lbl IN compiler_labels_future b.cs_next_label ==>
  !bb. MEM bb (emitted_blocks a b) ==> ~MEM lbl (bb_succs bb)
Proof
  rpt strip_tac >>
  drule_all emitted_block_targets_for_label_scope >> simp[]
QED

Triviality jnz_condition_not_label:
  i.inst_opcode = JNZ /\ label_positions_ok i /\ i.inst_operands = c :: ops ==>
  ~is_label_operand c
Proof
  strip_tac >> qpat_x_assum `label_positions_ok _` mp_tac >>
  asm_simp_tac (srw_ss()) [label_positions_ok_def] >>
  namedCases_on `ops` ["", "x rest"] >> simp[] >>
  Cases_on `x` >> simp[] >>
  namedCases_on `rest` ["", "y suffix"] >> simp[] >>
  Cases_on `y` >> simp[] >> Cases_on `suffix` >> simp[]
QED

Theorem o2_label_positions_ok_full_targets:
  o2_label_positions_ok i ==> get_successors i = extend_window_targets i
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = JNZ`
  >- (Cases_on `i.inst_operands` >>
      simp[extend_window_targets_def, get_successors_def, is_terminator_def,
           instruction_accessors] >>
      fs[Once o2_label_positions_ok_def] >> drule_all jnz_condition_not_label >>
      simp[scfg_nonlabel_get_label]) >>
  Cases_on `i.inst_opcode = DJMP`
  >- (Cases_on `i.inst_operands` >> fs[Once o2_label_positions_ok_def] >>
      fs[extend_window_targets_def, get_successors_def, is_terminator_def,
         instruction_accessors, scfg_nonlabel_get_label]) >>
  Cases_on `i.inst_opcode` >>
  asm_simp_tac bool_ss [extend_window_targets_def, get_successors_def,
                       is_terminator_def, opcode_case_def] >>
  fs[] >> qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def] >>
  simp[scfg_nonlabel_successors]
QED

Theorem inst_shape_ok_at_full_targets:
  inst_shape_ok_at shape i ==> get_successors i = extend_window_targets i
Proof
  Cases_on `shape` >> simp[inst_shape_ok_at_def] >>
  metis_tac[inst_shape_ok_o2_label_positions_ok, o2_label_positions_ok_full_targets]
QED

Theorem inst_shape_ok_full_targets:
  inst_shape_ok i ==> get_successors i = extend_window_targets i
Proof
  mp_tac (Q.INST [`shape` |-> `ShapeO1`] inst_shape_ok_at_full_targets) >>
  simp[inst_shape_ok_at_o1]
QED
