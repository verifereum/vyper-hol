Theory loweringReservedLoopScope
Ancestors
  loweringFirstRepeatFragments loweringShapeDefs runtimePeakMemoryCode
  compilerInstructionSuffix loweringStateRelDefs emitHelperProps compileEnv venomState
  list rich_list pred_set arithmetic

Theorem lowering_reserved_loop_emits:
  compile_state_ok a /\ peak_emit_step {} b c /\
  b.cs_blocks =
    <|bb_label := fresh_label_output hn a.cs_next_label; bb_instructions := header_code|> ::
    <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ opening|> ::
    a.cs_blocks /\
  b.cs_current_bb = fresh_label_output bn (a.cs_next_label + 1) /\
  b.cs_current_insts = [] /\ b.cs_next_label = a.cs_next_label + 3 /\
  d.cs_blocks =
    <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts ++ closing|> ::
    c.cs_blocks /\
  d.cs_current_bb = fresh_label_output en (a.cs_next_label + 2) /\
  d.cs_current_insts = [] /\ d.cs_next_label = c.cs_next_label /\
  EVERY (\i. EVERY (\l. l = fresh_label_output hn a.cs_next_label \/
    l = b.cs_current_bb \/ l = d.cs_current_bb) (get_successors i))
    (opening ++ header_code ++ closing) ==>
  peak_emit_step {} a d
Proof
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `cs_extends a b /\ cs_extends c d` by
    (conj_tac >> simp[cs_extends_def] >>
     rpt (goal_assum (drule_at Any)) >> simp[IS_PREFIX_APPEND]) >>
  `state_insts b = state_insts a ++ (opening ++ header_code) /\
   state_insts d = state_insts c ++ closing` by
    simp[state_insts_def, all_blocks_def, REVERSE_APPEND, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  `added_insts a b = opening ++ header_code /\ added_insts c d = closing` by
    asm_simp_tac bool_ss [added_insts_def, DROP_LENGTH_APPEND] >>
  `MAP (\bb. bb.bb_label) (all_blocks b) =
      MAP (\bb. bb.bb_label) (all_blocks a) ++ [fresh_label_output hn a.cs_next_label; b.cs_current_bb] /\
    MAP (\bb. bb.bb_label) (all_blocks d) =
      MAP (\bb. bb.bb_label) (all_blocks c) ++ [d.cs_current_bb]` by
    simp[all_blocks_def, REVERSE_APPEND, MAP_APPEND, APPEND_ASSOC] >>
  `added_labels a b = [fresh_label_output hn a.cs_next_label; b.cs_current_bb] /\
   added_labels c d = [d.cs_current_bb]` by
    (asm_simp_tac bool_ss [added_labels_def] >> metis_tac[LENGTH_MAP, DROP_LENGTH_APPEND]) >>
  `cs_extends b c /\ b.cs_next_label <= c.cs_next_label /\ compile_state_ok c` by
    fs[peak_emit_step_def] >>
  `d.cs_current_bb NOTIN bound_labels b` by
    (mp_tac (Q.INST [`header` |->
       `<|bb_label := fresh_label_output hn a.cs_next_label; bb_instructions := header_code|>`,
       `preheader` |-> `<|bb_label := a.cs_current_bb;
                          bb_instructions := a.cs_current_insts ++ opening|>`]
       lowering_reserved_loop_start_ok) >> simp[]) >>
  `d.cs_current_bb NOTIN compiler_labels_future b.cs_next_label` by
    simp[fresh_label_output_in_future] >>
  `d.cs_current_bb NOTIN bound_labels c` by
    (drule lowering_bound_labels_append >> fs[peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  `d.cs_current_bb NOTIN compiler_labels_future d.cs_next_label` by
    metis_tac[compiler_labels_future_antimono, SUBSET_DEF] >>
  `compile_state_ok d` by
    gvs[compile_state_ok_def, bound_labels_def, DISJOINT_INSERT] >>
  `cs_extends a c /\ cs_extends a d` by metis_tac[cs_extends_trans] >>
  `added_insts a d = (opening ++ header_code) ++ added_insts b c ++ closing` by
    metis_tac[added_insts_append, APPEND_ASSOC] >>
  `added_labels a d =
      [fresh_label_output hn a.cs_next_label; b.cs_current_bb] ++
      added_labels b c ++ [d.cs_current_bb]` by
    metis_tac[peak_added_labels_append, APPEND_ASSOC] >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    (irule compiler_labels_future_antimono >> simp[]) >>
  `a.cs_next_label + 2 < c.cs_next_label` by decide_tac >>
  `!nm. fresh_label_output nm a.cs_next_label IN compiler_labels_future a.cs_next_label DIFF
            compiler_labels_future c.cs_next_label /\
         fresh_label_output nm (a.cs_next_label + 1) IN compiler_labels_future a.cs_next_label DIFF
            compiler_labels_future c.cs_next_label /\
         fresh_label_output nm (a.cs_next_label + 2) IN compiler_labels_future a.cs_next_label DIFF
            compiler_labels_future c.cs_next_label` by
    (simp[fresh_label_output_in_future] >> decide_tac) >>
  fs[peak_emit_step_def, EVERY_APPEND, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED
