Theory uint2strFirstRepeat
Ancestors
  exprSimUint2Str builtinStrings compileEnv context emitHelper emitHelperProps fragExec
  loweringFirstRepeatCompose loweringFirstRepeatFragments loweringCopyLoopRegions
  runtimePeakMemoryCode loweringStateRelDefs loweringShapeDefs compilerInstructionSuffix
  venomInst venomState list rich_list pred_set arithmetic

Triviality u2s_label_indices:
  i < 6 /\ j < 6 ==> (u2s_label a i = u2s_label a j <=> i = j)
Proof
  strip_tac >> eq_tac >> simp[] >>
  simp[u2s_label_def, fresh_label_def] >> strip_tac >>
  drule fresh_label_output_inj >> simp[]
QED

Theorem uint2str_emitted_edges:
  compile_uint2str op n sz sa = (out,sb) ==>
  MAP (\bb. (bb.bb_label, bb_succs bb)) (REVERSE (emitted_blocks sa sb)) =
    [(sa.cs_current_bb,[u2s_label sa 0]);
     (u2s_label sa 0,[u2s_label sa 1; u2s_label sa 3]);
     (u2s_label sa 1,[u2s_label sa 2; u2s_label sa 4]);
     (u2s_label sa 2,[u2s_label sa 1]);
     (u2s_label sa 3,[u2s_label sa 5]);
     (u2s_label sa 4,[u2s_label sa 5])] /\
  sb.cs_current_bb = u2s_label sa 5 /\ sb.cs_current_insts = [] /\
  sb.cs_next_label = sa.cs_next_label + 6
Proof
  strip_tac >> drule compile_uint2str_layout >> strip_tac >>
  `a.cs_blocks = sa.cs_blocks /\ a.cs_current_bb = sa.cs_current_bb /\
    a.cs_next_label = sa.cs_next_label` by
    gvs[compile_alloc_buffer_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_var_def, fresh_id_def, emit_op_def, emit_def, LET_THM] >>
  `!k. u2s_label a k = u2s_label sa k` by
    simp[u2s_label_def, fresh_label_def] >>
  qpat_x_assum `u2s_layout _ _ _ _ _`
    (SUBST_ALL_TAC o REWRITE_RULE [u2s_layout_def]) >>
  `emitted_blocks sa (u2s_end a op ba.buf_operand n) = u2s_blocks a op ba.buf_operand n` by
    (irule emitted_blocks_append >> simp[u2s_end_def]) >>
  `u2s_label sa 0 <> u2s_label sa 1 /\
   u2s_label sa 1 <> u2s_label sa 3 /\
   u2s_label sa 2 <> u2s_label sa 4` by
    simp[u2s_label_indices] >>
  Cases_on `a.cs_current_insts` >>
  simp[u2s_end_def, u2s_blocks_def, u2s_setup_def, u2s_check_def,
       u2s_cond_def, u2s_body_def, u2s_zero_def, u2s_final_def,
       bb_succs_def, get_successors_def, u2s_inst_def, mk_inst_def,
       get_label_def, is_terminator_def, nub_def, LAST_APPEND, LAST_CONS_cond]
QED

Theorem uint2str_loop_regions:
  compile_state_ok sb /\
  DISJOINT allowed (compiler_labels_future sa.cs_next_label) /\
  compile_uint2str op n sz sa = (out,sb) ==>
  lowering_loop_regions (COMPL (compiler_labels_future sa.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks sa sb)
Proof
  strip_tac >> drule uint2str_emitted_edges >> strip_tac >>
  `bb_succs <|bb_label := u2s_label sa 5; bb_instructions := []|> = []` by simp[bb_succs_def] >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) (lowering_fragment_blocks sa sb) =
    [(sa.cs_current_bb,[u2s_label sa 0]);
     (u2s_label sa 0,[u2s_label sa 1;u2s_label sa 3]);
     (u2s_label sa 1,[u2s_label sa 2;u2s_label sa 4]);
     (u2s_label sa 2,[u2s_label sa 1]);
     (u2s_label sa 3,[u2s_label sa 5]);
     (u2s_label sa 4,[u2s_label sa 5]); (u2s_label sa 5,[])]` by
    simp[lowering_fragment_blocks_def, MAP_APPEND] >>
  drule_all lowering_fragment_edge_rows_distinct >> simp[] >> strip_tac >>
  irule lowering_loop_regions_uint2str_rows >> simp[] >>
  fs[DISJOINT_ALT'] >> rpt conj_tac >>
  gvs[u2s_label_def, fresh_label_def, fresh_label_output_in_future] >>
  qpat_assum `!x. x IN compiler_labels_future _ ==> x NOTIN allowed` irule >>
  simp[fresh_label_output_in_future]
QED

Triviality u2s_label_in_future:
  u2s_label a k IN compiler_labels_future n <=> n <= a.cs_next_label + k
Proof
  simp[u2s_label_def, fresh_label_def, fresh_label_output_in_future]
QED

Triviality uint2str_layout_peak:
  compile_state_ok a ==> peak_emit_step {} a (u2s_end a op buf n)
Proof
  strip_tac >>
  `cs_extends a (u2s_end a op buf n)` by
    (simp[cs_extends_def, u2s_end_def] >>
     simp[u2s_blocks_def, IS_PREFIX_APPEND]) >>
  `!k. u2s_label a k NOTIN bound_labels a` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> gen_tac >>
     `u2s_label a k IN compiler_labels_future a.cs_next_label` by simp[u2s_label_in_future] >>
     metis_tac[]) >>
  `compiler_labels_future (a.cs_next_label + 6) SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `compile_state_ok (u2s_end a op buf n)` by
    (qpat_x_assum `compile_state_ok a` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, u2s_end_def, u2s_blocks_def,
          MAP_APPEND, ALL_DISTINCT_APPEND, DISJOINT_ALT, u2s_label_indices,
          u2s_label_in_future] >> strip_tac >>
     rpt conj_tac >> rpt strip_tac >>
     gvs[SUBSET_DEF, bound_labels_def, u2s_label_in_future] >> metis_tac[]) >>
  `MAP (\bb. bb.bb_label) (all_blocks (u2s_end a op buf n)) =
    MAP (\bb. bb.bb_label) (all_blocks a) ++ MAP (u2s_label a) [0;1;2;3;4;5]` by
    simp[all_blocks_def, u2s_end_def, u2s_blocks_def, REVERSE_APPEND, MAP_APPEND, APPEND_ASSOC] >>
  `added_labels a (u2s_end a op buf n) = MAP (u2s_label a) [0;1;2;3;4;5]` by
    (PURE_ONCE_REWRITE_TAC [added_labels_def, GSYM MAP_DROP] >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> simp[DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  qabbrev_tac `tail = u2s_setup a op buf ++ u2s_check a ++ u2s_cond a ++ u2s_body a buf n ++
    u2s_zero a buf n ++ u2s_final a buf n` >>
  `state_insts (u2s_end a op buf n) = state_insts a ++ tail` by
    simp[Abbr `tail`, state_insts_def, all_blocks_def, u2s_end_def, u2s_blocks_def,
      REVERSE_APPEND, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  `added_insts a (u2s_end a op buf n) = tail` by
    (PURE_REWRITE_TAC [added_insts_def] >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> simp[DROP_LENGTH_APPEND]) >>
  simp[Abbr `tail`, peak_emit_step_def, u2s_setup_def, u2s_check_def,
       u2s_cond_def, u2s_body_def, u2s_zero_def, u2s_final_def, EVERY_APPEND,
       u2s_inst_def, mk_inst_def, get_successors_def, get_label_def,
       is_terminator_def, u2s_label_in_future] >>
  simp[u2s_end_def, u2s_label_in_future]
QED

Theorem uint2str_loop_region_action[simp]:
  lowering_copy_region_action (compile_uint2str op n sz)
Proof
  simp[lowering_copy_region_action_def] >> gen_tac >>
  rename1 `compile_state_ok start /\ _ ==> _` >> strip_tac >>
  Cases_on `compile_uint2str op n sz start` >>
  rename1 `compile_uint2str op n sz start = (ret,last)` >>
  drule compile_uint2str_layout >> strip_tac >>
  rename1 `compile_alloc_buffer (sz + n) start = (buf,allocated)` >>
  `lowering_copy_region_action (compile_alloc_buffer (sz + n))` by
    (simp[compile_alloc_buffer_def] >>
     irule lowering_copy_region_action_bind >> simp[] >>
     mp_tac (Q.INST [`opc` |-> `ALLOCA`, `ops` |-> `[Lit (n2w (sz + n))]`]
       lowering_copy_region_action_emit) >>
     simp[get_successors_def, mk_inst_def, is_terminator_def]) >>
  `peak_emit_step {} start allocated` by
    (qpat_x_assum `lowering_copy_region_action (compile_alloc_buffer (sz + n))`
       (mp_tac o Q.SPEC `start` o REWRITE_RULE [lowering_copy_region_action_def]) >>
     simp[]) >>
  `compile_state_ok allocated` by fs[peak_emit_step_def] >>
  `peak_emit_step {} allocated last` by metis_tac[uint2str_layout_peak, u2s_layout_def] >>
  simp[] >> conj_tac
  >- (fs[peak_emit_step_def] >>
      drule_all added_insts_append >> disch_then SUBST1_TAC >>
      drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
      imp_res_tac compiler_labels_future_antimono >>
      fs[SUBSET_DEF, EVERY_APPEND, EVERY_MEM] >>
      metis_tac[cs_extends_trans, LESS_EQ_TRANS]) >>
  conj_tac >- fs[u2s_layout_def, u2s_end_def, bb_succs_def] >>
  gen_tac >> irule (Q.INST [`allowed` |-> `{} : string -> bool`] uint2str_loop_regions
    |> SIMP_RULE (srw_ss()) []) >>
  metis_tac[peak_emit_step_def]
QED
