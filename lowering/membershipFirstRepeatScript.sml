Theory membershipFirstRepeat
Ancestors
  exprLowering exprSimBopRestWordLayout compileEnv fragExec
  loweringFirstRepeatCompose loweringFirstRepeatFragments emitHelperProps
  loweringCopyLoopRegions runtimePeakMemoryCode loweringShapeDefs loweringStateRelDefs
  context emitHelper compilerInstructionSuffix venomInst venomState list rich_list pred_set arithmetic

Triviality successors_with_last_instruction:
  bb_succs <|bb_label := l; bb_instructions := prefix ++ [inst]|> =
    REVERSE (nub (get_successors inst))
Proof
  Cases_on `prefix` >> simp[bb_succs_def, LAST_APPEND, LAST_CONS_cond]
QED

Theorem membership_loop_emitted_edges:
  compile_array_membership_loop needle arr len stride off
    (compile_ptr_load ctor imm loc) bound is_in sa = (out,sd) ==>
  ?h.
    ALL_DISTINCT [h.rw_entry; h.rw_cond; h.rw_body; h.rw_found; h.rw_incr; h.rw_exit] /\
    MAP (\bb. (bb.bb_label,bb_succs bb)) (REVERSE (emitted_blocks sa sd)) =
      [(sa.cs_current_bb,[h.rw_entry]);
       (h.rw_entry,[h.rw_cond]);
       (h.rw_cond,[h.rw_body;h.rw_exit]);
       (h.rw_body,[h.rw_incr;h.rw_found]);
       (h.rw_found,[h.rw_exit]);
       (h.rw_incr,[h.rw_cond])] /\
    h.rw_entry = fresh_label_output "in_entry" sa.cs_next_label /\
    h.rw_cond = fresh_label_output "in_cond" (sa.cs_next_label + 1) /\
    h.rw_body = fresh_label_output "in_body" (sa.cs_next_label + 2) /\
    h.rw_found = fresh_label_output "in_found" (sa.cs_next_label + 3) /\
    h.rw_incr = fresh_label_output "in_incr" (sa.cs_next_label + 4) /\
    h.rw_exit = fresh_label_output "in_exit" (sa.cs_next_label + 5) /\
    sd.cs_current_bb = h.rw_exit
Proof
  simp[rest_word_loop_factor_eq] >> strip_tac >>
  drule rest_word_loop_prefix_labels_distinct >>
  drule rest_word_loop_prefix_allocation >>
  drule rest_word_loop_prefix_shape >>
  drule rest_word_ptr_load_shape >> drule rest_word_loop_suffix_shape >>
  simp[rest_word_loop_prefix_shape_def, rest_word_loop_suffix_shape_def] >>
  rpt strip_tac >>
  `h.rw_exit <> h.rw_body` by metis_tac[] >>
  qexists_tac `h` >>
  asm_simp_tac std_ss [] >>
  simp[emitted_blocks_def, TAKE_LENGTH_TOO_LONG, TAKE_APPEND] >>
  simp[bb_succs_def, successors_with_last_instruction, get_successors_def,
       mk_inst_def, is_terminator_def, get_label_def, nub_def, LAST_CONS_cond]
QED

Triviality membership_loop_exit_no_successors:
  compile_array_membership_loop needle arr len stride off
    (compile_ptr_load ctor imm loc) bound is_in sa = (out,sd) ==>
  bb_succs <|bb_label := sd.cs_current_bb; bb_instructions := sd.cs_current_insts|> = []
Proof
  simp[rest_word_loop_factor_eq] >> strip_tac >> drule rest_word_loop_suffix_shape >>
  Cases_on `is_in` >> simp[rest_word_loop_suffix_shape_def] >> strip_tac >>
  gvs[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def, nub_def]
QED

Theorem membership_loop_regions:
  compile_state_ok sd /\
  DISJOINT allowed (compiler_labels_future sa.cs_next_label) /\
  compile_array_membership_loop needle arr len stride off
    (compile_ptr_load ctor imm loc) bound is_in sa = (out,sd) ==>
  lowering_loop_regions (COMPL (compiler_labels_future sa.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks sa sd)
Proof
  strip_tac >> drule membership_loop_emitted_edges >> strip_tac >>
  drule membership_loop_exit_no_successors >> simp[] >> strip_tac >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) (lowering_fragment_blocks sa sd) =
    [(sa.cs_current_bb,[h.rw_entry]); (h.rw_entry,[h.rw_cond]);
     (h.rw_cond,[h.rw_body;h.rw_exit]); (h.rw_body,[h.rw_incr;h.rw_found]);
     (h.rw_found,[h.rw_exit]); (h.rw_incr,[h.rw_cond]); (h.rw_exit,[])]` by
    fs[lowering_fragment_blocks_def, MAP_APPEND] >>
  drule_all lowering_fragment_edge_rows_distinct >> simp[] >> strip_tac >>
  irule lowering_loop_regions_membership_rows >> simp[] >>
  fs[DISJOINT_ALT'] >> rpt conj_tac >>
  gvs[fresh_label_output_in_future] >>
  qpat_assum `!x. x IN compiler_labels_future _ ==> x NOTIN allowed` irule >>
  simp[fresh_label_output_in_future]
QED

Triviality membership_ptr_load_stream:
  compile_ptr_load ctor imm loc op cs = (v,ct) ==>
  ?code. ct.cs_blocks = cs.cs_blocks /\
         ct.cs_current_bb = cs.cs_current_bb /\
         ct.cs_current_insts = cs.cs_current_insts ++ code /\
         ct.cs_next_label = cs.cs_next_label /\
         EVERY (\inst. get_successors inst = []) code
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, emit_op_def, emit_def,
       fresh_var_def, fresh_id_def] >>
  strip_tac >> gvs[] >>
  once_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED

Triviality membership_drop_length:
  (a:num) + b - (a + (b + c)) = 0
Proof
  decide_tac
QED

Triviality membership_loop_scoped_emission:
  compile_state_ok sa /\
  compile_array_membership_loop needle arr len stride off
    (compile_ptr_load ctor imm loc) bound is_in sa = (out,sd) ==>
  peak_emit_step {} sa sd
Proof
  simp[rest_word_loop_factor_eq] >> strip_tac >>
  drule rest_word_loop_prefix_labels_distinct >>
  drule rest_word_loop_prefix_allocation >>
  drule rest_word_loop_prefix_shape >>
  drule membership_ptr_load_stream >>
  drule rest_word_loop_suffix_allocation >>
  drule rest_word_loop_suffix_shape >>
  simp[rest_word_loop_prefix_shape_def, rest_word_loop_suffix_shape_def] >>
  rpt strip_tac >>
  `cs_extends sa sd` by
    (simp[cs_extends_def] >> qexists_tac `TAKE 6 sd.cs_blocks` >>
     simp[IS_PREFIX_APPEND, LAST_CONS_cond]) >>
  `sd.cs_next_label = sa.cs_next_label + 6` by metis_tac[] >>
  qabbrev_tac `labels = [h.rw_entry; h.rw_cond; h.rw_body; h.rw_found; h.rw_incr; h.rw_exit]` >>
  `!l. MEM l labels ==> l IN compiler_labels_future sa.cs_next_label /\
    l NOTIN compiler_labels_future sd.cs_next_label` by
    simp[Abbr `labels`, DISJ_IMP_THM, FORALL_AND_THM, fresh_label_output_in_future] >>
  `!l. MEM l labels ==> l NOTIN bound_labels sa` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  `ALL_DISTINCT labels` by simp[Abbr `labels`] >>
  `compiler_labels_future sd.cs_next_label SUBSET compiler_labels_future sa.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `compile_state_ok sd` by
    (fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, Abbr `labels`] >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  `MAP (\bb. bb.bb_label) (all_blocks sd) =
   MAP (\bb. bb.bb_label) (all_blocks sa) ++ labels` by
    simp[Abbr `labels`, all_blocks_def, MAP_APPEND, APPEND_ASSOC] >>
  `added_labels sa sd = labels` by
    (PURE_ONCE_REWRITE_TAC [added_labels_def, GSYM MAP_DROP] >>
     qpat_assum `MAP _ (all_blocks sd) = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  `EVERY (\l. l IN compiler_labels_future sa.cs_next_label /\
      l NOTIN compiler_labels_future (sa.cs_next_label + 6)) labels` by
    simp[Abbr `labels`, fresh_label_output_in_future] >>
  `EVERY (\inst. EVERY (\l. l IN compiler_labels_future sa.cs_next_label /\
      l NOTIN compiler_labels_future (sa.cs_next_label + 6)) (get_successors inst)) code` by
    (qpat_x_assum `EVERY _ code` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[EVERY_MEM]) >>
  simp[peak_emit_step_def] >>
  Cases_on `bound` >> Cases_on `0 < off` >> Cases_on `is_in` >>
  fs[] >>
  simp[added_insts_def, state_insts_def, all_blocks_def] >>
  simp[MAP_APPEND, FLAT_APPEND, APPEND_ASSOC, DROP_APPEND, DROP_LENGTH_TOO_LONG,
       EVERY_APPEND] >>
  simp[membership_drop_length, EVERY_APPEND] >>
  simp[get_successors_def, mk_inst_def, is_terminator_def, get_label_def,
       fresh_label_output_in_future]
QED

Theorem membership_loop_region_action[simp]:
  lowering_copy_region_action (compile_array_membership_loop needle arr len stride off
    (compile_ptr_load ctor imm loc) bound is_in)
Proof
  simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `compile_array_membership_loop needle arr len stride off
    (compile_ptr_load ctor imm loc) bound is_in a` >> simp[] >>
  imp_res_tac membership_loop_scoped_emission >>
  imp_res_tac membership_loop_exit_no_successors >> simp[] >>
  gen_tac >> irule (Q.INST [`allowed` |-> `{} : string -> bool`] membership_loop_regions
    |> SIMP_RULE (srw_ss()) []) >>
  metis_tac[peak_emit_step_def]
QED
