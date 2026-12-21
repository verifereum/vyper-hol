Theory createResultFirstRepeat
Ancestors
  builtinCreate compileEnv context emitHelper emitHelperProps fragExec
  loweringForwardRegions loweringFirstRepeatFragments loweringFirstRepeatCompose
  loweringCopyLoopRegions loweringShapeDefs loweringStateRelDefs runtimePeakMemoryCode
  venomInst venomState venomWf list rich_list pred_set arithmetic

Triviality create_branch_indices:
  a <> b /\ a <> c /\ b <> c /\
  MAP (\bb. (bb.bb_label,bb_succs bb)) fn.fn_blocks = [(a,[b;c]);(b,[]);(c,[])] ==>
  lowering_loop_regions exposed fn
Proof
  strip_tac >> irule lowering_loop_regions_forward_edges >>
  `fn_labels fn = [a;b;c]` by
    (qpat_x_assum `MAP _ fn.fn_blocks = _` (mp_tac o Q.AP_TERM `MAP FST`) >>
     simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `MAP _ fn.fn_blocks = _` mp_tac >>
  fs[MAP_APPEND] >>
  Cases_on `pre` >> fs[] >>
  rename1 `fn.fn_blocks = first::(rest ++ [bb] ++ post)` >>
  Cases_on `rest` >> fs[] >>
  rename1 `fn.fn_blocks = first::second::(rest ++ [bb] ++ post)` >>
  Cases_on `rest` >> simp[]
QED

Triviality create_result_forward_emission:
  compile_state_ok a /\ get_label res = NONE /\
  compile_check_create_result res T a = (out,b) ==>
  peak_emit_step {} a b /\ b.cs_current_insts = [] /\
  !fn exposed. lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  simp[compile_check_create_result_def, compile_alloc_buffer_def, LET_THM, fresh_label_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_void_def, emit_inst_def,
       emit_op_def, fresh_var_def, fresh_id_def, emit_def, new_block_def] >>
  strip_tac >>
  qabbrev_tac `fail_lbl = fresh_label_output "create_fail" a.cs_next_label` >>
  qabbrev_tac `ok_lbl = fresh_label_output "create_ok" (a.cs_next_label + 1)` >>
  qpat_x_assum `_ = b` (assume_tac o SYM) >>
  `get_label out = NONE` by metis_tac[] >>
  `fail_lbl <> ok_lbl` by
    (simp[Abbr `fail_lbl`, Abbr `ok_lbl`] >> strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  `!l. (l = fail_lbl \/ l = ok_lbl) ==> l IN compiler_labels_future a.cs_next_label /\
    l NOTIN compiler_labels_future (a.cs_next_label + 2)` by
    simp[Abbr `fail_lbl`, Abbr `ok_lbl`, DISJ_IMP_THM, FORALL_AND_THM, fresh_label_output_in_future] >>
  `!l. (l = fail_lbl \/ l = ok_lbl) ==> l NOTIN bound_labels a` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  `compiler_labels_future (a.cs_next_label + 2) SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `cs_extends a b` by
    (simp[cs_extends_def] >> qexists_tac `TAKE 2 b.cs_blocks` >>
     simp[IS_PREFIX_APPEND, LAST_CONS_cond]) >>
  `compile_state_ok b` by
    (fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]) >>
  `MAP (\bb. bb.bb_label) (all_blocks b) =
   MAP (\bb. bb.bb_label) (all_blocks a) ++ [fail_lbl;ok_lbl]` by
    simp[all_blocks_def, MAP_APPEND, APPEND_ASSOC] >>
  `added_labels a b = [fail_lbl;ok_lbl]` by
    (PURE_ONCE_REWRITE_TAC [added_labels_def, GSYM MAP_DROP] >>
     qpat_assum `MAP _ (all_blocks b) = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  conj_tac
  >- (simp[peak_emit_step_def, added_insts_def, state_insts_def, all_blocks_def,
           MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
      PURE_ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
      PURE_REWRITE_TAC [GSYM LENGTH_APPEND, DROP_LENGTH_APPEND] >>
      simp[get_successors_def, is_terminator_def,
           mk_inst_def, get_label_def, Abbr `fail_lbl`, Abbr `ok_lbl`,
           fresh_label_output_in_future]) >>
  simp[] >> rpt gen_tac >>
  irule create_branch_indices >>
  qexistsl_tac [`a.cs_current_bb`, `fail_lbl`, `ok_lbl`] >>
  fs[lowering_fragment_blocks_def, emitted_blocks_def, TAKE_APPEND, TAKE_LENGTH_TOO_LONG,
     bound_labels_def, bb_succs_def, mk_inst_def, get_successors_def, is_terminator_def,
     get_label_def, nub_def, LAST_APPEND_NOT_NIL, LAST_CONS_cond] >>
  Cases_on `a.cs_current_insts` >>
  simp[mk_inst_def, get_label_def, nub_def, is_terminator_def,
       LAST_APPEND_NOT_NIL, LAST_CONS_cond]
QED

Theorem check_create_result_region_action:
  (revert_on_failure ==> get_label result = NONE) ==>
  lowering_copy_region_action (compile_check_create_result result revert_on_failure)
Proof
  Cases_on `revert_on_failure` >> simp[]
  >~ [`compile_check_create_result _ F`] >- simp[compile_check_create_result_def] >>
  simp[lowering_copy_region_action_def] >> strip_tac >> gen_tac >> strip_tac >>
  Cases_on `compile_check_create_result result T a` >> simp[] >>
  drule_all create_result_forward_emission >> simp[bb_succs_def]
QED
