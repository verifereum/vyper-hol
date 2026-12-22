Theory wordCopyFirstRepeat
Ancestors
  compileEnv context emitHelper emitHelperProps fragExec venomInst venomState
  loweringFirstRepeatCompose loweringFirstRepeatFragments runtimePeakMemoryCode
  loweringCopyLoopRegions loweringStateRelDefs
  list rich_list pred_set

Triviality word_copy_open_code:
  (compile_ptr_load ctor imm ld addr sa = (v,sb) ==>
     sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
     sb.cs_next_label = sa.cs_next_label) /\
  (compile_ptr_store ctor imm sd addr v sa = ((),sb) ==>
     sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
     sb.cs_next_label = sa.cs_next_label) /\
  ((if scale = 1 then emit_op ADD [addr; Var ctr]
    else do offset <- emit_op MUL [Var ctr; Lit (n2w scale)];
            emit_op ADD [addr; offset] od) sa = (r,sb) ==>
     sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
     sb.cs_next_label = sa.cs_next_label)
Proof
  rpt conj_tac
  >- (Cases_on `ld` >> Cases_on `ctor` >> Cases_on `imm` >>
      simp[compile_ptr_load_def, compile_imm_load_word_def, emit_op_def,
           fresh_id_def, fresh_var_def, comp_bind_def, comp_ignore_bind_def,
           comp_return_def, emit_def] >> strip_tac >> gvs[])
  >- (Cases_on `sd` >> Cases_on `ctor` >> Cases_on `imm` >>
      simp[compile_ptr_store_def, compile_imm_store_word_def, emit_op_def, emit_void_def,
           fresh_id_def, fresh_var_def, comp_bind_def, comp_ignore_bind_def,
           comp_return_def, emit_def] >> strip_tac >> gvs[]) >>
  IF_CASES_TAC >>
  simp[emit_op_def, fresh_id_def, fresh_var_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def] >> strip_tac >> gvs[]
QED

Theorem word_copy_emitted_edges:
  compile_word_copy_loop_base src dst cnt ld sd ctor imm sa = (out,sb) ==>
  MAP (\bb. (bb.bb_label,bb_succs bb)) (REVERSE (emitted_blocks sa sb)) =
    [(sa.cs_current_bb,[fresh_label_output "wcopy_cond" sa.cs_next_label]);
     (fresh_label_output "wcopy_cond" sa.cs_next_label,
        [fresh_label_output "wcopy_body" (sa.cs_next_label + 1);
         fresh_label_output "wcopy_exit" (sa.cs_next_label + 2)]);
     (fresh_label_output "wcopy_body" (sa.cs_next_label + 1),
        [fresh_label_output "wcopy_cond" sa.cs_next_label])] /\
  sb.cs_current_bb = fresh_label_output "wcopy_exit" (sa.cs_next_label + 2) /\
  sb.cs_current_insts = [] /\ sb.cs_next_label = sa.cs_next_label + 3
Proof
  simp_tac bool_ss [compile_word_copy_loop_base_def, LET_THM,
       comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  imp_res_tac word_copy_open_code >>
  gvs[emit_op_def, emit_inst_def, fresh_label_def, fresh_var_def, fresh_id_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_def, new_block_def] >>
  simp[emitted_blocks_def, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
  `fresh_label_output "wcopy_exit" (sa.cs_next_label + 2) <>
   fresh_label_output "wcopy_body" (sa.cs_next_label + 1)` by
    (strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  rename1 `compile_ptr_store ctor imm sd _ _ _ = ((),latch)` >>
  Cases_on `sa.cs_current_insts` >> Cases_on `latch.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, is_terminator_def,
       get_label_def, nub_def, LAST_APPEND, LAST_CONS_cond, APPEND_ASSOC]
QED

Theorem word_copy_loop_regions:
  compile_state_ok sa /\
  DISJOINT allowed (compiler_labels_future sa.cs_next_label) /\
  compile_word_copy_loop_base src dst cnt ld sd ctor imm sa = (out,sb) ==>
  lowering_loop_regions (COMPL (compiler_labels_future sa.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks sa sb)
Proof
  strip_tac >> drule word_copy_emitted_edges >> strip_tac >>
  drule_all peak_extend_word_copy_step >> strip_tac >>
  `compile_state_ok sb` by fs[peak_copy_step_def, peak_emit_step_def] >>
  `bb_succs <|bb_label := fresh_label_output "wcopy_exit" (sa.cs_next_label + 2);
              bb_instructions := []|> = []` by simp[bb_succs_def] >>
  irule lowering_fragment_three_block_loop >>
  simp[fresh_label_output_in_future] >>
  fs[DISJOINT_ALT'] >> conj_tac >>
  qpat_assum `!x. x IN compiler_labels_future _ ==> x NOTIN allowed` irule >>
  simp[fresh_label_output_in_future]
QED

Theorem word_copy_loop_region_action[simp]:
  lowering_copy_region_action (compile_word_copy_loop_base src dst cnt ld sd ctor imm)
Proof
  simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `compile_word_copy_loop_base src dst cnt ld sd ctor imm a` >>
  rename1 `compile_word_copy_loop_base src dst cnt ld sd ctor imm a = (ret_val,end_st)` >>
  drule word_copy_emitted_edges >> strip_tac >>
  drule_all peak_extend_word_copy_step >> strip_tac >>
  `peak_emit_step {} a end_st` by fs[peak_copy_step_def] >>
  simp[bb_succs_def] >> gen_tac >>
  mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`, `sa` |-> `a`,
    `sb` |-> `end_st`, `out` |-> `ret_val`] word_copy_loop_regions) >> simp[]
QED
