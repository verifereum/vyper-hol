Theory callRevertFirstRepeat
Ancestors
  exprValueFirstRepeat loweringCopyLoopRegions loweringBranchFragments
  loweringFirstRepeatFragments loweringFirstRepeatCompose runtimePeakMemoryCode
  builtinSystem builtinSimple exprLowering compileEnv context emitHelper emitHelperProps
  loweringShapeDefs loweringStateRelDefs fragExec fragFuel venomInst venomState venomWf
  rich_list list pair pred_set arithmetic
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Triviality call_revert_forward:
  ALL_DISTINCT [head.bb_label;failed.bb_label;cont.bb_label] /\
  bb_succs head = [failed.bb_label;cont.bb_label] /\
  bb_succs failed = [] /\ bb_succs cont = [] ==>
  lowering_loop_regions exposed (fn with fn_blocks := [head;failed;cont])
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`head` |-> `head`,`left` |-> `fn with fn_blocks := [failed]`,
    `right` |-> `fn with fn_blocks := [cont]`,`protected` |-> `UNIV : string -> bool`,
    `join` |-> `F`] lowering_branches_join_regions) >>
  fs[fn_labels_def, fn_cfg_edge_def, lowering_loop_regions_singleton] >> metis_tac[MEM]
QED

Theorem call_revert_propagation_region_action:
  get_label success = NONE ==>
  lowering_copy_region_action
    (do fail_lbl <- fresh_label fail_name;
        cont_lbl <- fresh_label cont_name;
        emit_inst JNZ [success; Label cont_lbl; Label fail_lbl] [];
        new_block fail_lbl;
        rds <- emit_op RETURNDATASIZE [];
        rbuf <- compile_alloc_buffer 0;
        emit_void RETURNDATACOPY [rbuf.buf_operand; Lit 0w; rds];
        emit_inst REVERT [rbuf.buf_operand; rds] [];
        new_block cont_lbl;
        comp_return ()
     od)
Proof
  simp[lowering_copy_region_action_def] >> strip_tac >> gen_tac >> strip_tac >>
  qabbrev_tac `fail_lbl = fresh_label_output fail_name a.cs_next_label` >>
  qabbrev_tac `cont_lbl = fresh_label_output cont_name (a.cs_next_label + 1)` >>
  `fail_lbl <> cont_lbl` by
    (simp[Abbr `fail_lbl`, Abbr `cont_lbl`] >> strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  `!l. (l = fail_lbl \/ l = cont_lbl) ==> l IN compiler_labels_future a.cs_next_label /\
    l NOTIN compiler_labels_future (a.cs_next_label + 2)` by
    simp[Abbr `fail_lbl`, Abbr `cont_lbl`, DISJ_IMP_THM, FORALL_AND_THM, fresh_label_output_in_future] >>
  `!l. (l = fail_lbl \/ l = cont_lbl) ==> l NOTIN bound_labels a` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  `compiler_labels_future (a.cs_next_label + 2) SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  qabbrev_tac `b = SND (do fl <- fresh_label fail_name;
       cl <- fresh_label cont_name;
       emit_inst JNZ [success;Label cl;Label fl] [];
       new_block fl;
       rds <- emit_op RETURNDATASIZE [];
       rbuf <- compile_alloc_buffer 0;
       emit_void RETURNDATACOPY [rbuf.buf_operand;Lit 0w;rds];
       emit_inst REVERT [rbuf.buf_operand;rds] [];
       new_block cl;
       comp_return () od a)` >>
  `b.cs_next_label = a.cs_next_label + 2 /\ b.cs_current_bb = cont_lbl /\
   b.cs_current_insts = [] /\
   ?head failed. b.cs_blocks = failed :: head :: a.cs_blocks /\
     head.bb_label = a.cs_current_bb /\ failed.bb_label = fail_lbl /\
     head.bb_instructions = a.cs_current_insts ++ [mk_inst a.cs_next_id JNZ [success;Label cont_lbl;Label fail_lbl] []] /\
     (EVERY (\i. get_successors i = []) failed.bb_instructions)` by
    simp[Abbr `b`, compile_alloc_buffer_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
         emit_void_def, emit_inst_def, emit_op_def, fresh_var_def, fresh_label_def, fresh_id_def,
         emit_def, new_block_def, Abbr `fail_lbl`, Abbr `cont_lbl`, get_successors_def,
         is_terminator_def, mk_inst_def, get_label_def] >>
  `cs_extends a b` by simp[cs_extends_def] >>
  `compile_state_ok b` by
    (fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]) >>
  `added_labels a b = [fail_lbl;cont_lbl]` by
    (`MAP (\bb. bb.bb_label) (all_blocks b) = MAP (\bb. bb.bb_label) (all_blocks a) ++ [fail_lbl;cont_lbl]` by
       simp[all_blocks_def, MAP_APPEND, APPEND_ASSOC] >>
     PURE_ONCE_REWRITE_TAC [added_labels_def, GSYM MAP_DROP] >>
     qpat_assum `MAP _ (all_blocks b) = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  `state_insts b = state_insts a ++
      mk_inst a.cs_next_id JNZ [success;Label cont_lbl;Label fail_lbl] [] :: failed.bb_instructions` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  `added_insts a b = mk_inst a.cs_next_id JNZ [success;Label cont_lbl;Label fail_lbl] [] ::
    failed.bb_instructions` by simp[added_insts_def, DROP_LENGTH_APPEND] >>
  `get_successors (mk_inst a.cs_next_id JNZ [success;Label cont_lbl;Label fail_lbl] []) =
     [cont_lbl;fail_lbl]` by simp[mk_inst_def, get_successors_def, is_terminator_def, get_label_def] >>
  simp[] >> conj_tac
  >- (simp[peak_emit_step_def, EVERY_MEM, DISJ_IMP_THM, FORALL_AND_THM] >>
      fs[EVERY_MEM] >> metis_tac[MEM]) >>
  simp[bb_succs_def] >> gen_tac >>
  `lowering_fragment_blocks a b = [head;failed;<|bb_label := cont_lbl;bb_instructions := []|>]` by
    simp[lowering_fragment_blocks_def, emitted_blocks_def] >>
  `bb_succs failed = []` by
    (Cases_on `failed.bb_instructions` >> fs[bb_succs_def, EVERY_MEM] >>
     `MEM (LAST (h::t)) (h::t)` by simp[LAST_MEM] >>
     fs[MEM] >>
     metis_tac[]) >>
  simp[] >> irule call_revert_forward >> simp[bb_succs_def] >>
  conj_tac >- metis_tac[bound_labels_def, IN_INSERT] >>
  Cases_on `a.cs_current_insts` >> simp[nub_def, LAST_CONS_cond, LAST_APPEND_NOT_NIL]
QED

Theorem call_emit_region[simp]:
  MEM opc [DELEGATECALL;STATICCALL;CALL;RETURNDATASIZE;EXTCODESIZE;XOR] ==>
  lowering_copy_region_action (emit_op opc ops) /\
  lowering_copy_region_action (emit_void opc ops)
Proof
  strip_tac >> irule lowering_copy_region_action_emit >>
  gvs[get_successors_def, mk_inst_def, is_terminator_def]
QED

val compose = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[],
  irule lowering_copy_region_action_ignore_bind >> simp[],
  conj_tac, gen_tac]) >> simp[];

Theorem select_region_action[simp]:
  lowering_copy_region_action (compile_select c x y)
Proof
  simp[compile_select_def] >> compose
QED

Theorem extcodesize_check_region_action[simp]:
  lowering_copy_region_action (compile_extcodesize_check addr)
Proof
  simp[compile_extcodesize_check_def] >> compose
QED

Theorem return_value_decode_region_action[simp]:
  lowering_copy_region_action (compile_return_value_decode mn mx)
Proof
  simp[compile_return_value_decode_def] >> compose
QED

Theorem emit_op_region_bind_nonlabel:
  get_successors (mk_inst 0 opc ops []) = [] /\
  (!v. get_label v = NONE ==> lowering_copy_region_action (k v)) ==>
  lowering_copy_region_action (comp_bind (emit_op opc ops) k)
Proof
  strip_tac >>
  qabbrev_tac `k' = \v. if get_label v = NONE then k v else comp_return ARB` >>
  `comp_bind (emit_op opc ops) k = comp_bind (emit_op opc ops) k'` by
    (simp[FUN_EQ_THM, comp_bind_def] >> gen_tac >> Cases_on `emit_op opc ops x` >>
     rename1 `emit_op opc ops x = (v,b)` >>
     drule emitted_insts_emit_op >> simp[Abbr `k'`, get_label_def]) >>
  pop_assum SUBST1_TAC >> irule lowering_copy_region_action_bind >>
  simp[Abbr `k'`] >> conj_tac
  >- (gen_tac >> COND_CASES_TAC >> simp[]) >>
  drule lowering_copy_region_action_emit >> simp[]
QED

Theorem call_revert_then_region_action:
  get_label success = NONE /\ lowering_copy_region_action k ==>
  lowering_copy_region_action
    (do fail_lbl <- fresh_label fail_name;
        cont_lbl <- fresh_label cont_name;
        emit_inst JNZ [success; Label cont_lbl; Label fail_lbl] [];
        new_block fail_lbl;
        rds <- emit_op RETURNDATASIZE [];
        rbuf <- compile_alloc_buffer 0;
        emit_void RETURNDATACOPY [rbuf.buf_operand; Lit 0w; rds];
        emit_inst REVERT [rbuf.buf_operand; rds] [];
        new_block cont_lbl;
        k
     od)
Proof
  strip_tac >>
  `lowering_copy_region_action
     (comp_ignore_bind (do fl <- fresh_label fail_name; cl <- fresh_label cont_name;
       emit_inst JNZ [success;Label cl;Label fl] []; new_block fl;
       rds <- emit_op RETURNDATASIZE []; rbuf <- compile_alloc_buffer 0;
       emit_void RETURNDATACOPY [rbuf.buf_operand;Lit 0w;rds];
       emit_inst REVERT [rbuf.buf_operand;rds] []; new_block cl;
       comp_return () od) k)` by
    simp[lowering_copy_region_action_ignore_bind, call_revert_propagation_region_action] >>
  pop_assum mp_tac >>
  simp[comp_ignore_bind_def, comp_bind_assoc, comp_bind_return]
QED

Theorem raw_call_finish_region_action:
  lowering_copy_region_action
    (compile_raw_call_finish addr dp dl gas v ct n reverts outval outptr)
Proof
  Cases_on `ct` >> simp[compile_raw_call_finish_def] >>
  irule emit_op_region_bind_nonlabel >>
  simp[get_successors_def, mk_inst_def, is_terminator_def] >> gen_tac >> strip_tac >>
  Cases_on `reverts` >> Cases_on `0 < n` >> simp[] >>
  rpt (FIRST [irule call_revert_then_region_action >> simp[],
              irule lowering_copy_region_action_bind >> simp[],
              irule lowering_copy_region_action_ignore_bind >> simp[],
              conj_tac, gen_tac]) >> simp[]
QED
