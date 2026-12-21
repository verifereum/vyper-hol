Theory firstRepeatStmt
Ancestors
  firstRepeatStmtList firstRepeatStmtScope firstRepeatStmtControl firstRepeatAssert
  guardedStmtActions guardedLoweringRegions guardedScalarRegions guardedBuiltinRegions
  loweringFirstRepeatFragments loweringFirstRepeatCompose runtimePeakMemoryCode
  stmtLowering compileEnv context emitHelper emitHelperProps fragExec
  loweringStateRelDefs loweringShapeDefs vyperAST venomInst list pred_set pair

Triviality guarded_statement_regions:
  compile_stmt ce lc ty s a = ((),b) /\
  guarded_lowering_region_action (compile_stmt ce lc ty s) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
  DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
    (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  mp_tac (Q.INST [`m` |-> `compile_stmt ce lc ty s`,`v` |-> `()`,`z` |-> `b`,
                 `allowed` |-> `peak_stmt_targets ce lc`]
    (INST_TYPE [alpha |-> ``:unit``] guarded_scoped_prefix)) >> simp[cs_extends_refl]
QED

Triviality statement_no_new_block_regions:
  compile_stmt ce lc ty s a = ((),b) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
  a.cs_blocks = b.cs_blocks ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >> drule_all (cj 1 shaped_compile_stmt_targets) >> strip_tac >>
  irule lowering_open_regions_scoped_no_new_block >> simp[] >>
  qexists_tac `peak_stmt_targets ce lc` >> simp[] >>
  fs[IN_DISJOINT, bound_labels_def] >> first_x_assum (qspec_then `a.cs_current_bb` mp_tac) >> simp[]
QED

Triviality void_return_blocks:
  compile_stmt ce lc ty (Return NONE) a = ((),b) ==> a.cs_blocks = b.cs_blocks
Proof
  simp[Once compile_stmt_def, compile_return_unlock_def, compile_nonreentrant_unlock_def,
       emit_inst_def, emit_op_def, emit_void_def, fresh_id_def, fresh_var_def,
       emit_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[comp_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[]
QED

Triviality loop_control_blocks:
  compile_stmt ce lc ty s a = ((),b) /\ (s = Break \/ s = Continue) ==>
  a.cs_blocks = b.cs_blocks
Proof
  strip_tac >> gvs[] >> Cases_on `lc` >>
  fs[Once compile_stmt_def, emit_inst_def, fresh_id_def, emit_def,
     comp_bind_def, comp_ignore_bind_def, comp_return_def] >> gvs[]
QED

Theorem compile_statement_list_regions:
  (!ce lc ty s a b. compile_stmt ce lc ty s a = ((),b) /\
    compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
    bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
    DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
    DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) ==>
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
      (fn with fn_blocks := lowering_fragment_blocks a b)) /\
  (!ce lc ty ss a b. compile_stmts ce lc ty ss a = ((),b) /\
    compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
    bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
    DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
    DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) ==>
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
      (fn with fn_blocks := lowering_fragment_blocks a b))
Proof
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt (disch_then strip_assume_tac >> rpt gen_tac) >>
  all_tac >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _) _`] >-
    (drule compile_range_for_regions >> simp[] >> rpt gen_tac >> strip_tac >>
     first_x_assum drule_all >> simp[]) >>
  all_tac >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _) _`] >-
    (drule compile_array_for_regions >> simp[] >> rpt gen_tac >> strip_tac >>
     first_x_assum drule_all >> simp[]) >>
  all_tac >~ [`compile_stmt _ _ _ (If _ _ _) _`] >-
    (drule compile_statement_if_regions >> simp[] >> disch_then match_mp_tac >>
     rpt strip_tac >> gvs[]) >>
  all_tac >~ [`compile_stmt _ _ _ (Return NONE) _`] >-
    (irule statement_no_new_block_regions >> simp[] >> metis_tac[void_return_blocks]) >>
  all_tac >~ [`compile_stmts _ _ _ [] _`] >-
    (irule compile_stmts_nil_loop_regions >> metis_tac[MEM]) >>
  all_tac >~ [`compile_stmts _ _ _ (_::_) _`] >-
    (irule compile_stmts_cons_loop_regions >> simp[] >> metis_tac[lowering_open_block_live_no_successor]) >>
  FIRST [drule compile_statement_assert_regions >> simp[] >> NO_TAC,
         drule guarded_statement_regions >> simp[guarded_statement_actions] >> NO_TAC,
         drule statement_no_new_block_regions >> simp[] >>
           disch_then match_mp_tac >> drule loop_control_blocks >> simp[]]
QED
