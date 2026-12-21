Theory firstRepeatStmtScope
Ancestors
  firstRepeatTargetScope runtimePeakMemoryStmtAll
  runtimePeakMemoryCode loweringShapeDefs stmtLowering compileEnv
  runtimePeakMemoryExprAll runtimePeakMemoryStmt
  context venomInst venomWf list pred_set pair

Triviality shaped_target_region_step:
  peak_target_region_step window allowed {} a b /\
  EVERY inst_shape_ok (state_insts b) ==>
  peak_emit_step allowed a b /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b)
Proof
  strip_tac >> fs[peak_target_region_step_def] >> conj_tac
  >- (irule peak_emit_step_of_full_target_coverage >> simp[] >>
      rpt strip_tac >>
      `cs_extends a b` by fs[peak_target_emit_step_def] >>
      drule state_insts_cs_extends >> strip_tac >>
      fs[EVERY_MEM, MEM_APPEND] >> metis_tac[inst_shape_ok_full_targets]) >>
  fs[EVERY_MEM]
QED

Theorem compile_stmt_target_effects:
  (!ce lc ty s a b. compile_state_ok a /\ compile_stmt ce lc ty s a = ((),b) ==>
    peak_target_region_step (\_ _. T) (peak_stmt_targets ce lc) {} a b) /\
  (!ce lc ty ss a b. compile_state_ok a /\ compile_stmts ce lc ty ss a = ((),b) ==>
    peak_target_region_step (\_ _. T) (peak_stmt_targets ce lc) {} a b)
Proof
  mp_tac (Q.INST [`window` |-> `\(_ : instruction list) (_ : num). T`]
    dalloca_windows_compile_stmt_targets_all) >>
  simp[] >> metis_tac[SND]
QED

Theorem shaped_compile_stmt_targets:
  (!ce lc ty s a b.
     compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
     compile_stmt ce lc ty s a = ((),b) ==>
     peak_emit_step (peak_stmt_targets ce lc) a b /\
     EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b)) /\
  (!ce lc ty ss a b.
     compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
     compile_stmts ce lc ty ss a = ((),b) ==>
     peak_emit_step (peak_stmt_targets ce lc) a b /\
     EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b))
Proof
  mp_tac compile_stmt_target_effects >> strip_tac >>
  conj_tac >> rpt gen_tac >> strip_tac >>
  irule shaped_target_region_step >> simp[] >>
  qexists_tac `\(_ : instruction list) (_ : num). T` >> metis_tac[]
QED

Theorem shaped_compile_expr_targets:
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
  compile_expr ce ty e a = (v,b) ==>
  peak_emit_step {} a b /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b)
Proof
  strip_tac >>
  mp_tac (Q.INST [`window` |-> `\(_ : instruction list) (_ : num). T`]
    dalloca_windows_compile_expr_all_mutual) >>
  simp[] >> strip_tac >>
  irule shaped_target_region_step >> simp[] >>
  qexists_tac `\(_ : instruction list) (_ : num). T` >>
  irule peak_compile_expr_from_windows >> simp[] >>
  qexistsl_tac [`ce`,`e`,`ty`,`v`] >> simp[] >>
  fs[preserves_dalloca_windows_def] >> metis_tac[SND]
QED

Theorem first_repeat_state_shape_prefix:
  cs_extends a b /\ EVERY inst_shape_ok (state_insts b) ==>
  EVERY inst_shape_ok (state_insts a)
Proof
  strip_tac >> drule state_insts_cs_extends >> strip_tac >> fs[]
QED
