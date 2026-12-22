Theory firstRepeatStmtList
Ancestors
  firstRepeatStmtScope loweringFirstRepeatFragments runtimePeakMemoryCode
  loweringStateRelDefs stmtLowering compileEnv fragExec emitHelperProps
  vyperAST context venomInst venomWf list pred_set

Triviality declare_stmt_unchanged_code:
  declare_stmt_local ce stmt a = (ce',declared) ==>
  declared.cs_blocks = a.cs_blocks /\ declared.cs_current_bb = a.cs_current_bb /\
  declared.cs_current_insts = a.cs_current_insts /\ declared.cs_next_label = a.cs_next_label /\
  ce'.ce_ctor_exit_label = ce.ce_ctor_exit_label
Proof
  Cases_on `stmt` >> simp[declare_stmt_local_def, comp_return_def, declare_local_def] >>
  Cases_on `ce.ce_alloca_locals` >> simp[comp_bind_def, comp_return_def, fresh_var_def] >>
  strip_tac >> gvs[]
QED

Theorem compile_stmts_nil_loop_regions:
  compile_stmts ce lc ty [] a = ((),b) /\
  ~MEM a.cs_current_bb (bb_succs <|bb_label := a.cs_current_bb;
                                  bb_instructions := a.cs_current_insts|>) ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  simp[Once compile_stmt_def, comp_return_def] >>
  strip_tac >> gvs[] >> irule lowering_open_regions_no_new_block >> simp[cs_extends_refl]
QED

Theorem compile_stmts_cons_loop_regions:
  compile_stmts ce lc ty (s::ss) a = ((),b) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  DISJOINT allowed (bound_labels a) /\
  ~MEM a.cs_current_bb (bb_succs <|bb_label := a.cs_current_bb;
                                  bb_instructions := a.cs_current_insts|>) /\
  allowed = peak_stmt_targets ce lc /\
  (!ce' start last. compile_stmt ce' lc ty s start = ((),last) /\
    peak_stmt_targets ce' lc = allowed /\ compile_state_ok start /\
    EVERY inst_shape_ok (state_insts last) /\
    DISJOINT allowed (compiler_labels_future start.cs_next_label) /\
    DISJOINT allowed (bound_labels start) /\ ~block_is_terminated start ==>
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks start last)) /\
  (!ce' start last. compile_stmts ce' lc ty ss start = ((),last) /\
    peak_stmt_targets ce' lc = allowed /\ compile_state_ok start /\
    EVERY inst_shape_ok (state_insts last) /\
    DISJOINT allowed (compiler_labels_future start.cs_next_label) /\
    DISJOINT allowed (bound_labels start) /\ ~block_is_terminated start ==>
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  qpat_x_assum `compile_stmts ce lc ty (s::ss) a = ((),b)` mp_tac >>
  simp_tac bool_ss [Once compile_stmt_def, comp_bind_def, comp_get_def,
    comp_ignore_bind_def, comp_return_def] >>
  Cases_on `block_is_terminated a` >> simp[comp_return_def]
  >- (strip_tac >> gvs[] >> irule lowering_open_regions_no_new_block >> simp[cs_extends_refl]) >>
  Cases_on `declare_stmt_local ce s a` >>
  rename1 `declare_stmt_local ce s a = (ce',declared)` >>
  Cases_on `compile_stmt ce' lc ty s declared` >>
  rename1 `compile_stmt ce' lc ty s declared = (ignored,mid)` >>
  Cases_on `ignored` >> simp[comp_bind_def, comp_ignore_bind_def] >> strip_tac >>
  drule declare_stmt_unchanged_code >> strip_tac >>
  `compile_state_ok declared /\ ~block_is_terminated declared /\
   DISJOINT allowed (compiler_labels_future declared.cs_next_label) /\
   DISJOINT allowed (bound_labels declared) /\ peak_stmt_targets ce' lc = allowed` by
    fs[compile_state_ok_def, block_is_terminated_def, bound_labels_def, peak_stmt_targets_def] >>
  `compile_state_ok mid` by
    (drule_all (cj 1 compile_stmt_target_effects) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def]) >>
  `cs_extends mid b` by
    (drule_all (cj 2 compile_stmt_target_effects) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def]) >>
  `EVERY inst_shape_ok (state_insts mid)` by
    metis_tac[first_repeat_state_shape_prefix] >>
  `peak_emit_step allowed declared mid /\
   EVERY (\lbl. lbl IN compiler_labels_future declared.cs_next_label) (added_labels declared mid)` by
    (drule_all (cj 1 shaped_compile_stmt_targets) >> simp[]) >>
  `cs_extends declared mid /\ declared.cs_next_label <= mid.cs_next_label` by
    fs[peak_emit_step_def] >>
  `DISJOINT allowed (bound_labels mid)` by
    metis_tac[lowering_open_regions_preserve_scope] >>
  `DISJOINT allowed (compiler_labels_future mid.cs_next_label)` by
    metis_tac[compiler_labels_future_antimono, DISJOINT_ALT, SUBSET_DEF] >>
  `lowering_fragment_blocks a b = lowering_fragment_blocks declared b` by
    simp[lowering_fragment_blocks_def, emitted_blocks_def] >>
  simp[] >>
  qpat_x_assum `!ce' start last. compile_stmt ce' _ _ _ start = _ /\ _ ==> _` drule_all >>
  strip_tac >>
  Cases_on `block_is_terminated mid`
  >- (qpat_x_assum `compile_stmts ce' lc ty ss mid = ((),b)` mp_tac >>
      Cases_on `ss` >> simp[Once compile_stmt_def, comp_bind_def, comp_get_def,
                              comp_return_def] >> strip_tac >> gvs[]) >>
  qpat_x_assum `!ce' start last. compile_stmts ce' _ _ _ start = _ /\ _ ==> _` drule_all >>
  strip_tac >>
  `peak_emit_step allowed mid b` by
    (drule_all (cj 2 shaped_compile_stmt_targets) >> simp[]) >>
  qpat_assum `declared.cs_next_label = a.cs_next_label` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  qpat_assum `allowed = peak_stmt_targets ce lc` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  irule lowering_open_regions_compose_scoped >> qexists_tac `mid` >> simp[] >>
  fs[bound_labels_def, lowering_open_block_live_no_successor] >> metis_tac[]
QED
