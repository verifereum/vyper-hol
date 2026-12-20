Theory firstRepeatStmtControl
Ancestors
  firstRepeatStmtScope sourceRangeForFirstRepeat sourceArrayForFirstRepeat sourceForFirstRepeat
  sourceIfFirstRepeat guardedExpressionRegions guardedExprRegions guardedLoweringRegions
  loweringFirstRepeatFragments loweringFirstRepeatCompose loweringCopyLoopRegions
  runtimePeakMemoryCode loweringShapeDefs loweringStateRelDefs externalEntryShape
  stmtLowering stmtLoweringMono compileEnv exprLowering cfgDefs fragExec emitHelperProps
  vyperAST venomInst list pred_set pair

Theorem lowering_region_expose_unbound:
  cs_extends a b /\ DISJOINT extra (bound_labels b) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) ==>
  lowering_loop_regions (exposed UNION extra)
    (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  `set (fn_labels (fn with fn_blocks := lowering_fragment_blocks a b)) SUBSET bound_labels b` by
    (drule lowering_fragment_labels >> drule lowering_bound_labels_append >>
     simp[fn_labels_def, bound_labels_def, INSERT_SUBSET, SUBSET_DEF] >> metis_tac[]) >>
  fs[lowering_loop_regions_def, lowering_loop_region_def] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >> simp[] >>
  qexists_tac `region` >> fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]
QED

Theorem guarded_scoped_prefix:
  guarded_lowering_region_action m /\ m a = (v,b) /\ cs_extends b z /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts z) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT allowed (bound_labels a) /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) ==>
  peak_emit_step {} a b /\ compile_state_ok b /\
  DISJOINT allowed (bound_labels b) /\
  DISJOINT allowed (compiler_labels_future b.cs_next_label) /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  `EVERY inst_shape_ok (state_insts b)` by metis_tac[first_repeat_state_shape_prefix] >>
  `peak_emit_step {} a b /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (qpat_x_assum `guarded_lowering_region_action m`
       (mp_tac o Q.SPEC `a` o cj 2 o REWRITE_RULE [guarded_lowering_region_action_def]) >>
     simp[]) >>
  `cs_extends a b /\ compile_state_ok b /\ a.cs_next_label <= b.cs_next_label /\
   EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b)` by
    fs[peak_emit_step_def, EVERY_MEM] >>
  `DISJOINT allowed (bound_labels b)` by metis_tac[lowering_open_regions_preserve_scope] >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `DISJOINT allowed (compiler_labels_future b.cs_next_label)` by
    metis_tac[SUBSET_DEF, IN_DISJOINT] >>
  simp[] >> irule lowering_region_expose_unbound >> simp[]
QED

Theorem lowering_guarded_region_prefix_compose:
  peak_emit_step {} a b /\ compile_state_ok z /\ cs_extends b z /\
  DISJOINT allowed (bound_labels b) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  (!bb q. MEM bb (lowering_fragment_blocks b z) /\ MEM q (bb_succs bb) ==>
    q IN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks b z) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a z)
Proof
  strip_tac >> irule lowering_open_regions_compose >> simp[] >> qexists_tac `b` >>
  fs[peak_emit_step_def, bound_labels_def, EVERY_MEM] >>
  rpt strip_tac >>
  all_tac >~ [`q IN compiler_labels_future b.cs_next_label \/ q IN allowed`] >-
    (qpat_assum `!bb q. MEM bb (lowering_fragment_blocks b z) /\ _ ==> _`
       (qspecl_then [`bb`, `q`] mp_tac) >> simp[]) >>
  `MEM bb (lowering_fragment_blocks a b)` by
    simp[lowering_fragment_blocks_def, MEM_REVERSE, MEM_APPEND] >>
  drule_all lowering_fragment_edge_origin >> fs[] >> metis_tac[IN_DIFF]
QED

Theorem compile_stmts_child_regions:
  compile_stmts ce lc ty stmts a = ((),b) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts b) /\
  peak_stmt_targets ce lc SUBSET allowed /\
  DISJOINT allowed (bound_labels a) /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  (DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
   DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) ==>
   lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
     (fn with fn_blocks := lowering_fragment_blocks a b)) ==>
  peak_emit_step allowed a b /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >> drule_all (cj 2 shaped_compile_stmt_targets) >> strip_tac >>
  `peak_emit_step allowed a b` by
    (fs[peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  `DISJOINT allowed (bound_labels b) /\ cs_extends a b` by
    (fs[peak_emit_step_def] >> metis_tac[lowering_open_regions_preserve_scope]) >>
  `DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
   DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label)` by
    metis_tac[IN_DISJOINT, SUBSET_DEF] >>
  simp[] >>
  `(COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc) UNION allowed =
    COMPL (compiler_labels_future a.cs_next_label) UNION allowed` by
    (fs[SUBSET_DEF, EXTENSION] >> metis_tac[]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule lowering_region_expose_unbound >> simp[]
QED

Triviality guarded_compile_lower_value[simp]:
  guarded_lowering_region_action (lower_value compile_expr ce ty e)
Proof
  simp[lower_value_guarded_region_action, guarded_compile_expression]
QED

Triviality range_prefix_extends:
  compile_stmt ce lc ty (For id fty (Range e hi) cap stmts) a = ((),final) /\
  lower_value compile_expr ce fty e a = (first,sm) /\
  lower_value compile_expr ce fty hi sm = (last,scope) ==>
  cs_extends scope final
Proof
  strip_tac >> drule compile_for_range_emitted_edges >> strip_tac >> gvs[] >>
  `cs_extends body_start body_end` by metis_tac[compile_stmt_cs_mono, cs_mono_def] >>
  metis_tac[for_scaffold_extends]
QED

val for_body_regions_tac =
  rpt gen_tac >> strip_tac >>
  `EVERY inst_shape_ok (state_insts last)` by
    (irule first_repeat_state_shape_prefix >> qexists_tac `final` >> simp[]) >>
  `peak_stmt_targets bc (InLoop exit incr) SUBSET (incr INSERT exit INSERT allowed)` by
    (simp[peak_stmt_targets_def, Abbr `allowed`, SUBSET_DEF] >> metis_tac[]) >>
  match_mp_tac (Q.INST [`ce` |-> `bc`, `lc` |-> `InLoop exit incr`,
    `a` |-> `start`, `b` |-> `last`, `allowed` |-> `incr INSERT exit INSERT allowed`]
    compile_stmts_child_regions) >>
  simp[] >>
  qpat_assum `!bc exit' incr' start last. compile_stmts bc (InLoop exit' incr') _ _ start = _ /\ _ ==> _`
    (qspecl_then [`bc`,`exit`,`incr`,`start`,`last`] mp_tac) >> simp[];

Theorem compile_range_for_regions:
  compile_stmt ce lc ty (For id fty (Range e hi) cap stmts) a = ((),final) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts final) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
  DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) /\
  (!bc exit' incr' start last. compile_stmts bc (InLoop exit' incr') ty stmts start = ((),last) /\
    compile_state_ok start /\ EVERY inst_shape_ok (state_insts last) /\
    DISJOINT (peak_stmt_targets bc (InLoop exit' incr')) (bound_labels start) /\
    DISJOINT (peak_stmt_targets bc (InLoop exit' incr')) (compiler_labels_future start.cs_next_label) /\
    bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = [] ==>
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION
                            peak_stmt_targets bc (InLoop exit' incr'))
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
    (fn with fn_blocks := lowering_fragment_blocks a final)
Proof
  strip_tac >> qabbrev_tac `allowed = peak_stmt_targets ce lc` >>
  `compile_state_ok final` by
    (drule_all (cj 1 compile_stmt_target_effects) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def]) >>
  `!v sm w b. lower_value compile_expr ce fty e a = (v,sm) /\
    lower_value compile_expr ce fty hi sm = (w,b) ==>
    peak_emit_step {} a b /\ compile_state_ok b /\
    DISJOINT allowed (bound_labels b) /\
    DISJOINT allowed (compiler_labels_future b.cs_next_label) /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (rpt strip_tac >> drule_all range_prefix_extends >> strip_tac >>
     `comp_ignore_bind (lower_value compile_expr ce fty e)
        (lower_value compile_expr ce fty hi) a = (w,b)` by
       simp[comp_ignore_bind_def, comp_bind_def] >>
     mp_tac (Q.INST
       [`m` |-> `comp_ignore_bind (lower_value compile_expr ce fty e) (lower_value compile_expr ce fty hi)`,
        `z` |-> `final`, `v` |-> `w`, `b` |-> `b`]
       (INST_TYPE [alpha |-> ``:operand``] guarded_scoped_prefix)) >>
     simp[guarded_lowering_region_action_ignore_bind]) >>
  mp_tac (Q.INST [`cenv` |-> `ce`, `sa` |-> `a`, `z` |-> `hi`, `lctx` |-> `lc`,
    `bound` |-> `cap`, `allowed` |-> `allowed`] compile_range_for_scoped_regions) >>
  impl_tac >- (simp[] >> for_body_regions_tac) >>
  strip_tac >>
  qpat_x_assum `!v sm w b. lower_value _ _ _ _ _ = _ /\ _ ==> _` drule_all >>
  strip_tac >> irule lowering_guarded_region_prefix_compose >> simp[] >>
  qexists_tac `scope` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem compile_array_for_regions:
  compile_stmt ce lc ty (For id fty (Array e) cap stmts) a = ((),final) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts final) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
  DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) /\
  (!bc exit' incr' start last. compile_stmts bc (InLoop exit' incr') ty stmts start = ((),last) /\
    compile_state_ok start /\ EVERY inst_shape_ok (state_insts last) /\
    DISJOINT (peak_stmt_targets bc (InLoop exit' incr')) (bound_labels start) /\
    DISJOINT (peak_stmt_targets bc (InLoop exit' incr')) (compiler_labels_future start.cs_next_label) /\
    bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = [] ==>
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION
                            peak_stmt_targets bc (InLoop exit' incr'))
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
    (fn with fn_blocks := lowering_fragment_blocks a final)
Proof
  strip_tac >> qabbrev_tac `allowed = peak_stmt_targets ce lc` >>
  `compile_state_ok final` by
    (drule_all (cj 1 compile_stmt_target_effects) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def]) >>
  `!v b. compile_expr ce (expr_type e) e a = (v,b) ==>
    peak_emit_step {} a b /\ compile_state_ok b /\
    DISJOINT allowed (bound_labels b) /\
    DISJOINT allowed (compiler_labels_future b.cs_next_label) /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (rpt strip_tac >>
     `cs_extends b final` by
       (drule_all compile_for_array_expr_prefix_mono >>
        simp[exprLoweringPropsTheory.ci_mono_def]) >>
     mp_tac (Q.INST [`m` |-> `compile_expr ce (expr_type e) e`, `z` |-> `final`]
       (INST_TYPE [alpha |-> ``:vyper_value``] guarded_scoped_prefix)) >>
     simp[guarded_compile_expression]) >>
  mp_tac (Q.INST [`cenv` |-> `ce`, `sa` |-> `a`, `lctx` |-> `lc`,
    `bound` |-> `cap`, `allowed` |-> `allowed`] compile_array_for_scoped_regions) >>
  impl_tac >- (simp[] >> for_body_regions_tac) >>
  strip_tac >>
  qpat_x_assum `!v b. compile_expr _ _ _ _ = _ ==> _` drule_all >>
  strip_tac >> irule lowering_guarded_region_prefix_compose >> simp[] >>
  qexists_tac `scope` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem compile_statement_if_regions:
  compile_stmt ce lc ty (If e xs ys) a = ((),final) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts final) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
  DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) /\
  (!ss start last. (ss = xs \/ ss = ys) /\ compile_stmts ce lc ty ss start = ((),last) /\
    compile_state_ok start /\ EVERY inst_shape_ok (state_insts last) /\
    DISJOINT (peak_stmt_targets ce lc) (bound_labels start) /\
    DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future start.cs_next_label) /\
    bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = [] ==>
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION
                            peak_stmt_targets ce lc)
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
    (fn with fn_blocks := lowering_fragment_blocks a final)
Proof
  strip_tac >> qabbrev_tac `allowed = peak_stmt_targets ce lc` >>
  `compile_state_ok final` by
    (drule_all (cj 1 compile_stmt_target_effects) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def]) >>
  `!v b. lower_value compile_expr ce (BaseT BoolT) e a = (v,b) /\ cs_extends b final ==>
    peak_emit_step {} a b /\ compile_state_ok b /\
    DISJOINT allowed (bound_labels b) /\
    DISJOINT allowed (compiler_labels_future b.cs_next_label) /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`m` |-> `lower_value compile_expr ce (BaseT BoolT) e`, `z` |-> `final`]
       (INST_TYPE [alpha |-> ``:operand``] guarded_scoped_prefix)) >> simp[]) >>
  mp_tac compile_if_shaped_regions >>
  impl_tac >-
    (simp[] >> conj_tac
     >- (rpt gen_tac >> strip_tac >>
         `EVERY inst_shape_ok (state_insts last)` by
           (irule first_repeat_state_shape_prefix >> qexists_tac `final` >> simp[]) >>
         drule_all (cj 2 shaped_compile_stmt_targets) >> strip_tac >> fs[Abbr `allowed`] >>
         qpat_assum `!ss start last. (_ = _ \/ _ = _) /\ _ ==> _`
           (qspecl_then [`ss`,`start`,`last`] mp_tac) >>
         simp[bb_succs_def]) >>
     metis_tac[compile_stmt_cs_mono, cs_mono_def]) >>
  strip_tac >>
  qpat_x_assum `!v b. lower_value _ _ _ _ _ = _ /\ _ ==> _` drule_all >>
  strip_tac >> irule lowering_guarded_region_prefix_compose >> simp[] >>
  qexists_tac `scope` >> simp[] >> first_assum ACCEPT_TAC
QED
