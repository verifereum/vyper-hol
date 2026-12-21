Theory firstRepeatAssert
Ancestors
  firstRepeatStmtControl firstRepeatStmtScope guardedStmtActions guardedLoweringRegions guardedExprRegions
  guardedExpressionRegions sourceIfFirstRepeat loweringBranchFragments loweringForwardRegions
  loweringFirstRepeatFragments loweringFirstRepeatCompose runtimePeakMemoryCode
  stmtLowering exprLowering context compileEnv emitHelper emitHelperProps
  loweringStateRelDefs loweringShapeDefs fragExec venomInst venomWf cfgDefs
  vyperAST pred_set arithmetic list pair
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Triviality assert_scope_labels:
  compile_state_ok a /\
  reserved = a with cs_next_label := a.cs_next_label + 2 /\
  ok = fresh_label_output "assert_ok" a.cs_next_label /\
  bad = fresh_label_output "assert_fail" (a.cs_next_label + 1) ==>
  compile_state_ok reserved /\ bound_labels reserved = bound_labels a /\
  label_external reserved ok /\ label_external reserved bad /\ ok <> bad /\
  ok IN compiler_labels_future a.cs_next_label /\ bad IN compiler_labels_future a.cs_next_label
Proof
  strip_tac >>
  `compiler_labels_future reserved.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `ok <> bad` by
    (strip_tac >> fs[] >> drule fresh_label_output_inj >> simp[]) >>
  `ok IN compiler_labels_future a.cs_next_label /\ bad IN compiler_labels_future a.cs_next_label` by
    simp[fresh_label_output_in_future] >>
  `ok NOTIN bound_labels a /\ bad NOTIN bound_labels a` by
    (fs[compile_state_ok_def, DISJOINT_ALT] >> metis_tac[]) >>
  gvs[] >>
  fs[compile_state_ok_def, label_external_def, bound_labels_def,
     fresh_label_output_in_future, SUBSET_DEF, DISJOINT_ALT] >> metis_tac[]
QED

Triviality assert_fragments_join:
  compile_state_ok final /\ compile_state_ok start /\ cs_extends scope final /\
  scope.cs_next_label <= start.cs_next_label /\
  peak_emit_step {} start last /\
  start.cs_current_insts = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks start last) /\
  lowering_fragment_blocks scope final = header :: (lowering_fragment_blocks start last ++ [tail]) /\
  set (bb_succs header) = {tail.bb_label;start.cs_current_bb} /\
  header.bb_label IN bound_labels start /\
  tail.bb_label NOTIN compiler_labels_future start.cs_next_label /\ bb_succs tail = [] ==>
  (!bb q. MEM bb (lowering_fragment_blocks scope final) /\ MEM q (bb_succs bb) ==>
    q = tail.bb_label \/ q = start.cs_current_bb \/ q IN compiler_labels_future scope.cs_next_label) /\
  lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >>
  qabbrev_tac `fail_blocks = lowering_fragment_blocks start last` >>
  qabbrev_tac `protected = COMPL (compiler_labels_future start.cs_next_label) UNION allowed` >>
  `!bb q. MEM bb fail_blocks /\ MEM q (bb_succs bb) ==> q IN compiler_labels_future start.cs_next_label` by
    (rpt strip_tac >> fs[Abbr `fail_blocks`, peak_emit_step_def] >>
     drule_all lowering_fragment_edge_origin >> simp[bb_succs_def] >> strip_tac >>
     fs[EVERY_MEM] >>
     qpat_assum `!e. MEM e (added_insts start last) ==> _` (qspec_then `i` mp_tac) >> simp[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (header::(fail_blocks++[tail])))` by
    (qpat_assum `lowering_fragment_blocks scope final = _` (SUBST1_TAC o SYM) >>
     simp[lowering_fragment_labels_distinct]) >>
  `header.bb_label NOTIN compiler_labels_future start.cs_next_label /\
   start.cs_current_bb NOTIN compiler_labels_future start.cs_next_label` by
    (fs[peak_emit_step_def, compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >> metis_tac[]) >>
  `compiler_labels_future start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `MEM start.cs_current_bb (MAP (\bb. bb.bb_label) fail_blocks)` by
    (fs[Abbr `fail_blocks`, peak_emit_step_def] >> drule lowering_fragment_labels >> simp[]) >>
  conj_tac >- (fs[MEM_APPEND, EXTENSION, SUBSET_DEF] >> metis_tac[MEM]) >>
  simp[] >> match_mp_tac (Q.INST [`exit_label` |-> `tail.bb_label`,
    `head` |-> `header`, `join` |-> `F`, `left` |-> `fn with fn_blocks := fail_blocks`,
    `protected` |-> `protected`, `right` |-> `fn with fn_blocks := [tail]`]
    lowering_branches_join_regions) >>
  fs[fn_labels_def, fn_cfg_edge_def, MAP_APPEND, ALL_DISTINCT_APPEND,
     lowering_loop_regions_singleton, Abbr `protected`, EXTENSION, SUBSET_DEF] >>
  metis_tac[MEM]
QED

Triviality scoped_assert_branch:
  (do ok <- fresh_label "assert_ok";
      bad <- fresh_label "assert_fail";
      emit_inst JNZ [cond; Label ok; Label bad] [];
      new_block bad; failure; new_block ok; return () od) scope = ((),final) /\
  guarded_lowering_region_action failure /\ compile_state_ok scope /\
  EVERY inst_shape_ok (state_insts final) /\
  DISJOINT allowed (compiler_labels_future scope.cs_next_label) ==>
  cs_extends scope final /\
  (!bb q. MEM bb (lowering_fragment_blocks scope final) /\ MEM q (bb_succs bb) ==>
    q IN compiler_labels_future scope.cs_next_label) /\
  lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  qabbrev_tac `ok = fresh_label_output "assert_ok" scope.cs_next_label` >>
  qabbrev_tac `bad = fresh_label_output "assert_fail" (scope.cs_next_label + 1)` >>
  qabbrev_tac `reserved = scope with cs_next_label := scope.cs_next_label + 2` >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_label_def] >>
  sg `scope with cs_next_label := SUC (SUC scope.cs_next_label) = reserved`
  >- simp[Abbr `reserved`, DECIDE ``SUC (SUC n) = n + 2``] >>
  simp[GSYM ADD1] >>
  Cases_on `emit_inst JNZ [cond;Label ok;Label bad] [] reserved` >>
  rename1 `emit_inst JNZ _ _ _ = (u,head)` >> Cases_on `u` >>
  Cases_on `new_block bad head` >> rename1 `new_block bad head = (_,start)` >>
  Cases_on `failure start` >> rename1 `failure start = (v,last)` >>
  Cases_on `new_block ok last` >> simp[] >> strip_tac >>
  qpat_x_assum `_ = final` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ with cs_next_label := SUC (SUC _) = reserved` kall_tac >>
  rename1 `new_block ok last = (old,final)` >>
  `cs_extends reserved head /\ cs_extends head start /\ cs_extends last final` by
    metis_tac[cs_appends_emit_helpers, cs_appends_def, cs_extends_new_block] >>
  `cs_extends scope reserved` by (simp[cs_extends_def, Abbr `reserved`] >> qexists_tac `[]` >> simp[]) >>
  `cs_extends start last` by
    (qpat_assum `guarded_lowering_region_action failure`
       (mp_tac o Q.SPEC `start` o cj 1 o REWRITE_RULE [guarded_lowering_region_action_def]) >>
     simp[]) >>
  `cs_extends scope final` by metis_tac[cs_extends_trans] >> simp[] >>
  mp_tac (Q.INST [`a` |-> `scope`] assert_scope_labels) >>
  impl_tac >- simp[Abbr `reserved`, Abbr `ok`, Abbr `bad`] >> strip_tac >>
  drule_all compile_state_ok_emit_inst >> strip_tac >>
  `label_external head bad /\ label_external head ok` by
    (fs[label_external_def] >> metis_tac[]) >>
  `compile_state_ok start` by metis_tac[compile_state_ok_new_block] >>
  qpat_assum `new_block bad head = _` (assume_tac o MATCH_MP new_block_props) >>
  `label_external start ok` by gvs[label_external_def, bound_labels_def] >>
  `EVERY inst_shape_ok (state_insts last)` by metis_tac[first_repeat_state_shape_prefix] >>
  `peak_emit_step {} start last /\ lowering_loop_regions
      (COMPL (compiler_labels_future start.cs_next_label)) (fn with fn_blocks := lowering_fragment_blocks start last)` by
    (qpat_assum `guarded_lowering_region_action failure`
       (mp_tac o Q.SPEC `start` o cj 2 o REWRITE_RULE [guarded_lowering_region_action_def]) >>
     simp[bb_succs_def]) >>
  `label_external last ok` by
    (`EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start last)` by
       (qpat_assum `peak_emit_step {} start last` mp_tac >>
        simp_tac (srw_ss()) [peak_emit_step_def, EVERY_MEM]) >>
     metis_tac[lowering_branch_reserved_label_external]) >>
  `compile_state_ok last /\ compile_state_ok final` by
    (fs[peak_emit_step_def] >> metis_tac[compile_state_ok_new_block]) >>
  qabbrev_tac `header = <|bb_label := head.cs_current_bb; bb_instructions := head.cs_current_insts|>` >>
  qabbrev_tac `tail = <|bb_label := ok; bb_instructions := []|>` >>
  `head.cs_blocks = scope.cs_blocks` by simp[Abbr `reserved`] >>
  `lowering_fragment_blocks final final = [tail]` by
    (qpat_assum `new_block ok last = _` (strip_assume_tac o MATCH_MP new_block_props) >>
     simp[Abbr `tail`, lowering_fragment_blocks_def, emitted_blocks_def]) >>
  `lowering_fragment_blocks scope final = header :: (lowering_fragment_blocks start last ++ [tail])` by
    (mp_tac (Q.INST [`head_state` |-> `head`,`scope` |-> `scope`,`then_label` |-> `bad`,
       `left_start` |-> `start`,`left_end` |-> `last`,`else_label` |-> `ok`,
       `old_head` |-> `q`,`old_left` |-> `old`,
       `right_start` |-> `final`,`right_end` |-> `final`,`join` |-> `F`]
       lowering_branch_fragments) >>
     simp[Abbr `header`, cs_extends_refl]) >>
  `set (bb_succs header) = {ok;bad}` by
    (match_mp_tac (Q.INST [`id` |-> `reserved.cs_next_id`, `prefix` |-> `reserved.cs_current_insts`,
       `blocks` |-> `lowering_fragment_blocks start last ++ [tail]`] shaped_branch_header) >>
     qpat_assum `emit_inst JNZ _ _ _ = _` (assume_tac o MATCH_MP emit_inst_extends) >>
     simp[Abbr `header`]) >>
  `lowering_loop_regions
     (COMPL (compiler_labels_future start.cs_next_label) UNION allowed)
     (fn with fn_blocks := lowering_fragment_blocks start last)` by
    (`scope.cs_next_label <= start.cs_next_label` by simp[Abbr `reserved`] >>
     `compiler_labels_future start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
       simp[compiler_labels_future_antimono] >>
     `COMPL (compiler_labels_future start.cs_next_label) UNION allowed =
       COMPL (compiler_labels_future start.cs_next_label)` by
       (fs[EXTENSION, SUBSET_DEF, IN_DISJOINT] >> metis_tac[]) >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  mp_tac assert_fragments_join >>
  impl_tac >-
    (fs[Abbr `tail`, Abbr `header`, Abbr `reserved`, bb_succs_def, bound_labels_def,
        label_external_def, EXTENSION] >> metis_tac[MEM]) >>
  simp[Abbr `tail`] >> metis_tac[]
QED

Triviality compile_assert_region:
  compile_stmt ce lc ty (Assert e kind) a = ((),final) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts final) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT allowed (bound_labels a) /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  compile_stmt ce lc ty (Assert e kind) =
    (do cond <- lower_value compile_expr ce (BaseT BoolT) e;
        ok <- fresh_label "assert_ok";
        bad <- fresh_label "assert_fail";
        emit_inst JNZ [cond; Label ok; Label bad] [];
        new_block bad; failure; new_block ok; return () od) /\
  guarded_lowering_region_action failure ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a final)
Proof
  strip_tac >>
  `compile_state_ok final` by
    (drule_all (cj 1 compile_stmt_target_effects) >>
     simp[peak_target_region_step_def, peak_target_emit_step_def]) >>
  Cases_on `lower_value compile_expr ce (BaseT BoolT) e a` >>
  rename1 `lower_value _ _ _ _ _ = (cond,scope)` >>
  `(do ok <- fresh_label "assert_ok"; bad <- fresh_label "assert_fail";
       emit_inst JNZ [cond; Label ok; Label bad] [];
       new_block bad; failure; new_block ok; return () od) scope = ((),final)` by
    (qpat_x_assum `compile_stmt _ _ _ (Assert _ _) = _` (assume_tac o C AP_THM ``a:compile_state``) >>
     fs[comp_bind_def]) >>
  `cs_extends scope final` by
    (qpat_x_assum `(do ok <- fresh_label _; _ od) scope = _` mp_tac >>
     simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_label_def] >>
     rpt (pairarg_tac >> fs[]) >>
     rename1 `emit_inst JNZ _ _ _ = ((),head)` >>
     rename1 `failure start = (v,last)` >> strip_tac >>
     `cs_extends (scope with cs_next_label := scope.cs_next_label + 2) head` by
       metis_tac[cs_appends_emit_helpers, cs_appends_def] >>
     `cs_extends scope (scope with cs_next_label := scope.cs_next_label + 2)` by
       (simp[cs_extends_def] >> qexists_tac `[]` >> simp[]) >>
     `cs_extends start last` by
       (qpat_assum `guarded_lowering_region_action failure`
          (mp_tac o Q.SPEC `start` o cj 1 o REWRITE_RULE [guarded_lowering_region_action_def]) >>
        simp[]) >>
     metis_tac[cs_extends_new_block, cs_extends_trans]) >>
  mp_tac (Q.INST [`m` |-> `lower_value compile_expr ce (BaseT BoolT) e`, `z` |-> `final`,
    `v` |-> `cond`, `b` |-> `scope`] (INST_TYPE [alpha |-> ``:operand``] guarded_scoped_prefix)) >>
  simp[lower_value_guarded_region_action, guarded_compile_expression] >> strip_tac >>
  drule_all (Q.INST [`fn` |-> `fn`] scoped_assert_branch) >> simp[] >>
  disch_then (strip_assume_tac o Q.SPEC `fn`) >>
  irule lowering_guarded_region_prefix_compose >> simp[] >>
  qexists_tac `scope` >> simp[] >> metis_tac[]
QED

Theorem compile_statement_assert_regions:
  compile_stmt ce lc ty (Assert e kind) a = ((),final) /\
  compile_state_ok a /\ EVERY inst_shape_ok (state_insts final) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  DISJOINT (peak_stmt_targets ce lc) (bound_labels a) /\
  DISJOINT (peak_stmt_targets ce lc) (compiler_labels_future a.cs_next_label) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION peak_stmt_targets ce lc)
    (fn with fn_blocks := lowering_fragment_blocks a final)
Proof
  strip_tac >> irule (INST_TYPE [alpha |-> ``:unit``] compile_assert_region) >> simp[] >>
  Cases_on `kind`
  >- (qexistsl_tac [`ce`,`e`,`compile_empty_revert`,`AssertBare`,`lc`,`ty`] >>
      simp[guarded_revert_forms] >> simp[Once compile_stmt_def])
  >- (qexistsl_tac [`ce`,`e`,`emit_inst INVALID [] []`,`AssertUnreachable`,`lc`,`ty`] >>
      simp[guarded_revert_forms] >> simp[Once compile_stmt_def])
  >- (rename1 `AssertReason msg` >>
      qexistsl_tac [`ce`,`e`,`do v <- compile_reason_message ce msg;
        compile_revert_with_reason ce v (expr_type msg) (type_memory_bytes ce (expr_type msg)) od`,
        `AssertReason msg`,`lc`,`ty`] >>
      simp[guarded_revert_forms] >>
      simp[Once compile_stmt_def, LET_THM, comp_ignore_bind_def,
           comp_bind_assoc, fragFuelTheory.comp_bind_return])
  >> rename1 `AssertCustomError err` >>
  qexistsl_tac [`ce`,`e`,`compile_revert_with_custom_error ce err`,`AssertCustomError err`,`lc`,`ty`] >>
  simp[guarded_revert_forms] >> simp[Once compile_stmt_def]
QED
