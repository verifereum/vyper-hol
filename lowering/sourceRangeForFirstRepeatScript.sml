Theory sourceRangeForFirstRepeat
Ancestors
  sourceForFirstRepeat stmtLoweringMono loweringFirstRepeatFragments loweringFirstRepeatCompose
  loweringStateRelDefs loweringShapeDefs runtimePeakMemoryCode
  asmSplice stmtLowering compileEnv context
  emitHelperProps fragExec venomInst venomState venomWf
  vyperAST list rich_list pred_set arithmetic

Theorem compile_range_for_scoped_regions:
  compile_stmt cenv lctx ty (For id fty (Range e z) bound stmts) sa = ((),final) /\
  compile_state_ok final /\
  (!first sm last scope.
    lower_value compile_expr cenv fty e sa = (first,sm) /\
    lower_value compile_expr cenv fty z sm = (last,scope) ==>
    compile_state_ok scope /\
    DISJOINT allowed (bound_labels scope) /\
    DISJOINT allowed (compiler_labels_future scope.cs_next_label)) /\
  (!bc exit incr start last.
    compile_stmts bc (InLoop exit incr) ty stmts start = ((),last) /\
    bc.ce_ctor_exit_label = cenv.ce_ctor_exit_label /\
    compile_state_ok start /\ cs_extends last final /\
    bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = [] /\
    DISJOINT (incr INSERT exit INSERT allowed) (bound_labels start) /\
    DISJOINT (incr INSERT exit INSERT allowed) (compiler_labels_future start.cs_next_label) ==>
    peak_emit_step (incr INSERT exit INSERT allowed) start last /\
    EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start last) /\
    lowering_loop_regions
      (COMPL (compiler_labels_future start.cs_next_label) UNION (incr INSERT exit INSERT allowed))
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  ?first sm last scope.
    lower_value compile_expr cenv fty e sa = (first,sm) /\
    lower_value compile_expr cenv fty z sm = (last,scope) /\
    cs_extends scope final /\
    (!bb q. MEM bb (lowering_fragment_blocks scope final) /\ MEM q (bb_succs bb) ==>
      q IN compiler_labels_future scope.cs_next_label \/ q IN allowed) /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >> drule compile_for_range_emitted_edges >> strip_tac >>
  qpat_x_assum `!first sm last scope. _` drule_all >> strip_tac >>
  `compile_state_ok body_start` by simp[] >>
  `cs_extends body_start body_end` by metis_tac[compile_stmt_cs_mono, cs_mono_def] >>
  `cs_extends se body_start /\ cs_extends body_end final /\ cs_extends se final` by
    (irule for_scaffold_extends >> simp[]) >>
  `DISJOINT (incr INSERT exit_label INSERT allowed) (bound_labels body_start) /\
   DISJOINT (incr INSERT exit_label INSERT allowed) (compiler_labels_future body_start.cs_next_label)` by
    (qpat_assum `final.cs_current_bb = exit_label` (PURE_REWRITE_TAC o single o SYM) >>
     irule (Q.INST [`scope` |-> `se`, `last` |-> `body_end`, `head` |-> `head`,
       `initial` |-> `initial`, `latch` |-> `latch`, `preheader` |-> `preheader`,
       `tail` |-> `tail`] for_scaffold_child_scope) >>
     simp[fresh_label_output_in_future] >> conj_tac
     >- (qexists_tac `se` >> simp[]) >> qexists_tac `body_end` >> simp[]) >>
  `bb_succs <|bb_label := body_start.cs_current_bb; bb_instructions := body_start.cs_current_insts|> = []` by
    (Cases_on `body_start.cs_current_insts` >>
     fs[bb_succs_def, EVERY_MEM, LAST_CONS_cond] >>
     metis_tac[LAST_MEM, NOT_CONS_NIL]) >>
  qpat_x_assum `!bc exit incr start last. _`
    (qspecl_then [`bc`,`exit_label`,`incr`,`body_start`,`body_end`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl_tac [`first`,`sm`,`last`,`se`] >> simp[] >> conj_tac
  >- (mp_tac (Q.INST [`scope` |-> `se`, `final` |-> `final`, `start` |-> `body_start`,
        `last` |-> `body_end`, `head` |-> `head`, `initial` |-> `initial`,
        `latch` |-> `latch`, `preheader` |-> `preheader`, `tail` |-> `tail`,
        `incr` |-> `incr`, `allowed` |-> `allowed`] for_scaffold_fragment_targets) >>
      gvs[fresh_label_output_in_future]) >>
  irule lowering_for_regions_scoped >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [`head`,`initial`,`body_end`,`latch`,`preheader`,`body_start`,`tail`] >>
  gvs[fresh_label_output_in_future, DISJOINT_ALT, bound_labels_def] >>
  qpat_assum `!x. x IN allowed ==> x <> se.cs_current_bb /\ _`
    (qspec_then `se.cs_current_bb` (ACCEPT_TAC o SIMP_RULE (srw_ss()) []))
QED
