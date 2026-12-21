Theory sourceArrayForFirstRepeat
Ancestors
  sourceForFirstRepeat iterElemFirstRepeat loweringCopyLoopRegions
  loweringFirstRepeatFragments loweringFirstRepeatCompose compilerInstructionSuffix
  runtimePeakMemoryCode loweringStateRelDefs loweringShapeDefs stmtLoweringMono
  context compileEnv stmtLowering exprLowering vyperAST asmSplice fragExec emitHelperProps
  venomInst venomWf list rich_list finite_map pred_set arithmetic

Triviality array_iter_copy_action[simp]:
  lowering_copy_region_action
    (case FLOOKUP bc.ce_vars id of
       SOME (MemLoc off _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce arg (Lit (n2w off))
                      (elem_size_in_location ce loc src) loc (is_slot_addressed loc) fty src
          | SOME p =>
              do compile_iter_elem_copy ce arg p (elem_size_in_location ce loc src)
                   loc (is_slot_addressed loc) src src;
                 compile_store_memory ce p (Lit (n2w off)) fty src od)
     | SOME (PtrVar ptr_op _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce arg ptr_op
                      (elem_size_in_location ce loc src) loc (is_slot_addressed loc) fty src
          | SOME p =>
              do compile_iter_elem_copy ce arg p (elem_size_in_location ce loc src)
                   loc (is_slot_addressed loc) src src;
                 compile_store_memory ce p ptr_op fty src od)
     | _ => emit_void INVALID [])
Proof
  Cases_on `FLOOKUP bc.ce_vars id` >> simp[] >>
  rename1 `FLOOKUP bc.ce_vars id = SOME place` >>
  Cases_on `place` >> Cases_on `staged` >>
  simp[lowering_copy_region_action_ignore_bind]
QED

Triviality array_iter_body_emits:
  peak_emit_step {} a b /\ peak_emit_step allowed b c /\
  EVERY (\lbl. lbl IN compiler_labels_future b.cs_next_label) (added_labels b c) ==>
  peak_emit_step allowed a c /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a c)
Proof
  strip_tac >>
  `cs_extends a b /\ cs_extends b c /\ cs_extends a c /\
   a.cs_next_label <= b.cs_next_label /\ b.cs_next_label <= c.cs_next_label /\
   a.cs_next_label <= c.cs_next_label` by
    (fs[peak_emit_step_def] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]) >>
  drule_all added_insts_append >> strip_tac >>
  drule_all peak_added_labels_append >> strip_tac >>
  `compiler_labels_future c.cs_next_label SUBSET compiler_labels_future b.cs_next_label /\
   compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  fs[peak_emit_step_def, EVERY_APPEND, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Triviality array_iter_body_regions:
  peak_emit_step {} a b /\ peak_emit_step allowed b c /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  DISJOINT allowed (bound_labels b) /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >>
  `peak_emit_step allowed a b` by
    (fs[peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  `allowed SUBSET COMPL (compiler_labels_future a.cs_next_label)` by
    (fs[IN_DISJOINT, SUBSET_DEF] >> metis_tac[]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
     (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (irule lowering_loop_regions_exposed_subset >>
     qexists_tac `COMPL (compiler_labels_future a.cs_next_label)` >> fs[SUBSET_DEF] >> metis_tac[]) >>
  irule lowering_open_regions_compose_scoped >> qexists_tac `b` >> simp[] >>
  fs[bound_labels_def, DISJOINT_ALT] >> metis_tac[]
QED


Theorem compile_array_for_scoped_regions:
  compile_stmt cenv lctx ty (For id fty (Array e) bound stmts) sa = ((),final) /\
  compile_state_ok final /\
  (!vv scope. compile_expr cenv (expr_type e) e sa = (vv,scope) ==>
    compile_state_ok scope /\
    DISJOINT allowed (bound_labels scope) /\
    DISJOINT allowed (compiler_labels_future scope.cs_next_label)) /\
  (!bc exit incr start last.
    bc.ce_ctor_exit_label = cenv.ce_ctor_exit_label /\
    compile_stmts bc (InLoop exit incr) ty stmts start = ((),last) /\
    compile_state_ok start /\ cs_extends last final /\
    bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = [] /\
    DISJOINT (incr INSERT exit INSERT allowed) (bound_labels start) /\
    DISJOINT (incr INSERT exit INSERT allowed) (compiler_labels_future start.cs_next_label) ==>
    peak_emit_step (incr INSERT exit INSERT allowed) start last /\
    EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start last) /\
    lowering_loop_regions
      (COMPL (compiler_labels_future start.cs_next_label) UNION (incr INSERT exit INSERT allowed))
      (fn with fn_blocks := lowering_fragment_blocks start last)) ==>
  ?vv scope. compile_expr cenv (expr_type e) e sa = (vv,scope) /\
    cs_extends scope final /\
    (!bb q. MEM bb (lowering_fragment_blocks scope final) /\ MEM q (bb_succs bb) ==>
      q IN compiler_labels_future scope.cs_next_label \/ q IN allowed) /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >> drule compile_for_array_emitted_edges >> strip_tac >>
  qpat_x_assum `!vv scope. compile_expr _ _ _ _ = _ ==> _` drule_all >> strip_tac >>
  `compile_state_ok copy_start` by simp[] >>
  `bb_succs <|bb_label := copy_start.cs_current_bb; bb_instructions := copy_start.cs_current_insts|> = []` by
    (Cases_on `copy_start.cs_current_insts` >>
     fs[bb_succs_def, EVERY_MEM, LAST_CONS_cond] >> metis_tac[LAST_MEM, NOT_CONS_NIL]) >>
  qmatch_asmsub_abbrev_tac `copy_elem copy_start = ((),copy_end)` >>
  `lowering_copy_region_action copy_elem` by simp[Abbr `copy_elem`] >>
  `peak_emit_step {} copy_start copy_end /\
   bb_succs <|bb_label := copy_end.cs_current_bb; bb_instructions := copy_end.cs_current_insts|> = [] /\
   lowering_loop_regions (COMPL (compiler_labels_future copy_start.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks copy_start copy_end)` by
    (qpat_assum `lowering_copy_region_action copy_elem`
       (mp_tac o Q.SPEC `copy_start` o REWRITE_RULE [lowering_copy_region_action_def]) >>
     simp[]) >>
  `cs_extends copy_start copy_end /\ compile_state_ok copy_end /\
   copy_start.cs_next_label <= copy_end.cs_next_label /\
   EVERY (\lbl. lbl IN compiler_labels_future copy_start.cs_next_label)
     (added_labels copy_start copy_end)` by
    (qpat_x_assum `peak_emit_step {} _ _` mp_tac >> simp[peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  `cs_extends copy_end body_end` by
    metis_tac[compile_stmt_cs_mono, cs_mono_def] >>
  `cs_extends copy_start body_end` by metis_tac[cs_extends_trans] >>
  `cs_extends se copy_start /\ cs_extends body_end final /\ cs_extends se final` by
    (irule for_scaffold_extends >> simp[]) >>
  qabbrev_tac `targets = incr INSERT exit_label INSERT allowed` >>
  `DISJOINT targets (bound_labels copy_start) /\
   DISJOINT targets (compiler_labels_future copy_start.cs_next_label)` by
    (mp_tac (Q.INST [`scope` |-> `se`, `last` |-> `body_end`, `head` |-> `head`,
       `initial` |-> `initial`, `latch` |-> `latch`, `preheader` |-> `preheader`,
       `tail` |-> `tail`, `start` |-> `copy_start`, `incr` |-> `incr`,
       `final` |-> `final`, `allowed` |-> `allowed`] for_scaffold_child_scope) >>
     impl_tac >- gvs[fresh_label_output_in_future] >>
     simp[Abbr `targets`]) >>
  `DISJOINT targets (bound_labels copy_end) /\
   DISJOINT targets (compiler_labels_future copy_end.cs_next_label)` by
    (conj_tac >- metis_tac[lowering_open_regions_preserve_scope] >>
     metis_tac[IN_DISJOINT, SUBSET_DEF, compiler_labels_future_antimono]) >>
  qpat_x_assum `!bc exit incr start last. _ ==> peak_emit_step _ start last /\ _`
    (qspecl_then [`bc`,`exit_label`,`incr`,`copy_end`,`body_end`] mp_tac) >>
  impl_tac >- simp[Abbr `targets`] >> strip_tac >>
  `peak_emit_step targets copy_start body_end /\
   EVERY (\lbl. lbl IN compiler_labels_future copy_start.cs_next_label)
     (added_labels copy_start body_end)` by
    metis_tac[array_iter_body_emits, markerTheory.Abbrev_def] >>
  `lowering_loop_regions (COMPL (compiler_labels_future copy_start.cs_next_label) UNION targets)
     (fn with fn_blocks := lowering_fragment_blocks copy_start body_end)` by
    (match_mp_tac (Q.INST [`b` |-> `copy_end`] array_iter_body_regions) >>
     simp[] >> metis_tac[markerTheory.Abbrev_def]) >>
  qexistsl_tac [`vv`,`se`] >> simp[] >> conj_tac
  >- (mp_tac (Q.INST [`scope` |-> `se`, `final` |-> `final`, `start` |-> `copy_start`,
        `last` |-> `body_end`, `head` |-> `head`, `initial` |-> `initial`,
        `latch` |-> `latch`, `preheader` |-> `preheader`, `tail` |-> `tail`,
        `incr` |-> `incr`, `allowed` |-> `allowed`] for_scaffold_fragment_targets) >>
      gvs[Abbr `targets`, fresh_label_output_in_future]) >>
  irule lowering_for_regions_scoped >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [`head`,`initial`,`body_end`,`latch`,`preheader`,`copy_start`,`tail`] >>
  gvs[Abbr `targets`, fresh_label_output_in_future, DISJOINT_ALT, bound_labels_def] >>
  qpat_assum `!x. x IN allowed ==> x <> se.cs_current_bb /\ _`
    (qspec_then `se.cs_current_bb` (ACCEPT_TAC o SIMP_RULE (srw_ss()) []))
QED
