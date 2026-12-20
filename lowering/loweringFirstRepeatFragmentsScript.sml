Theory loweringFirstRepeatFragments
Ancestors
  loweringFirstRepeatCompose firstRepeatTargetScope runtimePeakMemoryCode
  loweringShapeDefs loweringStateRelDefs emitHelperProps
  compileEnv fragExec asmSplice venomState venomInst venomWf list rich_list pred_set arithmetic

Theorem block_successors_jmp:
  bb_succs <|bb_label := lbl; bb_instructions := is ++ [mk_inst id JMP [Label q] []]|> = [q]
Proof
  Cases_on `is` >> simp[bb_succs_def, LAST_CONS_cond, LAST_APPEND_NOT_NIL,
    get_successors_def, get_label_def, mk_inst_def, is_terminator_def, nub_def]
QED

Theorem sealed_blocks_append:
  cs_extends a b ==> b.cs_blocks = emitted_blocks a b ++ a.cs_blocks
Proof
  simp[cs_extends_def] >> metis_tac[emitted_blocks_append]
QED

Theorem lowering_loop_regions_compose_fragments:
  cs_extends a b /\ cs_extends b c /\ a.cs_next_label <= b.cs_next_label /\
  compile_state_ok b /\ compile_state_ok c /\
  DISJOINT allowed (set (MAP (\bb. bb.bb_label) b.cs_blocks)) /\
  (!bb q. MEM bb (emitted_blocks a b) /\ MEM q (bb_succs bb) ==>
    q NOTIN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  (!bb q. MEM bb (emitted_blocks b c) /\ MEM q (bb_succs bb) ==>
    q IN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks a b)) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks b c)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks a c))
Proof
  strip_tac >>
  imp_res_tac sealed_blocks_append >>
  `emitted_blocks a c = emitted_blocks b c ++ emitted_blocks a b` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  `DISJOINT (set (MAP (\bb. bb.bb_label) (emitted_blocks a b)))
            (set (MAP (\bb. bb.bb_label) (emitted_blocks b c)))` by
    (qpat_x_assum `compile_state_ok c` mp_tac >>
     simp[compile_state_ok_def, MAP_APPEND, ALL_DISTINCT_APPEND, DISJOINT_ALT']) >>
  `!lbl. MEM lbl (MAP (\bb. bb.bb_label) (emitted_blocks a b)) ==>
          lbl NOTIN compiler_labels_future b.cs_next_label /\ lbl NOTIN allowed` by
    (qpat_x_assum `compile_state_ok b` mp_tac >>
     qpat_x_assum `DISJOINT allowed _` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, MAP_APPEND, DISJOINT_ALT, DISJOINT_ALT'] >>
     metis_tac[]) >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  irule lowering_loop_regions_append >>
  map_every qexists_tac
    [`COMPL (compiler_labels_future a.cs_next_label) UNION allowed`,
     `COMPL (compiler_labels_future b.cs_next_label) UNION allowed`,
     `fn with fn_blocks := REVERSE (emitted_blocks a b)`,
     `fn with fn_blocks := REVERSE (emitted_blocks b c)`] >>
  simp[fn_labels_def, fn_cfg_edge_def, MAP_REVERSE, LIST_TO_SET_REVERSE, REVERSE_APPEND] >>
  fs[SUBSET_DEF, MEM_REVERSE] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem lowering_loop_regions_compose_peak_fragments:
  peak_emit_step allowed a b /\ peak_emit_step allowed b c /\
  DISJOINT allowed (set (MAP (\bb. bb.bb_label) b.cs_blocks)) /\
  (!i q. MEM i a.cs_current_insts /\ MEM q (get_successors i) ==>
    q NOTIN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  (!i q. MEM i b.cs_current_insts /\ MEM q (get_successors i) ==>
    q IN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks a b)) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks b c)) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks a c))
Proof
  strip_tac >> irule lowering_loop_regions_compose_fragments >>
  fs[peak_emit_step_def, EVERY_MEM] >> qexists_tac `b` >> simp[] >>
  rpt strip_tac >> drule_all emitted_block_successor >> metis_tac[]
QED

(* Include the last block while it is still open. The next fragment
   supplies that block's final instructions when the streams compose. *)
Definition lowering_fragment_blocks_def:
  lowering_fragment_blocks a b =
    REVERSE (emitted_blocks a b) ++
      [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>]
End

Theorem lowering_fragment_labels_distinct:
  compile_state_ok b ==>
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b))
Proof
  simp[compile_state_ok_def, lowering_fragment_blocks_def, MAP_APPEND,
       ALL_DISTINCT_APPEND, MAP_REVERSE, ALL_DISTINCT_REVERSE, MEM_REVERSE,
       emitted_blocks_def, MAP_TAKE] >>
  metis_tac[ALL_DISTINCT_TAKE, MEM_TAKE]
QED

Theorem lowering_fragment_edge_rows_distinct:
  compile_state_ok b /\
  MAP (\bb. (bb.bb_label, bb_succs bb)) (lowering_fragment_blocks a b) = rows ==>
  ALL_DISTINCT (MAP FST rows)
Proof
  strip_tac >> qpat_x_assum `MAP _ _ = rows` (SUBST1_TAC o SYM) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, lowering_fragment_labels_distinct]
QED

Theorem lowering_fragment_block_stream:
  cs_extends a b ==>
  all_blocks b = REVERSE a.cs_blocks ++ lowering_fragment_blocks a b
Proof
  strip_tac >> drule sealed_blocks_append >> strip_tac >>
  simp[all_blocks_def, lowering_fragment_blocks_def, REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem lowering_fragment_labels:
  cs_extends a b ==>
  MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b) =
    a.cs_current_bb :: added_labels a b
Proof
  strip_tac >>
  drule lowering_fragment_block_stream >> strip_tac >>
  drule cs_extends_block_stream >> strip_tac >>
  `lowering_fragment_blocks a b =
    <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ insts|> :: tail` by
    metis_tac[APPEND_11, APPEND_ASSOC, APPEND] >>
  qpat_assum `all_blocks b = REVERSE a.cs_blocks ++ [_] ++ tail`
    (fn th => pure_rewrite_tac[added_labels_def, th]) >>
  qpat_assum `lowering_fragment_blocks a b = _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp[all_blocks_def, MAP_APPEND] >>
  `LENGTH (MAP (\bb. bb.bb_label) (REVERSE a.cs_blocks) ++ [a.cs_current_bb]) =
     LENGTH a.cs_blocks + 1` by simp[] >>
  pop_assum (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> REFL_TAC
QED

Theorem lowering_fragment_successor:
  cs_extends a b /\ MEM bb (lowering_fragment_blocks a b) /\ MEM q (bb_succs bb) ==>
  ?i. (MEM i a.cs_current_insts \/ MEM i (added_insts a b)) /\ MEM q (get_successors i)
Proof
  strip_tac >> Cases_on `bb.bb_instructions = []` >- gvs[bb_succs_def] >>
  drule lowering_fragment_block_stream >> strip_tac >>
  drule cs_extends_block_stream >> strip_tac >>
  `lowering_fragment_blocks a b =
    <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ insts|> :: tail` by
    metis_tac[APPEND_11, APPEND_ASSOC, APPEND] >>
  qexists_tac `LAST bb.bb_instructions` >> conj_tac
  >- (imp_res_tac LAST_MEM >> gvs[MEM_APPEND, MEM_MAP, MEM_FLAT] >>
      metis_tac[]) >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_REVERSE, MEM_nub]
QED

Theorem lowering_open_regions_compose:
  cs_extends a b /\ cs_extends b c /\ a.cs_next_label <= b.cs_next_label /\
  compile_state_ok b /\ compile_state_ok c /\
  DISJOINT allowed (set (MAP (\bb. bb.bb_label) b.cs_blocks)) /\
  (!bb q. MEM bb (emitted_blocks a b) /\ MEM q (bb_succs bb) ==>
    q NOTIN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  (!bb q. MEM bb (lowering_fragment_blocks b c) /\ MEM q (bb_succs bb) ==>
    q IN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >>
  imp_res_tac sealed_blocks_append >>
  `emitted_blocks a c = emitted_blocks b c ++ emitted_blocks a b` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  `DISJOINT (set (MAP (\bb. bb.bb_label) (emitted_blocks a b)))
            (set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks b c)))` by
    (qpat_x_assum `compile_state_ok c` mp_tac >>
     simp[compile_state_ok_def, lowering_fragment_blocks_def, MAP_APPEND,
          MAP_REVERSE, LIST_TO_SET_REVERSE, ALL_DISTINCT_APPEND, DISJOINT_ALT'] >>
     metis_tac[]) >>
  `!lbl. MEM lbl (MAP (\bb. bb.bb_label) (emitted_blocks a b)) ==>
          lbl NOTIN compiler_labels_future b.cs_next_label /\ lbl NOTIN allowed` by
    (qpat_x_assum `compile_state_ok b` mp_tac >>
     qpat_x_assum `DISJOINT allowed _` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, MAP_APPEND, DISJOINT_ALT, DISJOINT_ALT'] >>
     metis_tac[]) >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := REVERSE (emitted_blocks a b))` by
    (irule lowering_loop_regions_prefix >>
     qexistsl_tac [`[<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>]`,
       `fn with fn_blocks := lowering_fragment_blocks a b`] >>
     simp[lowering_fragment_blocks_def]) >>
  `lowering_fragment_blocks a c =
    REVERSE (emitted_blocks a b) ++ lowering_fragment_blocks b c` by
    simp[lowering_fragment_blocks_def, REVERSE_APPEND, APPEND_ASSOC] >>
  irule lowering_loop_regions_append >>
  map_every qexists_tac
    [`COMPL (compiler_labels_future a.cs_next_label) UNION allowed`,
     `COMPL (compiler_labels_future b.cs_next_label) UNION allowed`,
     `fn with fn_blocks := REVERSE (emitted_blocks a b)`,
     `fn with fn_blocks := lowering_fragment_blocks b c`] >>
  simp[fn_labels_def, fn_cfg_edge_def, MAP_REVERSE, LIST_TO_SET_REVERSE] >>
  fs[SUBSET_DEF, MEM_REVERSE] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem lowering_open_regions_compose_peak:
  peak_emit_step allowed a b /\ peak_emit_step allowed b c /\
  DISJOINT allowed (set (MAP (\bb. bb.bb_label) b.cs_blocks)) /\
  (!i q. MEM i a.cs_current_insts /\ MEM q (get_successors i) ==>
    q NOTIN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  (!i q. MEM i b.cs_current_insts /\ MEM q (get_successors i) ==>
    q IN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >> irule lowering_open_regions_compose >>
  fs[peak_emit_step_def, EVERY_MEM] >> qexists_tac `b` >> simp[] >>
  conj_tac >> rpt strip_tac
  >- (drule_all emitted_block_successor >> metis_tac[]) >>
  drule_all lowering_fragment_successor >> metis_tac[]
QED

Triviality bb_succs_last:
  MEM q (bb_succs bb) <=>
  bb.bb_instructions <> [] /\ MEM q (get_successors (LAST bb.bb_instructions))
Proof
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def, MEM_REVERSE, MEM_nub]
QED

Theorem lowering_fragment_edge_origin:
  cs_extends a b /\ MEM bb (lowering_fragment_blocks a b) /\ MEM q (bb_succs bb) ==>
  MEM q (bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|>) \/
  ?i. MEM i (added_insts a b) /\ MEM q (get_successors i)
Proof
  strip_tac >>
  drule lowering_fragment_block_stream >> strip_tac >>
  drule cs_extends_block_stream >> strip_tac >>
  `lowering_fragment_blocks a b =
    <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ insts|> :: tail` by
    metis_tac[APPEND_11, APPEND_ASSOC, APPEND] >>
  qpat_x_assum `MEM bb (lowering_fragment_blocks a b)` mp_tac >> simp[] >>
  strip_tac
  >- (gvs[] >> Cases_on `insts = []` >> gvs[] >>
      disj2_tac >> qexists_tac `LAST insts` >>
      fs[bb_succs_last, MEM_APPEND, LAST_APPEND_NOT_NIL, LAST_MEM]) >>
  fs[bb_succs_last] >> disj2_tac >> qexists_tac `LAST bb.bb_instructions` >>
  simp[MEM_APPEND, MEM_FLAT, MEM_MAP] >> metis_tac[LAST_MEM]
QED

Theorem lowering_open_block_live_no_successor:
  ~block_is_terminated a ==>
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = []
Proof
  Cases_on `a.cs_current_insts` >>
  simp[block_is_terminated_def, bb_succs_def, get_successors_def, nub_def]
QED

Theorem lowering_open_regions_compose_scoped:
  peak_emit_step allowed a b /\ peak_emit_step allowed b c /\
  DISJOINT allowed (set (MAP (\bb. bb.bb_label) b.cs_blocks)) /\
  (!q. MEM q (bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|>) ==>
    q NOTIN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  (!q. MEM q (bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>) ==>
    q IN compiler_labels_future b.cs_next_label \/ q IN allowed) /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >> irule lowering_open_regions_compose >>
  fs[peak_emit_step_def, EVERY_MEM] >> qexists_tac `b` >> simp[] >>
  conj_tac >> rpt strip_tac
  >- (`MEM bb (lowering_fragment_blocks a b)` by
        simp[lowering_fragment_blocks_def, MEM_APPEND, MEM_REVERSE] >>
      drule_all lowering_fragment_edge_origin >> metis_tac[]) >>
  drule_all lowering_fragment_edge_origin >> metis_tac[]
QED

(* Scratch statement also local in runtimePeakMemoryCode.peak_bound_labels_append. *)
Theorem lowering_bound_labels_append:
  cs_extends a b ==> bound_labels b = bound_labels a UNION set (added_labels a b)
Proof
  strip_tac >> drule block_labels_cs_extends >>
  disch_then (mp_tac o Q.AP_TERM `set`) >>
  simp[all_blocks_def, MAP_APPEND, MAP_REVERSE, LIST_TO_SET_APPEND,
       LIST_TO_SET_REVERSE, EXTENSION, bound_labels_def] >> metis_tac[]
QED

Theorem lowering_open_regions_preserve_scope:
  cs_extends a b /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b) /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  DISJOINT allowed (bound_labels a) ==>
  DISJOINT allowed (bound_labels b)
Proof
  strip_tac >> drule lowering_bound_labels_append >>
  fs[DISJOINT_ALT, EVERY_MEM] >> metis_tac[]
QED

Theorem lowering_loop_regions_singleton:
  fn.fn_blocks = [bb] /\ ~MEM bb.bb_label (bb_succs bb) ==>
  lowering_loop_regions exposed fn
Proof
  simp[lowering_loop_regions_def, fn_cfg_edge_def, lowering_block_index_def,
       fn_labels_def, INDEX_OF_CONS, INDEX_OF_NIL] >> rpt strip_tac >> Cases_on `q = bb.bb_label` >> gvs[]
QED

Theorem lowering_open_regions_no_new_block:
  cs_extends a b /\ b.cs_blocks = a.cs_blocks /\
  ~MEM b.cs_current_bb (bb_succs <|bb_label := b.cs_current_bb;
                                  bb_instructions := b.cs_current_insts|>) ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >> irule lowering_loop_regions_singleton >>
  qexists_tac `<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>` >>
  simp[emitted_blocks_def, lowering_fragment_blocks_def]
QED

Theorem lowering_open_regions_scoped_no_new_block:
  peak_emit_step allowed a b /\ b.cs_blocks = a.cs_blocks /\
  a.cs_current_bb NOTIN allowed /\ compile_state_ok a /\
  ~MEM a.cs_current_bb (bb_succs <|bb_label := a.cs_current_bb;
                                  bb_instructions := a.cs_current_insts|>) ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  `cs_extends a b /\ a.cs_current_bb NOTIN compiler_labels_future a.cs_next_label` by
    (fs[peak_emit_step_def, compile_state_ok_def, bound_labels_def, DISJOINT_ALT'] >> metis_tac[]) >>
  `b.cs_current_bb = a.cs_current_bb` by
    (fs[cs_extends_def] >> gvs[APPEND_EQ_SELF]) >>
  irule lowering_open_regions_no_new_block >> simp[] >>
  strip_tac >>
  `MEM <|bb_label := a.cs_current_bb; bb_instructions := b.cs_current_insts|>
    (lowering_fragment_blocks a b)` by simp[lowering_fragment_blocks_def] >>
  drule_all lowering_fragment_edge_origin >>
  fs[peak_emit_step_def, EVERY_MEM] >> metis_tac[]
QED

Theorem lowering_fragment_three_block_loop:
  compile_state_ok b /\
  MAP (\bb. (bb.bb_label,bb_succs bb)) (REVERSE (emitted_blocks a b)) =
    [(a.cs_current_bb,[head_label]); (head_label,[body_label;b.cs_current_bb]);
     (body_label,[head_label])] /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  head_label NOTIN exposed /\ body_label NOTIN exposed ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  `MAP (\bb. (bb.bb_label,bb_succs bb)) (lowering_fragment_blocks a b) =
    [(a.cs_current_bb,[head_label]); (head_label,[body_label;b.cs_current_bb]);
     (body_label,[head_label]); (b.cs_current_bb,[])]` by
    simp[lowering_fragment_blocks_def, MAP_APPEND] >>
  drule_all lowering_fragment_edge_rows_distinct >> simp[] >> strip_tac >>
  irule lowering_loop_regions_three_block_loop >>
  qexistsl_tac [`body_label`,`b.cs_current_bb`,`head_label`,`a.cs_current_bb`] >> simp[]
QED

Theorem lowering_counted_loop_regions:
  b.cs_blocks = header :: preheader :: a.cs_blocks /\
  d.cs_blocks = latch :: c.cs_blocks /\ cs_extends b c /\ compile_state_ok d /\
  bb_succs preheader = [header.bb_label] /\
  bb_succs header = [b.cs_current_bb;d.cs_current_bb] /\
  bb_succs latch = [header.bb_label] /\ latch.bb_label = c.cs_current_bb /\
  bb_succs <|bb_label := d.cs_current_bb;bb_instructions := d.cs_current_insts|> = [] /\
  (!bb. MEM bb (emitted_blocks b c) ==>
    ~MEM preheader.bb_label (bb_succs bb) /\ ~MEM header.bb_label (bb_succs bb)) /\
  DISJOINT (header.bb_label INSERT
    set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks b c))) exposed /\
  lowering_loop_regions (header.bb_label INSERT b.cs_current_bb INSERT d.cs_current_bb INSERT exposed)
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >> drule sealed_blocks_append >> strip_tac >>
  qabbrev_tac `child = fn with fn_blocks := REVERSE (emitted_blocks b c)` >>
  qabbrev_tac `closed = fn with fn_blocks :=
     preheader :: header :: (child.fn_blocks ++ [latch])` >>
  qabbrev_tac `exit_block = <|bb_label := d.cs_current_bb;bb_instructions := d.cs_current_insts|>` >>
  `emitted_blocks a d = latch :: (emitted_blocks b c ++ [header;preheader])` by
    (irule emitted_blocks_append >> simp[APPEND_ASSOC]) >>
  `lowering_fragment_blocks a d = closed.fn_blocks ++ [exit_block]` by
    simp[lowering_fragment_blocks_def, Abbr `closed`, Abbr `exit_block`,
         Abbr `child`, REVERSE_APPEND, APPEND_ASSOC] >>
  `ALL_DISTINCT (fn_labels closed) /\ d.cs_current_bb NOTIN set (fn_labels closed)` by
    (`ALL_DISTINCT (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a d))` by
       (irule lowering_fragment_labels_distinct >> simp[]) >>
     pop_assum mp_tac >> simp[fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND, Abbr `exit_block`]) >>
  `lowering_loop_regions (header.bb_label INSERT b.cs_current_bb INSERT d.cs_current_bb INSERT exposed)
    child` by
    (irule lowering_loop_regions_prefix >>
     qexistsl_tac [`[<|bb_label := c.cs_current_bb;bb_instructions := c.cs_current_insts|>]`,
       `fn with fn_blocks := lowering_fragment_blocks b c`] >>
     simp[Abbr `child`, lowering_fragment_blocks_def]) >>
  `MEM b.cs_current_bb (fn_labels child ++ [latch.bb_label])` by
    (qpat_x_assum `cs_extends b c` (mp_tac o MATCH_MP lowering_fragment_labels) >>
     simp[fn_labels_def, Abbr `child`, lowering_fragment_blocks_def, MAP_APPEND] >>
     disch_then (mp_tac o Q.AP_TERM `MEM b.cs_current_bb`) >> simp[]) >>
  `~MEM preheader.bb_label (bb_succs header) /\ ~MEM header.bb_label (bb_succs header)` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels closed)` mp_tac >>
     qpat_x_assum `d.cs_current_bb NOTIN set (fn_labels closed)` mp_tac >>
     simp[Abbr `closed`, fn_labels_def, MAP_APPEND, MEM_APPEND] >> fs[fn_labels_def, MEM_APPEND] >>
     metis_tac[]) >>
  `lowering_loop_regions exposed closed` by
    (irule lowering_loop_regions_enclose_child >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`b.cs_current_bb`,`child`,`d.cs_current_bb`,`header`,`latch`,`preheader`] >>
     simp[Abbr `closed`, Abbr `child`, MEM_REVERSE, fn_labels_def] >>
     fs[lowering_fragment_blocks_def, MAP_APPEND, DISJOINT_INSERT, LIST_TO_SET_APPEND] >>
     metis_tac[compile_state_ok_def, MEM_MAP, DISJOINT_ALT]) >>
  irule lowering_loop_regions_append >>
  qexistsl_tac [`exposed`,`UNIV`,`closed`,`fn with fn_blocks := [exit_block]`] >>
  fs[fn_cfg_edge_def, fn_labels_def, Abbr `exit_block`, lowering_loop_regions_def, SUBSET_DEF]
QED

Theorem lowering_counted_loop_regions_scoped:
  b.cs_blocks = header :: preheader :: a.cs_blocks /\
  d.cs_blocks = latch :: c.cs_blocks /\ peak_emit_step {} b c /\
  compile_state_ok b /\ compile_state_ok d /\
  a.cs_next_label <= b.cs_next_label /\
  header.bb_label IN compiler_labels_future a.cs_next_label /\
  b.cs_current_bb IN compiler_labels_future a.cs_next_label /\
  d.cs_current_bb NOTIN compiler_labels_future b.cs_next_label /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  bb_succs preheader = [header.bb_label] /\
  bb_succs header = [b.cs_current_bb;d.cs_current_bb] /\
  bb_succs latch = [header.bb_label] /\ latch.bb_label = c.cs_current_bb /\
  bb_succs <|bb_label := b.cs_current_bb;bb_instructions := b.cs_current_insts|> = [] /\
  bb_succs <|bb_label := d.cs_current_bb;bb_instructions := d.cs_current_insts|> = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >>
  `cs_extends b c` by fs[peak_emit_step_def] >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `header.bb_label NOTIN compiler_labels_future b.cs_next_label /\
   preheader.bb_label NOTIN compiler_labels_future b.cs_next_label /\
   b.cs_current_bb NOTIN compiler_labels_future b.cs_next_label` by
    gvs[compile_state_ok_def, bound_labels_def, DISJOINT_INSERT] >>
  `!bb. MEM bb (emitted_blocks b c) ==>
      ~MEM preheader.bb_label (bb_succs bb) /\ ~MEM header.bb_label (bb_succs bb)` by
    (rpt strip_tac >>
     `MEM bb (lowering_fragment_blocks b c)` by
       simp[lowering_fragment_blocks_def, MEM_APPEND, MEM_REVERSE] >>
     drule_all lowering_fragment_edge_origin >>
     fs[peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  `!lbl. MEM lbl (MAP (\bb. bb.bb_label) (lowering_fragment_blocks b c)) ==>
     lbl IN compiler_labels_future a.cs_next_label` by
    (drule lowering_fragment_labels >> disch_then SUBST1_TAC >>
     fs[peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  qabbrev_tac `exposed = COMPL (compiler_labels_future a.cs_next_label) UNION allowed` >>
  `DISJOINT (header.bb_label INSERT
     set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks b c))) exposed` by
    (simp[Abbr `exposed`, DISJOINT_ALT] >> fs[DISJOINT_ALT] >> metis_tac[]) >>
  `lowering_loop_regions (header.bb_label INSERT b.cs_current_bb INSERT d.cs_current_bb INSERT exposed)
    (fn with fn_blocks := lowering_fragment_blocks b c)` by
    (irule lowering_loop_regions_exposed_subset >>
     qexists_tac `COMPL (compiler_labels_future b.cs_next_label)` >>
     simp[Abbr `exposed`, SUBSET_DEF] >> fs[SUBSET_DEF, DISJOINT_ALT] >> metis_tac[]) >>
  irule lowering_counted_loop_regions >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  map_every qexists_tac [`b`,`c`,`header`,`latch`,`preheader`] >> simp[]
QED

Triviality three_reserved_labels_distinct:
  fresh_label_output bn (n + 1) <> fresh_label_output hn n /\
  fresh_label_output en (n + 2) <> fresh_label_output hn n /\
  fresh_label_output en (n + 2) <> fresh_label_output bn (n + 1)
Proof
  rpt conj_tac >> strip_tac >> drule fresh_label_output_inj >> simp[]
QED

Theorem lowering_reserved_loop_start_ok:
  compile_state_ok a /\ b.cs_blocks = header :: preheader :: a.cs_blocks /\
  preheader.bb_label = a.cs_current_bb /\
  header.bb_label = fresh_label_output hn a.cs_next_label /\
  b.cs_current_bb = fresh_label_output bn (a.cs_next_label + 1) /\
  b.cs_next_label = a.cs_next_label + 3 ==>
  compile_state_ok b /\
  fresh_label_output en (a.cs_next_label + 2) NOTIN bound_labels b
Proof
  strip_tac >>
  `!name k. a.cs_next_label <= k ==> fresh_label_output name k NOTIN bound_labels a` by
    (fs[compile_state_ok_def, DISJOINT_ALT] >>
     metis_tac[fresh_label_output_in_future]) >>
  `DISJOINT (bound_labels a) (compiler_labels_future (a.cs_next_label + 3))` by
    (irule DISJOINT_SUBSET >> qexists_tac `compiler_labels_future a.cs_next_label` >>
     fs[compiler_labels_future_antimono, compile_state_ok_def]) >>
  gvs[compile_state_ok_def, bound_labels_def, fresh_label_output_in_future,
      three_reserved_labels_distinct, DISJOINT_INSERT]
QED

Theorem lowering_reserved_loop_regions:
  compile_state_ok a /\ b.cs_blocks = header :: preheader :: a.cs_blocks /\
  preheader.bb_label = a.cs_current_bb /\
  header.bb_label = fresh_label_output hn a.cs_next_label /\
  b.cs_current_bb = fresh_label_output bn (a.cs_next_label + 1) /\
  b.cs_next_label = a.cs_next_label + 3 /\
  d.cs_current_bb = fresh_label_output en (a.cs_next_label + 2) /\
  d.cs_next_label = c.cs_next_label /\
  d.cs_blocks = latch :: c.cs_blocks /\ latch.bb_label = c.cs_current_bb /\
  peak_emit_step {} b c /\
  bb_succs preheader = [header.bb_label] /\
  bb_succs header = [b.cs_current_bb; d.cs_current_bb] /\
  bb_succs latch = [header.bb_label] /\
  bb_succs <|bb_label := b.cs_current_bb;bb_instructions := b.cs_current_insts|> = [] /\
  bb_succs <|bb_label := d.cs_current_bb;bb_instructions := d.cs_current_insts|> = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a d)
Proof
  strip_tac >>
  `compile_state_ok b /\ d.cs_current_bb NOTIN bound_labels b` by
    (drule_all lowering_reserved_loop_start_ok >>
     disch_then (qspec_then `en` strip_assume_tac) >> fs[]) >>
  `d.cs_current_bb NOTIN compiler_labels_future b.cs_next_label` by
    simp[fresh_label_output_in_future] >>
  `cs_extends b c /\ b.cs_next_label <= c.cs_next_label /\ compile_state_ok c` by
    fs[peak_emit_step_def] >>
  `d.cs_current_bb NOTIN bound_labels c` by
    (drule lowering_bound_labels_append >> fs[peak_emit_step_def, EVERY_MEM] >>
     metis_tac[]) >>
  `d.cs_current_bb NOTIN compiler_labels_future c.cs_next_label` by
    metis_tac[compiler_labels_future_antimono, SUBSET_DEF] >>
  `compile_state_ok d` by
    gvs[compile_state_ok_def, bound_labels_def, DISJOINT_INSERT] >>
  mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`] lowering_counted_loop_regions_scoped) >>
  fs[fresh_label_output_in_future]
QED
