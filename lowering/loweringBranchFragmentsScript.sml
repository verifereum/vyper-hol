Theory loweringBranchFragments
Ancestors
  loweringForwardRegions loweringFirstRepeatFragments loweringFirstRepeatCompose
  runtimePeakMemoryCode stmtLowering compileEnv loweringStateRelDefs fragExec emitHelperProps emitHelper context
  loweringShapeDefs asmSplice venomInst venomState venomWf list rich_list pred_set arithmetic

Theorem lowering_fragment_new_block:
  cs_extends a b /\ new_block lbl b = (old,c) ==>
  lowering_fragment_blocks a c = lowering_fragment_blocks a b ++
    [<|bb_label := lbl; bb_instructions := []|>]
Proof
  strip_tac >> drule sealed_blocks_append >> strip_tac >>
  drule new_block_props >> strip_tac >>
  `c.cs_blocks = [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>] ++
    emitted_blocks a b ++ a.cs_blocks` by simp[] >>
  drule_then assume_tac emitted_blocks_append >>
  simp[lowering_fragment_blocks_def, REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem lowering_regions_seal_open_block:
  cs_extends a b /\ new_block lbl b = (old,c) /\ compile_state_ok c /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) ==>
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >> drule_all lowering_fragment_new_block >> strip_tac >>
  `~MEM lbl (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b))` by
    (drule lowering_fragment_labels_distinct >> disch_then (qspec_then `a` mp_tac) >>
     simp[MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  irule lowering_loop_regions_forward_tail >>
  qexistsl_tac [`<|bb_label := lbl; bb_instructions := []|>`,
    `fn with fn_blocks := lowering_fragment_blocks a b`] >> simp[fn_labels_def, bb_succs_def]
QED

Theorem lowering_forward_jump_region:
  cs_extends a b /\ compile_state_ok b /\
  emit_inst JMP [Label dest] [] b = ((),c) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) /\
  ~MEM dest (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b)) ==>
  cs_extends a c /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a c) /\
  MAP (\bb. bb.bb_label) (lowering_fragment_blocks a c) =
    MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b) /\
  (!bb q. MEM bb (lowering_fragment_blocks a c) /\ MEM q (bb_succs bb) ==>
    q = dest \/ ?old. MEM old (lowering_fragment_blocks a b) /\ MEM q (bb_succs old))
Proof
  strip_tac >>
  drule emit_inst_extends >> strip_tac >>
  `cs_extends b c` by metis_tac[cs_appends_emit_helpers, cs_appends_def] >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  qabbrev_tac `prefix = REVERSE (emitted_blocks a b)` >>
  qabbrev_tac `old = <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>` >>
  qabbrev_tac `tail = <|bb_label := b.cs_current_bb; bb_instructions := c.cs_current_insts|>` >>
  `lowering_fragment_blocks a b = prefix ++ [old] /\
   lowering_fragment_blocks a c = prefix ++ [tail]` by
    simp[lowering_fragment_blocks_def, Abbr `prefix`, Abbr `old`, Abbr `tail`, emitted_blocks_def] >>
  `tail.bb_label = old.bb_label /\ bb_succs tail = [dest]` by
    simp[Abbr `tail`, Abbr `old`, block_successors_jmp] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b))` by
    simp[lowering_fragment_labels_distinct] >>
  conj_tac
  >- (irule lowering_loop_regions_retarget_last >>
      qexistsl_tac [`prefix`,`tail`,`old`,`fn with fn_blocks := lowering_fragment_blocks a b`] >>
      fs[fn_labels_def, MAP_APPEND] >>
      qpat_x_assum `ALL_DISTINCT (MAP _ (lowering_fragment_blocks a b))` mp_tac >>
      simp[MAP_APPEND]) >>
  fs[MAP_APPEND, MEM_APPEND] >> rpt strip_tac
  >- (DISJ2_TAC >> qexists_tac `bb` >> simp[]) >>
  DISJ1_TAC >> gvs[]
QED

Theorem lowering_optional_jump_region:
  cs_extends a b /\ compile_state_ok b /\
  (if block_is_terminated b then c = b else emit_inst JMP [Label dest] [] b = ((),c)) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) /\
  ~MEM dest (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b)) ==>
  cs_extends a c /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a c) /\
  MAP (\bb. bb.bb_label) (lowering_fragment_blocks a c) =
    MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b) /\
  (!bb q. MEM bb (lowering_fragment_blocks a c) /\ MEM q (bb_succs bb) ==>
    q = dest \/ ?old. MEM old (lowering_fragment_blocks a b) /\ MEM q (bb_succs old))
Proof
  Cases_on `block_is_terminated b` >> simp[] >> metis_tac[lowering_forward_jump_region]
QED

Theorem lowering_branch_fragments:
  head_state.cs_blocks = scope.cs_blocks /\
  new_block then_label head_state = (old_head,left_start) /\
  cs_extends left_start left_end /\
  new_block else_label left_end = (old_left,right_start) /\
  cs_extends right_start right_end /\
  (if join then ?old_right. new_block exit_label right_end = (old_right,final)
   else final = right_end) ==>
  lowering_fragment_blocks scope final =
    <|bb_label := head_state.cs_current_bb; bb_instructions := head_state.cs_current_insts|> ::
    (lowering_fragment_blocks left_start left_end ++
     lowering_fragment_blocks right_start right_end ++
     (if join then [<|bb_label := exit_label; bb_instructions := []|>] else []))
Proof
  strip_tac >> imp_res_tac new_block_props >> imp_res_tac sealed_blocks_append >>
  Cases_on `join` >> fs[]
  >- (imp_res_tac new_block_props >>
      `final.cs_blocks =
       [<|bb_label := right_end.cs_current_bb; bb_instructions := right_end.cs_current_insts|>] ++
       emitted_blocks right_start right_end ++
       [<|bb_label := left_end.cs_current_bb; bb_instructions := left_end.cs_current_insts|>] ++
       emitted_blocks left_start left_end ++
       [<|bb_label := head_state.cs_current_bb; bb_instructions := head_state.cs_current_insts|>] ++
       scope.cs_blocks` by fs[APPEND_ASSOC] >>
      drule_then assume_tac emitted_blocks_append >>
      simp[lowering_fragment_blocks_def, REVERSE_APPEND, APPEND_ASSOC]) >>
  `right_end.cs_blocks = emitted_blocks right_start right_end ++
       [<|bb_label := left_end.cs_current_bb; bb_instructions := left_end.cs_current_insts|>] ++
       emitted_blocks left_start left_end ++
       [<|bb_label := head_state.cs_current_bb; bb_instructions := head_state.cs_current_insts|>] ++
       scope.cs_blocks` by fs[APPEND_ASSOC] >>
  drule_then assume_tac emitted_blocks_append >>
  simp[lowering_fragment_blocks_def, REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem lowering_branches_join_regions:
  whole.fn_blocks = head :: (left.fn_blocks ++ right.fn_blocks ++
    if join then [<|bb_label := exit_label; bb_instructions := []|>] else []) /\
  ALL_DISTINCT (fn_labels whole) /\
  ~MEM head.bb_label (bb_succs head) /\
  (!bb. MEM bb left.fn_blocks \/ MEM bb right.fn_blocks ==>
    ~MEM head.bb_label (bb_succs bb)) /\
  (!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)) /\
  (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN protected) /\
  (!q. MEM q (bb_succs head) ==> q IN protected) /\
  exposed SUBSET protected /\ lowering_loop_regions protected left /\
  lowering_loop_regions protected right ==>
  lowering_loop_regions exposed whole
Proof
  strip_tac >>
  qabbrev_tac `closed = whole with fn_blocks := head :: (left.fn_blocks ++ right.fn_blocks)` >>
  `ALL_DISTINCT (fn_labels closed)` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels whole)` mp_tac >>
     Cases_on `join` >> simp[Abbr `closed`, fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND,
       APPEND_ASSOC]) >>
  `lowering_loop_regions exposed closed` by
    (irule lowering_loop_regions_forward_branches >> simp[] >>
     qexistsl_tac [`head`,`left`,`protected`,`right`] >> simp[Abbr `closed`] >>
     metis_tac[]) >>
  Cases_on `join` >> fs[]
  >- (irule lowering_loop_regions_forward_tail >>
      qexistsl_tac [`<|bb_label := exit_label; bb_instructions := []|>`,`closed`] >>
      qpat_x_assum `ALL_DISTINCT (fn_labels whole)` mp_tac >>
      simp[Abbr `closed`, fn_labels_def, bb_succs_def, MAP_APPEND, ALL_DISTINCT_APPEND,
        APPEND_ASSOC, MEM_APPEND]) >>
  irule lowering_loop_regions_same_labels >>
  qexists_tac `closed` >> fs[Abbr `closed`, fn_labels_def, fn_cfg_edge_def]
QED

Theorem lowering_branches_merge_regions:
  whole.fn_blocks = head :: (left.fn_blocks ++ right.fn_blocks ++ extra ++ [exit]) /\
  ALL_DISTINCT (fn_labels whole) /\
  ~MEM head.bb_label (bb_succs head) /\
  (!bb. MEM bb left.fn_blocks \/ MEM bb right.fn_blocks ==>
    ~MEM head.bb_label (bb_succs bb)) /\
  (!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)) /\
  (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN protected) /\
  (!q. MEM q (bb_succs head) ==> q IN protected) /\
  exposed SUBSET protected /\ lowering_loop_regions protected left /\
  lowering_loop_regions protected right /\
  (extra = [] \/ ?merge_block. extra = [merge_block] /\ bb_succs merge_block = [exit.bb_label]) /\
  bb_succs exit = [] ==>
  lowering_loop_regions exposed whole
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `arms = whole with fn_blocks := head :: (left.fn_blocks ++ right.fn_blocks)` >>
  qabbrev_tac `closed = whole with fn_blocks := arms.fn_blocks ++ extra` >>
  `ALL_DISTINCT (fn_labels closed ++ [exit.bb_label])` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels whole)` mp_tac >>
     simp[Abbr `closed`, Abbr `arms`, fn_labels_def, MAP_APPEND, APPEND_ASSOC]) >>
  `ALL_DISTINCT (fn_labels arms ++ MAP (\bb. bb.bb_label) extra)` by
    (qpat_x_assum `ALL_DISTINCT (fn_labels closed ++ _)` mp_tac >>
     simp[Abbr `closed`, fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  `lowering_loop_regions exposed arms` by
    (irule lowering_loop_regions_forward_branches >> conj_tac
     >- fs[ALL_DISTINCT_APPEND] >>
     qexistsl_tac [`head`,`left`,`protected`,`right`] >> simp[Abbr `arms`] >> metis_tac[]) >>
  `lowering_loop_regions exposed closed` by
    (qpat_x_assum `extra = [] \/ _` strip_assume_tac
     >- fs[Abbr `closed`, Abbr `arms`] >>
     irule lowering_loop_regions_forward_tail >>
     qexistsl_tac [`merge_block`,`arms`] >>
     fs[Abbr `closed`, fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  irule lowering_loop_regions_forward_tail >>
  qexistsl_tac [`exit`,`closed`] >>
  fs[Abbr `closed`, Abbr `arms`, fn_labels_def, MAP_APPEND, ALL_DISTINCT_APPEND, APPEND_ASSOC] >>
  gvs[]
QED

Theorem lowering_branch_reserved_label_external:
  label_external a dest /\ peak_emit_step allowed a b /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b) ==>
  label_external b dest
Proof
  strip_tac >>
  `cs_extends a b /\ a.cs_next_label <= b.cs_next_label` by fs[peak_emit_step_def] >>
  drule lowering_bound_labels_append >>
  fs[label_external_def, EVERY_MEM] >> strip_tac >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem lowering_branch_reserve_label:
  peak_emit_step allowed a b /\ fresh_label suffix b = (lbl,c) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) ==>
  peak_emit_step allowed a c /\ label_external c lbl /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >>
  `compiler_labels_future c.cs_next_label SUBSET compiler_labels_future b.cs_next_label` by
    (gvs[fresh_label_def] >> simp[compiler_labels_future_antimono]) >>
  `lbl IN compiler_labels_future b.cs_next_label /\ lbl NOTIN compiler_labels_future c.cs_next_label` by
    gvs[fresh_label_def, fresh_label_output_in_future] >>
  `cs_extends a c` by metis_tac[cs_extends_fresh_label, cs_extends_trans, peak_emit_step_def] >>
  `c.cs_blocks = b.cs_blocks /\ c.cs_current_bb = b.cs_current_bb /\
   all_blocks c = all_blocks b /\ bound_labels c = bound_labels b /\
   lowering_fragment_blocks a c = lowering_fragment_blocks a b /\
   c.cs_next_label = b.cs_next_label + 1` by
    gvs[fresh_label_def, all_blocks_def, bound_labels_def,
       lowering_fragment_blocks_def, emitted_blocks_def] >>
  simp[peak_emit_step_def, label_external_def, added_labels_def, added_insts_def,
       state_insts_def] >>
  fs[peak_emit_step_def, compile_state_ok_def, EVERY_MEM, IN_DIFF, SUBSET_DEF,
     IN_DISJOINT, added_labels_def, added_insts_def, state_insts_def] >>
  metis_tac[]
QED

Theorem lowering_fragment_bound_label:
  cs_extends a b /\ MEM bb (lowering_fragment_blocks a b) ==>
  bb.bb_label IN bound_labels b
Proof
  strip_tac >> drule lowering_fragment_labels >> strip_tac >>
  drule lowering_bound_labels_append >> strip_tac >>
  `MEM bb.bb_label (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b))` by
    (simp[MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
  pop_assum mp_tac >> simp[bound_labels_def] >> metis_tac[]
QED

Theorem lowering_branch_jump_peak:
  peak_emit_step allowed a b /\ dest IN allowed /\
  emit_inst JMP [Label dest] [] b = ((),c) ==>
  peak_emit_step allowed a c
Proof
  strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_emit_step_def] >>
  drule_all compile_state_ok_emit_inst >> strip_tac >>
  drule emit_inst_extends >> strip_tac >>
  `cs_extends b c` by (irule cs_extends_same_block >> simp[]) >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `added_labels a c = added_labels a b` by simp[added_labels_def, all_blocks_def] >>
  `state_insts c = state_insts b ++ [mk_inst b.cs_next_id JMP [Label dest] []]` by
    simp[state_insts_def, all_blocks_def, APPEND_ASSOC, MAP_APPEND, FLAT_APPEND] >>
  `added_insts b c = [mk_inst b.cs_next_id JMP [Label dest] []]` by
    simp[added_insts_def, DROP_LENGTH_APPEND] >>
  drule_all compilerInstructionSuffixTheory.added_insts_append >> strip_tac >>
  fs[peak_emit_step_def, EVERY_APPEND, mk_inst_def, get_successors_def, get_label_def, is_terminator_def]
QED

Theorem lowering_branch_jump_scoped:
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  peak_emit_step allowed a b /\ dest NOTIN bound_labels b /\
  emit_inst JMP [Label dest] [] b = ((),c) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) ==>
  cs_extends a c /\ compile_state_ok c /\
  bound_labels c = bound_labels b /\ c.cs_next_label = b.cs_next_label /\
  MAP (\bb. bb.bb_label) (lowering_fragment_blocks a c) =
    MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a c) /\
  (!bb q. MEM bb (lowering_fragment_blocks a c) /\ MEM q (bb_succs bb) ==>
    q = dest \/ q IN allowed \/ q IN
      compiler_labels_future a.cs_next_label DIFF compiler_labels_future c.cs_next_label)
Proof
  strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_emit_step_def] >>
  `~MEM dest (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b))` by
    (simp[MEM_MAP] >> metis_tac[lowering_fragment_bound_label]) >>
  drule_all compile_state_ok_emit_inst >> strip_tac >>
  drule_all lowering_forward_jump_region >> strip_tac >> simp[] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >> simp[] >>
  `?i. MEM i (added_insts a b) /\ MEM q (get_successors i)` by
    metis_tac[lowering_fragment_edge_origin, cj 1 MEM] >>
  fs[peak_emit_step_def, EVERY_MEM, IN_DIFF] >> metis_tac[]
QED

Theorem lowering_branch_close_scoped:
  a.cs_current_insts = [] /\ peak_emit_step allowed a b /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b) /\
  label_external a dest /\
  (if block_is_terminated b then c = b else emit_inst JMP [Label dest] [] b = ((),c)) /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a b) ==>
  cs_extends a c /\ compile_state_ok c /\
  bound_labels c = bound_labels b /\ c.cs_next_label = b.cs_next_label /\
  lowering_loop_regions exposed (fn with fn_blocks := lowering_fragment_blocks a c) /\
  (!bb q. MEM bb (lowering_fragment_blocks a c) /\ MEM q (bb_succs bb) ==>
    q = dest \/ q IN allowed \/ q IN
      compiler_labels_future a.cs_next_label DIFF compiler_labels_future c.cs_next_label)
Proof
  strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[peak_emit_step_def] >>
  `label_external b dest` by metis_tac[lowering_branch_reserved_label_external] >>
  `compile_state_ok c /\ bound_labels c = bound_labels b /\ c.cs_next_label = b.cs_next_label` by
    (Cases_on `block_is_terminated b` >> fs[] >> metis_tac[compile_state_ok_emit_inst]) >>
  `~MEM dest (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b))` by
    (drule lowering_fragment_labels >> strip_tac >>
     drule lowering_bound_labels_append >> strip_tac >>
     qpat_x_assum `label_external b dest` (mp_tac o REWRITE_RULE [label_external_def]) >>
     qpat_x_assum `bound_labels b = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[bound_labels_def]) >>
  drule_all lowering_optional_jump_region >> strip_tac >> simp[] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >> simp[] >>
  `MEM q (bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|>) \/
   ?i. MEM i (added_insts a b) /\ MEM q (get_successors i)` by
    metis_tac[lowering_fragment_edge_origin] >>
  pop_assum mp_tac >>
  qpat_assum `a.cs_current_insts = []` (PURE_ONCE_REWRITE_TAC o single) >>
  fs[peak_emit_step_def, EVERY_MEM, bb_succs_def, IN_DIFF] >> metis_tac[]
QED
