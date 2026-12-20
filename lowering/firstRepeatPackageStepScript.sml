Theory firstRepeatPackageStep
Ancestors
  firstRepeatFunction guardedLoweringRegions loweringFirstRepeatFragments loweringFirstRepeatCompose
  loweringForwardRegions firstRepeatTargetScope runtimePeakMemoryCode loweringShapeDefs
  loweringStateRelDefs compileEnv emitHelperProps emitHelper venomInst venomWf
  fragFuel fragExec list rich_list pred_set pair arithmetic

Definition package_loop_step_def:
  package_loop_step allowed binds a b <=>
    cs_extends a b /\ compile_state_ok b /\ a.cs_next_label <= b.cs_next_label /\
    set (added_labels a b) SUBSET
      binds UNION (compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label) /\
    (!bb q. MEM bb (lowering_fragment_blocks a b) /\ MEM q (bb_succs bb) ==>
      q IN allowed UNION (compiler_labels_future a.cs_next_label DIFF compiler_labels_future b.cs_next_label)) /\
    !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a b)
End

Theorem scoped_body_package_loop_step:
  scoped_lowering_region_action allowed m /\
  compile_state_ok a /\ DISJOINT allowed (bound_labels a) /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts (SND (m a))) ==>
  package_loop_step allowed allowed a (SND (m a))
Proof
  strip_tac >>
  qpat_x_assum `scoped_lowering_region_action allowed m`
    (mp_tac o Q.SPEC `a` o cj 2 o REWRITE_RULE [scoped_lowering_region_action_def]) >>
  simp[] >> strip_tac >>
  `COMPL (compiler_labels_future a.cs_next_label) UNION allowed =
    COMPL (compiler_labels_future a.cs_next_label)` by
    (fs[EXTENSION, IN_DISJOINT] >> metis_tac[]) >>
  fs[package_loop_step_def, peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >>
  rpt strip_tac >> drule_all lowering_fragment_edge_origin >> simp[] >> strip_tac >>
  qpat_assum `!i. MEM i (added_insts _ _) ==> _` (qspec_then `i` mp_tac) >> simp[]
QED

Theorem package_loop_step_mono:
  package_loop_step allowed binds a b /\ allowed SUBSET more /\ binds SUBSET larger ==>
  package_loop_step more larger a b
Proof
  rw[package_loop_step_def] >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem package_loop_step_scope:
  package_loop_step allowed binds a b /\
  DISJOINT later (bound_labels a) /\ DISJOINT later (compiler_labels_future a.cs_next_label) /\
  DISJOINT later binds ==>
  DISJOINT later (bound_labels b) /\ DISJOINT later (compiler_labels_future b.cs_next_label)
Proof
  strip_tac >> fs[package_loop_step_def] >>
  drule lowering_bound_labels_append >> strip_tac >>
  drule compiler_labels_future_antimono >>
  fs[IN_DISJOINT, SUBSET_DEF] >> metis_tac[]
QED

Triviality package_loop_split_blocks:
  cs_extends a b /\ cs_extends b c ==>
  lowering_fragment_blocks a c =
    REVERSE (emitted_blocks a b) ++ lowering_fragment_blocks b c
Proof
  strip_tac >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `b.cs_blocks = emitted_blocks a b ++ a.cs_blocks` by
    (qpat_x_assum `cs_extends a b` mp_tac >>
     simp[cs_extends_def] >> metis_tac[emitted_blocks_append]) >>
  `all_blocks c = REVERSE b.cs_blocks ++ lowering_fragment_blocks b c` by
    simp[lowering_fragment_block_stream] >>
  qpat_assum `cs_extends a c` (mp_tac o MATCH_MP lowering_fragment_block_stream) >>
  qpat_assum `all_blocks c = _` (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `b.cs_blocks = _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp[REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem package_loop_step_compose:
  package_loop_step left left_binds a b /\ package_loop_step right right_binds b c /\
  DISJOINT left (compiler_labels_future a.cs_next_label) /\
  DISJOINT right (bound_labels b) ==>
  package_loop_step (left UNION right) (left_binds UNION right_binds) a c
Proof
  strip_tac >>
  fs[package_loop_step_def] >>
  drule_all package_loop_split_blocks >> strip_tac >>
  drule_all peak_added_labels_append >> strip_tac >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label /\
   compiler_labels_future c.cs_next_label SUBSET compiler_labels_future b.cs_next_label` by
     simp[compiler_labels_future_antimono] >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= c.cs_next_label` by decide_tac >>
  simp[] >>
  conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  conj_tac
  >- (fs[lowering_fragment_blocks_def, SUBSET_DEF] >> metis_tac[MEM_APPEND]) >>
  gen_tac >>
  match_mp_tac (Q.INST
    [`left` |-> `fn with fn_blocks := REVERSE (emitted_blocks a b)`,
     `right` |-> `fn with fn_blocks := lowering_fragment_blocks b c`,
     `protected` |-> `COMPL (compiler_labels_future b.cs_next_label)`]
    lowering_loop_regions_append_forward) >> simp[] >>
  `DISJOINT (set (MAP (\bb. bb.bb_label) (REVERSE (emitted_blocks a b))))
      (set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks b c)))` by
    (mp_tac (Q.INST [`b` |-> `c`, `a` |-> `a`] lowering_fragment_labels_distinct) >>
     qpat_x_assum `lowering_fragment_blocks a c = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[MAP_APPEND, ALL_DISTINCT_APPEND, DISJOINT_ALT]) >>
  `!q. MEM q (MAP (\bb. bb.bb_label) (REVERSE (emitted_blocks a b))) ==>
     q IN bound_labels b` by
    (qpat_x_assum `cs_extends a b` mp_tac >>
     simp[cs_extends_def] >> strip_tac >>
     drule emitted_blocks_append >> strip_tac >>
     simp[bound_labels_def, MAP_REVERSE, MAP_APPEND]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := REVERSE (emitted_blocks a b))` by
    (match_mp_tac (Q.INST [`whole` |-> `fn with fn_blocks := lowering_fragment_blocks a b`,
     `suffix` |-> `[<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>]`]
       lowering_loop_regions_prefix) >> simp[lowering_fragment_blocks_def]) >>
  `!bb. MEM bb (REVERSE (emitted_blocks a b)) ==> MEM bb (lowering_fragment_blocks a b)` by
    simp[lowering_fragment_blocks_def] >>
  fs[fn_labels_def, fn_cfg_edge_def, SUBSET_DEF, compile_state_ok_def, IN_DISJOINT] >>
  metis_tac[]
QED

Theorem package_loop_step_refl:
  compile_state_ok a /\ bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] ==>
  package_loop_step allowed binds a a
Proof
  simp[package_loop_step_def, cs_extends_refl, added_labels_def, all_blocks_def,
       MAP_REVERSE, DROP_LENGTH_TOO_LONG, lowering_fragment_blocks_def, emitted_blocks_def] >>
  strip_tac >> gen_tac >> irule lowering_loop_regions_singleton >> simp[]
QED

Theorem package_loop_step_new_block:
  package_loop_step allowed binds a b /\ new_block k b = (prev,c) /\ label_external b k ==>
  package_loop_step allowed (k INSERT binds) a c
Proof
  strip_tac >>
  `cs_extends a b /\ compile_state_ok b` by fs[package_loop_step_def] >>
  `cs_extends b c` by metis_tac[cs_extends_new_block] >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  qpat_assum `new_block k b = _` (strip_assume_tac o MATCH_MP new_block_props) >>
  `lowering_fragment_blocks b c =
    [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|>;
     <|bb_label := k; bb_instructions := []|>]` by
    simp[lowering_fragment_blocks_def, emitted_blocks_def] >>
  `added_labels b c = [k]` by
    (mp_tac (Q.INST [`a` |-> `b`,`b` |-> `c`] lowering_fragment_labels) >> simp[]) >>
  drule_all package_loop_split_blocks >> strip_tac >>
  `lowering_fragment_blocks a c = lowering_fragment_blocks a b ++ [<|bb_label := k; bb_instructions := []|>]` by
    simp[lowering_fragment_blocks_def, APPEND_ASSOC] >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `added_labels a c = added_labels a b ++ [k]` by
    metis_tac[peak_added_labels_append] >>
  qpat_x_assum `package_loop_step allowed binds a b`
    (strip_assume_tac o REWRITE_RULE [package_loop_step_def]) >>
  PURE_REWRITE_TAC [package_loop_step_def] >>
  qpat_assum `lowering_fragment_blocks a c = lowering_fragment_blocks a b ++ [_]`
    (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `added_labels a c = added_labels a b ++ [_]` (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `c.cs_next_label = b.cs_next_label` (PURE_ONCE_REWRITE_TAC o single) >>
  conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac >- (fs[MEM_APPEND, SUBSET_DEF] >> metis_tac[]) >>
  conj_tac >-
    (SIMP_TAC (srw_ss()) [MEM_APPEND] >> rpt strip_tac
     >- (first_x_assum drule_all >> simp[]) >>
     gvs[bb_succs_def]) >>
  gen_tac >>
  irule lowering_loop_regions_forward_tail >>
  qexistsl_tac [`<|bb_label := k; bb_instructions := []|>`,
                `fn with fn_blocks := lowering_fragment_blocks a b`] >>
  simp[bb_succs_def, fn_labels_def] >>
  qpat_assum `compile_state_ok c` (mp_tac o MATCH_MP
     (Q.INST [`a` |-> `a`, `b` |-> `c`] lowering_fragment_labels_distinct)) >>
  qpat_assum `lowering_fragment_blocks a c = lowering_fragment_blocks a b ++ [_]`
    (PURE_ONCE_REWRITE_TAC o single) >>
  SIMP_TAC (srw_ss()) [MAP_APPEND, ALL_DISTINCT_APPEND]
QED

Triviality package_loop_regions_weaken:
  lowering_loop_regions protected fn /\ exposed SUBSET protected ==> lowering_loop_regions exposed fn
Proof
  simp[lowering_loop_regions_def, lowering_loop_region_def] >>
  metis_tac[SUBSET_DEF, IN_DISJOINT]
QED

Theorem package_loop_step_fresh:
  compile_state_ok a /\ fresh_label s a = (k,mid) /\ package_loop_step (k INSERT allowed) binds mid b ==>
  package_loop_step allowed (binds DELETE k) a b
Proof
  strip_tac >>
  `peak_target_emit_step {} a mid /\ label_external mid k /\
   k IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future mid.cs_next_label` by
    metis_tac[cj 14 peak_target_emit_step_rules] >>
  `cs_extends a mid /\ a.cs_next_label <= mid.cs_next_label` by
    fs[peak_target_emit_step_def] >>
  qpat_x_assum `fresh_label s a = _` mp_tac >>
  simp[fresh_label_def] >> strip_tac >>
  `added_labels a mid = [] /\ emitted_blocks a mid = []` by
    (qpat_assum `a with cs_next_label := _ = mid` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     simp[added_labels_def, all_blocks_def, emitted_blocks_def, MAP_REVERSE, DROP_LENGTH_TOO_LONG]) >>
  fs[package_loop_step_def] >>
  `cs_extends a b` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= b.cs_next_label` by decide_tac >>
  drule_all package_loop_split_blocks >> simp[] >> strip_tac >>
  drule_all peak_added_labels_append >> simp[] >> strip_tac >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future mid.cs_next_label /\
   compiler_labels_future mid.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  simp[] >>
  conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  gen_tac >> irule package_loop_regions_weaken >>
  qexists_tac `COMPL (compiler_labels_future mid.cs_next_label)` >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem package_loop_step_emit:
  compile_state_ok a /\ emit_inst opc ops outs a = ((),b) /\
  DISJOINT allowed (bound_labels a) /\
  set (get_successors (mk_inst a.cs_next_id opc ops outs)) SUBSET allowed ==>
  package_loop_step allowed {} a b
Proof
  strip_tac >>
  drule_all compile_state_ok_emit_inst >> strip_tac >>
  qpat_assum `emit_inst opc ops outs a = _` (strip_assume_tac o MATCH_MP emit_inst_extends) >>
  `lowering_fragment_blocks a b = [<|bb_label := a.cs_current_bb; bb_instructions := b.cs_current_insts|>]` by
    simp[lowering_fragment_blocks_def, emitted_blocks_def] >>
  `bb_succs <|bb_label := a.cs_current_bb; bb_instructions := b.cs_current_insts|> =
    REVERSE (nub (get_successors (mk_inst a.cs_next_id opc ops outs)))` by
    (Cases_on `a.cs_current_insts` >> simp[bb_succs_def, LAST_CONS_cond]) >>
  `added_labels a b = []` by
    simp[added_labels_def, all_blocks_def, MAP_REVERSE, DROP_LENGTH_TOO_LONG] >>
  `cs_extends a b` by metis_tac[cs_appends_emit_helpers, cs_appends_def, SND] >>
  `a.cs_current_bb NOTIN allowed` by
    (fs[bound_labels_def, IN_DISJOINT] >> metis_tac[]) >>
  PURE_REWRITE_TAC [package_loop_step_def] >>
  qpat_assum `lowering_fragment_blocks a b = [_]` (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `bb_succs _ = _` (assume_tac o SIMP_RULE (srw_ss()) [ASSUME
    ``b.cs_current_insts = a.cs_current_insts ++ [mk_inst a.cs_next_id opc ops outs]``]) >>
  fs[SUBSET_DEF, MEM_nub, MEM_REVERSE] >>
  gen_tac >> irule lowering_loop_regions_singleton >>
  simp[MEM_nub, MEM_REVERSE] >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem package_loop_step_append_scoped:
  package_loop_step allowed binds a b /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  scoped_lowering_region_action targets m /\ DISJOINT targets (bound_labels b) /\
  DISJOINT targets (compiler_labels_future b.cs_next_label) /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts (SND (m b))) ==>
  package_loop_step (allowed UNION targets) (binds UNION targets) a (SND (m b))
Proof
  strip_tac >> match_mp_tac (Q.INST [`b` |-> `b`] package_loop_step_compose) >> simp[] >>
  irule scoped_body_package_loop_step >> fs[package_loop_step_def]
QED

Theorem package_loop_step_append_guarded:
  package_loop_step allowed binds a b /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  guarded_lowering_region_action m /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts (SND (m b))) ==>
  package_loop_step allowed binds a (SND (m b)) /\
  bb_succs <|bb_label := (SND (m b)).cs_current_bb;
             bb_instructions := (SND (m b)).cs_current_insts|> = []
Proof
  strip_tac >> conj_tac
  >- (mp_tac (Q.INST [`targets` |-> `{} : string -> bool`] package_loop_step_append_scoped) >>
      simp[guarded_scoped_action]) >>
  qpat_assum `guarded_lowering_region_action m`
    (mp_tac o Q.SPEC `b` o cj 2 o REWRITE_RULE [guarded_lowering_region_action_def]) >>
  fs[package_loop_step_def]
QED

Theorem package_loop_step_append_emit:
  package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  DISJOINT targets (bound_labels b) /\
  set (get_successors (mk_inst b.cs_next_id opc ops outs)) SUBSET targets ==>
  package_loop_step (allowed UNION targets) binds a (SND (emit_inst opc ops outs b))
Proof
  strip_tac >>
  `emit_inst opc ops outs b = ((),SND (emit_inst opc ops outs b))` by
    (Cases_on `emit_inst opc ops outs b` >> simp[oneTheory.one]) >>
  `package_loop_step targets {} b (SND (emit_inst opc ops outs b))` by
    (match_mp_tac (Q.INST [`opc` |-> `opc`, `ops` |-> `ops`, `outs` |-> `outs`] package_loop_step_emit) >>
     fs[package_loop_step_def]) >>
  mp_tac (Q.INST [`right_binds` |-> `{} : string -> bool`, `right` |-> `targets`,
     `left` |-> `allowed`, `left_binds` |-> `binds`, `c` |-> `SND (emit_inst opc ops outs b)`]
    package_loop_step_compose) >>
  simp[]
QED

Theorem package_loop_current_scope:
  package_loop_step allowed binds a b /\ label_external a k /\ k NOTIN binds ==>
  label_external b k
Proof
  strip_tac >>
  mp_tac (Q.INST [`later` |-> `{k}`] package_loop_step_scope) >>
  fs[label_external_def, IN_DISJOINT] >> metis_tac[]
QED

Theorem package_loop_step_add_block:
  package_loop_step allowed binds a b /\ label_external b k ==>
  package_loop_step allowed (k INSERT binds) a (SND (new_block k b)) /\
  bb_succs <|bb_label := (SND (new_block k b)).cs_current_bb;
             bb_instructions := (SND (new_block k b)).cs_current_insts|> = []
Proof
  strip_tac >> Cases_on `new_block k b` >>
  drule_all package_loop_step_new_block >> simp[] >>
  qpat_assum `new_block k b = _` (strip_assume_tac o MATCH_MP new_block_props) >>
  simp[bb_succs_def]
QED
