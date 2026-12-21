Theory loweringCopyLoopRegions
Ancestors
  loweringFirstRepeatFragments loweringFirstRepeatCompose
  compilerInstructionSuffix loweringShapeDefs runtimePeakMemoryCode loweringStateRelDefs
  context compileEnv emitHelper emitHelperProps fragExec venomInst venomState
  list rich_list pred_set arithmetic

Definition lowering_copy_region_action_def:
  lowering_copy_region_action m <=>
    !a. compile_state_ok a /\
        bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] ==>
      peak_emit_step {} a (SND (m a)) /\
      bb_succs <|bb_label := (SND (m a)).cs_current_bb;
                 bb_instructions := (SND (m a)).cs_current_insts|> = [] /\
      !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
        (fn with fn_blocks := lowering_fragment_blocks a (SND (m a)))
End

Theorem lowering_region_compose_allowed:
  peak_emit_step allowed a b /\ peak_emit_step allowed b c /\
  DISJOINT allowed (set (MAP (\bb. bb.bb_label) b.cs_blocks)) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  peak_emit_step allowed a c /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >> conj_tac
  >- (pure_rewrite_tac[peak_emit_step_def] >>
      `cs_extends a b /\ cs_extends b c /\ a.cs_next_label <= b.cs_next_label /\
        b.cs_next_label <= c.cs_next_label /\ compile_state_ok c` by fs[peak_emit_step_def] >>
      drule_all added_insts_append >> disch_then SUBST1_TAC >>
      drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
      simp[EVERY_APPEND] >> imp_res_tac compiler_labels_future_antimono >>
      fs[peak_emit_step_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]) >>
  irule lowering_open_regions_compose_scoped >> qexists_tac `b` >> simp[]
QED

Theorem lowering_copy_region_compose:
  peak_emit_step {} a b /\ peak_emit_step {} b c /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  peak_emit_step {} a c /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`] lowering_region_compose_allowed) >> simp[]
QED

Theorem lowering_copy_region_action_bind:
  lowering_copy_region_action m /\ (!x. lowering_copy_region_action (f x)) ==>
  lowering_copy_region_action (comp_bind m f)
Proof
  PURE_REWRITE_TAC [lowering_copy_region_action_def, comp_bind_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `m a` >> rename1 `m a = (x,b)` >>
  qabbrev_tac `c = SND (f x b)` >>
  `peak_emit_step {} a b /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a b)` by metis_tac[pairTheory.SND] >>
  `compile_state_ok b` by fs[peak_emit_step_def] >>
  `peak_emit_step {} b c /\
    bb_succs <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|> = [] /\
    !fn. lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks b c)` by
    metis_tac[markerTheory.Abbrev_def] >>
  `!fn. peak_emit_step {} a c /\ lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a c)` by
    (gen_tac >> irule lowering_copy_region_compose >> simp[] >> qexists_tac `b` >> simp[]) >>
  fs[] >> metis_tac[]
QED

Theorem lowering_copy_region_action_ignore_bind:
  lowering_copy_region_action m /\ lowering_copy_region_action n ==>
  lowering_copy_region_action (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, lowering_copy_region_action_bind]
QED

Theorem lowering_copy_region_action_return[simp]:
  lowering_copy_region_action (comp_return x)
Proof
  rw[lowering_copy_region_action_def, comp_return_def] >>
  `cs_extends a a /\ peak_emit_step {} a a` by
    simp[peak_emit_step_def, added_insts_def, added_labels_def, GSYM MAP_DROP, cs_extends_refl] >>
  simp[] >> irule lowering_open_regions_no_new_block >> simp[]
QED

Triviality copy_region_ordinary_emit:
  compile_state_ok a /\ get_successors (mk_inst id opc ops outs) = [] /\
  b.cs_next_label = a.cs_next_label /\ b.cs_blocks = a.cs_blocks /\
  b.cs_current_bb = a.cs_current_bb /\
  b.cs_current_insts = a.cs_current_insts ++ [mk_inst id opc ops outs] ==>
  peak_emit_step {} a b /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a b)
Proof
  strip_tac >>
  `cs_extends a b` by (irule cs_extends_same_block >> simp[]) >>
  `added_labels a b = []` by
    simp[added_labels_def, all_blocks_def, MAP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `added_insts a b = [mk_inst id opc ops outs]` by
    simp[added_insts_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND,
         APPEND_ASSOC, DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = []` by
    (Cases_on `a.cs_current_insts` >>
     gvs[bb_succs_def, LAST_APPEND, LAST_CONS_cond, nub_def]) >>
  simp[peak_emit_step_def] >>
  conj_tac >- fs[compile_state_ok_def, bound_labels_def] >>
  gen_tac >> irule lowering_open_regions_no_new_block >> simp[]
QED

Theorem lowering_copy_region_action_emit:
  get_successors (mk_inst 0 opc ops []) = [] ==>
  lowering_copy_region_action (emit_op opc ops) /\
  lowering_copy_region_action (emit_void opc ops)
Proof
  strip_tac >>
  `!id outs. get_successors (mk_inst id opc ops outs) = []` by
    (qpat_x_assum `get_successors _ = []` mp_tac >> simp[get_successors_def, mk_inst_def]) >>
  PURE_REWRITE_TAC [lowering_copy_region_action_def] >>
  conj_tac >> gen_tac >> strip_tac >>
  irule copy_region_ordinary_emit >>
  simp[emit_op_def, emit_void_def, emit_inst_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def, fresh_id_def, fresh_var_def] >>
  metis_tac[]
QED

Theorem lowering_copy_region_action_scalar_emit[simp]:
  MEM opc [ADD;MUL;MLOAD;MSTORE;MCOPY;SHR;GT;LT;NOT;AND;ISZERO;ASSERT;SSTORE;TSTORE] ==>
  lowering_copy_region_action (emit_op opc ops) /\
  lowering_copy_region_action (emit_void opc ops)
Proof
  strip_tac >>
  irule lowering_copy_region_action_emit >>
  gvs[get_successors_def, mk_inst_def, is_terminator_def]
QED

Theorem lowering_copy_region_action_invalid[simp]:
  lowering_copy_region_action (emit_void INVALID [])
Proof
  mp_tac (Q.INST [`opc` |-> `INVALID`, `ops` |-> `[] : operand list`]
    lowering_copy_region_action_emit) >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED

Theorem lowering_copy_region_action_emit_inst:
  get_successors (mk_inst 0 opc ops []) = [] ==>
  lowering_copy_region_action (emit_inst opc ops outs)
Proof
  strip_tac >>
  `!id. get_successors (mk_inst id opc ops outs) = []` by
    (qpat_x_assum `get_successors _ = []` mp_tac >> simp[get_successors_def, mk_inst_def]) >>
  PURE_REWRITE_TAC [lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  irule copy_region_ordinary_emit >>
  simp[emit_inst_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def, fresh_id_def] >> metis_tac[]
QED

Theorem lowering_copy_region_action_unchanged:
  (!a. (SND (m a)).cs_next_label = a.cs_next_label /\
       (SND (m a)).cs_blocks = a.cs_blocks /\
       (SND (m a)).cs_current_bb = a.cs_current_bb /\
       (SND (m a)).cs_current_insts = a.cs_current_insts) ==>
  lowering_copy_region_action m
Proof
  PURE_REWRITE_TAC [lowering_copy_region_action_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `a` strip_assume_tac) >>
  qabbrev_tac `b = SND (m a)` >> fs[] >>
  `cs_extends a b` by (irule cs_extends_same_block >> simp[]) >>
  `peak_emit_step {} a b` by
    fs[peak_emit_step_def, compile_state_ok_def, bound_labels_def,
       all_blocks_def, added_labels_def, state_insts_def, added_insts_def,
       GSYM MAP_DROP, DROP_LENGTH_TOO_LONG] >>
  simp[] >> irule lowering_open_regions_no_new_block >> simp[]
QED

Theorem lowering_copy_region_action_fresh_var[simp]:
  lowering_copy_region_action fresh_var
Proof
  irule lowering_copy_region_action_unchanged >> simp[fresh_var_def]
QED

Theorem alloc_buffer_region_action[simp]:
  lowering_copy_region_action (compile_alloc_buffer nbytes)
Proof
  simp[compile_alloc_buffer_def] >>
  irule lowering_copy_region_action_bind >> simp[] >>
  mp_tac (Q.INST [`opc` |-> `ALLOCA`, `ops` |-> `[Lit (n2w nbytes)]`]
    lowering_copy_region_action_emit) >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED
