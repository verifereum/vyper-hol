Theory boolChainFirstRepeat
Ancestors
  guardedLoweringRegions externalEntryShape exprShapedFirstRepeat shapedLoweringRegions loweringBranchFragments loweringForwardRegions
  loweringFirstRepeatFragments loweringFirstRepeatCompose loweringCopyLoopRegions
  runtimePeakMemoryCode exprLowering compileEnv emitHelper emitHelperProps fragExec
  loweringShapeDefs loweringStateRelDefs asmSplice context
  venomInst venomState unitShapeDefs list rich_list pair pred_set arithmetic

Triviality bool_chain_cons_emission:
  compile_bool_chain_ops cfn ce is_and result exit_label (e::e'::es) a = ((),z) ==>
  ?cond_op scope next_label short_label reserve head short_start assigned short_end next_start.
    lower_value cfn ce (BaseT BoolT) e a = (cond_op,scope) /\
    next_label = (if is_and then fresh_label_output "and_next" scope.cs_next_label
                 else fresh_label_output "or_next" (scope.cs_next_label + 1)) /\
    short_label = (if is_and then fresh_label_output "and_false" (scope.cs_next_label + 1)
                  else fresh_label_output "or_true" scope.cs_next_label) /\
    reserve = scope with cs_next_label := scope.cs_next_label + 2 /\
    emit_inst JNZ [cond_op; Label (if is_and then next_label else short_label);
                           Label (if is_and then short_label else next_label)] [] reserve = ((),head) /\
    SND (new_block short_label head) = short_start /\
    emit_inst ASSIGN [Lit (if is_and then 0w else 1w)] [result] short_start = ((),assigned) /\
    emit_inst JMP [Label exit_label] [] assigned = ((),short_end) /\
    SND (new_block next_label short_end) = next_start /\
    compile_bool_chain_ops cfn ce is_and result exit_label (e'::es) next_start = ((),z)
Proof
  PURE_ONCE_REWRITE_TAC [compile_bool_chain_ops_def] >>
  Cases_on `is_and` >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_label_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  (fn (asl,w) =>
    MAP_EVERY (fn v => Cases_on `^v`)
      (filter (fn v => type_of v = oneSyntax.one_ty) (free_varsl (w::asl))) (asl,w)) >>
  gvs[] >> metis_tac[pairTheory.SND]
QED

Triviality bool_chain_single_emission:
  compile_bool_chain_ops cfn ce is_and result exit_label [e] a = ((),z) ==>
  ?opnd scope assigned.
    lower_value cfn ce (BaseT BoolT) e a = (opnd,scope) /\
    emit_inst ASSIGN [opnd] [result] scope = ((),assigned) /\
    emit_inst JMP [Label exit_label] [] assigned = ((),z)
Proof
  simp[compile_bool_chain_ops_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> metis_tac[oneTheory.one]
QED

Triviality bool_chain_eval_assign:
  shaped_lowering_region_action (cfn ce (BaseT BoolT) e) ==>
  shaped_lowering_region_action (comp_bind (lower_value cfn ce (BaseT BoolT) e)
    (\opnd. emit_inst ASSIGN [opnd] [result]))
Proof
  strip_tac >> irule shaped_lowering_region_action_bind >> simp[lower_value_shaped_region_action] >>
  gen_tac >> irule lowering_copy_region_action_shaped >> irule lowering_copy_region_action_emit_inst >>
  simp[get_successors_def, is_terminator_def, mk_inst_def]
QED

Triviality bool_chain_preserve_exit:
  cs_extends a b /\ a.cs_next_label <= b.cs_next_label /\ label_external a exit_label /\
  EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a b) ==>
  label_external b exit_label
Proof
  strip_tac >> drule lowering_bound_labels_append >> strip_tac >>
  `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  fs[label_external_def, EVERY_MEM, SUBSET_DEF] >> metis_tac[]
QED

Triviality bool_chain_allow_exit:
  peak_emit_step {} a b ==> peak_emit_step {exit_label} a b
Proof
  simp[peak_emit_step_def, EVERY_MEM] >> metis_tac[]
QED

Triviality bool_chain_compose_exit:
  peak_emit_step {exit_label} a b /\ peak_emit_step {exit_label} b c /\
  label_external a exit_label /\ label_external b exit_label /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a b) /\
  lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks b c) ==>
  peak_emit_step {exit_label} a c /\
  lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a c)
Proof
  strip_tac >>
  `COMPL (compiler_labels_future a.cs_next_label) UNION {exit_label} =
   COMPL (compiler_labels_future a.cs_next_label) /\
   COMPL (compiler_labels_future b.cs_next_label) UNION {exit_label} =
   COMPL (compiler_labels_future b.cs_next_label)` by
    (fs[label_external_def, EXTENSION] >> metis_tac[]) >>
  `DISJOINT {exit_label} (set (MAP (\bb. bb.bb_label) b.cs_blocks))` by
    fs[label_external_def, bound_labels_def] >>
  mp_tac (Q.INST [`allowed` |-> `{exit_label}`] lowering_region_compose_allowed) >> simp[]
QED

Triviality bool_chain_short_path_forward:
  ALL_DISTINCT [head.bb_label;short.bb_label;next.bb_label] /\
  set (bb_succs head) = {short.bb_label;next.bb_label} /\
  bb_succs short = [exit_label] /\ bb_succs next = [] /\
  ~MEM exit_label [head.bb_label;short.bb_label;next.bb_label] ==>
  lowering_loop_regions protected (fn with fn_blocks := [head;short;next])
Proof
  strip_tac >> irule lowering_loop_regions_forward_edges >>
  simp[fn_labels_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `pre` >> fs[DISJOINT_ALT, EXTENSION] >>
  rename1 `[short;next] = rest ++ [bb] ++ post` >>
  Cases_on `rest` >> gvs[DISJOINT_ALT] >>
  rename1 `[next] = rest ++ [bb] ++ post` >>
  Cases_on `rest` >> gvs[DISJOINT_ALT]
QED

Triviality bool_chain_cons_short_path_scope:
  compile_state_ok scope /\ label_external scope exit_label /\
  next_label = (if is_and then fresh_label_output "and_next" scope.cs_next_label
               else fresh_label_output "or_next" (scope.cs_next_label + 1)) /\
  short_label = (if is_and then fresh_label_output "and_false" (scope.cs_next_label + 1)
                else fresh_label_output "or_true" scope.cs_next_label) /\
  reserve = scope with cs_next_label := scope.cs_next_label + 2 /\
  emit_inst JNZ [cond_op; Label (if is_and then next_label else short_label);
                         Label (if is_and then short_label else next_label)] [] reserve = ((),head) /\
  SND (new_block short_label head) = short_start /\
  emit_inst ASSIGN [Lit (if is_and then 0w else 1w)] [result] short_start = ((),assigned) /\
  emit_inst JMP [Label exit_label] [] assigned = ((),short_end) /\
  SND (new_block next_label short_end) = next_start ==>
  cs_extends scope next_start /\ compile_state_ok next_start /\ next_start.cs_current_insts = [] /\
  next_start.cs_next_label = scope.cs_next_label + 2 /\
  added_labels scope next_start = [short_label;next_label] /\
  label_external next_start exit_label /\
  (EVERY inst_shape_ok (state_insts next_start) ==>
    peak_emit_step {exit_label} scope next_start /\
    !fn protected. lowering_loop_regions protected
      (fn with fn_blocks := lowering_fragment_blocks scope next_start))
Proof
  strip_tac >>
  qpat_x_assum `reserve = scope with cs_next_label := _` SUBST_ALL_TAC >>
  `next_label <> short_label /\
   !l. (l = next_label \/ l = short_label) ==> l IN compiler_labels_future scope.cs_next_label /\
       l NOTIN compiler_labels_future (scope.cs_next_label + 2)` by
    (Cases_on `is_and` >> fs[fresh_label_output_in_future] >>
     rpt strip_tac >> gvs[fresh_label_output_in_future] >> drule fresh_label_output_inj >> simp[]) >>
  `!l. (l = next_label \/ l = short_label) ==> l NOTIN bound_labels scope /\ l <> exit_label` by
    (fs[compile_state_ok_def, label_external_def, IN_DISJOINT] >> metis_tac[]) >>
  `compiler_labels_future (scope.cs_next_label + 2) SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  qpat_assum `emit_inst JNZ _ _ _ = _` (strip_assume_tac o MATCH_MP emit_inst_extends) >>
  qpat_assum `emit_inst ASSIGN _ _ _ = _` (strip_assume_tac o MATCH_MP emit_inst_extends) >>
  qpat_assum `emit_inst JMP _ _ _ = _` (strip_assume_tac o MATCH_MP emit_inst_extends) >>
  `?old_short. new_block short_label head = (old_short,short_start)` by metis_tac[pairTheory.PAIR] >>
  `?old_next. new_block next_label short_end = (old_next,next_start)` by metis_tac[pairTheory.PAIR] >>
  qpat_assum `new_block short_label head = _` (strip_assume_tac o MATCH_MP new_block_props) >>
  qpat_assum `new_block next_label short_end = _` (strip_assume_tac o MATCH_MP new_block_props) >>
  qabbrev_tac `taken = if is_and then next_label else short_label` >>
  qabbrev_tac `skipped = if is_and then short_label else next_label` >>
  qabbrev_tac `branch_inst = mk_inst scope.cs_next_id JNZ [cond_op;Label taken;Label skipped] []` >>
  qabbrev_tac `assign_inst = mk_inst (scope.cs_next_id + 1) ASSIGN [Lit (if is_and then 0w else 1w)] [result]` >>
  qabbrev_tac `jump_inst = mk_inst (scope.cs_next_id + 2) JMP [Label exit_label] []` >>
  qabbrev_tac `head_bb = <|bb_label := scope.cs_current_bb;
                          bb_instructions := scope.cs_current_insts ++ [branch_inst]|>` >>
  qabbrev_tac `short_bb = <|bb_label := short_label;bb_instructions := [assign_inst;jump_inst]|>` >>
  qabbrev_tac `next_bb = <|bb_label := next_label;bb_instructions := []|>` >>
  `next_start.cs_blocks = short_bb::head_bb::scope.cs_blocks /\
   next_start.cs_next_label = scope.cs_next_label + 2 /\ next_start.cs_current_bb = next_label` by
    simp[Abbr `head_bb`, Abbr `short_bb`, Abbr `branch_inst`, Abbr `assign_inst`, Abbr `jump_inst`, ADD_ASSOC] >>
  `cs_extends scope next_start` by
    simp[cs_extends_def, Abbr `head_bb`] >>
  `compile_state_ok next_start /\ label_external next_start exit_label` by
    (Cases_on `is_and` >>
     gvs[compile_state_ok_def, bound_labels_def, label_external_def, DISJOINT_ALT, SUBSET_DEF,
         Abbr `head_bb`, Abbr `short_bb`] >> metis_tac[]) >>
  `lowering_fragment_blocks scope next_start = [head_bb;short_bb;next_bb]` by
    simp[lowering_fragment_blocks_def, emitted_blocks_def, Abbr `next_bb`] >>
  `added_labels scope next_start = [short_label;next_label]` by
    (drule lowering_fragment_labels >>
     simp[Abbr `head_bb`, Abbr `short_bb`, Abbr `next_bb`]) >>
  `state_insts next_start = state_insts scope ++ [branch_inst;assign_inst;jump_inst]` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND,
         Abbr `head_bb`, Abbr `short_bb`, APPEND_ASSOC] >>
  `added_insts scope next_start = [branch_inst;assign_inst;jump_inst]` by
    simp[added_insts_def, DROP_LENGTH_APPEND] >>
  rpt conj_tac >> simp[] >> strip_tac >>
  `inst_shape_ok branch_inst` by
    fs[EVERY_APPEND] >>
  `get_label cond_op = NONE` by
    (Cases_on `cond_op` >> fs[Abbr `branch_inst`, inst_shape_ok_def, label_positions_ok_def,
       mk_inst_def, get_label_def, stackPlanTypesTheory.is_label_operand_def]) >>
  `taken <> skipped /\ {taken;skipped} = {short_label;next_label}` by
    (Cases_on `is_and` >> simp[Abbr `taken`, Abbr `skipped`, INSERT_COMM]) >>
  conj_tac
  >- (simp[peak_emit_step_def, Abbr `branch_inst`, Abbr `assign_inst`, Abbr `jump_inst`,
           mk_inst_def, get_successors_def, get_label_def, is_terminator_def] >>
      rpt conj_tac >> metis_tac[Abbr `taken`, Abbr `skipped`]) >>
  rpt gen_tac >> match_mp_tac (Q.INST [`exit_label` |-> `exit_label`] bool_chain_short_path_forward) >>
  `scope.cs_current_bb IN bound_labels scope` by simp[bound_labels_def] >>
  `exit_label <> scope.cs_current_bb /\ exit_label <> short_label /\ exit_label <> next_label /\
   scope.cs_current_bb <> short_label /\ scope.cs_current_bb <> next_label` by
    metis_tac[label_external_def] >>
  conj_tac >- (simp[Abbr `head_bb`, Abbr `short_bb`, Abbr `next_bb`] >> metis_tac[]) >>
  conj_tac
  >- (Cases_on `scope.cs_current_insts` >>
      simp[Abbr `head_bb`, Abbr `branch_inst`, Abbr `short_bb`, Abbr `next_bb`, bb_succs_def,
           mk_inst_def, LAST_APPEND_NOT_NIL, LAST_CONS_cond, get_successors_def, get_label_def,
           is_terminator_def, nub_def, EXTENSION] >>
      Cases_on `is_and` >> gvs[Abbr `taken`, Abbr `skipped`] >> metis_tac[]) >>
  conj_tac
  >- simp[Abbr `short_bb`, Abbr `jump_inst`, bb_succs_def, mk_inst_def, get_successors_def,
          get_label_def, is_terminator_def, nub_def] >>
  simp[Abbr `head_bb`, Abbr `short_bb`, Abbr `next_bb`, bb_succs_def] >> metis_tac[]
QED

Theorem bool_chain_ops_scoped_regions:
  !es a z. compile_bool_chain_ops cfn ce is_and result exit_label es a = ((),z) /\
    compile_state_ok a /\ label_external a exit_label /\
    bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
    (!e. MEM e es ==> shaped_lowering_region_action (cfn ce (BaseT BoolT) e)) ==>
    cs_extends a z /\ compile_state_ok z /\ label_external z exit_label /\
    a.cs_next_label <= z.cs_next_label /\
    EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a z) /\
    (EVERY inst_shape_ok (state_insts z) ==>
      peak_emit_step {exit_label} a z /\
      !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
        (fn with fn_blocks := lowering_fragment_blocks a z))
Proof
  Induct >-
    (simp[compile_bool_chain_ops_def, comp_return_def] >> rpt strip_tac >> gvs[] >>
     simp[added_labels_def, GSYM MAP_DROP] >>
     mp_tac (Q.SPEC `a` (REWRITE_RULE [lowering_copy_region_action_def, comp_return_def]
       lowering_copy_region_action_return)) >> simp[cs_extends_refl, bool_chain_allow_exit]) >>
  gen_tac >> Cases_on `es` >> rpt gen_tac >> strip_tac
  >- (drule bool_chain_single_emission >> strip_tac >>
      `shaped_lowering_region_action (comp_bind (lower_value cfn ce (BaseT BoolT) h)
        (\opnd. emit_inst ASSIGN [opnd] [result]))` by
        (irule bool_chain_eval_assign >> fs[]) >>
      pop_assum (mp_tac o Q.SPEC `a` o REWRITE_RULE [shaped_lowering_region_action_def]) >>
      simp[comp_bind_def] >> strip_tac >>
      `label_external assigned exit_label` by metis_tac[bool_chain_preserve_exit] >>
      `compile_state_ok z /\ bound_labels z = bound_labels assigned /\
       z.cs_next_label = assigned.cs_next_label` by metis_tac[compile_state_ok_emit_inst] >>
      `cs_extends assigned z` by metis_tac[emit_inst_extends, cs_appends_emit_helpers, cs_appends_def] >>
      `cs_extends a z /\ label_external z exit_label` by metis_tac[cs_extends_trans, label_external_def] >>
      `added_labels a z = added_labels a assigned` by
        (drule emit_inst_extends >> simp[added_labels_def, all_blocks_def]) >>
      simp[] >> strip_tac >>
      `EVERY inst_shape_ok (state_insts assigned)` by
        (qpat_assum `cs_extends assigned z` (strip_assume_tac o MATCH_MP state_insts_cs_extends) >> gvs[]) >>
      `peak_emit_step {} a assigned /\
       !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
         (fn with fn_blocks := lowering_fragment_blocks a assigned)` by metis_tac[] >>
      `peak_emit_step {exit_label} a z` by metis_tac[bool_chain_allow_exit, lowering_branch_jump_peak, IN_SING] >>
      simp[] >> gen_tac >>
      `~MEM exit_label (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a assigned))` by
        (simp[MEM_MAP] >> metis_tac[label_external_def, lowering_fragment_bound_label]) >>
      mp_tac (Q.INST [`dest` |-> `exit_label`,`b` |-> `assigned`,`c` |-> `z`,
        `exposed` |-> `COMPL (compiler_labels_future a.cs_next_label)`]
        lowering_forward_jump_region) >> simp[]) >>
  drule bool_chain_cons_emission >> strip_tac >>
  `shaped_lowering_region_action (lower_value cfn ce (BaseT BoolT) h)` by
    (irule lower_value_shaped_region_action >> fs[]) >>
  pop_assum (mp_tac o Q.SPEC `a` o REWRITE_RULE [shaped_lowering_region_action_def]) >>
  simp[] >> strip_tac >>
  `label_external scope exit_label` by metis_tac[bool_chain_preserve_exit] >>
  drule_all bool_chain_cons_short_path_scope >> strip_tac >>
  `bb_succs <|bb_label := next_start.cs_current_bb; bb_instructions := next_start.cs_current_insts|> = []` by
    simp[bb_succs_def] >>
  qpat_x_assum `!a z. compile_bool_chain_ops _ _ _ _ _ _ a = _ /\ _ ==> _`
    (qspecl_then [`next_start`,`z`] mp_tac) >>
  impl_tac >- (simp[] >> fs[] >> metis_tac[]) >> strip_tac >>
  `cs_extends a z /\ cs_extends scope z` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= z.cs_next_label` by decide_tac >>
  `compiler_labels_future next_start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label /\
   compiler_labels_future scope.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `added_labels a z = added_labels a scope ++ [short_label;next_label] ++ added_labels next_start z` by
    (`added_labels a z = added_labels a scope ++ added_labels scope z` by simp[peak_added_labels_append] >>
     `added_labels scope z = added_labels scope next_start ++ added_labels next_start z` by
       simp[peak_added_labels_append] >> simp[]) >>
  `EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a z)` by
    (simp[EVERY_APPEND] >> Cases_on `is_and` >>
     fs[EVERY_MEM, SUBSET_DEF, fresh_label_output_in_future] >> metis_tac[]) >>
  simp[] >> strip_tac >>
  `EVERY inst_shape_ok (state_insts scope) /\ EVERY inst_shape_ok (state_insts next_start)` by
    (qpat_assum `cs_extends scope z` (strip_assume_tac o MATCH_MP state_insts_cs_extends) >>
     qpat_assum `cs_extends next_start z` (strip_assume_tac o MATCH_MP state_insts_cs_extends) >>
     metis_tac[EVERY_APPEND]) >>
  `!fn. peak_emit_step {exit_label} scope z /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks scope z)` by
    (gen_tac >> irule bool_chain_compose_exit >> simp[] >>
     qexists_tac `next_start` >> simp[] >> metis_tac[]) >>
  `!fn. peak_emit_step {exit_label} a z /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a z)` by
    (gen_tac >> irule bool_chain_compose_exit >> simp[] >>
     qexists_tac `scope` >> simp[] >> metis_tac[bool_chain_allow_exit]) >>
  metis_tac[]
QED

Theorem bool_chain_dispatch_shaped_region_action:
  (!e. MEM e (bool_chain_operands is_and (n - 1) (HD args)) ==>
       shaped_lowering_region_action (cfn ce (BaseT BoolT) e)) ==>
  shaped_lowering_region_action (compile_builtin_dispatch_body cfn ce rt ty (BoolChain is_and n) args)
Proof
  strip_tac >> rewrite_tac[shaped_lowering_region_action_def] >> gen_tac >> strip_tac >>
  qabbrev_tac `result = STRING #"%" (toString a.cs_next_var)` >>
  qabbrev_tac `exit_label = fresh_label_output "bool_exit" a.cs_next_label` >>
  qabbrev_tac `reserved = a with <|cs_next_var := a.cs_next_var + 1;cs_next_label := a.cs_next_label + 1|>` >>
  qabbrev_tac `es = bool_chain_operands is_and (n - 1) (HD args)` >>
  `SND (compile_builtin_dispatch_body cfn ce rt ty (BoolChain is_and n) args a) =
   SND (new_block exit_label (SND (compile_bool_chain_ops cfn ce is_and result exit_label es reserved)))` by
    (PURE_ONCE_REWRITE_TAC [compile_builtin_dispatch_body_def] >>
     simp[LET_THM, pairTheory.UNCURRY_DEF, fresh_var_def, fresh_label_def,
          Abbr `exit_label`, Abbr `reserved`, Abbr `result`, Abbr `es`] >>
     rpt (pairarg_tac >> simp[])) >>
  pop_assum SUBST1_TAC >>
  Cases_on `compile_bool_chain_ops cfn ce is_and result exit_label es reserved` >>
  rename1 `compile_bool_chain_ops cfn ce is_and result exit_label es reserved = (u,closed)` >>
  Cases_on `u` >> simp[] >>
  Cases_on `new_block exit_label closed` >> rename1 `new_block exit_label closed = (old,z)` >> simp[] >>
  `cs_extends a reserved /\ bound_labels reserved = bound_labels a /\
   reserved.cs_next_label = a.cs_next_label + 1 /\ reserved.cs_current_bb = a.cs_current_bb /\
   reserved.cs_current_insts = a.cs_current_insts /\ reserved.cs_blocks = a.cs_blocks` by
    (simp[Abbr `reserved`, bound_labels_def] >> irule cs_extends_same_block >> simp[]) >>
  `compiler_labels_future reserved.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `exit_label IN compiler_labels_future a.cs_next_label /\ exit_label NOTIN compiler_labels_future reserved.cs_next_label` by
    simp[Abbr `exit_label`, fresh_label_output_in_future] >>
  `compile_state_ok reserved /\ label_external reserved exit_label` by
    (fs[compile_state_ok_def, label_external_def, IN_DISJOINT, SUBSET_DEF] >> metis_tac[]) >>
  `bb_succs <|bb_label := reserved.cs_current_bb; bb_instructions := reserved.cs_current_insts|> = []` by simp[] >>
  `cs_extends reserved closed /\ compile_state_ok closed /\ label_external closed exit_label /\
    reserved.cs_next_label <= closed.cs_next_label /\
    EVERY (\lbl. lbl IN compiler_labels_future reserved.cs_next_label) (added_labels reserved closed) /\
    (EVERY inst_shape_ok (state_insts closed) ==>
      peak_emit_step {exit_label} reserved closed /\
      !fn. lowering_loop_regions (COMPL (compiler_labels_future reserved.cs_next_label))
        (fn with fn_blocks := lowering_fragment_blocks reserved closed))` by
    (irule (Q.INST_TYPE [`:'a` |-> `:expr`] bool_chain_ops_scoped_regions) >> simp[] >>
     qexistsl_tac [`ce`,`cfn`,`es`,`is_and`,`result`] >> simp[Abbr `es`]) >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  qpat_assum `new_block exit_label closed = _` (strip_assume_tac o MATCH_MP new_block_props) >>
  `cs_extends closed z` by metis_tac[cs_extends_new_block] >>
  `cs_extends a z /\ cs_extends reserved z` by metis_tac[cs_extends_trans] >>
  `state_insts z = state_insts closed /\ state_insts reserved = state_insts a` by
    simp[state_insts_def, all_blocks_def, FLAT_APPEND, MAP_APPEND] >>
  `added_insts a z = added_insts reserved closed` by simp[added_insts_def] >>
  `added_labels a z = added_labels reserved closed ++ [exit_label]` by
    (`all_blocks z = all_blocks closed ++ [<|bb_label := exit_label;bb_instructions := []|>] /\
      all_blocks reserved = all_blocks a` by simp[all_blocks_def, MAP_APPEND] >>
     `LENGTH (all_blocks a) <= LENGTH (all_blocks closed)` by
       (qpat_assum `cs_extends reserved closed` (strip_assume_tac o REWRITE_RULE [cs_extends_def]) >>
        simp[all_blocks_def]) >>
     simp[added_labels_def, DROP_APPEND1, MAP_APPEND]) >>
  `a.cs_next_label <= z.cs_next_label /\
   EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a z)` by
    (simp[EVERY_APPEND] >> fs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  simp[bb_succs_def] >> strip_tac >>
  `peak_emit_step {exit_label} reserved closed` by metis_tac[] >>
  conj_tac
  >- (fs[peak_emit_step_def, EVERY_MEM, IN_DIFF, MEM_APPEND, SUBSET_DEF, label_external_def] >>
      `exit_label IN compiler_labels_future a.cs_next_label` by simp[Abbr `exit_label`, fresh_label_output_in_future] >>
      metis_tac[]) >>
  gen_tac >>
  `lowering_fragment_blocks a z = lowering_fragment_blocks reserved z` by
    simp[lowering_fragment_blocks_def, emitted_blocks_def] >>
  simp[] >> irule lowering_loop_regions_exposed_subset >>
  qexists_tac `COMPL (compiler_labels_future reserved.cs_next_label)` >>
  conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
  irule lowering_regions_seal_open_block >> metis_tac[]
QED

Triviality bool_chain_head_shape_eq:
  (!st. EVERY inst_shape_ok (state_insts (SND (f ce (BaseT BoolT) e st))) ==>
    g ce (BaseT BoolT) e st = f ce (BaseT BoolT) e st) /\
  lower_value f ce (BaseT BoolT) e a = (opnd,m) /\
  cs_extends m z /\ EVERY inst_shape_ok (state_insts z) ==>
  lower_value g ce (BaseT BoolT) e a = (opnd,m)
Proof
  strip_tac >> Cases_on `f ce (BaseT BoolT) e a` >>
  rename1 `f ce (BaseT BoolT) e a = (vv,mid)` >>
  `unwrap_value ce vv mid = (opnd,m)` by fs[lower_value_def, comp_bind_def] >>
  `cs_extends mid m` by metis_tac[unwrap_value_labels, pairTheory.SND] >>
  `cs_extends mid z` by metis_tac[cs_extends_trans] >>
  `EVERY inst_shape_ok (state_insts mid)` by
    (drule state_insts_cs_extends >> strip_tac >> gvs[]) >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[lower_value_def, comp_bind_def]
QED

Triviality bool_chain_ops_shape_eq:
  (!ce ty e st. cs_extends st (SND (f ce ty e st)) /\
    EVERY (isPREFIX "@") (added_labels st (SND (f ce ty e st)))) ==>
  !es a.
    (!e st. MEM e es /\
      EVERY inst_shape_ok (state_insts (SND (f ce (BaseT BoolT) e st))) ==>
      g ce (BaseT BoolT) e st = f ce (BaseT BoolT) e st) /\
    EVERY inst_shape_ok
      (state_insts (SND (compile_bool_chain_ops f ce is_and result exit_label es a))) ==>
    compile_bool_chain_ops g ce is_and result exit_label es a =
    compile_bool_chain_ops f ce is_and result exit_label es a
Proof
  strip_tac >> Induct >> simp[compile_bool_chain_ops_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `compile_bool_chain_ops f ce is_and result exit_label (h::es) a` >>
  Cases_on `q` >> fs[] >>
  rename1 `compile_bool_chain_ops f ce is_and result exit_label (h::es) a = ((),z)` >>
  Cases_on `es`
  >- (drule bool_chain_single_emission >> strip_tac >>
      `cs_extends scope z` by metis_tac[cs_extends_emit_inst, cs_extends_trans] >>
      `lower_value g ce (BaseT BoolT) h a = (opnd,scope)` by
        (irule bool_chain_head_shape_eq >> simp[] >> conj_tac
         >- (qexists_tac `f` >> fs[DISJ_IMP_THM]) >> qexists_tac `z` >> simp[]) >>
      simp[compile_bool_chain_ops_def, comp_bind_def, comp_ignore_bind_def]) >>
  drule bool_chain_cons_emission >> strip_tac >>
  `cs_extends reserve head /\ cs_extends head short_start /\
   cs_extends short_start assigned /\ cs_extends assigned short_end /\
   cs_extends short_end next_start` by
    metis_tac[cs_extends_emit_inst, cs_extends_new_block, pairTheory.PAIR] >>
  `cs_extends scope reserve` by (irule cs_extends_same_block >> simp[]) >>
  `cs_extends scope next_start` by metis_tac[cs_extends_trans] >>
  `cs_extends next_start z` by
    (mp_tac (Q.SPEC `h'::t` (Q.INST [`cenv` |-> `ce`, `exit_lbl` |-> `exit_label`]
       compile_bool_chain_ops_labels)) >>
     impl_tac >- simp[lower_value_labels] >>
     disch_then (qspec_then `next_start` mp_tac) >> simp[]) >>
  `cs_extends scope z /\ EVERY inst_shape_ok (state_insts next_start)` by
    (qpat_assum `cs_extends next_start z` (strip_assume_tac o MATCH_MP state_insts_cs_extends) >>
     gvs[] >> metis_tac[cs_extends_trans]) >>
  `lower_value g ce (BaseT BoolT) h a = (cond_op,scope)` by
    (irule bool_chain_head_shape_eq >> simp[] >> conj_tac
     >- (qexists_tac `f` >> fs[DISJ_IMP_THM]) >> qexists_tac `z` >> simp[]) >>
  `compile_bool_chain_ops g ce is_and result exit_label (h'::t) next_start = ((),z)` by
    (first_x_assum (qspec_then `next_start` mp_tac) >> fs[DISJ_IMP_THM]) >>
  PURE_ONCE_REWRITE_TAC[compile_bool_chain_ops_def] >>
  Cases_on `is_and` >>
  fs[comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_label_def] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem guarded_bool_chain_dispatch:
  (!ce ty e st. cs_extends st (SND (f ce ty e st)) /\
    EVERY (isPREFIX "@") (added_labels st (SND (f ce ty e st)))) /\
  (!e. MEM e (bool_chain_operands is_and (n - 1) (HD args)) ==>
       guarded_lowering_region_action (f ce (BaseT BoolT) e)) ==>
  guarded_lowering_region_action
    (compile_builtin_dispatch_body f ce rt ty (BoolChain is_and n) args)
Proof
  strip_tac >> simp[guarded_lowering_region_action_def, compile_builtin_dispatch_body_labels] >>
  gen_tac >> strip_tac >>
  qabbrev_tac `g = \ce ty e st.
    if EVERY inst_shape_ok (state_insts (SND (f ce ty e st))) then f ce ty e st
    else (FST (f ce ty e st),st)` >>
  `shaped_lowering_region_action
      (compile_builtin_dispatch_body g ce rt ty (BoolChain is_and n) args)` by
    (irule bool_chain_dispatch_shaped_region_action >> rpt strip_tac >>
     irule lowering_copy_region_action_shaped >> simp[Abbr `g`] >>
     metis_tac[guarded_lowering_region_action_on_shaped_output]) >>
  `compile_builtin_dispatch_body g ce rt ty (BoolChain is_and n) args a =
    compile_builtin_dispatch_body f ce rt ty (BoolChain is_and n) args a` by
    (qpat_x_assum `EVERY inst_shape_ok _` mp_tac >>
     PURE_ONCE_REWRITE_TAC[compile_builtin_dispatch_body_def] >>
     simp[LET_THM, fresh_var_def, fresh_label_def, pairTheory.UNCURRY] >>
     strip_tac >>
     irule (METIS_PROVE [] ``x = y ==> h x = h y``) >>
     irule (METIS_PROVE [] ``x = y ==> h x = h y``) >>
     irule (METIS_PROVE [] ``x = y ==> h x = h y``) >>
     irule bool_chain_ops_shape_eq >>
     simp[Abbr `g`] >>
     fs[state_insts_def, new_block_def, all_blocks_def, MAP_APPEND, FLAT_APPEND]) >>
  qpat_x_assum `shaped_lowering_region_action _`
    (mp_tac o Q.SPEC `a` o REWRITE_RULE [shaped_lowering_region_action_def]) >>
  simp[]
QED
