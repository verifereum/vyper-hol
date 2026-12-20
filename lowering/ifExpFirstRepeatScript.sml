Theory ifExpFirstRepeat
Ancestors
  exprValueFirstRepeat loweringBranchFragments loweringFirstRepeatFragments
  loweringCopyLoopRegions loweringFirstRepeatCompose loweringStateRelDefs runtimePeakMemoryCode
  exprLowering compileEnv emitHelper emitHelperProps fragExec loweringShapeDefs
  vyperAST context venomInst venomState venomWf unitShapeDefs list rich_list pair pred_set arithmetic

Triviality ifexp_void_jump:
  emit_void JMP ops = emit_inst JMP ops []
Proof
  simp[emit_void_def, emit_inst_def]
QED

Triviality ifexp_assign_region:
  lowering_copy_region_action (emit_inst ASSIGN [opnd] [result])
Proof
  irule lowering_copy_region_action_emit_inst >>
  simp[get_successors_def, is_terminator_def, mk_inst_def]
QED

Triviality ifexp_arm_scoped_effect:
  lowering_copy_region_action (cfn ce ty exp) /\
  compile_state_ok start /\ start.cs_current_insts = [] /\
  cfn ce ty exp start = (vv,value_end) /\
  compile_ifexp_arm ce ann (lowered_value_type ce exp) vv value_end = (opnd,adapted) /\
  emit_inst ASSIGN [opnd] [result] adapted = ((),assigned) /\
  lowering_copy_region_action post_arm /\ post_arm assigned = (out,closed) ==>
  peak_emit_step {} start closed /\
  bb_succs <|bb_label := closed.cs_current_bb; bb_instructions := closed.cs_current_insts|> = [] /\
  !fn. lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks start closed)
Proof
  strip_tac >>
  `lowering_copy_region_action (comp_bind (cfn ce ty exp) (\vv.
     comp_bind (compile_ifexp_arm ce ann (lowered_value_type ce exp) vv)
      (\opnd. comp_ignore_bind (emit_inst ASSIGN [opnd] [result]) post_arm)))` by
    (irule lowering_copy_region_action_bind >> simp[] >> gen_tac >>
     irule lowering_copy_region_action_bind >> simp[] >> gen_tac >>
     irule lowering_copy_region_action_ignore_bind >> simp[ifexp_assign_region]) >>
  pop_assum (mp_tac o Q.SPEC `start` o REWRITE_RULE [lowering_copy_region_action_def]) >>
  simp[bb_succs_def, comp_bind_def, comp_ignore_bind_def]
QED

Triviality ifexp_arm_close:
  start.cs_current_insts = [] /\ peak_emit_step {} start move /\
  (!fn. lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks start move)) /\
  label_external start exit /\
  (if extra then fresh_label "then_merge" move = (target,reserved)
   else reserved = move /\ target = exit) /\
  emit_inst JMP [Label target] [] reserved = ((),closed) ==>
  cs_extends start closed /\ compile_state_ok closed /\
  start.cs_next_label <= closed.cs_next_label /\
  label_external closed target /\
  (extra ==> target IN compiler_labels_future start.cs_next_label) /\
  (!q. label_external start q ==> label_external closed q) /\
  (!q. MEM q (MAP (\bb. bb.bb_label) (lowering_fragment_blocks start closed)) ==>
       q = start.cs_current_bb \/ q IN compiler_labels_future start.cs_next_label) /\
  (!fn. lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks start closed)) /\
  (!bb q. MEM bb (lowering_fragment_blocks start closed) /\ MEM q (bb_succs bb) ==>
    q = target \/ q IN
      compiler_labels_future start.cs_next_label DIFF compiler_labels_future closed.cs_next_label)
Proof
  strip_tac >>
  `peak_emit_step {} start reserved /\ label_external reserved target /\
   (!fn. lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks start reserved))` by
    (Cases_on `extra` >> fs[]
     >- metis_tac[lowering_branch_reserve_label] >>
     irule lowering_branch_reserved_label_external >> qexistsl_tac [`start`,`{} : string -> bool`] >>
     fs[peak_emit_step_def, EVERY_MEM, IN_DIFF] >> metis_tac[]) >>
  `cs_extends start reserved /\ start.cs_next_label <= reserved.cs_next_label /\
   EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start reserved)` by
    fs[peak_emit_step_def, EVERY_MEM, IN_DIFF] >>
  `!q. label_external start q ==> label_external reserved q` by
    metis_tac[lowering_branch_reserved_label_external] >>
  `extra ==> target IN compiler_labels_future start.cs_next_label` by
    (Cases_on `extra` >> fs[] >>
     `start.cs_next_label <= move.cs_next_label` by fs[peak_emit_step_def] >>
     gvs[fresh_label_def, fresh_label_output_in_future]) >>
  `target NOTIN bound_labels reserved` by fs[label_external_def] >>
  `bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = []` by
    simp[bb_succs_def] >>
  `!fn. cs_extends start closed /\ compile_state_ok closed /\
    bound_labels closed = bound_labels reserved /\ closed.cs_next_label = reserved.cs_next_label /\
    MAP (\bb. bb.bb_label) (lowering_fragment_blocks start closed) =
      MAP (\bb. bb.bb_label) (lowering_fragment_blocks start reserved) /\
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks start closed) /\
    (!bb q. MEM bb (lowering_fragment_blocks start closed) /\ MEM q (bb_succs bb) ==>
      q = target \/ q IN
        compiler_labels_future start.cs_next_label DIFF compiler_labels_future closed.cs_next_label)` by
    (gen_tac >> mp_tac (Q.INST [`a` |-> `start`,`b` |-> `reserved`,`c` |-> `closed`,
      `dest` |-> `target`,`allowed` |-> `{} : string -> bool`,
      `exposed` |-> `COMPL (compiler_labels_future start.cs_next_label)`]
      lowering_branch_jump_scoped) >> impl_tac >- simp[] >>
      strip_tac >> fs[IN_DIFF] >> metis_tac[]) >>
  qpat_x_assum `!fn. cs_extends start closed /\ _` (fn th =>
    assume_tac (Q.SPEC `fn : ir_function` th) >> assume_tac th) >> fs[] >>
  conj_tac >- metis_tac[label_external_def] >>
  conj_tac >- metis_tac[label_external_def] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `MEM q (MAP _ (lowering_fragment_blocks start reserved))` mp_tac >>
      simp[lowering_fragment_labels] >> fs[EVERY_MEM] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality ifexp_head_reserved_labels:
  compile_state_ok scope /\
  reserve = scope with <|cs_next_var := scope.cs_next_var + 1;
                          cs_next_label := scope.cs_next_label + 3|> ==>
  compile_state_ok reserve /\ bound_labels reserve = bound_labels scope /\
  !suffix i. i < 3 ==>
      label_external reserve (fresh_label_output suffix (scope.cs_next_label + i))
Proof
  strip_tac >>
  `bound_labels reserve = bound_labels scope /\
   reserve.cs_next_label = scope.cs_next_label + 3` by simp[bound_labels_def] >>
  `compiler_labels_future reserve.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `compile_state_ok reserve` by
    (fs[compile_state_ok_def, IN_DISJOINT, SUBSET_DEF] >> metis_tac[]) >>
  simp[label_external_def, fresh_label_output_in_future] >>
  `!x. x IN compiler_labels_future scope.cs_next_label ==> x NOTIN bound_labels scope` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  simp[fresh_label_output_in_future]
QED

Triviality ifexp_head_region_scope:
  compile_state_ok scope /\
  reserve = scope with <|cs_next_var := scope.cs_next_var + 1;
                          cs_next_label := scope.cs_next_label + 3|> /\
  then_label = fresh_label_output "then" scope.cs_next_label /\
  else_label = fresh_label_output "else" (scope.cs_next_label + 1) /\
  exit_label = fresh_label_output "exit" (scope.cs_next_label + 2) /\
  emit_inst JNZ [cond_op;Label then_label;Label else_label] [] reserve = ((),head) /\
  new_block then_label head = (old,then_start) ==>
  compile_state_ok then_start /\ then_start.cs_current_insts = [] /\
  head.cs_blocks = scope.cs_blocks /\ head.cs_current_bb = scope.cs_current_bb /\
  cs_extends scope then_start /\ label_external then_start else_label /\
  label_external then_start exit_label /\ then_start.cs_next_label = scope.cs_next_label + 3 /\
  then_start.cs_current_bb = then_label /\
  bound_labels then_start = then_label INSERT bound_labels scope /\
  (get_label cond_op = NONE ==>
   bb_succs <|bb_label := head.cs_current_bb; bb_instructions := head.cs_current_insts|> =
     [else_label;then_label])
Proof
  strip_tac >> drule_all ifexp_head_reserved_labels >> strip_tac >>
  `cs_extends scope reserve` by (irule cs_extends_same_block >> simp[]) >>
  `compile_state_ok head /\ bound_labels head = bound_labels reserve /\
    head.cs_next_label = reserve.cs_next_label` by metis_tac[compile_state_ok_emit_inst] >>
  `label_external head then_label /\ label_external head else_label /\ label_external head exit_label` by
    (qpat_x_assum `!s i. i < 3 ==> label_external reserve _` (fn th =>
       MAP_EVERY mp_tac [Q.SPECL [`"then"`, `0`] th, Q.SPECL [`"else"`, `1`] th,
                         Q.SPECL [`"exit"`, `2`] th]) >>
     simp[label_external_def]) >>
  `then_label <> else_label /\ then_label <> exit_label` by
    (simp[] >> rpt strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  drule new_block_props >> strip_tac >>
  drule emit_inst_extends >> strip_tac >>
  `cs_extends scope then_start` by
    metis_tac[cs_extends_trans, cs_extends_new_block, cs_appends_emit_helpers, cs_appends_def] >>
  gvs[label_external_def] >>
  Cases_on `scope.cs_current_insts` >>
  simp[bb_succs_def, get_successors_def, mk_inst_def, get_label_def, is_terminator_def,
       nub_def, LAST_APPEND_NOT_NIL, LAST_CONS_cond]
QED

Theorem ifexp_body_emission_split:
  compile_expr_body cfn bfn tfn ce ty (IfExp ann cond then_exp else_exp) a = (out,z) ==>
  ?cond_op scope result reserve then_label else_label exit_label head
   then_start then_vv then_value then_op then_adapted then_move
   then_exit then_reserved then_closed else_start else_vv else_value
   else_op else_adapted else_move merge_vars else_merge else_closed merged.
    lower_value cfn ce (BaseT BoolT) cond a = (cond_op,scope) /\
    then_label = fresh_label_output "then" scope.cs_next_label /\
    else_label = fresh_label_output "else" (scope.cs_next_label + 1) /\
    exit_label = fresh_label_output "exit" (scope.cs_next_label + 2) /\
    reserve = scope with <|cs_next_var := scope.cs_next_var + 1;
                            cs_next_label := scope.cs_next_label + 3|> /\
    result = STRING #"%" (toString scope.cs_next_var) /\
    emit_inst JNZ [cond_op;Label then_label;Label else_label] [] reserve = ((),head) /\
    SND (new_block then_label head) = then_start /\
    cfn ce ty then_exp then_start = (then_vv,then_value) /\
    compile_ifexp_arm ce ann (lowered_value_type ce then_exp) then_vv then_value =
      (then_op,then_adapted) /\
    emit_inst ASSIGN [then_op] [result] then_adapted = ((),then_move) /\
    (if is_word_type ann then then_exit = exit_label /\ then_reserved = then_move
     else fresh_label "then_merge" then_move = (then_exit,then_reserved)) /\
    emit_inst JMP [Label then_exit] [] then_reserved = ((),then_closed) /\
    SND (new_block else_label then_closed) = else_start /\
    cfn ce ty else_exp else_start = (else_vv,else_value) /\
    compile_ifexp_arm ce ann (lowered_value_type ce else_exp) else_vv else_value =
      (else_op,else_adapted) /\
    emit_inst ASSIGN [else_op] [result] else_adapted = ((),else_move) /\
    merge_else_edge
      (pad_refs (Lit 0w)
        (MAX (LENGTH (ifexp_arm_refs ce ann (lowered_value_type ce then_exp) then_vv))
             (LENGTH (ifexp_arm_refs ce ann (lowered_value_type ce else_exp) else_vv)))
        (ifexp_arm_refs ce ann (lowered_value_type ce then_exp) then_vv))
      (pad_refs (Lit 0w)
        (MAX (LENGTH (ifexp_arm_refs ce ann (lowered_value_type ce then_exp) then_vv))
             (LENGTH (ifexp_arm_refs ce ann (lowered_value_type ce else_exp) else_vv)))
        (ifexp_arm_refs ce ann (lowered_value_type ce else_exp) else_vv))
      else_move = (merge_vars,else_merge) /\
    emit_inst JMP [Label exit_label] [] else_merge = ((),else_closed) /\
    (if is_word_type ann then merged = else_closed
     else emit_inst JMP [Label exit_label] []
       (SND (merge_then_edge merge_vars
         (pad_refs (Lit 0w)
           (MAX (LENGTH (ifexp_arm_refs ce ann (lowered_value_type ce then_exp) then_vv))
                (LENGTH (ifexp_arm_refs ce ann (lowered_value_type ce else_exp) else_vv)))
           (ifexp_arm_refs ce ann (lowered_value_type ce then_exp) then_vv))
         (SND (new_block then_exit else_closed)))) = ((),merged)) /\
    SND (new_block exit_label merged) = z
Proof
  PURE_REWRITE_TAC [compile_expr_body_def, expr_type_def] >>
  simp[LET_THM, fresh_var_def, fresh_label_def, comp_return_def,
       comp_bind_def, comp_ignore_bind_def] >>
  Cases_on `is_word_type ann` >> fs[] >>
  rpt (pairarg_tac >> fs[]) >>
  strip_tac >> gvs[] >>
  (fn (asl,w) =>
    MAP_EVERY (fn v => Cases_on `^v`)
      (filter (fn v => type_of v = oneSyntax.one_ty) (free_varsl (w::asl))) (asl,w)) >>
  gvs[comp_return_def, fresh_label_def, comp_bind_def, comp_ignore_bind_def,
      pairTheory.UNCURRY, ifexp_void_jump] >>
  metis_tac[pairTheory.SND]
QED

Triviality ifexp_merge_then_same_block:
  !vars refs start last.
    merge_then_edge vars refs start = ((),last) ==>
    cs_extends start last /\ last.cs_current_bb = start.cs_current_bb /\
    last.cs_blocks = start.cs_blocks /\ last.cs_next_label = start.cs_next_label
Proof
  Induct >> rpt gen_tac >> Cases_on `refs` >> simp[merge_then_edge_def, comp_return_def, cs_extends_refl] >>
  Cases_on `h` >> simp[merge_then_edge_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> rpt strip_tac >> gvs[] >>
  imp_res_tac emit_inst_extends >>
  metis_tac[cs_appends_emit_helpers, cs_appends_def, cs_extends_trans]
QED

Theorem ifexp_merge_block_fragment:
  cs_extends scope right_closed /\
  new_block then_label right_closed = (old,merge_start) /\
  merge_then_edge vars refs merge_start = ((),merge_end) /\
  emit_inst JMP [Label exit_label] [] merge_end = ((),merged) ==>
  cs_extends scope merged /\
  ?merge_block. lowering_fragment_blocks scope merged =
    lowering_fragment_blocks scope right_closed ++ [merge_block] /\
    merge_block.bb_label = then_label /\ bb_succs merge_block = [exit_label]
Proof
  strip_tac >> drule_all lowering_fragment_new_block >> strip_tac >>
  drule ifexp_merge_then_same_block >> strip_tac >>
  drule emit_inst_extends >> strip_tac >> drule new_block_props >> strip_tac >>
  `cs_extends scope merged` by
    metis_tac[cs_extends_trans, cs_extends_new_block, cs_appends_emit_helpers, cs_appends_def] >>
  simp[] >>
  qexists_tac `<|bb_label := then_label; bb_instructions := merged.cs_current_insts|>` >>
  `emitted_blocks scope merged = emitted_blocks scope merge_start` by simp[emitted_blocks_def] >>
  qpat_x_assum `lowering_fragment_blocks scope merge_start = _` mp_tac >>
  simp[lowering_fragment_blocks_def] >> strip_tac >>
  `REVERSE (emitted_blocks scope merge_start) = lowering_fragment_blocks scope right_closed` by
    simp[lowering_fragment_blocks_def] >>
  simp[] >> Cases_on `merge_end.cs_current_insts` >>
  fs[bb_succs_def, LAST_APPEND_NOT_NIL, LAST_CONS_cond, get_successors_def,
     mk_inst_def, is_terminator_def, get_label_def, nub_def]
QED

Triviality ifexp_finish_region:
  cs_extends scope right_closed /\ compile_state_ok right_closed /\
  label_external right_closed then_exit /\ label_external right_closed exit_label /\
  (extra ==> then_exit <> exit_label) /\
  (if extra then emit_inst JMP [Label exit_label] []
    (SND (merge_then_edge vars refs (SND (new_block then_exit right_closed)))) = ((),merged)
   else merged = right_closed) /\
  new_block exit_label merged = (prior,z) ==>
  cs_extends right_closed z /\ compile_state_ok z /\ z.cs_current_insts = [] /\
  ?extra_blocks.
    lowering_fragment_blocks scope z = lowering_fragment_blocks scope right_closed ++
      extra_blocks ++ [<|bb_label := exit_label; bb_instructions := []|>] /\
    LENGTH extra_blocks <= 1 /\ EVERY (\bb. bb_succs bb = [exit_label]) extra_blocks
Proof
  strip_tac >> Cases_on `extra` >> fs[]
  >- (Cases_on `new_block then_exit right_closed` >>
      rename1 `new_block then_exit right_closed = (old,merge_start)` >>
      Cases_on `merge_then_edge vars refs merge_start` >>
      rename1 `merge_then_edge vars refs merge_start = (u,merge_end)` >> Cases_on `u` >> fs[] >>
      drule_all ifexp_merge_block_fragment >> strip_tac >>
      `cs_extends right_closed merged` by
        (drule ifexp_merge_then_same_block >> strip_tac >> drule emit_inst_extends >> strip_tac >>
         metis_tac[cs_extends_trans, cs_extends_new_block, cs_appends_emit_helpers, cs_appends_def]) >>
      `compile_state_ok merge_start /\ label_external merge_start exit_label` by
        (drule_all compile_state_ok_new_block >> fs[label_external_def]) >>
      `compile_state_ok merge_end /\ label_external merge_end exit_label` by
        (drule ifexp_merge_then_same_block >> strip_tac >>
         fs[compile_state_ok_def, label_external_def, bound_labels_def]) >>
      `compile_state_ok merged /\ label_external merged exit_label` by
        (drule_all compile_state_ok_emit_inst >> fs[label_external_def]) >>
      `compile_state_ok z` by metis_tac[compile_state_ok_new_block] >>
      `lowering_fragment_blocks scope z = lowering_fragment_blocks scope merged ++
         [<|bb_label := exit_label; bb_instructions := []|>]` by
        metis_tac[lowering_fragment_new_block] >>
      `cs_extends right_closed z /\ z.cs_current_insts = []` by
        metis_tac[cs_extends_trans, cs_extends_new_block, new_block_props] >>
      simp[] >> qexists_tac `[merge_block]` >> simp[]) >>
  qpat_x_assum `merged = right_closed` SUBST_ALL_TAC >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  drule_all lowering_fragment_new_block >> strip_tac >>
  `cs_extends right_closed z /\ z.cs_current_insts = []` by
    metis_tac[cs_extends_new_block, new_block_props] >>
  simp[] >> qexists_tac `[]` >> simp[]
QED

Triviality ifexp_disjoint_arms:
  compile_state_ok then_start /\ compile_state_ok else_start /\
  else_start.cs_next_label = then_closed.cs_next_label /\
  then_start.cs_next_label <= then_closed.cs_next_label /\
  cs_extends then_start then_closed /\
  header.bb_label IN bound_labels then_start /\
  bound_labels else_start = else_label INSERT bound_labels then_closed /\
  label_external then_closed then_exit /\ label_external then_closed exit_label /\
  (!q. MEM q (fn_labels right) ==> q = else_label \/ q IN compiler_labels_future else_start.cs_next_label) /\
  left.fn_blocks = lowering_fragment_blocks then_start then_closed /\
  (!bb q. MEM bb left.fn_blocks /\ MEM q (bb_succs bb) ==>
    q = then_exit \/ q IN compiler_labels_future then_start.cs_next_label DIFF
                           compiler_labels_future then_closed.cs_next_label) /\
  (!bb q. MEM bb right.fn_blocks /\ MEM q (bb_succs bb) ==>
    q = exit_label \/ q IN compiler_labels_future else_start.cs_next_label) /\
  else_label NOTIN compiler_labels_future then_start.cs_next_label ==>
  (!bb. MEM bb left.fn_blocks \/ MEM bb right.fn_blocks ==> ~MEM header.bb_label (bb_succs bb)) /\
  (!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)) /\
  (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==>
         q IN COMPL (compiler_labels_future then_start.cs_next_label))
Proof
  strip_tac >>
  `header.bb_label IN bound_labels then_closed` by
    metis_tac[lowering_bound_labels_append, IN_UNION] >>
  `!q. q IN bound_labels then_start ==> q NOTIN compiler_labels_future then_start.cs_next_label` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  `!q. q IN bound_labels then_closed ==> q NOTIN compiler_labels_future else_start.cs_next_label` by
    (qpat_assum `compile_state_ok else_start` (mp_tac o cj 1 o REWRITE_RULE [compile_state_ok_def]) >>
     simp[IN_DISJOINT] >> metis_tac[]) >>
  `!q. MEM q (fn_labels left) ==> q IN bound_labels then_closed` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[lowering_fragment_bound_label]) >>
  fs[label_external_def, IN_DIFF, IN_COMPL, fn_cfg_edge_def] >> metis_tac[]
QED

Theorem ifexp_shaped_body_regions_with_targets:
  compile_expr_body cfn bfn tfn ce ty (IfExp ann cond then_exp else_exp) a = (out,z) /\
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts z) /\
  lowering_copy_region_action (cfn ce (BaseT BoolT) cond) /\
  lowering_copy_region_action (cfn ce ty then_exp) /\
  lowering_copy_region_action (cfn ce ty else_exp) ==>
  ?cond_op scope.
    lower_value cfn ce (BaseT BoolT) cond a = (cond_op,scope) /\
    cs_extends scope z /\ compile_state_ok z /\ z.cs_current_insts = [] /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks scope z) /\
    (!bb q. MEM bb (lowering_fragment_blocks scope z) /\ MEM q (bb_succs bb) ==>
      q IN compiler_labels_future scope.cs_next_label)
Proof
  strip_tac >> drule ifexp_body_emission_split >> strip_tac >>
  `?old_head. new_block then_label head = (old_head,then_start)` by metis_tac[pairTheory.PAIR] >>
  `?old_left. new_block else_label then_closed = (old_left,else_start)` by metis_tac[pairTheory.PAIR] >>
  `?old_exit. new_block exit_label merged = (old_exit,z)` by metis_tac[pairTheory.PAIR] >>
  `compile_state_ok scope` by
    (imp_res_tac lower_value_region_action >>
     fs[lowering_copy_region_action_def] >> metis_tac[peak_emit_step_def, pairTheory.SND]) >>
  drule_all ifexp_head_region_scope >> strip_tac >>
  qexistsl_tac [`cond_op`,`scope`] >> simp[] >>
  `peak_emit_step {} then_start then_move /\
   (!f. lowering_loop_regions (COMPL (compiler_labels_future then_start.cs_next_label))
     (f with fn_blocks := lowering_fragment_blocks then_start then_move))` by
    (`lowering_copy_region_action (cfn ce ty then_exp) /\
      compile_state_ok then_start /\ then_start.cs_current_insts = [] /\
      cfn ce ty then_exp then_start = (then_vv,then_value) /\
      compile_ifexp_arm ce ann (lowered_value_type ce then_exp) then_vv then_value =
        (then_op,then_adapted) /\
      emit_inst ASSIGN [then_op] [result] then_adapted = ((),then_move) /\
      lowering_copy_region_action (comp_return ()) /\ comp_return () then_move = ((),then_move)` by
        simp[comp_return_def] >>
     drule_all ifexp_arm_scoped_effect >> simp[]) >>
  `cs_extends then_start then_closed /\ compile_state_ok then_closed /\
   then_start.cs_next_label <= then_closed.cs_next_label /\
   label_external then_closed then_exit /\
   (~is_word_type ann ==> then_exit IN compiler_labels_future then_start.cs_next_label) /\
   (!q. label_external then_start q ==> label_external then_closed q) /\
   (!f. lowering_loop_regions (COMPL (compiler_labels_future then_start.cs_next_label))
     (f with fn_blocks := lowering_fragment_blocks then_start then_closed)) /\
   (!bb q. MEM bb (lowering_fragment_blocks then_start then_closed) /\ MEM q (bb_succs bb) ==>
     q = then_exit \/ q IN compiler_labels_future then_start.cs_next_label DIFF
                            compiler_labels_future then_closed.cs_next_label)` by
    (mp_tac (Q.INST [`start` |-> `then_start`,`move` |-> `then_move`,`reserved` |-> `then_reserved`,
      `target` |-> `then_exit`,`exit` |-> `exit_label`,`closed` |-> `then_closed`,
      `extra` |-> `~is_word_type ann`] ifexp_arm_close) >>
     impl_tac >- (simp[] >> Cases_on `is_word_type ann` >> fs[]) >>
     strip_tac >> fs[IN_DIFF] >> metis_tac[]) >>
  `else_label <> exit_label /\ else_label <> then_exit /\
   (~is_word_type ann ==> then_exit <> exit_label)` by
    (`else_label <> exit_label` by
       (simp[] >> strip_tac >> drule fresh_label_output_inj >> simp[]) >>
     Cases_on `is_word_type ann` >> fs[label_external_def] >> metis_tac[]) >>
  `compile_state_ok else_start /\ else_start.cs_current_insts = [] /\
   label_external else_start exit_label /\ label_external else_start then_exit /\
   else_start.cs_next_label = then_closed.cs_next_label /\
   else_start.cs_current_bb = else_label /\
   bound_labels else_start = else_label INSERT bound_labels then_closed` by
    (`label_external then_closed else_label /\ label_external then_closed exit_label` by metis_tac[] >>
     mp_tac (Q.SPECL [`else_label`,`then_closed`,`old_left`,`else_start`] compile_state_ok_new_block) >>
     impl_tac >- simp[] >> strip_tac >>
     qpat_assum `new_block else_label then_closed = _` (strip_assume_tac o MATCH_MP new_block_props) >>
     fs[label_external_def] >> metis_tac[]) >>
  suspend "right"
QED

Resume ifexp_shaped_body_regions_with_targets[right]:
  qabbrev_tac `then_refs = ifexp_arm_refs ce ann (lowered_value_type ce then_exp) then_vv` >>
  qabbrev_tac `else_refs = ifexp_arm_refs ce ann (lowered_value_type ce else_exp) else_vv` >>
  qabbrev_tac `n = MAX (LENGTH then_refs) (LENGTH else_refs)` >>
  `peak_emit_step {} else_start else_merge /\
   (!f. lowering_loop_regions (COMPL (compiler_labels_future else_start.cs_next_label))
     (f with fn_blocks := lowering_fragment_blocks else_start else_merge))` by
    (`lowering_copy_region_action (cfn ce ty else_exp) /\
      compile_state_ok else_start /\ else_start.cs_current_insts = [] /\
      cfn ce ty else_exp else_start = (else_vv,else_value) /\
      compile_ifexp_arm ce ann (lowered_value_type ce else_exp) else_vv else_value =
        (else_op,else_adapted) /\
      emit_inst ASSIGN [else_op] [result] else_adapted = ((),else_move) /\
      lowering_copy_region_action (merge_else_edge (pad_refs (Lit 0w) n then_refs)
        (pad_refs (Lit 0w) n else_refs)) /\
      merge_else_edge (pad_refs (Lit 0w) n then_refs) (pad_refs (Lit 0w) n else_refs) else_move =
        (merge_vars,else_merge)` by simp[] >>
     drule_all ifexp_arm_scoped_effect >> simp[]) >>
  `cs_extends else_start else_closed /\ compile_state_ok else_closed /\
   label_external else_closed then_exit /\ label_external else_closed exit_label /\
   (!f. lowering_loop_regions (COMPL (compiler_labels_future else_start.cs_next_label))
     (f with fn_blocks := lowering_fragment_blocks else_start else_closed)) /\
   (!q. MEM q (MAP (\bb. bb.bb_label) (lowering_fragment_blocks else_start else_closed)) ==>
       q = else_label \/ q IN compiler_labels_future else_start.cs_next_label) /\
   (!bb q. MEM bb (lowering_fragment_blocks else_start else_closed) /\ MEM q (bb_succs bb) ==>
     q = exit_label \/ q IN compiler_labels_future else_start.cs_next_label)` by
    (mp_tac (Q.INST [`start` |-> `else_start`,`move` |-> `else_merge`,`reserved` |-> `else_merge`,
      `target` |-> `exit_label`,`exit` |-> `exit_label`,`closed` |-> `else_closed`,
      `extra` |-> `F`] ifexp_arm_close) >> simp[IN_DIFF] >> metis_tac[]) >>
  `cs_extends head then_start /\ cs_extends then_closed else_start` by metis_tac[cs_extends_new_block] >>
  `cs_extends then_start else_closed` by metis_tac[cs_extends_trans] >>
  `cs_extends head else_closed /\ cs_extends scope else_closed` by metis_tac[cs_extends_trans] >>
  `cs_extends else_closed z /\ compile_state_ok z /\ z.cs_current_insts = [] /\
   ?extra_blocks. lowering_fragment_blocks scope z = lowering_fragment_blocks scope else_closed ++
      extra_blocks ++ [<|bb_label := exit_label;bb_instructions := []|>] /\
     LENGTH extra_blocks <= 1 /\ EVERY (\bb. bb_succs bb = [exit_label]) extra_blocks` by
    (mp_tac (Q.INST [`right_closed` |-> `else_closed`, `extra` |-> `~is_word_type ann`,
       `prior` |-> `old_exit`,`vars` |-> `merge_vars`,`refs` |-> `pad_refs (Lit 0w) n then_refs`]
       ifexp_finish_region) >>
     impl_tac >- (simp[] >> Cases_on `is_word_type ann` >> gvs[]) >> simp[]) >>
  `cs_extends scope z /\ cs_extends head z` by metis_tac[cs_extends_trans] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  suspend "compose"
QED

Resume ifexp_shaped_body_regions_with_targets[compose]:
  qabbrev_tac `header = <|bb_label := head.cs_current_bb; bb_instructions := head.cs_current_insts|>` >>
  qabbrev_tac `left = fn with fn_blocks := lowering_fragment_blocks then_start then_closed` >>
  qabbrev_tac `right = fn with fn_blocks := lowering_fragment_blocks else_start else_closed` >>
  qabbrev_tac `whole = fn with fn_blocks := lowering_fragment_blocks scope z` >>
  qabbrev_tac `protected = COMPL (compiler_labels_future then_start.cs_next_label)` >>
  qabbrev_tac `exit_block = <|bb_label := exit_label;bb_instructions := []|>` >>
  `get_label cond_op = NONE` by
    (`inst_shape_ok (mk_inst reserve.cs_next_id JNZ [cond_op;Label then_label;Label else_label] [])` by
       (qpat_assum `emit_inst JNZ _ _ reserve = _` (strip_assume_tac o MATCH_MP emit_inst_extends) >>
        qpat_x_assum `EVERY inst_shape_ok (state_insts z)` mp_tac >>
        qpat_assum `cs_extends head z` (SUBST1_TAC o MATCH_MP state_insts_cs_extends) >>
        fs[Abbr `header`, state_insts_def, all_blocks_def, MAP_APPEND, EVERY_APPEND]) >>
     Cases_on `cond_op` >> fs[inst_shape_ok_def, label_positions_ok_def, mk_inst_def, get_label_def,
       stackPlanTypesTheory.is_label_operand_def]) >>
  `bb_succs header = [else_label;then_label]` by simp[Abbr `header`] >>
  `whole.fn_blocks = header :: (left.fn_blocks ++ right.fn_blocks ++ extra_blocks ++ [exit_block])` by
    (mp_tac (Q.INST [`head_state` |-> `head`,`left_start` |-> `then_start`,
      `left_end` |-> `then_closed`,`right_start` |-> `else_start`,`right_end` |-> `else_closed`,
      `final` |-> `else_closed`,`join` |-> `F`] lowering_branch_fragments) >>
     impl_tac >- simp[] >>
     simp[Abbr `whole`, Abbr `header`, Abbr `left`, Abbr `right`, Abbr `exit_block`, APPEND_ASSOC]) >>
  `ALL_DISTINCT (fn_labels whole)` by
    (qpat_x_assum `whole.fn_blocks = _` kall_tac >>
     qpat_x_assum `lowering_fragment_blocks scope z = _` kall_tac >>
     simp[Abbr `whole`, fn_labels_def, lowering_fragment_labels_distinct]) >>
  `header.bb_label IN bound_labels scope /\ header.bb_label IN bound_labels then_start` by
    (`header.bb_label IN bound_labels scope` by simp[Abbr `header`, bound_labels_def] >> simp[]) >>
  `~MEM header.bb_label (bb_succs header)` by
    (fs[label_external_def] >>
     `then_label IN compiler_labels_future scope.cs_next_label` by simp[fresh_label_output_in_future] >>
     fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  `(!bb. MEM bb left.fn_blocks \/ MEM bb right.fn_blocks ==> ~MEM header.bb_label (bb_succs bb)) /\
   (!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)) /\
   (!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN protected)` by
    (mp_tac (Q.INST [`left` |-> `left`, `right` |-> `right`, `header` |-> `header`]
       ifexp_disjoint_arms) >> impl_tac
     >- (fs[Abbr `left`, Abbr `right`, fn_labels_def, label_external_def,
            fresh_label_output_in_future] >> metis_tac[]) >>
     simp[Abbr `protected`]) >>
  `!q. MEM q (bb_succs header) ==> q IN protected` by
    (simp[Abbr `protected`] >> rpt strip_tac >> gvs[fresh_label_output_in_future]) >>
  `COMPL (compiler_labels_future scope.cs_next_label) SUBSET protected /\
   protected SUBSET COMPL (compiler_labels_future else_start.cs_next_label)` by
    (`compiler_labels_future else_start.cs_next_label SUBSET compiler_labels_future then_start.cs_next_label /\
      compiler_labels_future then_start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
       simp[compiler_labels_future_antimono] >>
     fs[Abbr `protected`, SUBSET_DEF] >> metis_tac[]) >>
  `lowering_loop_regions protected left /\ lowering_loop_regions protected right` by
    (qpat_x_assum `whole.fn_blocks = _` kall_tac >>
     simp[Abbr `protected`, Abbr `left`, Abbr `right`] >>
     metis_tac[lowering_loop_regions_exposed_subset]) >>
  `bb_succs exit_block = []` by simp[Abbr `exit_block`, bb_succs_def] >>
  conj_tac
  >- (`lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label)) whole`
        suffices_by simp[Abbr `whole`] >>
      suspend "regions") >>
  `compiler_labels_future then_start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label /\
   compiler_labels_future else_start.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    (conj_tac >> irule compiler_labels_future_antimono >> simp[] >>
     decide_tac) >>
  `then_exit IN compiler_labels_future scope.cs_next_label` by
    (Cases_on `is_word_type ann` >> fs[fresh_label_output_in_future] >>
     metis_tac[SUBSET_DEF]) >>
  qpat_x_assum `whole.fn_blocks = _` mp_tac >>
  simp[Abbr `whole`, Abbr `left`, Abbr `right`] >> disch_then SUBST1_TAC >>
  simp[MEM_APPEND] >> rpt strip_tac >> gvs[EVERY_MEM, SUBSET_DEF, fresh_label_output_in_future]
  >- (qpat_assum `!bb q. MEM bb (lowering_fragment_blocks then_start then_closed) /\ _ ==> _`
        (mp_tac o Q.SPECL [`bb`,`q`]) >> simp[] >> metis_tac[]) >>
  qpat_assum `!bb q. MEM bb (lowering_fragment_blocks else_start else_closed) /\ _ ==> _`
    (mp_tac o Q.SPECL [`bb`,`q`]) >> simp[] >> strip_tac >> gvs[fresh_label_output_in_future] >> first_assum irule >> simp[]
QED

Resume ifexp_shaped_body_regions_with_targets[regions]:
  match_mp_tac (Q.INST [`head` |-> `header`, `left` |-> `left`, `right` |-> `right`,
    `extra` |-> `extra_blocks`, `exit` |-> `exit_block`, `protected` |-> `protected`]
    lowering_branches_merge_regions) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  Cases_on `extra_blocks` >> fs[Abbr `exit_block`] >> Cases_on `t` >> fs[]
QED

Finalise ifexp_shaped_body_regions_with_targets

Theorem ifexp_shaped_body_regions:
  compile_expr_body cfn bfn tfn ce ty (IfExp ann cond then_exp else_exp) a = (out,z) /\
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts z) /\
  lowering_copy_region_action (cfn ce (BaseT BoolT) cond) /\
  lowering_copy_region_action (cfn ce ty then_exp) /\
  lowering_copy_region_action (cfn ce ty else_exp) ==>
  ?cond_op scope.
    lower_value cfn ce (BaseT BoolT) cond a = (cond_op,scope) /\
    cs_extends scope z /\ compile_state_ok z /\ z.cs_current_insts = [] /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks scope z)
Proof
  strip_tac >> drule_all ifexp_shaped_body_regions_with_targets >> metis_tac[]
QED
