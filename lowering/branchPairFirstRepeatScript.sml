Theory branchPairFirstRepeat
Ancestors
  loweringBranchFragments loweringCopyLoopRegions loweringFirstRepeatCompose
  loweringFirstRepeatFragments compilerInstructionSuffix runtimePeakMemoryCode
  loweringShapeDefs loweringStateRelDefs fragExec context compileEnv emitHelper
  emitHelperProps venomInst venomState venomWf list rich_list pred_set arithmetic
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Triviality jump_new_block:
  compile_state_ok a /\ label_external a lbl /\
  emit_inst opc ops [] a = ((),b) /\ new_block lbl b = (old,c) ==>
  cs_extends a b /\ cs_extends b c /\ cs_extends a c /\
  b.cs_blocks = a.cs_blocks /\ b.cs_current_bb = a.cs_current_bb /\
  b.cs_current_insts = a.cs_current_insts ++ [mk_inst a.cs_next_id opc ops []] /\
  compile_state_ok b /\ compile_state_ok c /\ c.cs_next_label = a.cs_next_label /\
  bound_labels c = lbl INSERT bound_labels a /\ c.cs_current_bb = lbl /\
  c.cs_current_insts = [] /\ added_labels a c = [lbl] /\
  added_insts a c = [mk_inst a.cs_next_id opc ops []]
Proof
  strip_tac >> drule_all compile_state_ok_emit_inst >> strip_tac >>
  drule emit_inst_extends >> strip_tac >> drule new_block_props >> strip_tac >>
  `label_external b lbl` by fs[label_external_def] >>
  `cs_extends a b /\ cs_extends b c` by
    metis_tac[cs_appends_emit_helpers, cs_appends_def, cs_extends_new_block] >>
  drule_all compile_state_ok_new_block >> strip_tac >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `MAP (\bb. bb.bb_label) (all_blocks c) =
   MAP (\bb. bb.bb_label) (all_blocks a) ++ [lbl]` by
    simp[all_blocks_def, MAP_APPEND, APPEND_ASSOC] >>
  `added_labels a c = [lbl]` by
    (PURE_ONCE_REWRITE_TAC [added_labels_def, GSYM MAP_DROP] >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> simp[DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  `state_insts c = state_insts a ++ [mk_inst a.cs_next_id opc ops []]` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  simp[added_insts_def, DROP_LENGTH_APPEND]
QED

Triviality branch_pair_emission:
  (do lb <- fresh_label ln;
      rb <- fresh_label rn;
      jb <- fresh_label jn;
      emit_inst JNZ [cond; Label lb; Label rb] [];
      new_block lb;
      left;
      emit_inst JMP [Label jb] [];
      new_block rb;
      right;
      emit_inst JMP [Label jb] [];
      new_block jb;
      comp_return result od) a = (value,z) ==>
  ?r lb rb jb h ls le lc rs re right_closed oldh oldl oldr x y.
    r = a with cs_next_label := a.cs_next_label + 3 /\
    lb = fresh_label_output ln a.cs_next_label /\
    rb = fresh_label_output rn (a.cs_next_label + 1) /\
    jb = fresh_label_output jn (a.cs_next_label + 2) /\
    emit_inst JNZ [cond; Label lb; Label rb] [] r = ((),h) /\
    new_block lb h = (oldh,ls) /\ left ls = (x,le) /\
    emit_inst JMP [Label jb] [] le = ((),lc) /\
    new_block rb lc = (oldl,rs) /\ right rs = (y,re) /\
    emit_inst JMP [Label jb] [] re = ((),right_closed) /\ new_block jb right_closed = (oldr,z)
Proof
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_label_def] >>
  rpt (pairarg_tac >> simp[]) >>
  strip_tac >>
  (fn (asl, w) => MAP_EVERY (fn v => Cases_on `^v`)
    (filter (fn v => type_of v = oneSyntax.one_ty) (free_varsl (w :: asl))) (asl,w)) >>
  gvs[] >> metis_tac[]
QED

Triviality reserve_branch_labels:
  compile_state_ok a /\ r = a with cs_next_label := a.cs_next_label + 3 /\
  lb = fresh_label_output ln a.cs_next_label /\
  rb = fresh_label_output rn (a.cs_next_label + 1) /\
  jb = fresh_label_output jn (a.cs_next_label + 2) ==>
  cs_extends a r /\ compile_state_ok r /\ bound_labels r = bound_labels a /\
  added_labels a r = [] /\ added_insts a r = [] /\
  ALL_DISTINCT [lb;rb;jb] /\
  (!lbl. MEM lbl [lb;rb;jb] ==>
    label_external r lbl /\ lbl IN compiler_labels_future a.cs_next_label)
Proof
  strip_tac >>
  `bound_labels r = bound_labels a /\ r.cs_next_label = a.cs_next_label + 3` by
    simp[bound_labels_def] >>
  `compiler_labels_future r.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `cs_extends a r /\ added_labels a r = [] /\ added_insts a r = []` by
    simp[cs_extends_same_block, added_labels_def, added_insts_def, state_insts_def, all_blocks_def] >>
  `compile_state_ok r` by
    (qpat_x_assum `compile_state_ok a` mp_tac >>
     fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]) >>
  `ALL_DISTINCT [lb;rb;jb]` by
    (simp[] >> metis_tac[fresh_label_output_inj,
      DECIDE ``n <> n+1 /\ n <> n+2 /\ n+1 <> n+2``]) >>
  `!lbl. MEM lbl [lb;rb;jb] ==>
    lbl IN compiler_labels_future a.cs_next_label /\ lbl NOTIN compiler_labels_future r.cs_next_label` by
    simp[DISJ_IMP_THM, FORALL_AND_THM, fresh_label_output_in_future] >>
  simp[] >> fs[label_external_def, compile_state_ok_def, IN_DISJOINT] >> metis_tac[]
QED

Triviality region_arm_ends:
  lowering_copy_region_action m /\ compile_state_ok a /\ a.cs_current_insts = [] /\
  m a = (out,b) /\ label_external a dest /\ emit_inst JMP [Label dest] [] b = ((),c) ==>
  peak_emit_step {} a b /\ cs_extends a c /\ compile_state_ok c /\
  bound_labels c = bound_labels b /\ c.cs_next_label = b.cs_next_label /\
  (!lbl. label_external a lbl ==> label_external b lbl /\ label_external c lbl) /\
  (!fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a c)) /\
  (!bb q. MEM bb (lowering_fragment_blocks a c) /\ MEM q (bb_succs bb) ==>
    q = dest \/ q IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future c.cs_next_label)
Proof
  strip_tac >> fs[lowering_copy_region_action_def] >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[bb_succs_def] >> strip_tac >>
  `!lbl. label_external a lbl ==> label_external b lbl` by
    (rpt strip_tac >> irule lowering_branch_reserved_label_external >>
     qexistsl_tac [`a`,`∅`] >> simp[] >> fs[peak_emit_step_def, EVERY_MEM]) >>
  `dest NOTIN bound_labels b` by metis_tac[label_external_def] >>
  `!fn. cs_extends a c /\ compile_state_ok c /\ bound_labels c = bound_labels b /\
    c.cs_next_label = b.cs_next_label /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a c) /\
    (!bb q. MEM bb (lowering_fragment_blocks a c) /\ MEM q (bb_succs bb) ==>
      q = dest \/ q IN compiler_labels_future a.cs_next_label DIFF compiler_labels_future c.cs_next_label)` by
    (gen_tac >> mp_tac (Q.INST [`allowed` |-> `∅ : string -> bool`,
       `exposed` |-> `COMPL (compiler_labels_future a.cs_next_label)`]
       lowering_branch_jump_scoped) >> simp[bb_succs_def] >> metis_tac[]) >>
  fs[label_external_def, bb_succs_def] >> metis_tac[]
QED

Triviality branch_pair_regions_at:
  compile_state_ok a /\ get_label cond = NONE /\
  lowering_copy_region_action left /\ lowering_copy_region_action right /\
  r = a with cs_next_label := a.cs_next_label + 3 /\
  lb = fresh_label_output ln a.cs_next_label /\
  rb = fresh_label_output rn (a.cs_next_label + 1) /\
  jb = fresh_label_output jn (a.cs_next_label + 2) /\
  emit_inst JNZ [cond; Label lb; Label rb] [] r = ((),h) /\
  new_block lb h = (oldh,ls) /\ left ls = (x,le) /\
  emit_inst JMP [Label jb] [] le = ((),lc) /\
  new_block rb lc = (oldl,rs) /\ right rs = (y,re) /\
  emit_inst JMP [Label jb] [] re = ((),right_closed) /\ new_block jb right_closed = (oldr,z) ==>
  peak_emit_step {} a z /\ z.cs_current_insts = [] /\
  !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
    (fn with fn_blocks := lowering_fragment_blocks a z)
Proof
  strip_tac >> drule_all reserve_branch_labels >> strip_tac >>
  `label_external r lb /\ label_external r rb /\ label_external r jb /\
   lb IN compiler_labels_future a.cs_next_label /\ rb IN compiler_labels_future a.cs_next_label /\
   jb IN compiler_labels_future a.cs_next_label` by fs[DISJ_IMP_THM, FORALL_AND_THM] >>
  `cs_extends r h /\ cs_extends h ls /\ cs_extends r ls /\
   h.cs_blocks = a.cs_blocks /\ h.cs_current_bb = a.cs_current_bb /\
   h.cs_current_insts = a.cs_current_insts ++ [mk_inst r.cs_next_id JNZ [cond;Label lb;Label rb] []] /\
   compile_state_ok ls /\ ls.cs_next_label = r.cs_next_label /\
   bound_labels ls = lb INSERT bound_labels r /\ ls.cs_current_bb = lb /\ ls.cs_current_insts = [] /\
   added_labels r ls = [lb] /\ added_insts r ls = [mk_inst r.cs_next_id JNZ [cond;Label lb;Label rb] []]` by
    (drule_all jump_new_block >> strip_tac >> simp[]) >>
  `label_external ls rb /\ label_external ls jb` by
    (PURE_REWRITE_TAC [label_external_def] >> metis_tac[IN_INSERT, label_external_def, ALL_DISTINCT, MEM]) >>
  `peak_emit_step {} ls le /\ cs_extends ls lc /\ compile_state_ok lc /\
   bound_labels lc = bound_labels le /\ lc.cs_next_label = le.cs_next_label /\
   label_external lc rb /\ label_external lc jb /\ label_external le rb /\
   (!fn. lowering_loop_regions (COMPL (compiler_labels_future ls.cs_next_label))
     (fn with fn_blocks := lowering_fragment_blocks ls lc)) /\
   (!bb q. MEM bb (lowering_fragment_blocks ls lc) /\ MEM q (bb_succs bb) ==>
     q = jb \/ q IN compiler_labels_future ls.cs_next_label DIFF compiler_labels_future lc.cs_next_label)` by
    (drule_all region_arm_ends >> strip_tac >> gvs[] >> first_assum ACCEPT_TAC) >>
  `compile_state_ok le /\ cs_extends ls le /\ ls.cs_next_label <= le.cs_next_label` by
    fs[peak_emit_step_def] >>
  `cs_extends lc rs /\ cs_extends le rs /\ compile_state_ok rs /\ rs.cs_next_label = le.cs_next_label /\
   bound_labels rs = rb INSERT bound_labels le /\ rs.cs_current_bb = rb /\ rs.cs_current_insts = [] /\
   added_labels le rs = [rb] /\ added_insts le rs = [mk_inst le.cs_next_id JMP [Label jb] []]` by
    (mp_tac (Q.INST [`a` |-> `le`,`b` |-> `lc`,`c` |-> `rs`,`lbl` |-> `rb`,
       `old` |-> `oldl`,`opc` |-> `JMP`,`ops` |-> `[Label jb]`] jump_new_block) >> simp[]) >>
  `label_external rs jb` by
    (PURE_REWRITE_TAC [label_external_def] >> metis_tac[IN_INSERT, label_external_def, ALL_DISTINCT, MEM]) >>
  `peak_emit_step {} rs re /\ cs_extends rs right_closed /\ compile_state_ok right_closed /\
   bound_labels right_closed = bound_labels re /\ right_closed.cs_next_label = re.cs_next_label /\ label_external re jb /\
   (!fn. lowering_loop_regions (COMPL (compiler_labels_future rs.cs_next_label))
     (fn with fn_blocks := lowering_fragment_blocks rs right_closed)) /\
   (!bb q. MEM bb (lowering_fragment_blocks rs right_closed) /\ MEM q (bb_succs bb) ==>
     q = jb \/ q IN compiler_labels_future rs.cs_next_label DIFF compiler_labels_future right_closed.cs_next_label)` by
    (drule_all (Q.INST [`a` |-> `rs`,`b` |-> `re`,`c` |-> `right_closed`] region_arm_ends) >>
     strip_tac >> gvs[] >> first_assum ACCEPT_TAC) >>
  `compile_state_ok re /\ cs_extends rs re /\ rs.cs_next_label <= re.cs_next_label` by
    fs[peak_emit_step_def] >>
  `cs_extends right_closed z /\ cs_extends re z /\ compile_state_ok z /\ z.cs_next_label = re.cs_next_label /\
   z.cs_current_insts = [] /\ added_labels re z = [jb] /\
   added_insts re z = [mk_inst re.cs_next_id JMP [Label jb] []]` by
    (mp_tac (Q.INST [`a` |-> `re`,`b` |-> `right_closed`,`c` |-> `z`,`lbl` |-> `jb`,
       `old` |-> `oldr`,`opc` |-> `JMP`,`ops` |-> `[Label jb]`] jump_new_block) >> simp[]) >>
  `cs_extends a z` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= ls.cs_next_label /\ ls.cs_next_label <= rs.cs_next_label /\
   rs.cs_next_label <= z.cs_next_label` by gvs[] >>
  `compiler_labels_future z.cs_next_label SUBSET compiler_labels_future rs.cs_next_label /\
   compiler_labels_future rs.cs_next_label SUBSET compiler_labels_future ls.cs_next_label /\
   compiler_labels_future ls.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  `!lbl. MEM lbl [lb;rb;jb] ==>
   lbl IN compiler_labels_future a.cs_next_label /\ lbl NOTIN compiler_labels_future z.cs_next_label` by
    (fs[label_external_def, SUBSET_DEF] >> metis_tac[]) >>
  `cs_extends r z /\ cs_extends ls z /\ cs_extends le z /\ cs_extends rs z` by
    metis_tac[cs_extends_trans] >>
  `added_labels a z = [lb] ++ added_labels ls le ++ [rb] ++ added_labels rs re ++ [jb] /\
   added_insts a z = [mk_inst r.cs_next_id JNZ [cond;Label lb;Label rb] []] ++
     added_insts ls le ++ [mk_inst le.cs_next_id JMP [Label jb] []] ++
     added_insts rs re ++ [mk_inst re.cs_next_id JMP [Label jb] []]` by
    (MAP_EVERY (fn (start,mid) =>
       MAP_EVERY (fn th =>
         mp_tac (Q.INST [`a` |-> start,`b` |-> mid,`c` |-> `z`] th) >> simp[] >> strip_tac)
         [peak_added_labels_append, added_insts_append])
       [(`re`,`z`),(`rs`,`re`),(`le`,`rs`),(`ls`,`le`),(`r`,`ls`),(`a`,`r`)] >> simp[]) >>
  ASM_REWRITE_TAC [] >> conj_tac
  >- (`!id. get_successors (mk_inst id JMP [Label jb] []) = [jb] /\
        get_successors (mk_inst id JNZ [cond;Label lb;Label rb] []) = [lb;rb]` by
        simp[mk_inst_def, get_successors_def, is_terminator_def, get_label_def] >>
      `compiler_labels_future z.cs_next_label SUBSET compiler_labels_future le.cs_next_label /\
       compiler_labels_future rs.cs_next_label SUBSET compiler_labels_future a.cs_next_label` by
        metis_tac[SUBSET_TRANS] >>
      `a.cs_next_label <= z.cs_next_label` by decide_tac >>
      qpat_x_assum `r = _` kall_tac >> qpat_x_assum `lb = _` kall_tac >>
      qpat_x_assum `rb = _` kall_tac >> qpat_x_assum `jb = _` kall_tac >>
      fs[peak_emit_step_def, EVERY_APPEND, EVERY_MEM, DISJ_IMP_THM, FORALL_AND_THM, IN_DIFF, SUBSET_DEF] >>
      metis_tac[MEM]) >>
  suspend "join"
QED

Resume branch_pair_regions_at[join]:
  gen_tac >>
  qabbrev_tac `head = <|bb_label := h.cs_current_bb;bb_instructions := h.cs_current_insts|>` >>
  qabbrev_tac `lf = fn with fn_blocks := lowering_fragment_blocks ls lc` >>
  qabbrev_tac `rf = fn with fn_blocks := lowering_fragment_blocks rs right_closed` >>
  qabbrev_tac `whole = fn with fn_blocks := lowering_fragment_blocks a z` >>
  qabbrev_tac `protected = COMPL (compiler_labels_future ls.cs_next_label)` >>
  `whole.fn_blocks = head :: (lf.fn_blocks ++ rf.fn_blocks ++
     [<|bb_label := jb;bb_instructions := []|>])` by
    (mp_tac (Q.INST [`head_state` |-> `h`,`scope` |-> `a`,`then_label` |-> `lb`,
       `left_start` |-> `ls`,`old_head` |-> `oldh`,`left_end` |-> `lc`,
       `else_label` |-> `rb`,`right_start` |-> `rs`,`old_left` |-> `oldl`,
       `right_end` |-> `right_closed`,`exit_label` |-> `jb`,`final` |-> `z`,`join` |-> `T`]
       lowering_branch_fragments) >>
     simp[Abbr `head`, Abbr `lf`, Abbr `rf`, Abbr `whole`] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels whole)` by
    (qpat_x_assum `whole.fn_blocks = _` kall_tac >>
     simp[Abbr `whole`, fn_labels_def, lowering_fragment_labels_distinct]) >>
  `head.bb_label = a.cs_current_bb /\ set (bb_succs head) = {lb;rb}` by
    (Cases_on `a.cs_current_insts` >>
     simp[Abbr `head`, bb_succs_def, LAST_CONS_cond, LAST_APPEND_NOT_NIL,
          mk_inst_def, get_successors_def, is_terminator_def, get_label_def,
          MEM_nub, EXTENSION] >> metis_tac[]) >>
  `head.bb_label NOTIN compiler_labels_future a.cs_next_label` by
    (qpat_x_assum `compile_state_ok a` mp_tac >>
     simp[compile_state_ok_def, bound_labels_def, DISJOINT_ALT] >> metis_tac[]) >>
  `head.bb_label NOTIN compiler_labels_future ls.cs_next_label /\
   head.bb_label NOTIN compiler_labels_future rs.cs_next_label /\
   head.bb_label <> lb /\ head.bb_label <> rb /\ head.bb_label <> jb` by
    metis_tac[SUBSET_DEF] >>
  `!q. MEM q (fn_labels lf) ==> q IN bound_labels lc` by
    (simp[Abbr `lf`, fn_labels_def, MEM_MAP] >> metis_tac[lowering_fragment_bound_label]) >>
  `!q. MEM q (fn_labels rf) ==> q = rb \/ q IN compiler_labels_future rs.cs_next_label` by
    (`added_labels rs right_closed = added_labels rs re` by
       (qpat_assum `emit_inst JMP [Label jb] [] re = ((),right_closed)`
          (strip_assume_tac o MATCH_MP emit_inst_extends) >> simp[added_labels_def, all_blocks_def]) >>
     simp[Abbr `rf`, fn_labels_def, lowering_fragment_labels] >>
     fs[peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  `!p q. fn_cfg_edge rf p q ==> ~MEM q (fn_labels lf)` by
    (rpt strip_tac >> `q IN bound_labels lc` by metis_tac[] >>
     fs[Abbr `rf`, fn_cfg_edge_def, IN_DIFF, label_external_def, compile_state_ok_def, IN_DISJOINT] >>
     metis_tac[]) >>
  `!p q. fn_cfg_edge lf p q /\ MEM q (fn_labels rf) ==> q IN protected` by
    (rpt strip_tac >> fs[Abbr `lf`, fn_cfg_edge_def, IN_DIFF, label_external_def, Abbr `protected`] >>
     metis_tac[]) >>
  `!bb. MEM bb lf.fn_blocks \/ MEM bb rf.fn_blocks ==> ~MEM head.bb_label (bb_succs bb)` by
    (rpt strip_tac >> fs[Abbr `lf`, Abbr `rf`, IN_DIFF] >> metis_tac[]) >>
  `!q. MEM q (bb_succs head) ==> q IN protected` by
    (qpat_x_assum `set (bb_succs head) = _` (mp_tac o REWRITE_RULE [EXTENSION]) >>
     simp[Abbr `protected`, DISJ_IMP_THM, FORALL_AND_THM, fresh_label_output_in_future]) >>
  `~MEM head.bb_label (bb_succs head)` by
    (qpat_x_assum `set (bb_succs head) = _`
       (assume_tac o SIMP_RULE (srw_ss()) [EXTENSION]) >> metis_tac[]) >>
  `lowering_loop_regions protected lf` by simp[Abbr `protected`, Abbr `lf`] >>
  `lowering_loop_regions protected rf` by
    (irule lowering_loop_regions_exposed_subset >>
     qexists_tac `COMPL (compiler_labels_future rs.cs_next_label)` >>
     conj_tac >- metis_tac[markerTheory.Abbrev_def, SUBSET_DEF, IN_COMPL] >>
     metis_tac[markerTheory.Abbrev_def]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label)) whole`
    suffices_by simp[Abbr `whole`] >>
  match_mp_tac (Q.INST [`exit_label` |-> `jb`,`head` |-> `head`,`join` |-> `T`,
    `left` |-> `lf`,`right` |-> `rf`,`protected` |-> `protected`]
    lowering_branches_join_regions) >>
  asm_rewrite_tac [COND_CLAUSES] >>
  metis_tac[markerTheory.Abbrev_def, SUBSET_DEF, IN_COMPL]
QED

Finalise branch_pair_regions_at[local]

Theorem branch_pair_region_action:
  get_label cond = NONE /\ lowering_copy_region_action left /\ lowering_copy_region_action right ==>
  lowering_copy_region_action
    (do lb <- fresh_label ln;
        rb <- fresh_label rn;
        jb <- fresh_label jn;
        emit_inst JNZ [cond; Label lb; Label rb] [];
        new_block lb;
        left;
        emit_inst JMP [Label jb] [];
        new_block rb;
        right;
        emit_inst JMP [Label jb] [];
        new_block jb;
        comp_return result od)
Proof
  strip_tac >> simp[lowering_copy_region_action_def] >> gen_tac >> strip_tac >>
  Cases_on `(do lb <- fresh_label ln; rb <- fresh_label rn; jb <- fresh_label jn;
    emit_inst JNZ [cond; Label lb; Label rb] []; new_block lb; left;
    emit_inst JMP [Label jb] []; new_block rb; right;
    emit_inst JMP [Label jb] []; new_block jb; comp_return result od) a` >>
  drule branch_pair_emission >> strip_tac >> drule_all branch_pair_regions_at >> simp[bb_succs_def]
QED
