Theory sourceIfFirstRepeat
Ancestors
  loweringBranchFragments loweringForwardRegions loweringFirstRepeatFragments loweringFirstRepeatCompose
  firstRepeatTargetScope loweringCallBudgetHistory runtimePeakMemoryCode
  stmtLowering exprLowering vyperAST compileEnv context
  emitHelper emitHelperProps fragExec loweringStateRelDefs loweringShapeDefs asmSplice
  venomInst venomState venomWf list rich_list pred_set arithmetic

Triviality compile_if_fresh_branches:
  compile_stmt ce lc ty (If e xs ys) a = ((),final) ==>
  ?cond scope reserved head ts tl te es el ee then_label else_label exit_label oldh oldt.
    lower_value compile_expr ce (BaseT BoolT) e a = (cond,scope) /\
    then_label = fresh_label_output "then" scope.cs_next_label /\
    else_label = fresh_label_output "else" (scope.cs_next_label + 1) /\
    exit_label = fresh_label_output "if_exit" (scope.cs_next_label + 2) /\
    reserved = scope with cs_next_label := scope.cs_next_label + 3 /\
    emit_inst JNZ [cond; Label then_label; Label else_label] [] reserved = ((),head) /\
    new_block then_label head = (oldh,ts) /\
    compile_stmts ce lc ty xs ts = ((),tl) /\
    (if block_is_terminated tl then te = tl
     else emit_inst JMP [Label exit_label] [] tl = ((),te)) /\
    new_block else_label te = (oldt,es) /\
    compile_stmts ce lc ty ys es = ((),el) /\
    (if block_is_terminated el then ee = el
     else emit_inst JMP [Label exit_label] [] el = ((),ee)) /\
    (if ~block_is_terminated tl \/ ~block_is_terminated el then
       ?olde. new_block exit_label ee = (olde,final)
     else final = ee)
Proof
  PURE_REWRITE_TAC [Once compile_stmt_def] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_get_def, comp_return_def,
       fresh_label_def, emit_jmp_if_not_terminated_def] >>
  rpt (pairarg_tac >> simp[]) >>
  (fn (asl, w) =>
    MAP_EVERY (fn v => Cases_on `^v`)
      (filter (fn v => type_of v = oneSyntax.one_ty) (free_varsl (w :: asl))) (asl,w)) >>
  rename1 `lower_value compile_expr ce (BaseT BoolT) e a = (cond,scope)` >>
  rename1 `emit_inst JNZ _ _ _ = ((),head)` >>
  rename1 `new_block _ head = (oldh,ts)` >>
  rename1 `compile_stmts ce lc ty xs ts = ((),tl)` >>
  rename1 `new_block _ te = (oldt,es)` >>
  rename1 `compile_stmts ce lc ty ys es = ((),el)` >>
  rename1 `(if block_is_terminated el then _ else _) el = ((),ee)` >>
  strip_tac >>
  qexistsl_tac [`te`,`es`,`el`,`ee`,`oldt`] >>
  Cases_on `block_is_terminated tl` >> Cases_on `block_is_terminated el` >>
  fs[comp_bind_def, comp_return_def] >>
  pairarg_tac >> gvs[]
QED

Triviality if_arm_start_scope:
  new_block lbl before = (old,start) /\ compile_state_ok before /\
  label_external before lbl /\ lbl NOTIN allowed /\
  DISJOINT allowed (bound_labels before) /\
  DISJOINT allowed (compiler_labels_future before.cs_next_label) ==>
  compile_state_ok start /\ start.cs_current_bb = lbl /\ start.cs_current_insts = [] /\
  start.cs_next_label = before.cs_next_label /\
  DISJOINT allowed (bound_labels start) /\
  DISJOINT allowed (compiler_labels_future start.cs_next_label)
Proof
  strip_tac >> drule_all compile_state_ok_new_block >> strip_tac >>
  drule new_block_props >> simp[DISJOINT_INSERT]
QED

Triviality branch_head_targets:
  inst_shape_ok (mk_inst id JNZ [cond; Label tl; Label el] []) ==>
  set (bb_succs <|bb_label := lbl;
    bb_instructions := prefix ++ [mk_inst id JNZ [cond; Label tl; Label el] []]|>) = {tl;el}
Proof
  strip_tac >> drule inst_shape_ok_full_targets >> strip_tac >>
  Cases_on `prefix` >>
  fs[bb_succs_def, LAST_APPEND_NOT_NIL, LAST_CONS_cond, EXTENSION, MEM_REVERSE, MEM_nub] >>
  PURE_REWRITE_TAC [extend_window_targets_def, mk_inst_def] >>
  simp_tac (srw_ss()) [get_successors_def, get_label_def, is_terminator_def]
QED

Triviality fragment_label_bound:
  cs_extends a b ==>
  set (MAP (\bb. bb.bb_label) (lowering_fragment_blocks a b)) SUBSET bound_labels b
Proof
  strip_tac >> drule lowering_fragment_labels >> strip_tac >>
  drule lowering_bound_labels_append >> strip_tac >>
  qpat_x_assum `bound_labels b = _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp[bound_labels_def, SUBSET_DEF] >> metis_tac[]
QED

Triviality reserved_if_labels:
  compile_state_ok scope /\
  DISJOINT allowed (bound_labels scope) /\
  DISJOINT allowed (compiler_labels_future scope.cs_next_label) /\
  reserved = scope with cs_next_label := scope.cs_next_label + 3 /\
  t = fresh_label_output "then" scope.cs_next_label /\
  e = fresh_label_output "else" (scope.cs_next_label + 1) /\
  j = fresh_label_output "if_exit" (scope.cs_next_label + 2) ==>
  compile_state_ok reserved /\ bound_labels reserved = bound_labels scope /\
  label_external reserved t /\ label_external reserved e /\ label_external reserved j /\
  DISJOINT allowed (compiler_labels_future reserved.cs_next_label) /\
  t NOTIN allowed /\ e NOTIN allowed /\ j NOTIN allowed /\
  t <> e /\ e <> j /\ t <> j
Proof
  strip_tac >>
  `bound_labels reserved = bound_labels scope /\
   reserved.cs_next_label = scope.cs_next_label + 3` by simp[bound_labels_def] >>
  `compiler_labels_future reserved.cs_next_label SUBSET
   compiler_labels_future scope.cs_next_label` by simp[compiler_labels_future_antimono] >>
  `!l. l IN compiler_labels_future scope.cs_next_label ==> l NOTIN bound_labels scope /\ l NOTIN allowed` by
    (fs[compile_state_ok_def, IN_DISJOINT] >> metis_tac[]) >>
  `!suffix k. scope.cs_next_label <= k /\ k < scope.cs_next_label + 3 ==>
    label_external reserved (fresh_label_output suffix k) /\
    fresh_label_output suffix k NOTIN allowed` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!l. l IN compiler_labels_future _ ==> _`
       (qspec_then `fresh_label_output suffix k` mp_tac) >>
     simp[label_external_def, fresh_label_output_in_future] >> decide_tac) >>
  `compile_state_ok reserved /\ DISJOINT allowed (compiler_labels_future reserved.cs_next_label)` by
    (qpat_x_assum `compiler_labels_future reserved.cs_next_label SUBSET _` mp_tac >>
     fs[compile_state_ok_def, bound_labels_def, DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `!suffix k. _`
    (fn th => map_every (mp_tac o C Q.SPECL th)
      [[`"then"`,`scope.cs_next_label`],
       [`"else"`,`scope.cs_next_label + 1`],
       [`"if_exit"`,`scope.cs_next_label + 2`]]) >>
  simp[] >> rpt strip_tac >> metis_tac[fresh_label_output_inj,
    DECIDE ``n <> n+1 /\ n <> n+2 /\ n+1 <> n+2``]
QED

Theorem shaped_branch_header:
  cs_extends scope final /\ EVERY inst_shape_ok (state_insts final) /\
  lowering_fragment_blocks scope final = header :: blocks /\
  header.bb_instructions = prefix ++ [mk_inst id JNZ [cond; Label tl; Label el] []] ==>
  set (bb_succs header) = {tl;el}
Proof
  strip_tac >> drule lowering_fragment_block_stream >> strip_tac >>
  `inst_shape_ok (mk_inst id JNZ [cond; Label tl; Label el] [])` by
    (qpat_x_assum `EVERY inst_shape_ok _` mp_tac >>
     simp[state_insts_def, MAP_APPEND, EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `header = <|bb_label := header.bb_label;
              bb_instructions := prefix ++ [mk_inst id JNZ [cond; Label tl; Label el] []]|>` by
    simp[basic_block_component_equality] >>
  pop_assum SUBST1_TAC >> irule branch_head_targets >> metis_tac[]
QED

Triviality if_fragment_targets:
  set (bb_succs header) = {then_label;else_label} /\
  then_label IN future /\ else_label IN future /\ exit_label IN future /\
  (!bb q. MEM bb left /\ MEM q (bb_succs bb) ==>
    q = exit_label \/ q IN allowed \/ q IN fl DIFF gl) /\
  (!bb q. MEM bb right /\ MEM q (bb_succs bb) ==>
    q = exit_label \/ q IN allowed \/ q IN fr DIFF gr) /\
  fl SUBSET future /\ fr SUBSET future ==>
  !bb q. MEM bb (header :: (left ++ right ++
      if join then [<|bb_label := exit_label; bb_instructions := []|>] else [])) /\
    MEM q (bb_succs bb) ==> q IN future \/ q IN allowed
Proof
  strip_tac >> Cases_on `join` >> simp[MEM_APPEND] >>
  rpt strip_tac >> gvs[bb_succs_def] >> fs[EXTENSION, SUBSET_DEF, IN_DIFF] >> metis_tac[]
QED

Theorem compile_if_shaped_regions:
  compile_stmt ce lc ty (If e xs ys) a = ((),final) /\
  compile_state_ok final /\ EVERY inst_shape_ok (state_insts final) /\
  (!cond scope. lower_value compile_expr ce (BaseT BoolT) e a = (cond,scope) /\
    cs_extends scope final ==>
    compile_state_ok scope /\ DISJOINT allowed (bound_labels scope) /\
    DISJOINT allowed (compiler_labels_future scope.cs_next_label)) /\
  (!ss start last. (ss = xs \/ ss = ys) /\
    compile_stmts ce lc ty ss start = ((),last) /\
    compile_state_ok start /\ start.cs_current_insts = [] /\ cs_extends last final /\
    DISJOINT allowed (bound_labels start) /\
    DISJOINT allowed (compiler_labels_future start.cs_next_label) ==>
    peak_emit_step allowed start last /\
    EVERY (\lbl. lbl IN compiler_labels_future start.cs_next_label) (added_labels start last) /\
    lowering_loop_regions (COMPL (compiler_labels_future start.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks start last)) /\
  (!ss start last. (ss = xs \/ ss = ys) /\ compile_stmts ce lc ty ss start = ((),last) ==>
    cs_extends start last) ==>
  ?cond scope. lower_value compile_expr ce (BaseT BoolT) e a = (cond,scope) /\
    cs_extends scope final /\
    (!bb q. MEM bb (lowering_fragment_blocks scope final) /\ MEM q (bb_succs bb) ==>
      q IN compiler_labels_future scope.cs_next_label \/ q IN allowed) /\
    lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks scope final)
Proof
  strip_tac >> drule compile_if_fresh_branches >> strip_tac >>
  `cs_extends scope reserved` by (simp[cs_extends_def] >> qexists_tac `[]` >> simp[]) >>
  `cs_extends reserved head` by metis_tac[cs_appends_emit_helpers, cs_appends_def] >>
  `cs_extends head ts /\ cs_extends te es` by metis_tac[cs_extends_new_block] >>
  `cs_extends ts tl /\ cs_extends es el` by metis_tac[] >>
  `cs_extends tl te /\ cs_extends el ee` by
    (Cases_on `block_is_terminated tl` >> Cases_on `block_is_terminated el` >>
     fs[] >> metis_tac[cs_appends_emit_helpers, cs_appends_def, cs_extends_refl]) >>
  `cs_extends ee final` by
    (Cases_on `~block_is_terminated tl \/ ~block_is_terminated el` >>
     fs[] >> metis_tac[cs_extends_refl, cs_extends_new_block]) >>
  `cs_extends el final /\ cs_extends es final` by metis_tac[cs_extends_trans] >>
  `cs_extends tl final /\ cs_extends te final` by metis_tac[cs_extends_trans] >>
  `cs_extends scope final` by metis_tac[cs_extends_trans] >>
  qpat_x_assum `!cond scope. lower_value _ _ _ _ _ = _ /\ _ ==> _` drule_all >> strip_tac >>
  drule_all reserved_if_labels >> strip_tac >>
  drule_all compile_state_ok_emit_inst >> strip_tac >>
  `label_external head then_label /\ label_external head else_label /\
   label_external head exit_label /\ DISJOINT allowed (bound_labels head) /\
   DISJOINT allowed (compiler_labels_future head.cs_next_label)` by
    gvs[label_external_def] >>
  `compile_state_ok ts /\ ts.cs_current_bb = then_label /\ ts.cs_current_insts = [] /\
   ts.cs_next_label = head.cs_next_label /\ DISJOINT allowed (bound_labels ts) /\
   DISJOINT allowed (compiler_labels_future ts.cs_next_label)` by
    (drule_all (Q.INST [`lbl` |-> `then_label`] if_arm_start_scope) >> simp[]) >>
  `bound_labels ts = then_label INSERT bound_labels head` by
    (qpat_assum `new_block then_label head = _` (mp_tac o MATCH_MP new_block_props) >>
     simp[bound_labels_def]) >>
  `label_external ts else_label /\ label_external ts exit_label` by
    gvs[label_external_def] >>
  qpat_assum `!ss start last. _ ==> peak_emit_step _ start last /\ _`
    (qspecl_then [`xs`,`ts`,`tl`] mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `label_external tl else_label` by metis_tac[lowering_branch_reserved_label_external] >>
  `cs_extends ts te /\ compile_state_ok te /\ bound_labels te = bound_labels tl /\
   te.cs_next_label = tl.cs_next_label /\
   lowering_loop_regions (COMPL (compiler_labels_future ts.cs_next_label) UNION allowed)
     (fn with fn_blocks := lowering_fragment_blocks ts te) /\
   (!bb q. MEM bb (lowering_fragment_blocks ts te) /\ MEM q (bb_succs bb) ==>
     q = exit_label \/ q IN allowed \/ q IN
       compiler_labels_future ts.cs_next_label DIFF compiler_labels_future te.cs_next_label)` by
    (irule lowering_branch_close_scoped >> simp[]) >>
  `label_external te else_label /\ label_external te exit_label` by
    (fs[label_external_def] >> metis_tac[lowering_branch_reserved_label_external, label_external_def]) >>
  `ts.cs_next_label <= te.cs_next_label` by
    (qpat_assum `peak_emit_step allowed ts tl`
       (assume_tac o cj 2 o REWRITE_RULE [peak_emit_step_def]) >>
     metis_tac[]) >>
  `DISJOINT allowed (bound_labels te) /\
   DISJOINT allowed (compiler_labels_future te.cs_next_label)` by
    (conj_tac >- metis_tac[lowering_open_regions_preserve_scope] >>
     metis_tac[compiler_labels_future_antimono, SUBSET_DEF, IN_DISJOINT]) >>
  `compile_state_ok es /\ es.cs_current_bb = else_label /\ es.cs_current_insts = [] /\
   es.cs_next_label = te.cs_next_label /\ DISJOINT allowed (bound_labels es) /\
   DISJOINT allowed (compiler_labels_future es.cs_next_label)` by
    (drule_all (Q.INST [`lbl` |-> `else_label`] if_arm_start_scope) >> simp[]) >>
  `bound_labels es = else_label INSERT bound_labels te` by
    (qpat_x_assum `new_block else_label te = _` (mp_tac o MATCH_MP new_block_props) >>
     strip_tac >> gvs[bound_labels_def]) >>
  `label_external es exit_label` by gvs[label_external_def] >>
  qpat_assum `!ss start last. _ ==> peak_emit_step _ start last /\ _`
    (qspecl_then [`ys`,`es`,`el`] mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `cs_extends es ee /\ compile_state_ok ee /\ bound_labels ee = bound_labels el /\
   ee.cs_next_label = el.cs_next_label /\
   lowering_loop_regions (COMPL (compiler_labels_future es.cs_next_label) UNION allowed)
     (fn with fn_blocks := lowering_fragment_blocks es ee) /\
   (!bb q. MEM bb (lowering_fragment_blocks es ee) /\ MEM q (bb_succs bb) ==>
     q = exit_label \/ q IN allowed \/ q IN
       compiler_labels_future es.cs_next_label DIFF compiler_labels_future ee.cs_next_label)` by
    (irule lowering_branch_close_scoped >> simp[]) >>
  suspend "join"
QED

Resume compile_if_shaped_regions[join]:
  qabbrev_tac `header = <|bb_label := head.cs_current_bb; bb_instructions := head.cs_current_insts|>` >>
  qabbrev_tac `left = fn with fn_blocks := lowering_fragment_blocks ts te` >>
  qabbrev_tac `right = fn with fn_blocks := lowering_fragment_blocks es ee` >>
  qabbrev_tac `whole = fn with fn_blocks := lowering_fragment_blocks scope final` >>
  qabbrev_tac `protected = COMPL (compiler_labels_future ts.cs_next_label) UNION allowed` >>
  `whole.fn_blocks = header :: (left.fn_blocks ++ right.fn_blocks ++
    if ~block_is_terminated tl \/ ~block_is_terminated el then
       [<|bb_label := exit_label; bb_instructions := []|>] else [])` by
    (mp_tac (Q.INST [`head_state` |-> `head`,`scope` |-> `scope`,
       `then_label` |-> `then_label`,`left_start` |-> `ts`,`old_head` |-> `oldh`,
       `left_end` |-> `te`,`else_label` |-> `else_label`,`right_start` |-> `es`,
       `old_left` |-> `oldt`,`right_end` |-> `ee`,`exit_label` |-> `exit_label`,
       `final` |-> `final`,`join` |-> `~block_is_terminated tl \/ ~block_is_terminated el`]
       lowering_branch_fragments) >>
     impl_tac >- gvs[] >>
     simp[Abbr `whole`, Abbr `header`, Abbr `left`, Abbr `right`]) >>
  `ALL_DISTINCT (fn_labels whole)` by
    (qpat_x_assum `whole.fn_blocks = _` kall_tac >>
     simp[Abbr `whole`, fn_labels_def, lowering_fragment_labels_distinct]) >>
  `set (bb_succs header) = {then_label;else_label}` by
    (irule shaped_branch_header >> conj_tac
     >- (qexistsl_tac [`cond`,`reserved.cs_next_id`,`reserved.cs_current_insts`] >>
         qpat_assum `emit_inst JNZ _ _ reserved = _` (assume_tac o MATCH_MP emit_inst_extends) >>
         gvs[Abbr `header`]) >>
     qexistsl_tac [`TL whole.fn_blocks`,`final`,`scope`] >>
     `lowering_fragment_blocks scope final = whole.fn_blocks` by
       (qpat_x_assum `whole.fn_blocks = _` kall_tac >> simp[Abbr `whole`]) >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
  `header.bb_label = scope.cs_current_bb` by simp[Abbr `header`] >>
  `header.bb_label IN bound_labels scope` by simp[bound_labels_def] >>
  `header.bb_label IN bound_labels head` by metis_tac[] >>
  `header.bb_label IN bound_labels te /\ header.bb_label IN bound_labels es` by
    metis_tac[lowering_bound_labels_append, IN_UNION, IN_INSERT] >>
  `header.bb_label NOTIN compiler_labels_future ts.cs_next_label /\
   header.bb_label NOTIN compiler_labels_future es.cs_next_label /\
   header.bb_label NOTIN allowed` by
    (qpat_assum `compile_state_ok head`
       (assume_tac o cj 1 o REWRITE_RULE [compile_state_ok_def]) >>
     qpat_assum `compile_state_ok es`
       (assume_tac o cj 1 o REWRITE_RULE [compile_state_ok_def]) >>
     metis_tac[IN_DISJOINT]) >>
  `set (fn_labels left) SUBSET bound_labels te` by
    (simp[Abbr `left`, fn_labels_def] >> metis_tac[fragment_label_bound]) >>
  `!q. MEM q (fn_labels right) ==> q = else_label \/ q IN compiler_labels_future es.cs_next_label` by
    (simp[Abbr `right`, fn_labels_def] >>
     `MAP (\bb. bb.bb_label) (lowering_fragment_blocks es ee) = es.cs_current_bb :: added_labels es ee` by
       metis_tac[lowering_fragment_labels] >>
     `added_labels es ee = added_labels es el` by
       (Cases_on `block_is_terminated el` >> fs[] >>
        imp_res_tac emit_inst_extends >> fs[added_labels_def, all_blocks_def]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qexistsl_tac [`cond`,`scope`] >> simp[] >>
  conj_tac >-
    (`scope.cs_next_label <= ts.cs_next_label` by simp[] >>
     `ts.cs_next_label <= es.cs_next_label` by
       (qpat_assum `peak_emit_step allowed ts tl` (mp_tac o REWRITE_RULE [peak_emit_step_def]) >>
        simp[]) >>
     `compiler_labels_future ts.cs_next_label SUBSET compiler_labels_future scope.cs_next_label /\
      compiler_labels_future es.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
       (rpt conj_tac >> irule compiler_labels_future_antimono >> metis_tac[LESS_EQ_TRANS]) >>
     mp_tac (Q.INST [`future` |-> `compiler_labels_future scope.cs_next_label`,
       `left` |-> `lowering_fragment_blocks ts te`, `right` |-> `lowering_fragment_blocks es ee`,
       `fl` |-> `compiler_labels_future ts.cs_next_label`, `gl` |-> `compiler_labels_future te.cs_next_label`,
       `fr` |-> `compiler_labels_future es.cs_next_label`, `gr` |-> `compiler_labels_future ee.cs_next_label`,
       `join` |-> `~block_is_terminated tl \/ ~block_is_terminated el`] if_fragment_targets) >>
     impl_tac >-
       (simp[fresh_label_output_in_future] >> rpt conj_tac >> rpt gen_tac >>
        all_tac >~ [`MEM bb (lowering_fragment_blocks ts te)`] >-
          (qpat_assum `!bb q. MEM bb (lowering_fragment_blocks ts te) /\ _ ==> _`
             (qspecl_then [`bb`,`q`] mp_tac) >> simp[IN_DIFF]) >>
        qpat_assum `!bb q. MEM bb (lowering_fragment_blocks es ee) /\ _ ==> _`
          (qspecl_then [`bb`,`q`] mp_tac) >> simp[IN_DIFF]) >>
     `lowering_fragment_blocks scope final = whole.fn_blocks` by
       (qpat_x_assum `whole.fn_blocks = _` kall_tac >> simp[Abbr `whole`]) >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `whole.fn_blocks = header :: _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[Abbr `left`, Abbr `right`] >> metis_tac[]) >>
  `lowering_loop_regions (COMPL (compiler_labels_future scope.cs_next_label) UNION allowed) whole`
    suffices_by simp[Abbr `whole`] >>
  suspend "compose"
QED

Resume compile_if_shaped_regions[compose]:
  `!p q. fn_cfg_edge left p q ==> q NOTIN compiler_labels_future es.cs_next_label` by
    (fs[fn_cfg_edge_def, Abbr `left`, label_external_def, IN_DIFF, IN_DISJOINT] >> metis_tac[]) >>
  `!p q. fn_cfg_edge right p q ==> ~MEM q (fn_labels left)` by
    (rpt strip_tac >>
     `q IN bound_labels te` by fs[SUBSET_DEF] >>
     fs[fn_cfg_edge_def, Abbr `right`, compile_state_ok_def, label_external_def,
        IN_DIFF, IN_DISJOINT] >> metis_tac[]) >>
  `!bb. MEM bb left.fn_blocks \/ MEM bb right.fn_blocks ==>
     ~MEM header.bb_label (bb_succs bb)` by
    (rpt strip_tac >>
     fs[Abbr `left`, Abbr `right`, label_external_def, IN_DIFF] >> metis_tac[]) >>
  `compiler_labels_future es.cs_next_label SUBSET compiler_labels_future ts.cs_next_label /\
   compiler_labels_future ts.cs_next_label SUBSET compiler_labels_future scope.cs_next_label` by
    (conj_tac
     >- metis_tac[compiler_labels_future_antimono] >>
     irule compiler_labels_future_antimono >> simp[]) >>
  `!q. MEM q (bb_succs header) ==> q IN protected` by
    (gen_tac >> strip_tac >>
     qpat_assum `set (bb_succs header) = _` (mp_tac o Q.SPEC `q` o REWRITE_RULE [EXTENSION]) >>
     simp[Abbr `protected`, fresh_label_output_in_future] >> strip_tac >> gvs[fresh_label_output_in_future]) >>
  `~MEM header.bb_label (bb_succs header)` by
    (qpat_assum `set (bb_succs header) = _`
       (mp_tac o Q.SPEC `header.bb_label` o REWRITE_RULE [EXTENSION]) >>
     `header.bb_label <> then_label /\ header.bb_label <> else_label` by
       metis_tac[label_external_def] >>
     simp[]) >>
  `lowering_loop_regions protected right` by
    (irule lowering_loop_regions_exposed_subset >>
     qexists_tac `COMPL (compiler_labels_future es.cs_next_label) UNION allowed` >>
     qpat_x_assum `compiler_labels_future es.cs_next_label SUBSET compiler_labels_future ts.cs_next_label`
       mp_tac >>
     simp[Abbr `protected`, Abbr `right`, SUBSET_DEF] >> metis_tac[]) >>
  `!p q. fn_cfg_edge left p q /\ MEM q (fn_labels right) ==> q IN protected` by
    (rpt strip_tac >>
     `q = else_label` by metis_tac[] >>
     `MEM else_label (bb_succs header)` by
       (qpat_assum `set (bb_succs header) = _`
         (mp_tac o Q.SPEC `else_label` o REWRITE_RULE [EXTENSION]) >>
        simp[]) >>
     metis_tac[]) >>
  `(COMPL (compiler_labels_future scope.cs_next_label) UNION allowed) SUBSET protected` by
    (qpat_x_assum `compiler_labels_future ts.cs_next_label SUBSET compiler_labels_future scope.cs_next_label`
       mp_tac >>
     simp[Abbr `protected`, SUBSET_DEF] >> metis_tac[]) >>
  match_mp_tac (Q.INST [`exit_label` |-> `exit_label`, `head` |-> `header`,
    `join` |-> `~block_is_terminated tl \/ ~block_is_terminated el`,
    `left` |-> `left`,`right` |-> `right`,`protected` |-> `protected`]
    lowering_branches_join_regions) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise compile_if_shaped_regions
