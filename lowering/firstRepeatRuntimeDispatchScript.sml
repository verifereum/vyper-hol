Theory firstRepeatRuntimeDispatch
Ancestors
  firstRepeatModuleBodies firstRepeatPackageStep firstRepeatFunction guardedLoweringRegions
  guardedScalarRegions firstRepeatStmtScope loweringFirstRepeatFragments firstRepeatTargetScope
  runtimePeakMemoryCode externalEntryShape moduleLowering compileEnv context loweringShapeDefs venomState
  loweringStateRelDefs emitHelperProps emitHelper fragFuel fragExec venomInst venomWf list pred_set pair
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Theorem package_fresh_label_scope:
  compile_state_ok a /\ fresh_label suffix a = (k,b) ==>
  cs_extends a b /\ compile_state_ok b /\ label_external b k /\
  (!l. label_external a l ==> l <> k /\ label_external b l)
Proof
  strip_tac >> drule_all (cj 14 peak_target_emit_step_rules) >> strip_tac >>
  fs[peak_target_emit_step_def, label_external_def, fresh_label_def, bound_labels_def] >>
  qpat_assum `a with cs_next_label := _ = b` (SUBST_ALL_TAC o SYM) >>
  `compiler_labels_future (a.cs_next_label + 1) SUBSET compiler_labels_future a.cs_next_label` by
    simp[compiler_labels_future_antimono] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality package_effect_prefix_guarded:
  guarded_lowering_region_action m /\ m a = (x,b) /\
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  package_loop_step allowed binds b c /\
  DISJOINT allowed (bound_labels b) /\ EVERY inst_shape_ok (state_insts c) ==>
  package_loop_step allowed binds a c
Proof
  strip_tac >>
  `EVERY inst_shape_ok (state_insts b)` by
    (fs[package_loop_step_def] >> metis_tac[first_repeat_state_shape_prefix]) >>
  `package_loop_step {} {} a b` by
    (mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`, `m` |-> `m`]
       scoped_body_package_loop_step) >> simp[guarded_scoped_action]) >>
  mp_tac (Q.INST [`left` |-> `{} : string -> bool`, `left_binds` |-> `{} : string -> bool`,
      `right` |-> `allowed`, `right_binds` |-> `binds`] package_loop_step_compose) >> simp[]
QED

Theorem package_jnz_open:
  compile_state_ok a /\ label_external a k /\ label_external a l /\ get_label cond = NONE ==>
  package_loop_step {k;l} {k} a (SND (new_block k (SND (emit_inst JNZ [cond;Label k;Label l] [] a)))) /\
  bb_succs <|bb_label := (SND (new_block k (SND (emit_inst JNZ [cond;Label k;Label l] [] a)))).cs_current_bb;
             bb_instructions := (SND (new_block k (SND (emit_inst JNZ [cond;Label k;Label l] [] a)))).cs_current_insts|> = []
Proof
  strip_tac >>
  qabbrev_tac `b = SND (emit_inst JNZ [cond;Label k;Label l] [] a)` >>
  `emit_inst JNZ [cond;Label k;Label l] [] a = ((),b)` by
    (simp[Abbr `b`] >> Cases_on `emit_inst JNZ [cond;Label k;Label l] [] a` >> simp[oneTheory.one]) >>
  `package_loop_step {k;l} {} a b` by
    (irule package_loop_step_emit >> fs[label_external_def, IN_DISJOINT] >>
     qexistsl_tac [`JNZ`, `[cond;Label k;Label l]`, `[] : string list`] >>
     simp[mk_inst_def, get_successors_def, get_label_def, is_terminator_def]) >>
  `label_external b k` by metis_tac[package_loop_current_scope, NOT_IN_EMPTY] >>
  drule_all package_loop_step_add_block >> simp[]
QED

Theorem package_selector_case:
  compile_state_ok a /\ label_external a k /\ k NOTIN targets /\
  (!l. l IN targets ==> label_external a l) /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  (!s. compile_state_ok s /\
    bb_succs <|bb_label := s.cs_current_bb; bb_instructions := s.cs_current_insts|> = [] /\
    (!l. l IN targets ==> label_external s l) /\ EVERY inst_shape_ok (state_insts (SND (code s))) ==>
    package_loop_step targets {} s (SND (code s))) /\
  EVERY inst_shape_ok (state_insts (SND (compile_selector_case method sel k code a))) ==>
  package_loop_step (k INSERT targets) {k} a (SND (compile_selector_case method sel k code a)) /\
  bb_succs
    <|bb_label := (SND (compile_selector_case method sel k code a)).cs_current_bb;
      bb_instructions := (SND (compile_selector_case method sel k code a)).cs_current_insts|> = []
Proof
  simp[compile_selector_case_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, UNCURRY] >>
  Cases_on `emit_op EQ [method;Lit (n2w sel)] a` >> rename1 `emit_op EQ _ a = (eq,p)` >>
  Cases_on `fresh_label "next" p` >> rename1 `fresh_label "next" p = (next,b)` >>
  simp[] >> strip_tac >>
  qabbrev_tac `start = SND (new_block k (SND (emit_inst JNZ [eq;Label k;Label next] [] b)))` >>
  qabbrev_tac `fin = SND (code (start : compile_state))` >>
  qabbrev_tac `z = SND (new_block next fin)` >>
  `guarded_lowering_region_action (emit_op EQ [method;Lit (n2w sel)])` by
    simp[guarded_emit_op_void] >>
  `compile_state_ok p /\
    label_external p k /\ (!l. l IN targets ==> label_external p l)` by
    (drule_all compile_state_ok_emit_op >> simp[] >> strip_tac >>
     fs[label_external_def]) >>
  `get_label eq = NONE` by (drule emitted_insts_emit_op >> simp[get_label_def]) >>
  drule_all package_fresh_label_scope >> strip_tac >>
  `package_loop_step {k;next} {k} b start /\
   bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = []` by
    (simp[Abbr `start`] >> irule package_jnz_open >> metis_tac[]) >>
  `package_loop_step targets {} start fin` by
    (`compile_state_ok start` by fs[package_loop_step_def] >>
     `!l. l IN targets ==> label_external start l` by
       metis_tac[package_loop_current_scope, IN_SING] >>
     `EVERY inst_shape_ok (state_insts fin)` by
       (irule first_repeat_state_shape_prefix >> qexists_tac `z` >> simp[Abbr `z`] >>
        Cases_on `new_block next fin` >> metis_tac[cs_extends_new_block, SND]) >>
     qpat_assum `!s. compile_state_ok s /\ _ ==> _` (mp_tac o Q.SPEC `start`) >>
     simp[Abbr `fin`]) >>
  `DISJOINT targets (bound_labels start) /\
   DISJOINT {k;next} (compiler_labels_future b.cs_next_label)` by
    (simp[IN_DISJOINT] >> metis_tac[package_loop_current_scope, label_external_def, IN_SING, IN_INSERT]) >>
  `package_loop_step ({k;next} UNION targets) {k} b fin` by
    (mp_tac (Q.INST [`left` |-> `{k;next}`, `right` |-> `targets`,
         `a` |-> `b`, `b` |-> `start`, `c` |-> `fin`,
         `left_binds` |-> `{k}`, `right_binds` |-> `{} : string -> bool`] package_loop_step_compose) >>
     simp[]) >>
  `label_external fin next` by metis_tac[package_loop_current_scope, IN_SING] >>
  `package_loop_step (next INSERT (k INSERT targets)) {next;k} b z /\
   bb_succs <|bb_label := z.cs_current_bb; bb_instructions := z.cs_current_insts|> = []` by
    (mp_tac (Q.INST [`a` |-> `b`, `b` |-> `fin`, `allowed` |-> `{k;next} UNION targets`,
        `binds` |-> `{k}`, `k` |-> `next`] package_loop_step_add_block) >>
     simp[Abbr `z`, INSERT_COMM, INSERT_UNION_EQ]) >>
  `k <> next` by metis_tac[] >>
  `package_loop_step (k INSERT targets) {k} p z` by
    (mp_tac (Q.INST [`a` |-> `p`, `mid` |-> `b`, `b` |-> `z`, `k` |-> `next`,
         `s` |-> `"next"`, `allowed` |-> `k INSERT targets`, `binds` |-> `{next;k}`]
       package_loop_step_fresh) >> simp[DELETE_INSERT, DELETE_NON_ELEMENT_RWT]) >>
  simp[] >> match_mp_tac (Q.INST [`m` |-> `emit_op EQ [method;Lit (n2w sel)]`,
     `b` |-> `p`, `x` |-> `eq`] (INST_TYPE [alpha |-> ``:operand``] package_effect_prefix_guarded)) >>
  simp[IN_DISJOINT, Abbr `z`, Abbr `fin`, Abbr `start`] >>
  metis_tac[label_external_def]
QED

Triviality guarded_dispatch_ops:
  guarded_lowering_region_action
    (do cds <- emit_op CALLDATASIZE [];
        cmp <- emit_op LT [cds;Lit 4w];
        emit_op ISZERO [cmp]
     od) /\
  guarded_lowering_region_action
    (do raw <- emit_op CALLDATALOAD [Lit 0w];
        emit_op SHR [Lit 224w;raw]
     od)
Proof
  rpt (FIRST [conj_tac, gen_tac, match_mp_tac guarded_lowering_region_action_bind,
              CHANGED_TAC (simp[guarded_emit_op_void])])
QED

Triviality dispatch_ops_scope:
  (do cds <- emit_op CALLDATASIZE [];
      cmp <- emit_op LT [cds;Lit 4w];
      emit_op ISZERO [cmp]
   od) a = (v,b) /\ compile_state_ok a ==>
  compile_state_ok b /\ bound_labels b = bound_labels a /\
  b.cs_next_label = a.cs_next_label /\ get_label v = NONE
Proof
  simp[comp_bind_def] >> rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac compile_state_ok_emit_op >> simp[] >>
  drule emitted_insts_emit_op >> simp[get_label_def]
QED

Theorem package_linear_dispatch_prefix:
  compile_state_ok a /\ label_external a fb /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts (SND (compile_linear_dispatch_prefix fb a))) ==>
  package_loop_step {fb} {} a (SND (compile_linear_dispatch_prefix fb a)) /\
  bb_succs
    <|bb_label := (SND (compile_linear_dispatch_prefix fb a)).cs_current_bb;
      bb_instructions := (SND (compile_linear_dispatch_prefix fb a)).cs_current_insts|> = []
Proof
  qabbrev_tac `setup = do cds <- emit_op CALLDATASIZE [];
                         cmp <- emit_op LT [cds;Lit 4w];
                         emit_op ISZERO [cmp] od` >>
  qabbrev_tac `tail = do raw <- emit_op CALLDATALOAD [Lit 0w];
                         emit_op SHR [Lit 224w;raw] od` >>
  `compile_linear_dispatch_prefix fb =
    comp_bind setup (\v. do k <- fresh_label "dispatch";
                           emit_inst JNZ [v;Label k;Label fb] [];
                           new_block k;
                           tail od)` by
    simp[compile_linear_dispatch_prefix_def, Abbr `setup`, Abbr `tail`, comp_bind_assoc] >>
  asm_rewrite_tac [] >>
  simp[comp_bind_def, comp_ignore_bind_def, UNCURRY] >>
  Cases_on `setup a` >> rename1 `setup a = (v,p)` >>
  Cases_on `fresh_label "dispatch" p` >> rename1 `fresh_label "dispatch" p = (k,b)` >>
  simp[] >> strip_tac >>
  qabbrev_tac `start = SND (new_block k (SND (emit_inst JNZ [v;Label k;Label fb] [] b)))` >>
  qabbrev_tac `z = SND ((tail : operand compiler) start)` >>
  `compile_state_ok p /\ label_external p fb /\ get_label v = NONE` by
    (mp_tac (Q.INST [`b` |-> `p`] dispatch_ops_scope) >>
     qpat_assum `Abbrev (setup = _)`
       (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[] >> fs[label_external_def]) >>
  drule_all package_fresh_label_scope >> strip_tac >>
  `label_external b fb` by metis_tac[] >>
  `package_loop_step {k;fb} {k} b start /\
   bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = []` by
    simp[Abbr `start`, package_jnz_open] >>
  `DISJOINT {k;fb} (compiler_labels_future b.cs_next_label)` by
    fs[IN_DISJOINT, label_external_def] >>
  `package_loop_step {k;fb} {k} b z /\
   bb_succs <|bb_label := z.cs_current_bb; bb_instructions := z.cs_current_insts|> = []` by
    (mp_tac (Q.INST [`a` |-> `b`, `b` |-> `start`, `allowed` |-> `{k;fb}`,
         `binds` |-> `{k}`, `m` |-> `tail : operand compiler`]
      (INST_TYPE [alpha |-> ``:operand``] package_loop_step_append_guarded)) >>
     simp[Abbr `z`, Abbr `tail`, guarded_dispatch_ops]) >>
  `package_loop_step {fb} {} p z` by
    (mp_tac (Q.INST [`a` |-> `p`, `mid` |-> `b`, `b` |-> `z`, `k` |-> `k`,
         `s` |-> `"dispatch"`, `allowed` |-> `{fb}`, `binds` |-> `{k}`]
       package_loop_step_fresh) >> simp[DELETE_INSERT]) >>
  simp[] >>
  match_mp_tac (Q.INST [`m` |-> `setup : operand compiler`, `x` |-> `v`, `b` |-> `p`]
    (INST_TYPE [alpha |-> ``:operand``] package_effect_prefix_guarded)) >>
  fs[Abbr `setup`, guarded_dispatch_ops, label_external_def, IN_DISJOINT]
QED

Theorem package_append_selector_case:
  package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  k INSERT targets SUBSET allowed /\ label_external b k /\ k NOTIN targets /\
  (!l. l IN targets ==> label_external b l) /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  (!s. compile_state_ok s /\
    bb_succs <|bb_label := s.cs_current_bb; bb_instructions := s.cs_current_insts|> = [] /\
    (!l. l IN targets ==> label_external s l) /\ EVERY inst_shape_ok (state_insts (SND (code s))) ==>
    package_loop_step targets {} s (SND (code s))) /\
  EVERY inst_shape_ok (state_insts (SND (compile_selector_case method sel k code b))) ==>
  package_loop_step allowed (k INSERT binds) a (SND (compile_selector_case method sel k code b)) /\
  bb_succs
    <|bb_label := (SND (compile_selector_case method sel k code b)).cs_current_bb;
      bb_instructions := (SND (compile_selector_case method sel k code b)).cs_current_insts|> = []
Proof
  strip_tac >>
  `compile_state_ok b` by fs[package_loop_step_def] >>
  mp_tac (Q.INST [`a` |-> `b`] package_selector_case) >>
  simp[] >> strip_tac >>
  `DISJOINT (k INSERT targets) (bound_labels b)` by
    (simp[IN_DISJOINT] >> metis_tac[label_external_def]) >>
  `allowed UNION (k INSERT targets) = allowed /\ binds UNION {k} = k INSERT binds` by
     (fs[EXTENSION, SUBSET_DEF] >> metis_tac[]) >>
  mp_tac (Q.INST [`left` |-> `allowed`, `right` |-> `k INSERT targets`,
     `left_binds` |-> `binds`, `right_binds` |-> `{k}`,
     `c` |-> `SND (compile_selector_case method sel k (code : α compiler) b)`]
    package_loop_step_compose) >>
  simp[]
QED

Theorem scoped_external_package:
  (FST pkg).ce_ctor_exit_label = NONE ==>
  scoped_lowering_region_action {} (compile_external_fn_body pkg)
Proof
  PairCases_on `pkg` >> simp[compile_external_fn_body_def] >> strip_tac >>
  irule scoped_action_prefix_ignore >>
  simp[guarded_function_checks, scoped_external_function_body]
QED

Theorem package_append_selector_scoped:
  package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  k IN allowed /\ label_external b k /\
  bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
  scoped_lowering_region_action {} code /\
  EVERY inst_shape_ok (state_insts (SND (compile_selector_case method sel k code b))) ==>
  package_loop_step allowed (k INSERT binds) a (SND (compile_selector_case method sel k code b)) /\
  bb_succs
    <|bb_label := (SND (compile_selector_case method sel k code b)).cs_current_bb;
      bb_instructions := (SND (compile_selector_case method sel k code b)).cs_current_insts|> = []
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`targets` |-> `{} : string -> bool`] package_append_selector_case) >>
  simp[scoped_body_package_loop_step]
QED
