Theory firstRepeatRuntimeLinear
Ancestors
  firstRepeatRuntimeDispatch firstRepeatModuleBodies firstRepeatPackageStep firstRepeatFunction
  guardedLoweringRegions guardedScalarRegions firstRepeatStmtScope loweringFirstRepeatFragments
  externalEntryShape moduleLowering stmtLowering compileEnv context emitHelperProps emitHelper fragFuelRuntime fragFuel fragExec
  loweringShapeDefs loweringStateRelDefs venomInst venomState list pred_set pair alist
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Theorem package_linear_fn_checks:
  !sels a b allowed binds.
    ALL_DISTINCT (MAP SND sels) /\ set (MAP SND sels) SUBSET allowed /\
    (!l. MEM l (MAP SND sels) ==> label_external a l /\ l NOTIN binds) /\
    EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) pkgs /\
    package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    EVERY inst_shape_ok (state_insts (SND (compile_linear_fn_checks method sels pkgs b))) ==>
    package_loop_step allowed (binds UNION set (MAP SND sels)) a
      (SND (compile_linear_fn_checks method sels pkgs b)) /\
    bb_succs <|bb_label := (SND (compile_linear_fn_checks method sels pkgs b)).cs_current_bb;
               bb_instructions := (SND (compile_linear_fn_checks method sels pkgs b)).cs_current_insts|> = []
Proof
  Induct >- simp[compile_linear_fn_checks_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[Once compile_linear_fn_checks_def, INSERT_SUBSET, comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
  strip_tac >>
  `binds UNION (h1 INSERT set (MAP SND sels)) = (h1 INSERT binds) UNION set (MAP SND sels)` by
    (simp[EXTENSION] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_linear_fn_checks method sels pkgs mid)))` >>
  `cs_extends mid (SND (compile_linear_fn_checks method sels pkgs mid))` by
    (mp_tac (Q.SPECL [`sels`, `pkgs`, `method`, `K T : string -> bool`] compile_linear_fn_checks_labels) >>
     simp[EVERY_MEM]) >>
  `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
  `label_external b h1` by metis_tac[package_loop_current_scope] >>
  `package_loop_step allowed (h1 INSERT binds) a mid /\
   bb_succs <|bb_label := mid.cs_current_bb; bb_instructions := mid.cs_current_insts|> = []` by
    (qpat_x_assum `Abbrev (mid = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     Cases_on `ALOOKUP pkgs h1` >> fs[comp_return_def]
     >- (irule package_loop_step_mono >> goal_assum (drule_at Any) >> simp[SUBSET_DEF]) >>
     rename1 `ALOOKUP pkgs h1 = SOME pkg` >>
     `(FST pkg).ce_ctor_exit_label = NONE` by
       (drule ALOOKUP_MEM >> fs[EVERY_MEM] >> metis_tac[FST, SND]) >>
     irule package_append_selector_scoped >> simp[scoped_external_package]) >>
  PURE_ONCE_REWRITE_TAC [compile_linear_fn_checks_def] >>
  simp[comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
  qpat_assum `Abbrev (mid = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `!a b allowed binds. _ ==> _`
    (mp_tac o Q.SPECL [`a`, `mid`, `allowed`, `h1 INSERT binds`]) >>
  simp[] >> metis_tac[]
QED

Theorem scoped_runtime_fallback:
  OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE) fb ==>
  scoped_lowering_region_action {}
    (case fb of NONE => compile_empty_revert
     | SOME (ce,pay,nr,key,tr,view,stmts,rt) => compile_fallback_body ce pay nr key tr view stmts rt)
Proof
  Cases_on `fb` >-
    (simp[compile_empty_revert_def] >>
     irule guarded_scoped_action >> irule guarded_lowering_region_action_bind >>
     simp[guarded_emit_inst]) >>
  PairCases_on `x` >> simp[scoped_fallback_body]
QED

Theorem package_append_jump:
  package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  label_external b k /\ k IN allowed ==>
  package_loop_step allowed binds a (SND (emit_inst JMP [Label k] [] b))
Proof
  strip_tac >>
  mp_tac (Q.INST [`targets` |-> `{k}`, `opc` |-> `JMP`, `ops` |-> `[Label k]`,
                 `outs` |-> `[] : string list`] package_loop_step_append_emit) >>
  `allowed UNION {k} = allowed` by (simp[EXTENSION] >> metis_tac[]) >>
  fs[label_external_def, IN_DISJOINT, mk_inst_def, get_successors_def, get_label_def, is_terminator_def]
QED

Theorem package_runtime_suffix:
  package_loop_step allowed binds start b /\ DISJOINT allowed (compiler_labels_future start.cs_next_label) /\
  label_external b fl /\ scoped_lowering_region_action {} (fcode : unit compiler) /\
  ALL_DISTINCT (MAP FST ints) /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ints /\
  (!k. MEM k (MAP FST ints) ==> label_external start k /\ k NOTIN (fl INSERT binds)) /\
  z = SND (compile_internal_fn_bodies ints (SND (fcode (SND (new_block fl b))))) /\
  EVERY inst_shape_ok (state_insts z) ==>
  package_loop_step allowed ((fl INSERT binds) UNION set (MAP FST ints)) start z
Proof
  strip_tac >> gvs[] >> qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_internal_fn_bodies ints mid)))` >>
  `cs_extends mid (SND (compile_internal_fn_bodies ints mid))` by
    (mp_tac (Q.SPECL [`ints`, `K T : string -> bool`] compile_internal_fn_bodies_labels) >>
     simp[EVERY_MEM]) >>
  `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
  `package_loop_step allowed (fl INSERT binds) start mid` by
    (unabbrev_all_tac >> irule package_scoped_body_after_block >> simp[]) >>
  irule package_internal_function_bodies >> simp[]
QED

Theorem package_runtime_suffix_extends:
  scoped_lowering_region_action {} (fcode : unit compiler) ==>
  cs_extends b (SND (compile_internal_fn_bodies ints (SND (fcode (SND (new_block fl b))))))
Proof
  strip_tac >>
  `cs_extends b (SND (new_block fl b))` by
    (Cases_on `new_block fl b` >> metis_tac[cs_extends_new_block, SND]) >>
  `cs_extends (SND (new_block fl b)) (SND (fcode (SND (new_block fl b))))` by
    fs[scoped_lowering_region_action_def] >>
  mp_tac (Q.SPECL [`ints`, `K T : string -> bool`] compile_internal_fn_bodies_labels) >>
  simp[EVERY_MEM] >> metis_tac[cs_extends_trans]
QED

Theorem package_generate_runtime_linear:
  compile_generate_runtime sels pkgs ints fb Linear bc mb db info a = ((),z) /\
  labs = MAP SND (MAP (\(sel,lbl,tag). (sel,lbl)) (sels : (num # string # bool) list)) /\
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  ALL_DISTINCT labs /\ (!k. MEM k labs ==> label_external a k) /\
  ALL_DISTINCT (MAP FST ints) /\
  (!k. MEM k (MAP FST ints) ==> label_external a k /\ ~MEM k labs) /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) pkgs /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ints /\
  OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE) fb /\
  EVERY inst_shape_ok (state_insts z) ==>
  package_loop_step (set labs) (set labs UNION set (MAP FST ints)) a z
Proof
  strip_tac >>
  qpat_x_assum `compile_generate_runtime _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_generate_runtime_linear_split, comp_bind_def, comp_ignore_bind_def, comp_return_def, UNCURRY] >>
  Cases_on `fresh_label "fallback" a` >> rename1 `fresh_label "fallback" a = (fl,p)` >>
  Cases_on `compile_linear_dispatch_prefix fl p` >> rename1 `compile_linear_dispatch_prefix fl p = (mid,b)` >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `SND (compile_internal_fn_bodies ints (SND (fcode (SND (new_block fl j))))) = z` >>
  qabbrev_tac `c = SND (compile_linear_fn_checks mid (MAP (\(sel,lbl,tag). (sel,lbl)) (sels : (num # string # bool) list)) pkgs b)` >>
  `scoped_lowering_region_action {} (fcode : unit compiler)` by
    simp[Abbr `fcode`, scoped_runtime_fallback] >>
  `cs_extends j z` by
    (qpat_assum `SND (compile_internal_fn_bodies _ _) = z` (SUBST1_TAC o SYM) >>
     irule package_runtime_suffix_extends >> simp[]) >>
  `cs_extends c j` by (simp[Abbr `j`, Abbr `c`, emit_inst_labels]) >>
  `cs_extends b c` by
    (simp[Abbr `c`] >>
     mp_tac (Q.SPECL [`MAP (\(sel,lbl,tag). (sel,lbl)) (sels : (num # string # bool) list)`, `pkgs`, `mid`, `K T : string -> bool`]
       compile_linear_fn_checks_labels) >> simp[EVERY_MEM]) >>
  `EVERY inst_shape_ok (state_insts c) /\ EVERY inst_shape_ok (state_insts b)` by
    metis_tac[cs_extends_trans, first_repeat_state_shape_prefix] >>
  drule_all package_fresh_label_scope >> strip_tac >>
  `bb_succs <|bb_label := p.cs_current_bb; bb_instructions := p.cs_current_insts|> = []` by
    (qpat_x_assum `fresh_label "fallback" a = _` mp_tac >> simp[fresh_label_def] >> strip_tac >> gvs[]) >>
  `DISJOINT (fl INSERT set labs) (compiler_labels_future p.cs_next_label)` by
    (simp[IN_DISJOINT] >> metis_tac[label_external_def]) >>
  `package_loop_step (fl INSERT set labs) {} p b /\
   bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = []` by
    (mp_tac (Q.INST [`a` |-> `p`, `fb` |-> `fl`] package_linear_dispatch_prefix) >> simp[] >> strip_tac >>
     irule package_loop_step_mono >> goal_assum (drule_at Any) >> simp[SUBSET_DEF]) >>
  `package_loop_step (fl INSERT set labs) (set labs) p c` by
    (mp_tac (Q.SPECL [`MAP (\(sel,lbl,tag). (sel,lbl)) (sels : (num # string # bool) list)`,
      `p`, `b`, `fl INSERT set labs`, `{} : string -> bool`]
      (Q.INST [`pkgs` |-> `pkgs`, `method` |-> `mid`] package_linear_fn_checks)) >>
     fs[Abbr `c`, SUBSET_DEF] >> metis_tac[]) >>
  `fl NOTIN set labs` by (simp[] >> metis_tac[]) >>
  `label_external c fl` by metis_tac[package_loop_current_scope] >>
  `package_loop_step (fl INSERT set labs) (set labs) p j` by
    (qpat_assum `Abbrev (j = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     irule package_append_jump >> simp[Abbr `c`]) >>
  `label_external j fl` by metis_tac[package_loop_current_scope] >>
  `package_loop_step (fl INSERT set labs) ((fl INSERT set labs) UNION set (MAP FST ints)) p z` by
    (mp_tac (Q.INST [`start` |-> `p`, `b` |-> `j`, `allowed` |-> `fl INSERT set labs`,
         `binds` |-> `set labs`, `fcode` |-> `fcode : unit compiler`] package_runtime_suffix) >>
     simp[] >> metis_tac[]) >>
  `((fl INSERT set labs) UNION set (MAP FST ints)) DELETE fl =
    set labs UNION set (MAP FST ints)` by
    (simp[EXTENSION] >> metis_tac[]) >>
  drule_all package_loop_step_fresh >> simp[]
QED
