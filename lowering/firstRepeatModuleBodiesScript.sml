Theory firstRepeatModuleBodies
Ancestors
  firstRepeatFunction firstRepeatPackageStep guardedLoweringRegions guardedScalarRegions
  firstRepeatStmtScope firstRepeatTargetScope loweringFirstRepeatFragments runtimePeakMemoryCode
  externalEntryShape moduleLowering stmtLowering compileEnv context emitHelper emitHelperProps
  loweringShapeDefs loweringStateRelDefs compilerInstructionSuffix fragFuel fragExec
  venomInst venomWf list pred_set pair

Theorem package_scoped_body_after_block:
  package_loop_step allowed binds a b /\
  DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
  label_external b k /\
  scoped_lowering_region_action {} m /\
  EVERY inst_shape_ok (state_insts (SND (m (SND (new_block k b))))) ==>
  package_loop_step allowed (k INSERT binds) a (SND (m (SND (new_block k b))))
Proof
  strip_tac >> drule_all package_loop_step_add_block >> strip_tac >>
  mp_tac (Q.INST [`targets` |-> `{} : string -> bool`, `b` |-> `SND (new_block k b)`,
                  `binds` |-> `k INSERT binds`] package_loop_step_append_scoped) >>
  simp[]
QED

Theorem package_internal_function_bodies:
  !pkgs a b allowed binds.
    ALL_DISTINCT (MAP FST pkgs) /\
    EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) pkgs /\
    (!k. MEM k (MAP FST pkgs) ==> label_external a k /\ k NOTIN binds) /\
    package_loop_step allowed binds a b /\
    DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
    EVERY inst_shape_ok (state_insts (SND (compile_internal_fn_bodies pkgs b))) ==>
    package_loop_step allowed (binds UNION set (MAP FST pkgs)) a
      (SND (compile_internal_fn_bodies pkgs b))
Proof
  Induct >- simp[compile_internal_fn_bodies_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[Once compile_internal_fn_bodies_def, comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY] >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_internal_fn_bodies pkgs mid)))` >>
  `cs_extends mid (SND (compile_internal_fn_bodies pkgs mid))` by
    (mp_tac (Q.SPECL [`pkgs`, `K T : string -> bool`] compile_internal_fn_bodies_labels) >>
     simp[EVERY_MEM]) >>
  `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
  `label_external b h0` by metis_tac[package_loop_current_scope] >>
  `package_loop_step allowed (h0 INSERT binds) a mid` by
    (unabbrev_all_tac >> irule package_scoped_body_after_block >>
     simp[scoped_internal_function]) >>
  `binds UNION (h0 INSERT set (MAP FST pkgs)) =
    (h0 INSERT binds) UNION set (MAP FST pkgs)` by (simp[EXTENSION] >> metis_tac[]) >>
  PURE_ONCE_REWRITE_TAC [compile_internal_fn_bodies_def] >>
  simp[comp_ignore_bind_def, comp_bind_def, pairTheory.UNCURRY] >>
  qpat_assum `Abbrev (mid = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `!a b allowed binds. _ ==> package_loop_step _ _ _ _`
    (match_mp_tac o Q.SPECL [`a`, `mid`, `allowed`, `h0 INSERT binds`]) >>
  simp[] >> metis_tac[]
QED
