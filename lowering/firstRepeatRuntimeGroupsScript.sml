Theory firstRepeatRuntimeGroups
Ancestors
  firstRepeatRuntimeDispatch firstRepeatRuntimeLinear firstRepeatGroupedRows
  firstRepeatPackageStep firstRepeatFunction firstRepeatModuleBodies guardedLoweringRegions
  firstRepeatStmtScope loweringFirstRepeatFragments groupedEntryCounters exprLoweringProps externalEntryShape fragFuelRuntime stmtLowering
  moduleLowering loweringShapeDefs loweringStateRelDefs emitHelperProps emitHelper compileEnv
  context fragFuel fragExec venomInst venomWf rich_list list pred_set pair
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Triviality package_kwarg_selector_body:
  compile_state_ok s /\ label_external s common.ec_common_label /\
  bb_succs <|bb_label := s.cs_current_bb; bb_instructions := s.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts (SND
    ((do compile_entry_checks cds common.ec_payable;
         compile_entry_point_kwargs common.ec_env vars off nkw common.ec_common_label
      od) s))) ==>
  package_loop_step {common.ec_common_label} {} s (SND
    ((do compile_entry_checks cds common.ec_payable;
         compile_entry_point_kwargs common.ec_env vars off nkw common.ec_common_label
      od) s))
Proof
  qabbrev_tac `m = do compile_entry_checks cds common.ec_payable;
                     compile_init_kwargs common.ec_env (vars : (α # operand # type # expr) list) off nkw (Lit 0w) od` >>
  `(do compile_entry_checks cds common.ec_payable;
        compile_entry_point_kwargs common.ec_env vars off nkw common.ec_common_label od) =
    comp_ignore_bind m (emit_inst JMP [Label common.ec_common_label] [])` by
    simp[Abbr `m`, compile_entry_point_kwargs_def, comp_ignore_bind_def, comp_bind_assoc] >>
  asm_rewrite_tac [] >>
  `guarded_lowering_region_action (m : unit compiler)` by
    (simp[Abbr `m`] >> irule guarded_lowering_region_action_ignore_bind >>
     simp[guarded_function_checks, guarded_init_kwargs]) >>
  Cases_on `(m : unit compiler) s` >> rename1 `m s = (u,t)` >>
  simp[comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
  `EVERY inst_shape_ok (state_insts t)` by
    (irule first_repeat_state_shape_prefix >> goal_assum (drule_at Any) >> simp[emit_inst_labels]) >>
  `package_loop_step {common.ec_common_label} {} s t` by
    (mp_tac (Q.INST [`allowed` |-> `{common.ec_common_label}`, `binds` |-> `{} : string -> bool`,
       `a` |-> `s`, `b` |-> `s`, `m` |-> `m : unit compiler`]
      (INST_TYPE [alpha |-> ``:unit``] package_loop_step_append_guarded)) >>
     fs[package_loop_step_refl, label_external_def, IN_DISJOINT]) >>
  `label_external t common.ec_common_label` by metis_tac[package_loop_current_scope, NOT_IN_EMPTY] >>
  irule package_append_jump >> fs[label_external_def, IN_DISJOINT]
QED

Triviality package_group_entries:
  !entries a b allowed binds.
    ALL_DISTINCT (MAP (\(_,k,_,_). k) entries) /\ set (MAP (\(_,k,_,_). k) entries) SUBSET allowed /\
    (!k. MEM k (MAP (\(_,k,_,_). k) entries) ==> label_external a k /\ k NOTIN binds) /\
    common.ec_common_label IN allowed /\ label_external a common.ec_common_label /\
    common.ec_common_label NOTIN binds /\ ~MEM common.ec_common_label (MAP (\(_,k,_,_). k) entries) /\
    package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    EVERY inst_shape_ok (state_insts (SND (compile_group_entries method entries common vars off b))) ==>
    package_loop_step allowed (binds UNION set (MAP (\(_,k,_,_). k) entries)) a
      (SND (compile_group_entries method entries common vars off b)) /\
    bb_succs <|bb_label := (SND (compile_group_entries method entries common vars off b)).cs_current_bb;
               bb_instructions := (SND (compile_group_entries method entries common vars off b)).cs_current_insts|> = []
Proof
  Induct >- simp[compile_group_entries_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[Once compile_group_entries_def, INSERT_SUBSET, comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
  strip_tac >>
  `binds UNION (h1 INSERT set (MAP (\(_,k,_,_). k) entries)) =
   (h1 INSERT binds) UNION set (MAP (\(_,k,_,_). k) entries)` by
    (gvs[EXTENSION, MEM_APPEND] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_group_entries method entries common vars off mid)))` >>
  `cs_extends mid (SND (compile_group_entries method entries common vars off mid))` by
    simp[REWRITE_RULE [ci_mono_def] compile_group_entries_ci_mono] >>
  `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
  `label_external b h1 /\ label_external b common.ec_common_label` by
    metis_tac[package_loop_current_scope] >>
  `package_loop_step allowed (h1 INSERT binds) a mid /\
   bb_succs <|bb_label := mid.cs_current_bb; bb_instructions := mid.cs_current_insts|> = []` by
    (qpat_x_assum `Abbrev (mid = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     match_mp_tac (Q.INST [`targets` |-> `{common.ec_common_label}`]
       (INST_TYPE [alpha |-> ``:unit``] package_append_selector_case)) >>
     simp[] >> rpt strip_tac >>
     mp_tac (Q.INST [`cds` |-> `h2`, `nkw` |-> `h3`] package_kwarg_selector_body) >>
     fs[comp_ignore_bind_def, comp_bind_def, UNCURRY]) >>
  PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  simp[comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
  qpat_assum `Abbrev (mid = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `!a b allowed binds. _ ==> _`
    (mp_tac o Q.SPECL [`a`, `mid`, `allowed`, `h1 INSERT binds`]) >>
  simp[] >> metis_tac[]
QED

Triviality package_external_groups:
  !groups rows method a b allowed binds.
    LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[]) /\ (FST (SND pkg)).ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups rows /\
    ALL_DISTINCT (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) /\
    set (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) SUBSET allowed /\
    (!l. MEM l (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) ==> label_external a l /\ l NOTIN binds) /\
    package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    EVERY inst_shape_ok (state_insts (SND (compile_external_groups method groups b))) ==>
    package_loop_step allowed (binds UNION set (FLAT (MAP FST rows))) a
      (SND (compile_external_groups method groups b)) /\
    bb_succs <|bb_label := (SND (compile_external_groups method groups b)).cs_current_bb;
               bb_instructions := (SND (compile_external_groups method groups b)).cs_current_insts|> = []
Proof
  Induct >- (Cases >> simp[compile_external_groups_def, comp_return_def]) >>
  gen_tac >> Cases >> simp[] >>
  namedCases_on `h` ["sel pkg","common entries specs off"] >>
  rpt gen_tac
  >- (PairCases_on `sel` >> PairCases_on `pkg` >>
      simp[Once compile_external_groups_def, comp_ignore_bind_def, comp_bind_def, UNCURRY,
           INSERT_SUBSET, FORALL_AND_THM, DISJ_IMP_THM] >>
      strip_tac >> gvs[INSERT_SUBSET, DISJ_IMP_THM, FORALL_AND_THM] >>
      qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_external_groups method groups mid)))` >>
      `cs_extends mid (SND (compile_external_groups method groups mid))` by
        simp[REWRITE_RULE [ci_mono_def] compile_external_groups_ci_mono] >>
      `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
      `label_external b sel1` by metis_tac[package_loop_current_scope] >>
      `package_loop_step allowed (sel1 INSERT binds) a mid /\
       bb_succs <|bb_label := mid.cs_current_bb; bb_instructions := mid.cs_current_insts|> = []` by
        (qpat_x_assum `Abbrev (mid = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         irule package_append_selector_scoped >> simp[scoped_external_package]) >>
      `binds UNION (sel1 INSERT set (FLAT (MAP FST t))) =
       (sel1 INSERT binds) UNION set (FLAT (MAP FST t))` by
        (gvs[EXTENSION, MEM_APPEND] >> metis_tac[]) >>
      PURE_ONCE_REWRITE_TAC [compile_external_groups_def] >>
      simp[comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
      qpat_assum `Abbrev (mid = _)`
        (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
      qpat_x_assum `!rows method a b allowed binds. _ ==> _`
        (mp_tac o Q.SPECL [`t`, `method`, `a`, `mid`, `allowed`, `sel1 INSERT binds`]) >>
      fs[MEM_APPEND, INSERT_UNION_EQ] >> metis_tac[]) >>
  simp[Once compile_external_groups_def, comp_ignore_bind_def, comp_bind_def, comp_return_def, UNCURRY] >>
  strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_external_groups method groups mid)))` >>
  qmatch_asmsub_abbrev_tac `Abbrev (mid = SND (compile_group_entries method entries common kwvars off alloc))` >>
  `cs_extends mid (SND (compile_external_groups method groups mid))` by
    simp[REWRITE_RULE [ci_mono_def] compile_external_groups_ci_mono] >>
  `cs_extends alloc mid` by simp[Abbr `mid`, REWRITE_RULE [ci_mono_def] compile_group_entries_ci_mono] >>
  `EVERY inst_shape_ok (state_insts mid) /\ EVERY inst_shape_ok (state_insts alloc)` by
    metis_tac[cs_extends_trans, first_repeat_state_shape_prefix] >>
  `package_loop_step allowed binds a alloc /\
   bb_succs <|bb_label := alloc.cs_current_bb; bb_instructions := alloc.cs_current_insts|> = []` by
    (unabbrev_all_tac >> irule package_loop_step_append_guarded >> simp[guarded_create_kwarg_allocas]) >>
  qabbrev_tac `ls = MAP (\(_,k,_,_). k) entries` >>
  `package_loop_step allowed (binds UNION set ls) a mid /\
   bb_succs <|bb_label := mid.cs_current_bb; bb_instructions := mid.cs_current_insts|> = []` by
    (mp_tac (Q.SPECL [`entries`, `a`, `alloc`, `allowed`, `binds`]
       (Q.INST [`vars` |-> `kwvars : (string # operand # type # expr) list`]
         (INST_TYPE [alpha |-> ``:string``] package_group_entries))) >>
     fs[Abbr `mid`, Abbr `ls`, ALL_DISTINCT_APPEND, MEM_APPEND, SUBSET_DEF, DISJOINT_ALT] >>
     metis_tac[]) >>
  `binds UNION set (ls ++ FLAT (MAP FST t)) =
   (binds UNION set ls) UNION set (FLAT (MAP FST t))` by simp[LIST_TO_SET_APPEND, UNION_ASSOC] >>
  PURE_ONCE_REWRITE_TAC [compile_external_groups_def] >>
  simp[comp_ignore_bind_def, comp_bind_def, comp_return_def, UNCURRY] >>
  qpat_assum `Abbrev (alloc = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (kwvars = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (mid = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `!rows method a b allowed binds. _ ==> _`
    (mp_tac o Q.SPECL [`t`, `method`, `a`, `mid`, `allowed`, `binds UNION set ls`]) >>
  fs[ALL_DISTINCT_APPEND, MEM_APPEND, SUBSET_DEF, DISJOINT_ALT] >> metis_tac[]
QED

Triviality package_common_jobs:
  !jobs ls a b allowed binds.
    LIST_REL (\j k. case j of
      ExternalLegacyJob _ => F
    | ExternalCommonJob common vars =>
        k = common.ec_common_label /\ common.ec_env.ce_ctor_exit_label = NONE) jobs ls /\
    ALL_DISTINCT ls /\ (!k. MEM k ls ==> label_external a k /\ k NOTIN binds) /\
    package_loop_step allowed binds a b /\ DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
    EVERY inst_shape_ok (state_insts (SND (compile_external_jobs jobs b))) ==>
    package_loop_step allowed (binds UNION set ls) a (SND (compile_external_jobs jobs b))
Proof
  Induct >- (Cases >> simp[compile_external_jobs_def, comp_return_def]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h` >> simp[] >>
  rpt gen_tac >> simp[Once compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
  strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `EVERY inst_shape_ok (state_insts (SND (compile_external_jobs jobs mid)))` >>
  `cs_extends mid (SND (compile_external_jobs jobs mid))` by
    (Cases_on `compile_external_jobs jobs mid` >> rename1 `compile_external_jobs jobs mid = (u,c)` >>
     Cases_on `u` >>
     `LIST_REL (\j k. case j of ExternalLegacyJob pkg => k = FST pkg
          | ExternalCommonJob common vars => k = common.ec_common_label) jobs t` by
       (irule LIST_REL_mono >> goal_assum (drule_at Any) >> Cases >> simp[]) >>
     drule_all scratch_runtime_group_job_occurrences >> simp[]) >>
  `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
  `label_external b e.ec_common_label` by metis_tac[package_loop_current_scope] >>
  `package_loop_step allowed (e.ec_common_label INSERT binds) a mid` by
    (unabbrev_all_tac >> irule package_scoped_body_after_block >> simp[scoped_common_function_body]) >>
  `binds UNION (e.ec_common_label INSERT set t) =
   (e.ec_common_label INSERT binds) UNION set t` by (gvs[EXTENSION, MEM_APPEND] >> metis_tac[]) >>
  PURE_ONCE_REWRITE_TAC [compile_external_jobs_def] >>
  simp[comp_ignore_bind_def, comp_bind_def, UNCURRY] >>
  qpat_assum `Abbrev (mid = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `!ls a b allowed binds. _ ==> _`
    (mp_tac o Q.SPECL [`t`, `a`, `mid`, `allowed`, `e.ec_common_label INSERT binds`]) >>
  simp[] >> metis_tac[]
QED

Triviality package_group_dispatch:
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[]) /\ (FST (SND pkg)).ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups rows /\
  ALL_DISTINCT (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) /\
  ls = FLAT (MAP FST rows) ++ FLAT (MAP SND rows) /\
  (!k. MEM k ls ==> label_external a k /\ k <> fl) /\ label_external a fl /\
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  compile_group_dispatch_linear groups fl a = (jobs,b) /\
  EVERY inst_shape_ok (state_insts b) ==>
  package_loop_step (fl INSERT set ls) (set (FLAT (MAP FST rows))) a b
Proof
  strip_tac >>
  qpat_x_assum `compile_group_dispatch_linear _ _ _ = _` mp_tac >>
  simp[compile_group_dispatch_linear_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, UNCURRY] >>
  Cases_on `compile_linear_dispatch_prefix fl a` >> rename1 `compile_linear_dispatch_prefix fl a = (mid,p)` >>
  Cases_on `compile_external_groups mid groups p` >> rename1 `compile_external_groups mid groups p = (js,cut)` >>
  simp[] >> strip_tac >>
  `EVERY inst_shape_ok (state_insts cut) /\ EVERY inst_shape_ok (state_insts p)` by
    (`cs_extends cut b` by metis_tac[emit_inst_labels] >>
     `cs_extends p cut` by
       (mp_tac (Q.SPECL [`groups`, `p`] (REWRITE_RULE [ci_mono_def] compile_external_groups_ci_mono)) >>
        simp[]) >>
     metis_tac[first_repeat_state_shape_prefix, cs_extends_trans]) >>
  `DISJOINT (fl INSERT set ls) (compiler_labels_future a.cs_next_label)` by
    (gvs[IN_DISJOINT, label_external_def, MEM_APPEND] >> metis_tac[]) >>
  `package_loop_step (fl INSERT set ls) {} a p /\
   bb_succs <|bb_label := p.cs_current_bb; bb_instructions := p.cs_current_insts|> = []` by
    (mp_tac (Q.INST [`fb` |-> `fl`] package_linear_dispatch_prefix) >> simp[] >> strip_tac >>
     irule package_loop_step_mono >> goal_assum (drule_at Any) >> simp[SUBSET_DEF]) >>
  `package_loop_step (fl INSERT set ls) (set (FLAT (MAP FST rows))) a cut` by
    (mp_tac (Q.SPECL [`groups`,`rows`,`mid`,`a`,`p`,`fl INSERT set ls`,`{} : string -> bool`]
       package_external_groups) >> simp[] >> fs[SUBSET_DEF, MEM_APPEND] >> metis_tac[]) >>
  `label_external cut fl` by
    (irule package_loop_current_scope >> goal_assum (drule_at Any) >> gvs[MEM_APPEND] >> metis_tac[]) >>
  qpat_assum `SND (emit_inst JMP _ _ _) = b` (SUBST1_TAC o SYM) >>
  irule package_append_jump >> gvs[]
QED

Theorem package_generate_runtime_grouped:
  compile_generate_grouped_runtime groups ints fb a = ((),z) /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[]) /\ (FST (SND pkg)).ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]) /\
        common.ec_env.ce_ctor_exit_label = NONE) groups rows /\
  ls = FLAT (MAP FST rows) ++ FLAT (MAP SND rows) /\
  ALL_DISTINCT ls /\ (!k. MEM k ls ==> label_external a k) /\
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  ALL_DISTINCT (MAP FST ints) /\
  (!k. MEM k (MAP FST ints) ==> label_external a k /\ ~MEM k ls) /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ints /\
  OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE) fb /\
  EVERY inst_shape_ok (state_insts z) ==>
  package_loop_step (set ls) (set ls UNION set (MAP FST ints)) a z
Proof
  strip_tac >>
  qpat_x_assum `compile_generate_grouped_runtime _ _ _ _ = _` mp_tac >>
  simp[compile_generate_grouped_runtime_split, comp_ignore_bind_def, comp_bind_def, comp_return_def, UNCURRY] >>
  Cases_on `fresh_label "fallback" a` >> rename1 `fresh_label "fallback" a = (fl,p)` >>
  Cases_on `compile_group_dispatch_linear groups fl p` >> rename1 `compile_group_dispatch_linear groups fl p = (jobs,b)` >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `SND (compile_internal_fn_bodies ints (SND (fcode (SND (new_block fl c))))) = z` >>
  `LIST_REL (\j k. case j of
      ExternalLegacyJob _ => F
    | ExternalCommonJob common vars =>
        k = common.ec_common_label /\ common.ec_env.ce_ctor_exit_label = NONE)
    jobs (FLAT (MAP SND rows))` by
    (qpat_assum `compile_group_dispatch_linear groups fl p = _`
      (SUBST1_TAC o SYM o REWRITE_RULE [FST] o Q.AP_TERM `FST`) >>
     irule scratch_runtime_region_dispatch_jobs_result >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     Cases >> simp[] >> PairCases_on `p'` >> simp[]) >>
  `scoped_lowering_region_action {} (fcode : unit compiler)` by
    simp[Abbr `fcode`, scoped_runtime_fallback] >>
  `cs_extends b c` by
    (`LIST_REL (\j k. case j of ExternalLegacyJob pkg => k = FST pkg
            | ExternalCommonJob common vars => k = common.ec_common_label)
       jobs (FLAT (MAP SND rows))` by
       (irule LIST_REL_mono >> goal_assum (drule_at Any) >> Cases >> simp[]) >>
     qpat_x_assum `Abbrev (c = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     Cases_on `compile_external_jobs jobs b` >> Cases_on `q` >>
     drule_all scratch_runtime_group_job_occurrences >> simp[]) >>
  `cs_extends c z` by
    (qpat_assum `SND (compile_internal_fn_bodies _ _) = z` (SUBST1_TAC o SYM) >>
     irule package_runtime_suffix_extends >> simp[]) >>
  `EVERY inst_shape_ok (state_insts c) /\ EVERY inst_shape_ok (state_insts b)` by
    metis_tac[cs_extends_trans, first_repeat_state_shape_prefix] >>
  drule_all package_fresh_label_scope >> strip_tac >>
  `bb_succs <|bb_label := p.cs_current_bb; bb_instructions := p.cs_current_insts|> = []` by
    (qpat_x_assum `fresh_label "fallback" a = _` mp_tac >> simp[fresh_label_def] >> strip_tac >> gvs[]) >>
  `DISJOINT (fl INSERT set ls) (compiler_labels_future p.cs_next_label)` by
    (gvs[IN_DISJOINT, label_external_def, MEM_APPEND] >> metis_tac[]) >>
  `package_loop_step (fl INSERT set ls) (set (FLAT (MAP FST rows))) p b` by
    (mp_tac (Q.INST [`a` |-> `p`] package_group_dispatch) >> simp[] >>
     impl_tac
     >- (conj_tac
         >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >> Cases >> simp[]) >>
         gvs[MEM_APPEND] >> metis_tac[]) >> simp[]) >>
  `package_loop_step (fl INSERT set ls) (set ls) p c` by
    (qpat_x_assum `Abbrev (c = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     mp_tac (Q.SPECL [`jobs`, `FLAT (MAP SND (rows : (string list # string list) list))`, `p`, `b`, `fl INSERT set ls`,
       `set (FLAT (MAP FST (rows : (string list # string list) list)))`] package_common_jobs) >>
     gvs[ALL_DISTINCT_APPEND, MEM_APPEND, DISJOINT_ALT] >> metis_tac[]) >>
  `label_external c fl` by
    (irule package_loop_current_scope >> goal_assum (drule_at Any) >> metis_tac[]) >>
  `package_loop_step (fl INSERT set ls) ((fl INSERT set ls) UNION set (MAP FST ints)) p z` by
    (mp_tac (Q.INST [`start` |-> `p`, `b` |-> `c`, `allowed` |-> `fl INSERT set ls`,
         `binds` |-> `set ls`, `fcode` |-> `fcode : unit compiler`] package_runtime_suffix) >>
     simp[] >> metis_tac[]) >>
  `((fl INSERT set ls) UNION set (MAP FST ints)) DELETE fl =
    set ls UNION set (MAP FST ints)` by
    (gvs[EXTENSION, MEM_APPEND] >> metis_tac[]) >>
  drule_all package_loop_step_fresh >> simp[]
QED
