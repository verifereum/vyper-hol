Theory firstRepeatGroupedRows
Ancestors
  runtimePeakMemoryPackage fragFuelRuntime groupedInternalLabels entryRejectCode externalEntryChecks
  externalEntryShape groupedEntryCounters groupedKeywordAllocas entryCompileIntervals
  moduleLowering exprLoweringProps compileVyper vyperCompiler compileEnv emitHelperProps loweringShapeDefs
  loweringStateRelDefs venomInst fragExec list rich_list pred_set pair

(* Scratch copy of the grouped runtime package's local label occurrence chain. *)
Theorem scratch_runtime_label_occurrences_compose[local]:
  cs_extends a b /\ cs_extends b c /\
  rich_list$sublist x (added_labels a b) /\ rich_list$sublist y (added_labels b c) ==>
  rich_list$sublist (x ++ y) (added_labels a c)
Proof
  strip_tac >> drule_all externalEntryShapeTheory.added_labels_trans >>
  disch_then SUBST1_TAC >> simp[rich_listTheory.sublist_append_pair]
QED

Theorem scratch_runtime_label_occurrence_open[local]:
  cs_extends a b /\ new_block lbl b = (r,c) /\ cs_extends c d ==>
  rich_list$sublist [lbl] (added_labels a d)
Proof
  strip_tac >>
  `cs_extends b c` by metis_tac[cs_extends_new_block] >>
  `added_labels b c = [lbl]` by metis_tac[externalEntryShapeTheory.added_labels_new_block] >>
  `rich_list$sublist [lbl] (added_labels b d)` by
    (drule_at (Pat `cs_extends b c`) externalEntryShapeTheory.added_labels_trans >>
     disch_then drule >> simp[rich_listTheory.sublist_def]) >>
  `added_labels a d = added_labels a b ++ added_labels b d` by
    metis_tac[cs_extends_trans, externalEntryShapeTheory.added_labels_trans] >>
  simp[rich_listTheory.sublist_append_include]
QED

Theorem scratch_runtime_external_body_occurrences[local]:
  !pkgs a b. compile_external_fn_bodies pkgs a = ((),b) ==>
    cs_extends a b /\ rich_list$sublist (MAP FST pkgs) (added_labels a b)
Proof
  Induct
  >- simp[compile_external_fn_bodies_def, comp_return_def, cs_extends_refl,
          rich_listTheory.sublist_nil] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_external_fn_bodies_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `new_block lbl a = (old,start)` >>
  rename1 `compile_external_fn_body _ start = (_,cut)` >>
  `cs_extends start cut` by
    metis_tac[externalEntryShapeTheory.compile_external_fn_body_labels, pairTheory.SND] >>
  `cs_extends a cut` by metis_tac[cs_extends_new_block, cs_extends_trans] >>
  `rich_list$sublist [lbl] (added_labels a cut)` by
    metis_tac[scratch_runtime_label_occurrence_open, cs_extends_refl] >>
  `cs_extends cut b /\ rich_list$sublist (MAP FST pkgs) (added_labels cut b)` by
    metis_tac[] >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  drule_all scratch_runtime_label_occurrences_compose >> simp[]
QED

Theorem scratch_runtime_selector_case_occurrence[local]:
  compile_selector_case method sel lbl action a = ((),b) /\
  (!t. cs_extends t (SND (action t))) ==>
  cs_extends a b /\ sublist [lbl] (added_labels a b)
Proof
  simp[compile_selector_case_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `emit_op EQ _ a = (_,s1)` >>
  rename1 `fresh_label "next" s1 = (_,s2)` >>
  rename1 `emit_inst JNZ _ _ s2 = (_,pre)` >>
  rename1 `new_block lbl pre = (_,start)` >>
  rename1 `action start = (_,done)` >>
  `cs_extends a pre` by
    (`cs_extends a s1 /\ cs_extends s1 s2 /\ cs_extends s2 pre` by
       metis_tac[cs_appends_def, cs_appends_emit_helpers, cs_appends_prims] >>
     metis_tac[cs_extends_trans]) >>
  `cs_extends start b` by metis_tac[cs_extends_new_block, cs_extends_trans, pairTheory.SND] >>
  metis_tac[scratch_runtime_label_occurrence_open, cs_extends_new_block, cs_extends_trans]
QED

Theorem scratch_runtime_group_entry_occurrences[local]:
  !entries a b.
    compile_group_entries mid entries common vars off a = ((),b) ==>
    sublist (MAP (\(_,lbl,_,_). lbl) entries) (added_labels a b)
Proof
  Induct >- simp[rich_listTheory.sublist_nil] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[Once compile_group_entries_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  drule scratch_runtime_selector_case_occurrence >>
  impl_tac
  >- (gen_tac >> simp[comp_ignore_bind_def, comp_bind_def] >> pairarg_tac >> simp[] >>
      metis_tac[externalEntryShapeTheory.compile_entry_checks_labels, pairTheory.SND,
        REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_entry_point_kwargs_ci_mono,
        cs_extends_trans]) >>
  strip_tac >>
  rename1 `compile_group_entries _ entries _ _ _ cut = _` >>
  `cs_extends cut b` by
    metis_tac[REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_group_entries_ci_mono,
      pairTheory.SND] >>
  first_x_assum drule >> strip_tac >>
  drule_all scratch_runtime_label_occurrences_compose >> simp[]
QED

Theorem scratch_runtime_external_group_occurrences[local]:
  !groups rows a jobs b.
    LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => FST row = [k]
    | ExternalDefaults common entries specs off => FST row = MAP (\(_,k,_,_). k) entries)
      groups rows /\
    compile_external_groups method groups a = (jobs,b) ==>
    sublist (FLAT (MAP FST rows)) (added_labels a b)
Proof
  Induct >- (Cases >> simp[rich_listTheory.sublist_nil]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      rpt gen_tac >> simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def] >>
      rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
      drule scratch_runtime_selector_case_occurrence >>
      simp[externalEntryShapeTheory.compile_external_fn_body_labels] >> strip_tac >>
      rename1 `compile_external_groups _ groups cut = (jobs,b)` >>
      `cs_extends cut b` by
        metis_tac[REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_external_groups_ci_mono,
          pairTheory.SND] >>
      `sublist (FLAT (MAP FST t)) (added_labels cut b)` by metis_tac[] >>
      drule_all scratch_runtime_label_occurrences_compose >> simp[]) >>
  rpt gen_tac >> simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `compile_create_kwarg_allocas _ _ a = (_,alloc)` >>
  rename1 `compile_group_entries _ entries _ _ _ alloc = (_,cut)` >>
  `cs_extends a alloc /\ cs_extends alloc cut /\ cs_extends cut b` by
    metis_tac[REWRITE_RULE [ci_mono_def] groupedKeywordAllocasTheory.compile_create_kwarg_allocas_mono,
      REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_group_entries_ci_mono,
      REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_external_groups_ci_mono, pairTheory.SND] >>
  `sublist (FLAT (MAP FST t)) (added_labels cut b)` by metis_tac[] >>
  `sublist (MAP (\(_,k,_,_). k) entries) (added_labels alloc cut)` by
    metis_tac[scratch_runtime_group_entry_occurrences] >>
  drule_all scratch_runtime_label_occurrences_compose >> strip_tac >>
  `added_labels a b = added_labels a alloc ++ added_labels alloc b` by
    metis_tac[externalEntryShapeTheory.added_labels_trans, cs_extends_trans] >>
  simp[rich_listTheory.sublist_append_include]
QED

Theorem scratch_runtime_group_job_occurrences:
  !jobs labels a b.
    LIST_REL (\j k. case j of ExternalLegacyJob pkg => k = FST pkg
                  | ExternalCommonJob common vars => k = common.ec_common_label) jobs labels /\
    compile_external_jobs jobs a = ((),b) ==>
    cs_extends a b /\ sublist labels (added_labels a b)
Proof
  Induct >- (Cases >> simp[compile_external_jobs_def, comp_return_def, cs_extends_refl, rich_listTheory.sublist_nil]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >> rpt gen_tac >>
      simp[compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def] >>
      rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
      rename1 `compile_external_fn_bodies [(lbl,_,_,_,_,_,_,_,_,_,_)] a = (_,cut)` >>
      drule scratch_runtime_external_body_occurrences >> simp[] >> strip_tac >>
      `cs_extends cut b /\ sublist t (added_labels cut b)` by metis_tac[] >>
      conj_tac >- metis_tac[cs_extends_trans] >>
      drule_all scratch_runtime_label_occurrences_compose >> simp[]) >>
  rpt gen_tac >> simp[compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `new_block common.ec_common_label a = (old,start)` >>
  rename1 `compile_common_function_body _ _ _ _ _ _ _ _ _ start = (_,cut)` >>
  `cs_extends start cut` by
    (qpat_x_assum `compile_common_function_body _ _ _ _ _ _ _ _ _ start = _` mp_tac >>
     simp[compile_common_function_body_def, comp_bind_def] >> pairarg_tac >> fs[] >>
     metis_tac[externalEntryShapeTheory.compile_register_positional_args_labels,
       externalEntryShapeTheory.compile_guarded_body_labels, pairTheory.SND, cs_extends_trans]) >>
  `cs_extends a cut` by metis_tac[cs_extends_new_block, cs_extends_trans] >>
  `sublist [common.ec_common_label] (added_labels a cut)` by
    metis_tac[scratch_runtime_label_occurrence_open, cs_extends_refl] >>
  `cs_extends cut b /\ sublist t (added_labels cut b)` by metis_tac[] >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  drule_all scratch_runtime_label_occurrences_compose >> simp[]
QED

Theorem scratch_runtime_group_dispatch_occurrences[local]:
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => FST row = [k]
    | ExternalDefaults common entries specs off => FST row = MAP (\(_,k,_,_). k) entries)
      groups rows /\
  compile_group_dispatch_linear groups fb a = (jobs,b) ==>
  sublist (FLAT (MAP FST rows)) (added_labels a b)
Proof
  strip_tac >> qpat_x_assum `compile_group_dispatch_linear _ _ _ = _` mp_tac >>
  simp[compile_group_dispatch_linear_def, comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `compile_external_groups _ groups cut = (jobs,last)` >>
  `sublist (FLAT (MAP FST rows)) (added_labels cut last)` by
    metis_tac[scratch_runtime_external_group_occurrences] >>
  `cs_extends cut last` by
    metis_tac[REWRITE_RULE [ci_mono_def] groupedEntryCountersTheory.compile_external_groups_ci_mono,
      pairTheory.SND] >>
  `cs_extends last b` by metis_tac[cs_appends_def, cs_appends_emit_helpers] >>
  `cs_extends a cut` by
    metis_tac[externalEntryShapeTheory.compile_linear_dispatch_prefix_labels, pairTheory.SND] >>
  `added_labels a b = added_labels a cut ++ (added_labels cut last ++ added_labels last b)` by
    metis_tac[externalEntryShapeTheory.added_labels_trans, cs_extends_trans] >>
  qpat_assum `added_labels a b = _` SUBST1_TAC >>
  irule rich_listTheory.sublist_append_include >>
  irule rich_listTheory.sublist_trans >>
  qexists_tac `added_labels cut last` >> simp[rich_listTheory.sublist_append_suffix]
QED

Theorem scratch_runtime_group_phase_rows:
  !groups rows.
    LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = (FST pkg,[]) /\ k = FST pkg
    | ExternalDefaults common entries specs off =>
        row = (common.ec_common_label, MAP (\(_,k,_,_). k) entries)) groups rows /\
    EVERY P (FLAT (MAP SND rows) ++ MAP FST rows) ==>
    ?phases. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups phases /\
      EVERY P (FLAT (MAP FST phases) ++ FLAT (MAP SND phases))
Proof
  Induct >- (Cases >> simp[] >> qexists_tac `[]` >> simp[]) >>
  gen_tac >> Cases >> simp[] >>
  namedCases_on `h` ["sel pkg", "common entries specs off"]
  >- (PairCases_on `sel` >>
      simp[EVERY_APPEND] >> rpt strip_tac >> gvs[] >>
      first_x_assum drule >> simp[] >> strip_tac >>
      qexists_tac `([FST pkg],[])::phases` >> simp[EVERY_APPEND]) >>
  simp[EVERY_APPEND] >> rpt strip_tac >> gvs[] >>
  first_x_assum drule >> simp[] >> strip_tac >>
  qexists_tac `(MAP (\(_,k,_,_). k) entries,[common.ec_common_label])::phases` >>
  simp[EVERY_APPEND]
QED

Theorem scratch_runtime_grouped_run_result[local]:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit ==>
  ?fin data.
    compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) /\
    extract_context_with_internals "__entry" ints fin = SOME (unit.cu_context,data) /\
    lowering_context_ok unit.cu_context
Proof
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem scratch_runtime_region_group_jobs_result[local]:
  !groups rows method s.
    LIST_REL (\g row. case g of
      ExternalSingle sel pkg => SND row = []
    | ExternalDefaults common entries specs off =>
        SND row = [common.ec_common_label] /\
        !vars. P (ExternalCommonJob common vars) common.ec_common_label) groups rows ==>
    LIST_REL P (FST (compile_external_groups method groups s)) (FLAT (MAP SND rows))
Proof
  Induct >- (Cases >> simp[compile_external_groups_def, comp_return_def]) >>
  gen_tac >> Cases >> simp[] >> Cases_on `h`
  >- (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
      simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
           comp_return_def, pairTheory.UNCURRY]) >>
  simp[compile_external_groups_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, pairTheory.UNCURRY]
QED

Theorem scratch_runtime_region_dispatch_jobs_result:
  LIST_REL (\g row. case g of
    ExternalSingle sel pkg => SND row = []
  | ExternalDefaults common entries specs off =>
      SND row = [common.ec_common_label] /\
      !vars. P (ExternalCommonJob common vars) common.ec_common_label) groups rows ==>
  LIST_REL P (FST (compile_group_dispatch_linear groups fb s)) (FLAT (MAP SND rows))
Proof
  simp[compile_group_dispatch_linear_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, pairTheory.UNCURRY] >>
  metis_tac[scratch_runtime_region_group_jobs_result]
QED

Theorem scratch_runtime_group_rows_distinct:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label])) groups rows ==>
  ALL_DISTINCT (FLAT (MAP FST rows) ++ FLAT (MAP SND rows))
Proof
  strip_tac >>
  `?fn. venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn` by
    (drule scratch_runtime_grouped_run_result >> strip_tac >>
     qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
     simp[extract_context_with_internals_def, AllCaseEqs()] >> strip_tac >>
     qpat_x_assum `_ = unit.cu_context` (SUBST1_TAC o SYM) >>
     simp[mk_venom_context_def, mk_raw_function_def, lookup_function_def, FIND_thm]) >>
  drule_all entryRejectCodeTheory.run_grouped_lowering_dispatch_code >> strip_tac >>
  `sublist (FLAT (MAP FST rows)) (added_labels sf sd)` by
    (irule scratch_runtime_group_dispatch_occurrences >>
     goal_assum (drule_at Any) >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     Cases >> simp[] >> PairCases_on `p` >> simp[]) >>
  `LIST_REL (\j k. case j of ExternalLegacyJob pkg => k = FST pkg
               | ExternalCommonJob common vars => k = common.ec_common_label)
     jobs (FLAT (MAP SND rows))` by
    (qpat_assum `compile_group_dispatch_linear groups _ _ = _`
       (SUBST1_TAC o SYM o REWRITE_RULE [pairTheory.FST] o Q.AP_TERM `FST`) >>
     irule scratch_runtime_region_dispatch_jobs_result >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     Cases >> simp[] >> PairCases_on `p` >> simp[]) >>
  drule_all scratch_runtime_group_job_occurrences >> strip_tac >>
  drule_all scratch_runtime_label_occurrences_compose >> strip_tac >>
  `ALL_DISTINCT (added_labels sf sx)` by
    (`cs_extends sf sx` by metis_tac[cs_extends_trans] >>
     `added_labels sf se = added_labels sf sx ++ added_labels sx se` by
       metis_tac[externalEntryShapeTheory.added_labels_trans] >>
     `ALL_DISTINCT (added_labels sf se)` by
       metis_tac[cs_extends_trans, block_labels_cs_extends, ALL_DISTINCT_APPEND] >>
     qpat_x_assum `ALL_DISTINCT (added_labels sf se)` mp_tac >>
     simp[ALL_DISTINCT_APPEND]) >>
  metis_tac[rich_listTheory.sublist_ALL_DISTINCT]
QED
