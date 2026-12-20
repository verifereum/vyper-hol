Theory firstRepeatLinkedRuntime
Ancestors
  firstRepeatRuntimeGroups firstRepeatRuntimeLinear firstRepeatGroupedRows
  firstRepeatPackageNames firstRepeatPackageStep firstRepeatShapeTargets
  loweringFirstRepeatSource loweringFirstRepeatFragments linkedRuntimeFirstRepeatShape
  runtimePeakMemoryPackage defaultDispatchModsRun compileUnitPackageShape bodyFullShadowInternalCode
  groupedInternalLabels externalEntryChecks loweringShapeProps vyperCompiler compileUnit compileVyper
  compileEnv context firstRepeatCfg unitShapeDefs venomWf venomInst moduleLowering
  loweringShapeDefs loweringStateRelDefs emitHelperProps fragExec list pred_set pair

Triviality runtime_initial_scope:
  compile_state_ok (initial_compile_state "__entry") /\
  bb_succs <|bb_label := (initial_compile_state "__entry").cs_current_bb;
             bb_instructions := (initial_compile_state "__entry").cs_current_insts|> = []
Proof
  simp[initial_compile_state_def, compile_state_ok_def, IN_DISJOINT, bound_labels_def, bb_succs_def] >>
  strip_tac >> drule runtime_future_label_prefix >> simp[]
QED

Triviality runtime_initial_label_external:
  isPREFIX "fn_" k \/ isPREFIX "internal " k ==>
  label_external (initial_compile_state "__entry") k
Proof
  `(isPREFIX "fn_" k \/ isPREFIX "internal " k) ==> k <> "__entry" /\ ~isPREFIX "@" k` by
    (Cases_on `k` >> simp[] >> Cases_on `t` >> simp[] >> strip_tac >> fs[]) >>
  disch_tac >>
  `k <> "__entry" /\ k NOTIN compiler_labels_future 0` by
    metis_tac[runtime_future_label_prefix] >>
  simp[label_external_def, initial_compile_state_def, bound_labels_def]
QED


Triviality runtime_initial_names:
  (!k. MEM k labs ==> isPREFIX "fn_" k) /\
  (!k. MEM k internals ==> isPREFIX "internal " k) ==>
  (!k. MEM k labs ==> label_external (initial_compile_state "__entry") k) /\
  (!k. MEM k internals ==>
    label_external (initial_compile_state "__entry") k /\ ~MEM k labs)
Proof
  strip_tac >>
  `!k. isPREFIX "internal " k ==> ~isPREFIX "fn_" k` by
     (Cases >> simp[] >> Cases_on `t` >> simp[]) >>
  metis_tac[runtime_initial_label_external]
QED

Triviality runtime_shape_and_names:
  extract_context_with_internals "__entry" ints z = SOME (ctx,data) /\
  o1_source_unit_ok <|cu_context := ctx; cu_data_segment := data|> /\
  lowering_context_ok ctx /\ EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) ==>
  EVERY inst_shape_ok (state_insts z) /\ ALL_DISTINCT (MAP FST ints) /\
  (!k. MEM k (MAP FST ints) ==> isPREFIX "internal " k)
Proof
  strip_tac >> conj_tac
  >- (drule every_extracted_context_state_insts >>
      fs[o1_source_unit_ok_def, unit_shape_ok_def, EVERY_MEM, fn_shape_ok_def] >> metis_tac[]) >>
  conj_tac
  >- (drule_all extract_context_descriptors_distinct >> simp[package_labels_descriptors]) >>
  `EVERY (isPREFIX "internal ") (MAP FST (internal_fn_descriptors ints))` by
    simp[EVERY_MAP] >>
  qpat_x_assum `EVERY _ (MAP FST (internal_fn_descriptors ints))`
    (mp_tac o PURE_REWRITE_RULE [package_labels_descriptors]) >>
  simp[EVERY_MEM]
QED

Triviality runtime_initial_extract_first_repeat:
  extract_context_with_internals "__entry" ints z = SOME (ctx,data) /\
  o1_source_unit_ok <|cu_context := ctx; cu_data_segment := data|> /\
  (!k. MEM k (MAP FST ints) ==> isPREFIX "internal " k) /\
  package_loop_step allowed binds (initial_compile_state "__entry") z ==>
  !func lbl. MEM func ctx.ctx_functions /\ fn_first_repeat_label func lbl ==> num_preds func lbl = 2
Proof
  strip_tac >>
  `"__entry" NOTIN compiler_labels_future 0` by
    (strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  drule extract_context_internal_names >> simp[package_labels_descriptors] >> strip_tac >>
  `EVERY (\f. f.fn_name NOTIN compiler_labels_future 0) ctx.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     Cases_on `f.fn_name = "__entry"` >> fs[] >>
     `MEM (f.fn_name) (MAP (\g. g.fn_name) ctx.ctx_functions)` by (simp[MEM_MAP] >> metis_tac[]) >>
     qpat_x_assum `MEM f.fn_name (MAP _ _)` mp_tac >>
     PURE_ASM_REWRITE_TAC [] >> simp[] >> strip_tac >>
     `label_external (initial_compile_state "__entry") f.fn_name` by
       (irule runtime_initial_label_external >> simp[] >> metis_tac[]) >>
     fs[label_external_def, initial_compile_state_def]) >>
  `!fn. lowering_loop_regions (COMPL (compiler_labels_future 0)) (fn with fn_blocks := all_blocks z)` by
    (qpat_x_assum `package_loop_step _ _ _ z`
      (strip_assume_tac o REWRITE_RULE [package_loop_step_def]) >>
     drule lowering_fragment_block_stream >> simp[initial_compile_state_def] >> strip_tac >>
     gen_tac >> first_x_assum (mp_tac o Q.SPEC `fn`) >> simp[initial_compile_state_def]) >>
  qpat_assum `extract_context_with_internals _ _ _ = SOME (ctx,data)`
    (mp_tac o PART_MATCH (lhand o lhand)
      (SIMP_RULE (srw_ss()) []
        (Q.INST [`unit` |-> `<|cu_context := ctx; cu_data_segment := data|>`,
           `exposed` |-> `COMPL (compiler_labels_future 0)`,
           `fn` |-> `ARB : ir_function`] extracted_source_regions_first_repeat_preds)) o concl) >>
  simp[]
QED

Triviality linear_selector_name_map:
  MAP SND (MAP (\(sel,lbl,tag). (sel,lbl)) sels) = MAP (FST o SND) sels
Proof
  simp[MAP_MAP_o] >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM, FORALL_PROD]
QED

Triviality runtime_ordinary_first_repeat:
  run_lowering sels pkgs ints fb policy bc mb db info "__entry" = SOME unit /\
  o1_source_unit_ok unit /\
  EVERY (\(sel,k,z). isPREFIX "fn_" k) sels /\
  EVERY (\p. isPREFIX "fn_" (FST p)) pkgs /\
  MAP (FST o SND) sels = MAP FST pkgs /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) pkgs /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ints /\
  OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE) fb ==>
  !func lbl. MEM func unit.cu_context.ctx_functions /\ fn_first_repeat_label func lbl ==> num_preds func lbl = 2
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST pkgs)` by
    (drule runtime_ordinary_package_labels_distinct >> fs[internal_label_ok_def]) >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >> strip_tac >>
  gvs[lowering_policy_ok_def] >>
  qpat_assum `extract_context_with_internals _ _ _ = _`
    (mp_tac o PART_MATCH (lhand o lhand) runtime_shape_and_names o concl) >>
  simp[] >> strip_tac >>
  qabbrev_tac `ls = MAP FST (pkgs : (string # compile_env # (string # bool # bool # num # abi_dec_info) list #
     num # bool # bool # num # bool # bool # stmt list # type option) list)` >>
  `ls = MAP SND (MAP (\(sel,lbl,tag). (sel,lbl)) (sels : (num # string # bool) list))` by
    simp[Abbr `ls`, linear_selector_name_map] >>
  `!k. MEM k ls ==> isPREFIX "fn_" k` by
    (simp[Abbr `ls`, MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>

  `(!k. MEM k ls ==> label_external (initial_compile_state "__entry") k) /\
    (!k. MEM k (MAP FST ints) ==>
      label_external (initial_compile_state "__entry") k /\ ~MEM k ls)` by
    (match_mp_tac runtime_initial_names >> fs[]) >>
  `package_loop_step (set ls) (set ls UNION set (MAP FST ints)) (initial_compile_state "__entry") st1` by
    (mp_tac (Q.INST [`labs` |-> `ls`, `a` |-> `initial_compile_state "__entry"`, `z` |-> `st1`]
       package_generate_runtime_linear) >>
     fs[runtime_initial_scope]) >>
  qpat_assum `extract_context_with_internals _ _ _ = SOME (ctx,data)`
    (mp_tac o PART_MATCH (lhand o lhand)
      (Q.INST [`allowed` |-> `set ls`, `binds` |-> `set ls UNION set (MAP FST ints)`]
         runtime_initial_extract_first_repeat) o concl) >>
  simp[]
QED

Triviality runtime_grouped_first_repeat:
  run_grouped_lowering groups ints fb policy "__entry" = SOME unit /\
  o1_source_unit_ok unit /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[]) /\ (FST (SND pkg)).ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]) /\
        common.ec_env.ce_ctor_exit_label = NONE) groups rows /\
  EVERY (isPREFIX "fn_") (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) /\
  EVERY group_entry_labels_ok groups /\
  EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints) /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ints /\
  OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE) fb ==>
  !func lbl. MEM func unit.cu_context.ctx_functions /\ fn_first_repeat_label func lbl ==> num_preds func lbl = 2
Proof
  strip_tac >>
  qabbrev_tac `ls = FLAT (MAP FST (rows : (string list # string list) list)) ++ FLAT (MAP SND rows)` >>
  `ALL_DISTINCT ls` by
    (simp[Abbr `ls`] >>
     drule scratch_runtime_group_rows_distinct >> fs[internal_label_ok_def] >>
     disch_then irule >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     Cases >> simp[] >> PairCases_on `p` >> simp[]) >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  qpat_assum `extract_context_with_internals _ _ _ = _`
    (mp_tac o PART_MATCH (lhand o lhand) runtime_shape_and_names o concl) >>
  simp[] >> strip_tac >>
  `(!k. MEM k ls ==> label_external (initial_compile_state "__entry") k) /\
    (!k. MEM k (MAP FST ints) ==>
      label_external (initial_compile_state "__entry") k /\ ~MEM k ls)` by
    (match_mp_tac runtime_initial_names >> fs[EVERY_MEM]) >>
  `package_loop_step (set ls) (set ls UNION set (MAP FST ints)) (initial_compile_state "__entry") st1` by
    (mp_tac (Q.INST [`a` |-> `initial_compile_state "__entry"`, `z` |-> `st1`]
       package_generate_runtime_grouped) >>
     fs[runtime_initial_scope, Abbr `ls`] >> metis_tac[]) >>
  qpat_assum `extract_context_with_internals _ _ _ = SOME (ctx,data)`
    (mp_tac o PART_MATCH (lhand o lhand)
      (Q.INST [`allowed` |-> `set ls`, `binds` |-> `set ls UNION set (MAP FST ints)`]
         runtime_initial_extract_first_repeat) o concl) >>
  simp[]
QED

Triviality list_rel_every_left:
  !xs ys. LIST_REL R xs ys /\ EVERY P xs ==>
    LIST_REL (\x y. R x y /\ P x) xs ys
Proof
  Induct >> simp[] >> gen_tac >> Cases >> simp[]
QED

Triviality runtime_grouped_package_rows:
  ?rows. LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[]) /\ (FST (SND pkg)).ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries, [common.ec_common_label]) /\
        common.ec_env.ce_ctor_exit_label = NONE)
      (MAP (package_external_group_unit mods target tr keys) exts) rows /\
    EVERY (isPREFIX "fn_") (FLAT (MAP FST rows) ++ FLAT (MAP SND rows))
Proof
  qabbrev_tac `groups = MAP (package_external_group_unit mods target tr keys) exts` >>
  mp_tac (Q.INST [`linked_fs` |-> `exts`] runtime_group_unit_package_rows) >>
  qpat_assum `Abbrev (groups = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  drule_all scratch_runtime_group_phase_rows >> strip_tac >>
  qexists_tac `phases` >> simp[] >>
  `EVERY (\g. case g of
        ExternalSingle _ pkg => (FST (SND pkg)).ce_ctor_exit_label = NONE
      | ExternalDefaults common _ _ _ => common.ec_env.ce_ctor_exit_label = NONE) groups` by
    simp[Abbr `groups`, EVERY_MAP, EVERY_MEM, package_group_ctor_scope] >>
  drule_all list_rel_every_left >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  Cases >> simp[] >> PairCases_on `p` >> simp[]
QED

Theorem lower_vyper_runtime_unit_mods_first_repeat_preds:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
   !func lbl.
     MEM func unit.cu_context.ctx_functions /\ fn_first_repeat_label func lbl ==>
     num_preds func lbl = 2
Proof
  strip_tac >> drule linked_runtime_first_repeat_source_shape >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  rename1 `classify_functions_unit _ _ = (exts,ints,fb,_,_)` >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  qpat_x_assum `classify_functions_unit _ _ = _` (fn th =>
    PURE_REWRITE_TAC [lower_vyper_runtime_unit_mods_def, th, LET_THM]) >>
  CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >>
  qmatch_goalsub_abbrev_tac `(if admitted then (if _ then _ else _) else NONE) = SOME _` >>
  qpat_x_assum `Abbrev (admitted = _)` kall_tac >>
  reverse (Cases_on `admitted` >> PURE_REWRITE_TAC [COND_CLAUSES])
  >- simp[] >>
  qmatch_goalsub_abbrev_tac `run_grouped_lowering _ ips fps _ _` >>
  `EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ips)` by
    simp[Abbr `ips`, runtime_linked_internal_descriptor_labels] >>
  `EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ips` by
    simp[Abbr `ips`, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, package_internal_ctor_scope] >>
  `OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE) fps` by
    simp[Abbr `fps`, package_fallback_ctor_scope] >>
  Cases_on `EXISTS (external_has_defaults o SND) exts`
  >- (Cases_on `EVERY (external_defaults_no_sha256 o SND) exts` >> simp[] >> strip_tac >>
      qmatch_asmsub_abbrev_tac `run_grouped_lowering groups _ _ _ _` >>
      `EVERY group_entry_labels_ok groups` by
        simp[Abbr `groups`, EVERY_MAP, EVERY_MEM, package_external_group_unit_labels] >>
      mp_tac (Q.INST [`tr` |-> `T`, `target` |-> `rpolicy.rpol_target`,
        `keys` |-> `K global_nonreentrant_slot : string -> num`] runtime_grouped_package_rows) >>
      qpat_assum `Abbrev (groups = _)`
        (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      strip_tac >>
      mp_tac (Q.INST [`rows` |-> `rows : (string list # string list) list`,
        `ints` |-> `ips`, `fb` |-> `fps`, `policy` |-> `rpolicy`]
        runtime_grouped_first_repeat) >> fs[]) >>
  simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `run_lowering sels eps _ _ _ _ _ _ _ _` >>
  `EVERY (\(sel,k,z). isPREFIX "fn_" k) sels` by
    simp[Abbr `sels`, build_selectors_fn_labels] >>
  `EVERY (\p. isPREFIX "fn_" (FST p)) eps /\ MAP (FST o SND) sels = MAP FST eps` by
    simp[Abbr `sels`, Abbr `eps`, linked_runtime_selector_labels] >>
  `EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) eps` by
    simp[Abbr `eps`, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF, package_external_ctor_scope] >>
  drule runtime_ordinary_first_repeat >> simp[] >> metis_tac[]
QED

Theorem lower_vyper_runtime_unit_mods_first_repeat_preds_bounded:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  EVERY fn_first_repeat_preds_bounded unit.cu_context.ctx_functions
Proof
  strip_tac >> drule lower_vyper_runtime_unit_mods_first_repeat_preds >>
  simp[EVERY_MEM, fn_first_repeat_preds_bounded_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED
