Theory firstRepeatLinkedDeploy
Ancestors
  firstRepeatDeploy firstRepeatPackageStep firstRepeatPackageNames firstRepeatShapeTargets loweringFirstRepeatSource
  linkedDeployFirstRepeatShape runtimePeakMemoryPackage bodyFullShadowInternalCode
  firstRepeatCfg compileUnit compileVyper compileEnv vyperCompiler
  loweringFirstRepeatFragments loweringShapeDefs loweringStateRelDefs loweringFirstRepeatCompose unitShapeDefs venomWf venomInst
  emitHelperProps fragExec list pred_set pair

Triviality deploy_initial_external:
  isPREFIX "internal " k ==>
  label_external (initial_compile_state "__deploy") k
Proof
  strip_tac >>
  `~isPREFIX "@" k /\ k <> "__deploy"` by
    (Cases_on `k` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  `k NOTIN compiler_labels_future 0` by metis_tac[runtime_future_label_prefix] >>
  fs[label_external_def, bound_labels_def, initial_compile_state_def]
QED

Triviality deploy_runner_first_repeat:
  run_deploy_lowering has rp bc cap args ds pkgs ce stmts pay nr key tr "__deploy" = SOME unit /\
  o1_source_unit_ok unit /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) pkgs /\
  EVERY (\p. isPREFIX "internal " (FST p)) pkgs ==>
  !func lbl. MEM func unit.cu_context.ctx_functions /\ fn_first_repeat_label func lbl ==>
    num_preds func lbl = 2
Proof
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ start = ((),fin)` >>
  `"__deploy" NOTIN compiler_labels_future 0` by
    (strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  qpat_assum `extract_context_with_internals _ _ _ = SOME (ctx,_)`
    (strip_assume_tac o REWRITE_RULE [package_labels_descriptors] o MATCH_MP extract_context_internal_names) >>
  `ALL_DISTINCT (MAP FST pkgs)` by
    fs[lowering_context_ok_def, ctx_fn_names_def, install_immutable_reservation_def] >>
  `EVERY inst_shape_ok (state_insts fin)` by
    (drule every_extracted_context_state_insts >>
     disch_then match_mp_tac >>
     fs[o1_source_unit_ok_def, unit_shape_ok_def, EVERY_MEM, fn_shape_ok_def,
        install_immutable_reservation_def] >> rpt strip_tac >>
     qpat_assum `!e. MEM e ctx.ctx_functions ==> fn_entry_label e = _ /\ _` drule >>
     simp[]) >>
  `compile_state_ok start /\
   bb_succs <|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts|> = []` by
    simp[Abbr `start`, initial_compile_state_def, compile_state_ok_def, DISJOINT_ALT, bound_labels_def, bb_succs_def] >>
  `!k. MEM k (MAP FST pkgs) ==> label_external start k` by
    (simp[Abbr `start`, MEM_MAP] >> rpt strip_tac >> gvs[] >>
     irule deploy_initial_external >> fs[EVERY_MEM]) >>
  `package_loop_step {} (set (MAP FST pkgs)) start fin` by
    (mp_tac (Q.INST [`a` |-> `start`, `sz` |-> `LENGTH (bc : byte list)`, `ints` |-> `pkgs`,
       `data_size` |-> `ds`] package_generate_deploy) >> simp[]) >>
  `!fn. lowering_loop_regions (COMPL (compiler_labels_future 0)) (fn with fn_blocks := all_blocks fin)` by
    (`start.cs_next_label = 0 /\ start.cs_blocks = []` by simp[Abbr `start`, initial_compile_state_def] >>
     qpat_assum `package_loop_step _ _ start fin`
       (strip_assume_tac o REWRITE_RULE [package_loop_step_def]) >>
     drule lowering_fragment_block_stream >> simp[] >> strip_tac >> gen_tac >>
     qpat_assum `!fn. lowering_loop_regions _ _` (mp_tac o Q.SPEC `fn`) >>
     qpat_assum `start.cs_next_label = 0` (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
  fs[install_immutable_reservation_def] >>
  `o1_source_unit_ok <|cu_context := ctx; cu_data_segment := data|>` by
    (qpat_x_assum `o1_source_unit_ok _` mp_tac >>
     simp[o1_source_unit_ok_def, unit_shape_ok_def, entry_fn_first_def,
          internal_termination_ok_def]) >>
  `EVERY (\f. f.fn_name NOTIN compiler_labels_future 0) ctx.ctx_functions` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     Cases_on `f.fn_name = "__deploy"` >> fs[] >>
     `MEM (f.fn_name) (MAP (\g. g.fn_name) ctx.ctx_functions)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     qpat_x_assum `MEM f.fn_name (MAP _ _)` mp_tac >>
     PURE_ASM_REWRITE_TAC [] >> simp[] >>
     strip_tac >>
     `label_external start f.fn_name` by metis_tac[] >>
     fs[label_external_def, Abbr `start`, initial_compile_state_def]) >>
  qpat_assum `extract_context_with_internals _ _ _ = SOME (ctx,data)`
    (mp_tac o PART_MATCH (lhand o lhand)
      (SIMP_RULE (srw_ss()) []
        (Q.INST [`unit` |-> `<|cu_context := ctx; cu_data_segment := data|>`,
           `exposed` |-> `COMPL (compiler_labels_future 0)`,
           `fn` |-> `ARB : ir_function`] extracted_source_regions_first_repeat_preds)) o concl) >>
  simp[]
QED

Theorem lower_vyper_deploy_unit_mods_first_repeat_preds:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit ==>
  !func lbl. MEM func unit.cu_context.ctx_functions /\ fn_first_repeat_label func lbl ==>
    num_preds func lbl = 2
Proof
  strip_tac >> drule linked_deploy_first_repeat_source_shape >> strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  PURE_REWRITE_TAC [lower_vyper_deploy_unit_mods_def, LET_THM] >> BETA_TAC >>
  pairarg_tac >> PURE_ASM_REWRITE_TAC[] >>
  CONV_TAC (DEPTH_CONV (BETA_CONV ORELSEC pairLib.PAIRED_BETA_CONV)) >>
  qmatch_goalsub_abbrev_tac `if reject then NONE else _` >>
  Cases_on `reject` >- simp[] >>
  qpat_x_assum `Abbrev _` kall_tac >> simp[] >>
  Cases_on `ctor_fn`
  >- (simp[set_constructor_package_target_def] >> strip_tac >>
      drule deploy_runner_first_repeat >> simp[]) >>
  simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `run_deploy_lowering _ _ _ _ _ _ pkgs _ _ _ _ _ _ _ = _` >>
  `EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) pkgs` by
    simp[Abbr `pkgs`, EVERY_MAP, EVERY_MEM, package_internal_ctor_scope] >>
  `EVERY (\p. isPREFIX "internal " (FST p)) pkgs` by
    (`EVERY (isPREFIX "internal ") (MAP FST (internal_fn_descriptors pkgs))` by
       simp[EVERY_MAP, Abbr `pkgs`, runtime_linked_internal_descriptor_labels] >>
     qpat_x_assum `EVERY _ (MAP FST (internal_fn_descriptors pkgs))`
       (mp_tac o PURE_REWRITE_RULE [package_labels_descriptors]) >>
     simp[EVERY_MAP, combinTheory.o_DEF]) >>
  drule deploy_runner_first_repeat >> simp[]
QED

Theorem lower_vyper_deploy_unit_mods_first_repeat_preds_bounded:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode = SOME unit ==>
  EVERY fn_first_repeat_preds_bounded unit.cu_context.ctx_functions
Proof
  strip_tac >> drule lower_vyper_deploy_unit_mods_first_repeat_preds >>
  simp[EVERY_MEM, fn_first_repeat_preds_bounded_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED
