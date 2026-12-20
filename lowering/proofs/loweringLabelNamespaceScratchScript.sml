Theory loweringLabelNamespaceScratch
Ancestors
  vyperCompiler venomCompilerWf venomInst loweringShapeDefs loweringShapeProps
  loweringPackageInsts ctorGeneratorShape supportedExprTraverse list pair string
  compileUnit compileVyper compileUnitPackageShape loweringShapeSource
  runtimeUnitShapeMods

val outside_inline = ``\(bb : basic_block). ~isPREFIX "inl" bb.bb_label``

val lowered_block_label = ``\(bb : basic_block).
  bb.bb_label = "__entry" \/ bb.bb_label = "__deploy" \/
  internal_label_ok bb.bb_label \/ jump_label_ok bb.bb_label``

Triviality generated_segment_labels:
  EVERY (\d. internal_label_ok (FST d)) descriptors /\
  LIST_REL (internal_segment_mode_ok static) descriptors segments ==>
  EVERY ^lowered_block_label (FLAT segments)
Proof
  BETA_TAC >> qid_spec_tac `segments` >> Induct_on `descriptors`
  >- (Cases >> simp[]) >>
  gen_tac >> PairCases_on `h` >> Cases >> simp[] >>
  rename1 `internal_segment_mode_ok static _ segment` >>
  Cases_on `segment` >>
  simp[internal_segment_mode_ok_def, EVERY_APPEND, EVERY_MAP] >>
  strip_tac >> gvs[EVERY_MEM, jump_label_ok_def] >> metis_tac[]
QED

Triviality generated_block_labels:
  all_blocks st = entry_blocks ++ FLAT segments /\
  entry_blocks <> [] /\
  ((HD entry_blocks).bb_label = "__entry" \/ (HD entry_blocks).bb_label = "__deploy") /\
  EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry_blocks)) /\
  EVERY (\d. internal_label_ok (FST d)) descriptors /\
  LIST_REL (internal_segment_mode_ok static) descriptors segments ==>
  EVERY ^lowered_block_label (all_blocks st)
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE generated_segment_labels) >> strip_tac >>
  Cases_on `entry_blocks` >> gvs[EVERY_APPEND, EVERY_MAP, EVERY_MEM, MEM_MAP] >>
  metis_tac[]
QED

Triviality lowered_block_label_outside_inline:
  ^lowered_block_label bb ==> ^outside_inline bb
Proof
  BETA_TAC >> PURE_REWRITE_TAC [jump_label_ok_def, internal_label_ok_def,
    rich_listTheory.IS_PREFIX_APPEND] >> strip_tac >> gvs[isPREFIX_THM] >>
  drule compiler_label_prefix >> strip_tac >> gvs[isPREFIX_THM]
QED

val labels_ok = ``\unit. EVERY (\l. ~isPREFIX "inl" l) (unit_label_namespace unit)``

Triviality extracted_block_labels:
  extract_context_with_internals entry internals st = SOME (ctx,data) /\
  EVERY ^lowered_block_label (all_blocks st) ==>
  EVERY (\func. EVERY ^outside_inline func.fn_blocks) ctx.ctx_functions
Proof
  BETA_TAC >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule package_internal_blocks_subset >> strip_tac >>
  gvs[mk_venom_context_def, mk_raw_function_def, EVERY_MEM,
      EVERY_MAP, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[order_abi_encode_blocks_mem] >>
  metis_tac[SIMP_RULE (srw_ss()) [] (BETA_RULE lowered_block_label_outside_inline)]
QED

val labels_simp = [unit_label_namespace_def, EVERY_FLAT, EVERY_MAP, fn_labels_def]

Triviality run_module_runtime_label_namespace:
  run_lowering sels externals internals fallback rp buckets metadata dense info
    "__entry" = SOME unit /\
  EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) sels /\
  EVERY (external_fn_shape_mode_ok F) externals /\
  fallback_shape_mode_ok F fallback /\
  EVERY (internal_fn_shape_mode_ok F) internals /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internals) ==>
  ^labels_ok unit
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[lowering_policy_ok_def] >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`static` |-> `F`] compile_generate_runtime_shape_mode)) >>
  strip_tac >>
  imp_res_tac (BETA_RULE generated_block_labels) >>
  simp labels_simp >>
  drule (REWRITE_RULE [AND_IMP_INTRO] (BETA_RULE extracted_block_labels)) >>
  simp[] >> metis_tac[]
QED

Triviality run_module_grouped_label_namespace:
  run_grouped_lowering groups internals fallback rp "__entry" = SOME unit /\
  EVERY (external_group_shape_mode_ok F) groups /\
  fallback_shape_mode_ok F fallback /\
  EVERY (internal_fn_shape_mode_ok F) internals /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internals) ==>
  ^labels_ok unit
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule_all (Q.INST [`static` |-> `F`] compile_generate_grouped_runtime_shape_mode) >>
  strip_tac >>
  imp_res_tac (BETA_RULE generated_block_labels) >>
  simp labels_simp >>
  drule (REWRITE_RULE [AND_IMP_INTRO] (BETA_RULE extracted_block_labels)) >>
  simp[] >> metis_tac[]
QED

Triviality run_module_deploy_label_namespace:
  run_deploy_lowering has rp bc imm args data_size internals ce stmts pay nr key trans
    "__deploy" = SOME unit /\
  (has ==> cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE /\
           ~supported_stmts_expr_exists (expr_shape_root_mode F) stmts /\
           EVERY (internal_fn_shape_mode_ok F) internals /\
           EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internals)) ==>
  ^labels_ok unit
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[install_immutable_reservation_def] >>
  dxrule (Q.INST [`static` |-> `F`] compile_generate_deploy_shape_mode) >>
  impl_tac >- fs[] >>
  strip_tac >>
  `EVERY (\d. internal_label_ok (FST d))
    (internal_fn_descriptors (if has then internals else []))` by
    (Cases_on `has` >> fs[internal_fn_descriptors_def]) >>
  imp_res_tac (BETA_RULE generated_block_labels) >>
  simp labels_simp >>
  drule (REWRITE_RULE [AND_IMP_INTRO] (BETA_RULE extracted_block_labels)) >>
  simp[] >> metis_tac[]
QED

Theorem lowered_deploy_label_namespace:
  lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit ==>
  ^labels_ok unit
Proof
  BETA_TAC >>
  pure_rewrite_tac[lower_vyper_deploy_unit_mods_def, LET_THM] >> BETA_TAC >>
  pairarg_tac >> PURE_ASM_REWRITE_TAC[] >>
  CONV_TAC (DEPTH_CONV (BETA_CONV ORELSEC pairLib.PAIRED_BETA_CONV)) >>
  qmatch_goalsub_abbrev_tac `if reject then NONE else _` >>
  Cases_on `reject` >- simp[] >>
  qpat_x_assum `Abbrev _` kall_tac >> simp[] >>
  Cases_on `ctor_fn`
  >- (simp[set_constructor_package_target_def] >> strip_tac >>
      drule (BETA_RULE run_module_deploy_label_namespace) >> simp[]) >>
  simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  drule (BETA_RULE run_module_deploy_label_namespace) >>
  simp[] >> disch_then match_mp_tac >>
  qmatch_asmsub_rename_tac `package_constructor_unit _ _ _ ctor_decl` >>
  PairCases_on `ctor_decl` >>
  `cenv_static_mode_ok F
      (build_compile_env_unit mods NONE Deploy ctor_decl0 ctor_decl3 ctor_decl4
         ctor_decl6 ctor_decl7 T) /\
    (build_compile_env_unit mods NONE Deploy ctor_decl0 ctor_decl3 ctor_decl4
       ctor_decl6 ctor_decl7 T).ce_return_pc = NONE` by
    simp[Q.INST [`static` |-> `F`, `vis` |-> `Deploy`]
      build_compile_env_unit_static_mode, expr_shape_root_mode_dynamic,
      EVERY_MEM, dynamic_raw_expr_shape] >>
  gvs[package_constructor_unit_def, set_constructor_package_target_def,
      update_cenv_nonreentrant_def, expr_shape_root_mode_dynamic,
      dynamic_raw_stmt_shape, cenv_static_mode_ok_def] >>
  qmatch_asmsub_abbrev_tac `run_deploy_lowering T _ _ _ _ _ packages _ _ _ _ _ _ _ = _` >>
  qpat_assum `Abbrev (packages = _)`
    (assume_tac o PURE_REWRITE_RULE[markerTheory.Abbrev_def]) >>
  drule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
  impl_tac
  >- (simp[EVERY_MEM, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
      gen_tac >> rename1 `MEM f _ ==> _` >> PairCases_on `f` >>
      simp[dynamic_raw_stmt_shape]) >>
  strip_tac >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality packaged_fallback_shape_dynamic:
  fallback_shape_mode_ok F
    (set_fallback_package_target target
      (package_fallback_fn_unit mods trans (keymap : string -> num) fallback))
Proof
  Cases_on `fallback` >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
       fallback_shape_mode_ok_def] >>
  rename1 `package_fallback_fn_unit _ _ _ (SOME decl)` >>
  PairCases_on `decl` >>
  `external_fn_shape_mode_ok F
    (set_external_package_target target
      (package_external_fn_unit mods trans keymap
        (decl0,decl1,decl2,decl3,decl4,decl5,([] : expr list),decl7,decl8)))` by
    simp[package_external_fn_unit_shape_dynamic] >>
  gvs[package_external_fn_unit_def, set_external_package_target_def,
       external_fn_shape_mode_ok_def, package_fallback_fn_unit_def,
       set_fallback_package_target_def, fallback_shape_mode_ok_def]
QED

Theorem lowered_runtime_label_namespace:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  ^labels_ok unit
Proof
  BETA_TAC >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  PURE_ASM_REWRITE_TAC[lower_vyper_runtime_unit_mods_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV (BETA_CONV ORELSEC pairLib.PAIRED_BETA_CONV)) >>
  qmatch_goalsub_abbrev_tac `if admitted then (if _ then _ else _) else NONE` >>
  reverse (Cases_on `admitted`) >- simp[] >>
  qpat_x_assum `Abbrev (admitted = _)` kall_tac >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  qmatch_goalsub_abbrev_tac `run_grouped_lowering _ ips fps _ _` >>
  `EVERY (internal_fn_shape_mode_ok F) ips /\
   EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips)` by
    (qpat_assum `Abbrev (ips = _)`
       (assume_tac o PURE_REWRITE_RULE[markerTheory.Abbrev_def]) >>
     drule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
     impl_tac >-
       simp[EVERY_MEM, FORALL_PROD, expr_shape_root_mode_dynamic,
            dynamic_raw_expr_shape, dynamic_raw_stmt_shape] >>
     disch_then ACCEPT_TAC) >>
  `fallback_shape_mode_ok F fps` by
    simp[Abbr `fps`, packaged_fallback_shape_dynamic] >>
  IF_CASES_TAC
  >- (IF_CASES_TAC >> simp[] >> strip_tac >>
      drule (BETA_RULE run_module_grouped_label_namespace) >>
      simp[EVERY_MAP, EVERY_MEM] >>
      metis_tac[package_external_fn_unit_shape_dynamic,
                package_external_group_unit_shape_from_package]) >>
  strip_tac >>
  drule (BETA_RULE run_module_runtime_label_namespace) >>
  simp[build_selectors_fn_labels, EVERY_MAP, EVERY_MEM,
       package_external_fn_unit_shape_dynamic]
QED
