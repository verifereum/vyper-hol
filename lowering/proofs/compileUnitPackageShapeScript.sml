Theory compileUnitPackageShape
Ancestors
  list pair finite_map rich_list compileUnit compileVyper compileEnv
  loweringShapeProps loweringShapeSource bodyFullShadowInternalCode
  supportedExprTraverse supportedStmtTraverse
  vyperCompiler venomInst loweringShapeDefs

Theorem expr_shape_root_mode_dynamic:
  expr_shape_root_mode F = expr_raw_shape_root_mode F
Proof
  simp[FUN_EQ_THM, expr_shape_root_mode_def, expr_raw_shape_root_mode_def]
QED

Theorem module_var_locations_src_static[local]:
  !tops src vars.
    (!k loc. FLOOKUP vars k = SOME loc ==> static_loc loc) ==>
    !k loc. FLOOKUP (add_module_var_locations_src src tops vars) k = SOME loc ==>
      static_loc loc
Proof
  Induct >- simp[add_module_var_locations_src_def] >>
  rpt gen_tac >> strip_tac >> simp[add_module_var_locations_src_def] >>
  first_x_assum match_mp_tac >>
  Cases_on `h` >> simp[] >> rpt CASE_TAC >>
  rw[FLOOKUP_UPDATE] >> gvs[static_loc_def] >> metis_tac[]
QED

Theorem module_var_locations_mods_static[local]:
  !mods vars.
    (!k loc. FLOOKUP vars k = SOME loc ==> static_loc loc) ==>
    !k loc. FLOOKUP (add_module_var_locations_mods mods vars) k = SOME loc ==>
      static_loc loc
Proof
  Induct >- simp[add_module_var_locations_mods_def] >>
  Cases_on `h` >> simp[add_module_var_locations_mods_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum match_mp_tac >>
  match_mp_tac module_var_locations_src_static >> first_assum ACCEPT_TAC
QED

Theorem annotated_immutables_src_static[local]:
  !tops src vars.
    (!k loc. FLOOKUP vars k = SOME loc ==> static_loc loc) ==>
    !k loc. FLOOKUP (add_annotated_immutables_src src tops vars) k = SOME loc ==>
      static_loc loc
Proof
  Induct >- simp[add_annotated_immutables_src_def] >>
  Cases_on `h` >> simp[add_annotated_immutables_src_def] >> rpt CASE_TAC >>
  rpt gen_tac >> strip_tac >> first_x_assum match_mp_tac >>
  rw[FLOOKUP_UPDATE] >> gvs[static_loc_def] >> metis_tac[]
QED

Theorem annotated_immutables_mods_static[local]:
  !mods vars.
    (!k loc. FLOOKUP vars k = SOME loc ==> static_loc loc) ==>
    !k loc. FLOOKUP (add_annotated_immutables_mods mods vars) k = SOME loc ==>
      static_loc loc
Proof
  Induct >- simp[add_annotated_immutables_mods_def] >>
  Cases_on `h` >> simp[add_annotated_immutables_mods_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum match_mp_tac >>
  match_mp_tac annotated_immutables_src_static >> first_assum ACCEPT_TAC
QED

Theorem immutable_locations_unit_static[local]:
  (!k loc. FLOOKUP vars k = SOME loc ==> static_loc loc) ==>
  !k loc. FLOOKUP (add_immutable_locations_unit sft mods vars) k = SOME loc ==>
    static_loc loc
Proof
  strip_tac >> Cases_on `mods`
  >- (simp[add_immutable_locations_unit_def, add_annotated_immutables_mods_def] >>
      first_assum ACCEPT_TAC) >>
  PairCases_on `h` >> Cases_on `t`
  >- (Cases_on `h0` >> simp[add_immutable_locations_unit_def]
      >- (rpt strip_tac >> drule add_immutable_locations_FLOOKUP >>
          strip_tac >> gvs[static_loc_def] >> metis_tac[]) >>
      match_mp_tac annotated_immutables_mods_static >> first_assum ACCEPT_TAC) >>
  simp[add_immutable_locations_unit_def] >>
  match_mp_tac annotated_immutables_mods_static >> first_assum ACCEPT_TAC
QED

val _ = Parse.hide "body";

Theorem build_compile_env_unit_static_locations:
  (!k loc. FLOOKUP
     (build_compile_env_unit mods src vis mut fname args ret body use_trans).ce_vars
     k = SOME loc ==> static_loc loc) /\
  (!k loc. FLOOKUP
     (build_compile_env_unit mods src vis mut fname args ret body use_trans).ce_module_vars
     k = SOME loc ==> static_loc loc)
Proof
  simp[build_compile_env_unit_def] >> rpt (pairarg_tac >> gvs[]) >>
  `!k loc. FLOOKUP
     (FST (allocate_args (get_struct_fields (make_struct_fields_map_mods mods))
                        args 0 FEMPTY)) k = SOME loc ==> static_loc loc` by
    (match_mp_tac allocate_args_static >> simp[]) >>
  `!k loc. FLOOKUP
     (add_immutable_locations_unit (get_struct_fields (make_struct_fields_map_mods mods))
       mods (add_module_var_locations_mods mods FEMPTY)) k = SOME loc ==>
     static_loc loc` by
    (match_mp_tac immutable_locations_unit_static >>
     match_mp_tac module_var_locations_mods_static >> simp[]) >>
  qpat_x_assum `allocate_args _ _ _ _ = _`
    (SUBST_ALL_TAC o SYM o SRULE [] o Q.AP_TERM `FST`) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem build_compile_env_unit_static_mode:
  EVERY (\nd. ~supported_exprs_exists (expr_shape_root_mode static) (SND nd))
    (build_func_defaults_mods mods) ==>
  cenv_static_mode_ok static
    (build_compile_env_unit mods src vis mut fname args ret ss use_trans) /\
  (vis <> Internal ==>
    (build_compile_env_unit mods src vis mut fname args ret ss use_trans).ce_return_pc = NONE)
Proof
  strip_tac >>
  mp_tac (Q.INST [`body` |-> `ss`] build_compile_env_unit_static_locations) >>
  simp[build_compile_env_unit_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >>
  Cases_on `vis = Internal` >>
  gvs[allocate_internal_special_vars_def, AllCaseEqs(), cenv_static_mode_ok_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem package_internal_fn_unit_shape:
  packages =
    MAP (set_internal_package_target target o
         package_internal_fn_unit mods use_trans nkeys is_ctor imm_len) fns /\
  EVERY (\nd. ~supported_exprs_exists (expr_shape_root_mode static) (SND nd))
    (build_func_defaults_mods mods) /\
  EVERY (\(src,mut,nr,rr,name,args,dflts,ret,ss).
    ~supported_stmts_expr_exists (expr_shape_root_mode static) ss /\
    (static ==> ~EXISTS stmt_has_extend ss)) fns ==>
  EVERY (internal_fn_shape_mode_ok static) packages /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages)
Proof
  strip_tac >> gvs[] >>
  qpat_x_assum `EVERY _ fns` mp_tac >>
  Induct_on `fns` >- simp[internal_fn_descriptors_def] >>
  gen_tac >> PairCases_on `h` >>
  simp[package_internal_fn_unit_def, set_internal_package_target_def,
       internal_fn_descriptors_def] >>
  strip_tac >>
  qpat_x_assum `EVERY _ fns ==> _` drule >> strip_tac >> simp[] >>
  reverse conj_tac
  >- (pure_rewrite_tac[loweringShapeDefsTheory.internal_label_ok_def] >>
      irule internal_fn_label_prefix) >>
  `cenv_static_mode_ok static
     (build_compile_env_unit mods h0 Internal h1 h4 h5 h7 h8 use_trans)` by
    metis_tac[build_compile_env_unit_static_mode] >>
  gvs[internal_fn_shape_mode_ok_def, update_cenv_nonreentrant_def,
      cenv_static_mode_ok_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem package_external_fn_unit_shape_dynamic:
  external_fn_shape_mode_ok F
    (set_external_package_target target (package_external_fn_unit mods trans nkeys sf))
Proof
  PairCases_on `sf` >>
  qabbrev_tac `ce = build_compile_env_unit mods sf0 External sf1 sf4 sf5 sf7 sf8 trans` >>
  `cenv_static_mode_ok F ce /\ (External <> Internal ==> ce.ce_return_pc = NONE)` by
    (unabbrev_all_tac >> match_mp_tac build_compile_env_unit_static_mode >>
     simp[expr_shape_root_mode_dynamic, EVERY_MEM, dynamic_raw_expr_shape]) >>
  Cases_on `sf7 = NoneT` >>
  gvs[package_external_fn_unit_def, set_external_package_target_def,
      external_fn_shape_mode_ok_def, update_cenv_ret_abi_def,
      update_cenv_nonreentrant_def, cenv_static_mode_ok_def,
      expr_shape_root_mode_dynamic, dynamic_raw_stmt_shape] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem package_external_group_unit_shape_dynamic:
  external_group_shape_mode_ok F (package_external_group_unit mods target trans nkeys sf)
Proof
  `external_fn_shape_mode_ok F
    (set_external_package_target target (package_external_fn_unit mods trans nkeys sf))` by
    simp[package_external_fn_unit_shape_dynamic] >>
  PairCases_on `sf` >>
  simp[package_external_group_unit_def] >> IF_CASES_TAC >> simp[]
  >- simp[external_group_shape_mode_ok_def, compute_selector_def, IS_PREFIX_APPEND] >>
  qmatch_asmsub_abbrev_tac `external_fn_shape_mode_ok F pkg` >>
  PairCases_on `pkg` >>
  fs[external_fn_shape_mode_ok_def, external_group_shape_mode_ok_def,
     external_common_shape_mode_ok_def, external_common_label_def,
     jump_label_ok_def, IS_PREFIX_APPEND] >>
  conj_tac
  >- simp[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD, external_prefix_label_def,
          compute_selector_def, IS_PREFIX_APPEND] >>
  simp[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
       expr_shape_root_mode_dynamic, dynamic_raw_expr_shape]
QED

Theorem package_fallback_fn_unit_shape_dynamic:
  fallback_shape_mode_ok F
    (set_fallback_package_target target
       (package_fallback_fn_unit mods trans (nkeys:string -> num)
        (fb : (num option # function_mutability # bool # bool # string #
               (string # type) list # 'a list # type # stmt list) option)))
Proof
  Cases_on `fb`
  >- simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
          fallback_shape_mode_ok_def] >>
  qmatch_goalsub_rename_tac `SOME sf` >>
  `external_fn_shape_mode_ok F
     (set_external_package_target target
       (package_external_fn_unit mods trans nkeys sf))` by
    simp[package_external_fn_unit_shape_dynamic] >>
  PairCases_on `sf` >>
  gvs[package_external_fn_unit_def, set_external_package_target_def,
      external_fn_shape_mode_ok_def, package_fallback_fn_unit_def,
      set_fallback_package_target_def, fallback_shape_mode_ok_def]
QED

Theorem package_internal_fn_unit_shape_dynamic:
  EVERY (internal_fn_shape_mode_ok F)
    (MAP (set_internal_package_target target o
          package_internal_fn_unit mods trans nkeys is_ctor imm_len) fns) /\
  EVERY (\d. internal_label_ok (FST d))
    (internal_fn_descriptors (MAP (set_internal_package_target target o
      package_internal_fn_unit mods trans nkeys is_ctor imm_len) fns))
Proof
  irule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD, expr_shape_root_mode_dynamic,
       dynamic_raw_stmt_shape, dynamic_raw_expr_shape] >>
  qexistsl_tac [`fns`,`imm_len`,`is_ctor`,`mods`,`nkeys`,`target`,`trans`] >>
  simp[]
QED

Theorem package_constructor_unit_shape_dynamic:
  set_constructor_package_target target (package_constructor_unit mods trans nkeys src) =
    (ce,args,pay,nr,key,tr,ss,rt) ==>
  cenv_static_mode_ok F ce /\ ce.ce_return_pc = NONE
Proof
  PairCases_on `src` >>
  `cenv_static_mode_ok F
       (build_compile_env_unit mods NONE Deploy src0 src3 src4 src6 src7 trans) /\
   (build_compile_env_unit mods NONE Deploy src0 src3 src4 src6 src7 trans).ce_return_pc = NONE` by
    simp[Q.INST [`static` |-> `F`,`vis` |-> `Deploy`] build_compile_env_unit_static_mode,
         EVERY_MEM, expr_shape_root_mode_dynamic, dynamic_raw_expr_shape] >>
  simp[package_constructor_unit_def, set_constructor_package_target_def] >> strip_tac >>
  gvs[update_cenv_nonreentrant_def, cenv_static_mode_ok_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem extract_context_descriptors_distinct:
  extract_context_with_internals entry packages st = SOME (ctx,data) /\
  lowering_context_ok ctx ==>
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages))
Proof
  strip_tac >> drule extract_context_internal_names >> strip_tac >>
  fs[lowering_context_ok_def, ctx_fn_names_def]
QED
