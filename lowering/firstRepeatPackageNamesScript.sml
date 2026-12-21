Theory firstRepeatPackageNames
Ancestors
  compileUnit compileVyper compileEnv vyperCompiler runtimePeakMemoryPackage moduleLowering list pair

(* Scratch statement also local in bodyIntCallLinkedPackage.linked_package_descriptor_names. *)
Theorem package_labels_descriptors:
  !pkgs. MAP FST (internal_fn_descriptors pkgs) = MAP FST pkgs
Proof
  Induct >> simp[internal_fn_descriptors_def] >>
  gen_tac >> PairCases_on `h` >> simp[internal_fn_descriptors_def]
QED

Theorem package_internal_ctor_scope:
  (FST (SND (set_internal_package_target target
    (package_internal_fn_unit mods tr keys ctor cap src)))).ce_ctor_exit_label = NONE
Proof
  PairCases_on `src` >>
  simp[package_internal_fn_unit_def, set_internal_package_target_def,
       update_cenv_nonreentrant_def, build_compile_env_unit_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem package_external_ctor_scope:
  (FST (SND (set_external_package_target target
    (package_external_fn_unit mods tr keys src)))).ce_ctor_exit_label = NONE
Proof
  PairCases_on `src` >> Cases_on `src7 = NoneT` >>
  simp[package_external_fn_unit_def, set_external_package_target_def,
       update_cenv_ret_abi_def, update_cenv_nonreentrant_def, build_compile_env_unit_def] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem package_fallback_ctor_scope:
  OPTION_ALL (\p. (FST p).ce_ctor_exit_label = NONE)
    (set_fallback_package_target target (package_fallback_fn_unit mods tr keys src))
Proof
  Cases_on `src` >- simp[set_fallback_package_target_def, package_fallback_fn_unit_def] >>
  PairCases_on `x` >> Cases_on `x7 = NoneT` >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def, update_cenv_ret_abi_def,
       update_cenv_nonreentrant_def, build_compile_env_unit_def] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem package_group_ctor_scope:
  (case package_external_group_unit mods target tr keys src of
     ExternalSingle _ pkg => (FST (SND pkg)).ce_ctor_exit_label = NONE
   | ExternalDefaults common _ _ _ => common.ec_env.ce_ctor_exit_label = NONE)
Proof
  PairCases_on `src` >> simp[package_external_group_unit_def] >>
  IF_CASES_TAC >> simp[package_external_ctor_scope] >> pairarg_tac >> simp[] >>
  `(FST (SND (set_external_package_target target
    (package_external_fn_unit mods tr keys (src0,src1,src2,src3,src4,src5,src6,src7,src8))))).ce_ctor_exit_label = NONE` by
    simp[package_external_ctor_scope] >>
  qpat_assum `set_external_package_target _ _ = _`
    (RULE_ASSUM_TAC o PURE_REWRITE_RULE o single) >> fs[]
QED
