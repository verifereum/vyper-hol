(* Linear and grouped lowering use the same window for all function
   bodies. Grouped lowering also compiles omitted defaults. *)
Theory linkedRuntimeDallocaWindows
Ancestors
  runtimePeakMemoryStmtAll runtimePeakMemoryExprAll runtimePeakMemoryExpr
  runtimePeakMemoryPackage runtimePeakMemoryRuntime runtimePeakMemoryCode
  compileUnit compileVyper moduleLowering vyperCompiler stmtLowering
  compileEnv venomInst list pair option compileUnitPackageShape

Theorem linked_runtime_stmt_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !ce ty ss st. ce.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts ce NoLoop ty ss st))
Proof
  strip_tac >> drule_all dalloca_windows_compile_stmt_targets_all >> strip_tac >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`ce`,`NoLoop`,`ty`,`ss`,`st`] mp_tac) >>
  simp[peak_stmt_targets_def]
QED

Theorem linked_runtime_expr_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !ce ty e st. compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_expr ce ty e st))
Proof
  strip_tac >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (simp[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
  rpt strip_tac >> Cases_on `compile_expr ce ty e st` >> simp[] >>
  metis_tac[runtimePeakMemoryStmtTheory.peak_compile_expr_from_windows]
QED

Theorem linked_runtime_selector_labels[local]:
  MAP (FST o SND) (build_selectors tenv (MAP SND fs)) =
    MAP FST (MAP (set_external_package_target target o
      package_external_fn_unit mods tr keys) fs) /\
  EVERY (\p. isPREFIX "fn_" (FST p))
    (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs)
Proof
  Induct_on `fs` >> simp[build_selectors_def] >> gen_tac >> PairCases_on `h` >>
  fs[build_selectors_def, compute_selector_def, package_external_fn_unit_def,
     set_external_package_target_def, combinTheory.o_DEF]
QED

Theorem linked_compile_env_exit[local]:
  (build_compile_env_unit mods src vis mut name args rt ss tr).ce_ctor_exit_label = NONE
Proof
  simp[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on `vis = Internal` >> simp[]
QED

Theorem linked_runtime_external_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_external_function_body ce args nr key tr vw ss rt st)))
    (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  simp[combinTheory.o_DEF, package_external_fn_unit_def, set_external_package_target_def] >>
  rpt strip_tac >> irule runtime_region_external_body >>
  Cases_on `f7 = NoneT` >>
  simp[update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem linked_internal_package_regions:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st)))
    (MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys mode ilen) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  simp[combinTheory.o_DEF, package_internal_fn_unit_def, set_internal_package_target_def] >>
  rpt strip_tac >> irule packaged_region_internal_body >>
  simp[update_cenv_nonreentrant_def, linked_compile_env_exit]
QED

Theorem linked_runtime_fallback_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  case set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) of
    NONE => T
  | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  Cases_on `fb` >> simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  PairCases_on `x` >> simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  rpt strip_tac >> irule runtime_region_fallback_body >>
  Cases_on `x7 = NoneT` >>
  simp[update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem linked_runtime_group_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_expr common.ec_env ct e st))))
    (MAP (package_external_group_unit mods target tr keys) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`window` |-> `window`] linked_runtime_expr_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  Cases_on `NULL f6` >> Cases_on `f7 = NoneT` >>
  simp[package_external_group_unit_def, package_external_fn_unit_def,
       set_external_package_target_def, update_cenv_nonreentrant_def,
       update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem lower_vyper_runtime_unit_dalloca_windows_mods:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >>
  strip_tac >> gen_tac >> disch_tac
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
    (irule runtime_grouped_package_region_windows >>
     goal_assum (drule_at (Pat `run_grouped_lowering _ _ _ _ _ = SOME _`)) >>
     goal_assum (drule_at (Pat `MEM _ _`)) >>
     simp[EVERY_MAP, groupedInternalLabelsTheory.package_external_group_unit_labels,
          runtime_linked_internal_descriptor_labels] >>
     drule_all linked_runtime_group_regions >> strip_tac >>
     mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`, `linked_fs` |-> `q`]
       runtime_group_unit_package_rows) >>
     strip_tac >> qexists_tac `rows` >> fs[EVERY_MAP] >>
     conj_tac
     >- (irule (SIMP_RULE (srw_ss()) [EVERY_MAP] linked_internal_package_regions) >> simp[]) >>
     irule linked_runtime_fallback_regions >> simp[]) >>
  irule runtime_ordinary_package_region_windows >>
  goal_assum (drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  goal_assum (drule_at (Pat `MEM _ _`)) >>
  simp[linked_runtime_selector_labels, runtime_linked_internal_descriptor_labels] >>
  metis_tac[linked_runtime_external_regions, linked_internal_package_regions,
            linked_runtime_fallback_regions]
QED

Theorem linked_external_package_exit[local,simp]:
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt). ce.ce_ctor_exit_label = NONE)
    (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs)
Proof
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  Cases_on `f7 = NoneT` >>
  simp[combinTheory.o_DEF, package_external_fn_unit_def, set_external_package_target_def,
       update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem linked_internal_package_exit[simp]:
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt). ce.ce_ctor_exit_label = NONE)
    (MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys mode ilen) fs)
Proof
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  simp[combinTheory.o_DEF, package_internal_fn_unit_def, set_internal_package_target_def,
       update_cenv_nonreentrant_def, linked_compile_env_exit]
QED

Theorem linked_fallback_package_exit[local,simp]:
  case set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) of
    NONE => T
  | SOME (ce,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
Proof
  Cases_on `fb` >> simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  PairCases_on `x` >> Cases_on `x7 = NoneT` >>
  simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
       update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem linked_group_package_exit[local,simp]:
  EVERY (\g. case g of
      ExternalSingle sel (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) => ce.ce_ctor_exit_label = NONE
    | ExternalDefaults common entries specs off => common.ec_env.ce_ctor_exit_label = NONE)
    (MAP (package_external_group_unit mods target tr keys) fs)
Proof
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  Cases_on `NULL f6` >> Cases_on `f7 = NoneT` >>
  simp[package_external_group_unit_def, package_external_fn_unit_def,
       set_external_package_target_def, update_cenv_nonreentrant_def,
       update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem lower_vyper_runtime_unit_mods_decode_windows:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_decode_windows fn
Proof
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >>
  strip_tac >> gen_tac >> disch_tac
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
    (irule runtime_grouped_package_decode_windows >>
     goal_assum (drule_at (Pat `run_grouped_lowering _ _ _ _ _ = SOME _`)) >>
     goal_assum (drule_at (Pat `MEM _ _`)) >>
     simp[groupedInternalLabelsTheory.package_external_group_unit_labels,
          runtime_linked_internal_descriptor_labels] >>
     mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`, `linked_fs` |-> `q`]
       runtime_group_unit_package_rows) >>
     strip_tac >> qexists_tac `rows` >> fs[EVERY_MAP, groupedInternalLabelsTheory.package_external_group_unit_labels]) >>
  irule runtime_ordinary_package_decode_windows >>
  goal_assum (drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  goal_assum (drule_at (Pat `MEM _ _`)) >>
  simp[linked_runtime_selector_labels, runtime_linked_internal_descriptor_labels]
QED

Theorem lower_vyper_runtime_unit_mods_scoped_restore_windows:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_scoped_restore_windows fn
Proof
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >>
  strip_tac >> gen_tac >> disch_tac
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
    (irule runtime_grouped_package_scoped_restore_windows >>
     goal_assum (drule_at (Pat `run_grouped_lowering _ _ _ _ _ = SOME _`)) >>
     goal_assum (drule_at (Pat `MEM _ _`)) >>
     simp[groupedInternalLabelsTheory.package_external_group_unit_labels,
          package_internal_fn_unit_shape_dynamic, package_fallback_fn_unit_shape_dynamic,
          EVERY_MAP, EVERY_MEM, package_external_group_unit_shape_dynamic] >>
     mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`, `linked_fs` |-> `q`]
       runtime_group_unit_package_rows) >>
     strip_tac >> qexists_tac `rows` >>
     fs[EVERY_MAP, EVERY_MEM, groupedInternalLabelsTheory.package_external_group_unit_labels]) >>
  irule runtime_ordinary_package_scoped_restore_windows >>
  goal_assum (drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  goal_assum (drule_at (Pat `MEM _ _`)) >>
  simp[linked_runtime_selector_labels, package_internal_fn_unit_shape_dynamic,
       package_fallback_fn_unit_shape_dynamic, EVERY_MAP, EVERY_MEM, combinTheory.o_DEF,
       package_external_fn_unit_shape_dynamic]
QED
