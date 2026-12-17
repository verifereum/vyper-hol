(* The generator covers the main constructor and the actual ordered
   internal packages, including imported constructors. *)
Theory linkedDeployDallocaWindows
Ancestors
  runtimePeakMemoryStmtAll runtimePeakMemoryRuntime deployPeakMemoryBound
  linkedRuntimeDallocaWindows runtimePeakMemoryPackage
  runtimePeakMemoryCode compileUnit compileVyper moduleLowering
  vyperCompiler stmtLowering compileEnv venomInst list pair option

Theorem lower_vyper_deploy_unit_dalloca_windows_mods:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  Cases_on `r2` >> simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs()]
  >- (simp[set_constructor_package_target_def] >>
      rpt strip_tac >> irule run_deploy_lowering_without_constructor_windows >>
      rpt (goal_assum (drule_at Any))) >>
  pairarg_tac >> simp[] >>
  rpt strip_tac >> irule run_deploy_lowering_region_windows >>
  goal_assum (drule_at (Pat `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  simp[runtime_linked_internal_descriptor_labels, linked_internal_package_regions] >>
  irule deploy_constructor_entry_region >> reverse conj_tac
  >- (simp[loweringStateRelDefsTheory.compile_state_ok_def, initial_compile_state_def,
           loweringStateRelDefsTheory.bound_labels_def, pred_setTheory.DISJOINT_ALT] >>
      strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  drule_all dalloca_windows_compile_stmt_targets_all >> simp[]
QED

Theorem lower_vyper_deploy_unit_mods_decode_windows:
  lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_decode_windows fn
Proof
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  Cases_on `r2` >> simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs()]
  >- (simp[set_constructor_package_target_def] >>
      rpt strip_tac >> irule run_deploy_lowering_no_ctor_decode_windows >>
      rpt (goal_assum (drule_at Any))) >>
  pairarg_tac >> simp[] >>
  rpt strip_tac >> irule run_deploy_lowering_decode_windows >>
  goal_assum (drule_at (Pat `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  simp[runtime_linked_internal_descriptor_labels, linked_internal_package_exit]
QED

Theorem lowered_units_decode_windows:
  (lower_vyper_runtime_unit source_tops rp = SOME unit \/
   lower_vyper_deploy_unit source_tops rp runtime_bc = SOME unit \/
   lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_decode_windows fn
Proof
  rpt strip_tac >>
  metis_tac[lower_vyper_runtime_unit_mods_decode_windows,
            lower_vyper_deploy_unit_mods_decode_windows,
            lower_vyper_runtime_unit_mods_singleton, lower_vyper_deploy_unit_mods_singleton]
QED
