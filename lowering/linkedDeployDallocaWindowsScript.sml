(* The generator covers the main constructor and the actual ordered
   internal packages, including imported constructors. *)
Theory linkedDeployDallocaWindows
Ancestors
  runtimePeakMemoryStmtAll runtimePeakMemoryRuntime deployPeakMemoryBound
  linkedRuntimeDallocaWindows runtimePeakMemoryPackage
  runtimePeakMemoryCode compileUnit compileVyper moduleLowering
  vyperCompiler stmtLowering compileEnv venomInst list pair option

Theorem lower_vyper_deploy_unit_dalloca_windows_mods_with_runs:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    if track then function_dalloca_windows_with_extend_runs window fn
    else function_dalloca_windows window fn
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  Cases_on `r2` >> simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs()]
  >- (simp[set_constructor_package_target_def] >>
      rpt strip_tac >> irule (SIMP_RULE bool_ss [] run_deploy_lowering_without_constructor_windows) >>
      rpt (goal_assum (drule_at Any))) >>
  pairarg_tac >> simp[] >> rpt strip_tac >>
  `function_dalloca_windows_with_extend_runs window fn` suffices_by
    (Cases_on `track` >> simp[]) >>
  simp_tac bool_ss [] >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] (SIMP_RULE bool_ss []
    (Q.INST [`track` |-> `T`] run_deploy_lowering_region_windows_with_runs))) >>
  disch_then (qspecl_then [`window`, `fn`] mp_tac) >>
  simp[runtime_linked_internal_descriptor_labels] >> impl_tac
  >- (W (fn (_, goal) =>
        let val entry = find_term (can (match_term ``compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _``))
        in mp_tac (PART_MATCH entry (Q.INST [`track` |-> `T`]
          deploy_constructor_entry_region_with_runs) (entry goal)) end) >>
      simp[] >> impl_tac
      >- (reverse conj_tac
          >- (simp[loweringStateRelDefsTheory.compile_state_ok_def, initial_compile_state_def,
                   loweringStateRelDefsTheory.bound_labels_def, pred_setTheory.DISJOINT_ALT] >>
              strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
          mp_tac (Q.INST [`window` |-> `window`] dalloca_windows_compile_stmt_targets_with_runs) >>
          simp[]) >>
      strip_tac >> simp[EVERY_MAP] >>
      irule (SIMP_RULE (srw_ss()) [EVERY_MAP, GSYM AND_IMP_INTRO] linked_internal_package_regions_with_runs) >> simp[]) >>
  simp[]
QED

Theorem lower_vyper_deploy_unit_dalloca_windows_mods =
  SIMP_RULE bool_ss [] (Q.INST [`track` |-> `F`]
    lower_vyper_deploy_unit_dalloca_windows_mods_with_runs)
