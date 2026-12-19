(* The generator covers the main constructor and the actual ordered
   internal packages, including imported constructors. *)
Theory linkedDeployDallocaWindows
Ancestors
  linkedRawUnitShape ptrOkCheck ptrDiscipline concretizeAnalysisRoots
  loweringCallBudgetHistory pointerClosure pointerConfinedDefs memLocDefs venomFnInstsProofs pred_set
  runtimePeakMemoryStmtAll runtimePeakMemoryRuntime deployPeakMemoryBound
  linkedRuntimeDallocaWindows runtimePeakMemoryPackage
  runtimePeakMemoryCode compileUnit compileVyper moduleLowering
  vyperCompiler stmtLowering compileEnv venomInst list pair option compileUnitPackageShape
  functionInlinerRestoreContract venomInstIdsProps allocaFrontierBound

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

Theorem lower_vyper_deploy_unit_mods_scoped_restore_windows:
  lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_scoped_restore_windows fn
Proof
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  Cases_on `r2` >> simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs()]
  >- (simp[set_constructor_package_target_def] >>
      rpt strip_tac >> irule run_deploy_lowering_no_ctor_scoped_restore_windows >>
      rpt (goal_assum (drule_at Any))) >>
  pairarg_tac >> simp[] >>
  rpt strip_tac >> irule run_deploy_lowering_scoped_restore_windows >>
  goal_assum (drule_at (Pat `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  simp[package_internal_fn_unit_shape_dynamic, linked_internal_package_exit] >>
  metis_tac[package_constructor_unit_shape_dynamic]
QED

Theorem lowered_units_scoped_restore_windows:
  (lower_vyper_runtime_unit source_tops rp = SOME unit \/
   lower_vyper_deploy_unit source_tops rp runtime_bc = SOME unit \/
   lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==> function_scoped_restore_windows fn
Proof
  rpt strip_tac >>
  metis_tac[lower_vyper_runtime_unit_mods_scoped_restore_windows,
            lower_vyper_deploy_unit_mods_scoped_restore_windows,
            lower_vyper_runtime_unit_mods_singleton, lower_vyper_deploy_unit_mods_singleton]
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

Theorem restore_root_no_pointer_stores[local]:
  fn_ptr_ok P fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] ==>
  !i dst x. MEM i (fn_insts fn) /\
    MEM i.inst_opcode [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] /\
    i.inst_operands = [dst; Var x] ==> x NOTIN pointer_derived_vars fn {v}
Proof
  strip_tac >>
  `MEM (EL a opening.bb_instructions) (fn_insts fn) /\
   (EL a opening.bb_instructions).inst_opcode = DALLOCA` by
    (fs[extend_restore_ok_def] >> irule MEM_fn_insts >> qexists_tac `opening` >> simp[EL_MEM]) >>
  `{v} SUBSET ptr_roots P fn` by
    (simp[ptr_roots_def, inst_output_def] >> disj1_tac >> disj2_tac >>
     qexists_tac `EL a opening.bb_instructions` >> simp[]) >>
  `pointer_derived_vars fn {v} SUBSET fn_pv P fn` by
    (simp[fn_pv_def] >> irule ptr_derived_mono >> simp[ptr_roots_finite]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `x IN fn_pv P fn` by metis_tac[SUBSET_DEF] >>
  `i.inst_opcode <> SETFMP` by fs[] >>
  `ptr_use_ok P (fn_pv P fn) i` by metis_tac[fn_ptr_ok_non_setfmp] >>
  qpat_x_assum `ptr_use_ok _ _ _` (mp_tac o REWRITE_RULE [ptr_use_ok_def]) >>
  strip_tac >> first_x_assum (qspec_then `x` mp_tac) >>
  fs[] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  gvs[is_pointer_preserving_op_def, mem_write_ops_def, mem_read_ops_def] >>
  Cases_on `dst = Var x` >> simp[]
QED

Theorem lowered_units_restore_no_pointer_stores:
  (lower_vyper_runtime_unit source_tops rp = SOME unit \/
   lower_vyper_deploy_unit source_tops rp runtime_bc = SOME unit \/
   lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) /\
  MEM fn unit.cu_context.ctx_functions /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] ==>
  !i dst x. MEM i (fn_insts fn) /\
    MEM i.inst_opcode [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] /\
    i.inst_operands = [dst; Var x] ==> x NOTIN pointer_derived_vars fn {v}
Proof
  strip_tac >>
  `lowering_context_ok unit.cu_context` by
    metis_tac[lower_vyper_runtime_unit_raw_shape_mods, lower_vyper_deploy_unit_raw_shape_mods,
              lower_vyper_runtime_unit_mods_singleton, lower_vyper_deploy_unit_mods_singleton] >>
  `ptr_ok_check unit.cu_context` by fs[lowering_context_ok_def] >>
  drule ptr_ok_check_sound >> simp[EVERY_MEM] >>
  disch_then (drule_then strip_assume_tac) >>
  mp_tac (Q.INST [`P` |-> `\nm. set (ctx_ptr_param_list unit.cu_context nm)`]
    restore_root_no_pointer_stores) >> simp[]
QED

Theorem lowered_units_restore_discipline_no_store:
  !source_tops rp runtime_bc mods exps unit.
    (lower_vyper_runtime_unit source_tops rp = SOME unit \/
     lower_vyper_deploy_unit source_tops rp runtime_bc = SOME unit \/
     lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
     lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) ==>
    !fn closing r.
      MEM fn unit.cu_context.ctx_functions /\ MEM closing fn.fn_blocks /\
      r < LENGTH closing.bb_instructions /\
      (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening a mids v.
        extend_restore_ok fn.fn_blocks opening a mids closing r /\
        extend_decode_window_ok fn opening a mids closing r /\
        inl_restore_confined fn opening a mids closing r /\
        (EL a opening.bb_instructions).inst_outputs = [v] /\
        inl_restore_redefined_before_use fn closing r
          (pointer_derived_vars fn {v}) /\
        (!i dst x. MEM i (fn_insts fn) /\
          MEM i.inst_opcode [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] /\
          i.inst_operands = [dst; Var x] ==>
          x NOTIN pointer_derived_vars fn {v})
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  `lowering_context_ok unit.cu_context` by
    metis_tac[lower_vyper_runtime_unit_raw_shape_mods, lower_vyper_deploy_unit_raw_shape_mods,
              lower_vyper_runtime_unit_mods_singleton, lower_vyper_deploy_unit_mods_singleton] >>
  `ALL_DISTINCT (fn_labels fn) /\ fn_inst_ids_distinct fn` by
    (fs[lowering_context_ok_def, EVERY_MEM, venomWfTheory.fn_inst_ids_distinct_def,
        GSYM venomInstIdsPropsTheory.fn_insts_blocks_map_id, GSYM fn_insts_def] >>
     metis_tac[ctx_inst_ids_distinct_fn]) >>
  `function_scoped_restore_windows fn` by metis_tac[lowered_units_scoped_restore_windows] >>
  qpat_x_assum `function_scoped_restore_windows fn`
    (mp_tac o REWRITE_RULE [function_scoped_restore_windows_def]) >>
  disch_then (qspecl_then [`closing`,`r`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`opening`,`j`,`mids`,`root`] >> simp[] >>
  mp_tac (Q.INST [`unit` |-> `unit`, `source_tops` |-> `source_tops`,
    `rp` |-> `rp`, `runtime_bc` |-> `runtime_bc`, `mods` |-> `mods`, `exps` |-> `exps`,
    `fn` |-> `fn`, `opening` |-> `opening`, `a` |-> `j`,
    `mids` |-> `mids`, `closing` |-> `closing`, `r` |-> `r`, `v` |-> `root`]
    lowered_units_restore_no_pointer_stores) >> simp[]
QED

Theorem lowered_units_restore_discipline:
  !source_tops rp runtime_bc mods exps unit.
    (lower_vyper_runtime_unit source_tops rp = SOME unit \/
     lower_vyper_deploy_unit source_tops rp runtime_bc = SOME unit \/
     lower_vyper_runtime_unit_mods mods exps rp = SOME unit \/
     lower_vyper_deploy_unit_mods mods exps rp runtime_bc = SOME unit) ==>
    !fn. MEM fn unit.cu_context.ctx_functions ==> inl_restore_discipline fn
Proof
  simp[inl_restore_discipline_def] >> metis_tac[lowered_units_restore_discipline_no_store]
QED
