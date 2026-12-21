Theory o2WalkTailContracts
Ancestors
  o2WalkBranchOpt o2WalkAssertCombiner o2WalkFmpPrune o2WalkDft o2WalkCfgNorm
  o2WalkCert o2WalkCertIntro o2WalkStepWrappers o2FnRowCheck
  o2RowReachable o2RowPseudos o2RowLabelAdd o2ScfgDjumpSccpRow
  o2OpcodeAbsenceCfg o2ScfgOpcodeAbsenceLocal o2OpcodeAbsenceFrame
  o2PassContract o1PassContract o2UnitShapeDefs o2UnitShapeProps fnScheduleRowContract
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  branchOptDefs branchOptCarries assertCombinerDefs acReachability fmpPruneDefs
  dftDefs o1DftStepAt cfgNormDefs livenessDefs fmpStepBridge venomWf venomInst list pair

Triviality o2_walk_branch_opt_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 45 rp (CFP_Simple VP_BranchOptimization)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  drule_all o2_walk_cert_branch_opt >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_BranchOptimization`,
      `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def]) >>
  qabbrev_tac `live_at = \l. LENGTH (live_vars_at (liveness_analyze fn) l 0)` >>
  `branch_opt_function_supply live_at s fn = (out.fpo_function,out.fpo_supply)` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs(), Abbr `live_at`] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ EVERY o2_label_positions_ok (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >>
  qpat_x_assum `o2_fn_row 45 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  simp[o2_fn_row_def] >> rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_branch_opt_canonical_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_branch_opt_pseudos_prefix),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2_branch_opt_no_label_second_add),
    drule_all_then ACCEPT_TAC branch_opt_preserves_wf_ssa,
    drule_all_then ACCEPT_TAC branch_opt_preserves_all_reachable,
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST [`excluded` |-> `ALLOCA`] scfg_opcode_absence_branch))]
QED

Theorem o2_walk_branch_opt_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 45 rp
    (CFP_Simple VP_BranchOptimization)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_branch_opt_shared]
QED

Theorem o2_walk_branch_opt_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 45 rp
    (CFP_Simple VP_BranchOptimization)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_branch_opt_shared]
QED

Triviality o2_walk_assert_combiner_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 48 rp (CFP_Simple VP_AssertCombiner)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  drule_all o2_walk_cert_assert_combiner >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_AssertCombiner`,
      `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def]) >>
  `ac_transform_function s fn = (out.fpo_function,out.fpo_supply)` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  qpat_x_assum `o2_fn_row 48 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  simp[o2_fn_row_def] >> rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_assert_combiner_canonical_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_assert_combiner_pseudos_prefix),
    drule_all_then (fn th => mp_tac th >> simp[] >> NO_TAC) ac_preserves_wf_ssa,
    (mp_tac (Q.INST [`su` |-> `s`] ac_preserves_all_reachable) >> simp[] >> NO_TAC),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST [`excluded` |-> `ALLOCA`] scfg_opcode_absence_assert_combiner))]
QED

Theorem o2_walk_assert_combiner_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 48 rp (CFP_Simple VP_AssertCombiner)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_assert_combiner_shared]
QED

Theorem o2_walk_assert_combiner_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 48 rp (CFP_Simple VP_AssertCombiner)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_assert_combiner_shared]
QED

Triviality o2_walk_fmp_prune_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 55 rp (CFP_Simple VP_FmpPrune)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  drule_all o2_walk_cert_fmp_prune_row_facts >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `fmp_prune_function fn = SOME out.fpo_function` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  qpat_x_assum `o2_fn_row 55 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  simp[o2_fn_row_def] >> rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_fmp_prune_all_reachable),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_fmp_prune_pseudos_prefix),
    drule_all_then ACCEPT_TAC o2_opcode_absence_fmp_prune]
QED

Theorem o2_walk_fmp_prune_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 55 rp (CFP_Simple VP_FmpPrune)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_fmp_prune_shared]
QED

Theorem o2_walk_fmp_prune_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 55 rp (CFP_Simple VP_FmpPrune)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_fmp_prune_shared]
QED

Triviality o2_walk_dft_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 58 rp (CFP_Simple VP_DFT)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  qpat_x_assum `o2_fn_row 58 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  drule_all walk_cert_dft >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `out.fpo_function = dft_fn fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_dft] >>
  `wf_function fn` by fs[o1_fn_shape_at_def] >>
  simp[o2_fn_row_def, dft_fn_wf_ssa, o2_opcode_absence_dft]
QED

Theorem o2_walk_dft_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 58 rp (CFP_Simple VP_DFT)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_dft_shared]
QED

Theorem o2_walk_dft_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 58 rp (CFP_Simple VP_DFT)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_dft_shared]
QED

Triviality o2_walk_cfg_norm_shared:
  rows_step_contract_with_shape ShapeO2 o2_fn_row 59 rp (CFP_Simple VP_CFGNormalization)
Proof
  simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  drule_all o2_cfg_norm_structural >> strip_tac >>
  `?rels. cfg_norm_function_supply s fn = SOME (out.fpo_function,rels,out.fpo_supply)` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  qpat_x_assum `o2_fn_row 59 fn` (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  simp[o2_fn_row_def] >> rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST [`op` |-> `MEMTOP`] o2_opcode_absence_cfg_norm)),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST [`op` |-> `ALLOCA`] o2_opcode_absence_cfg_norm))]
QED

Theorem o2_walk_cfg_norm_linear:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 59 rp (CFP_Simple VP_CFGNormalization)
Proof
  irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_cfg_norm_shared]
QED

Theorem o2_walk_cfg_norm_table:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 59 rp (CFP_Simple VP_CFGNormalization)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_cfg_norm_shared]
QED
