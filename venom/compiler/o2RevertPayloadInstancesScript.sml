Theory o2RevertPayloadInstances
Ancestors
  o2PassContract o1PassContract o1PipelineCompose o1ContractTheorems
  venomPassSchedule

Triviality deterministic_run_contract_at_shape_o1:
  k < LENGTH o1_fn_passes /\ k <> 2 /\ k <> 3 /\ k <> 7 /\
  o1_run_contract rpolicy D k ==>
  o1_run_contract_at_shape ShapeO1 rpolicy D k
Proof
  simp[o1_run_contract_at_shape_def, o1_stage_contract_at_shape_def,
       o1_run_contract_def, o1_stage_contract_def] >>
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!C C' vs. _ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _`
    (qspecl_then [`C`, `C'`, `vs`] mp_tac) >>
  simp[] >> strip_tac >>
  fs[o1_pre_def, o1_run_state_ok_def] >>
  rpt strip_tac >>
  irule o1_deterministic_row_revert_payload >> simp[] >>
  qexistsl_tac [`C`, `D`, `rpolicy`] >> simp[]
QED

Theorem make_ssa_run_contract_with_payload:
  o1_run_contract_at_shape ShapeO1 rpolicy D 0 /\
  o1_run_contract_at_shape ShapeO1 rpolicy D 4
Proof
  conj_tac >> irule deterministic_run_contract_at_shape_o1 >>
  simp[o1_fn_passes_def, o1_contract_make_ssa_1, o1_contract_make_ssa_2]
QED

Theorem lower_dload_run_contract_with_payload:
  o1_run_contract_at_shape ShapeO1 rpolicy D 1
Proof
  irule deterministic_run_contract_at_shape_o1 >>
  simp[o1_fn_passes_def, o1_contract_lower_dload]
QED

Theorem concretize_run_contract_with_payload:
  o1_run_contract_gas_at_shape ShapeO1 rpolicy D fmp 2
Proof
  simp[o1_run_contract_gas_at_shape_def, o1_stage_contract_gas_at_shape_def] >>
  rpt gen_tac >> strip_tac >> fs[o1_run_state_ok_def] >>
  drule_all o1_concretize_revert_payload_witness >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> simp[] >> strip_tac >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  simp[arithmeticTheory.ADD1]
QED

Theorem fmp_lowering_run_contract_with_payload:
  o1_run_contract_gas_at_shape ShapeO1 rpolicy D fmp 3
Proof
  simp[o1_run_contract_gas_at_shape_def, o1_stage_contract_gas_at_shape_def] >>
  rpt gen_tac >> strip_tac >> fs[o1_run_state_ok_def] >>
  drule_all o1_fmp_lowering_revert_payload_witness >>
  disch_then (qspec_then `fmp` (qx_choose_then `vi` strip_assume_tac)) >>
  qexists_tac `vi` >> simp[] >> strip_tac >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  simp[arithmeticTheory.ADD1]
QED

Theorem simplify_cfg_run_contract_with_payload:
  o1_run_contract_at_shape ShapeO1 rpolicy D 5
Proof
  irule deterministic_run_contract_at_shape_o1 >>
  simp[o1_fn_passes_def, o1_contract_simplify_cfg]
QED

Theorem sue_run_contract_with_payload:
  o1_run_contract_at_shape ShapeO1 rpolicy D 6
Proof
  irule deterministic_run_contract_at_shape_o1 >>
  simp[o1_fn_passes_def, o1_contract_sue]
QED

Theorem dft_run_contract_with_payload:
  o1_run_contract_gas_at_shape ShapeO1 rpolicy D fmp 7
Proof
  simp[o1_run_contract_gas_at_shape_def, o1_stage_contract_gas_at_shape_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all o1_dft_revert_payload_witness >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> simp[] >> strip_tac >>
  qpat_x_assum `!D. o1_inv D 7 C vi ==> _` (qspec_then `D` mp_tac) >>
  simp[arithmeticTheory.ADD1]
QED

Theorem cfg_norm_run_contract_with_payload:
  o1_run_contract_at_shape ShapeO1 rpolicy D 8
Proof
  irule deterministic_run_contract_at_shape_o1 >>
  simp[o1_fn_passes_def, o1_contract_cfg_normalization]
QED
