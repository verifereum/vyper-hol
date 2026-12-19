Theory o2RevertPayloadInstances
Ancestors
  o2PassContract o1PassContract o1PipelineCompose o1ContractTheorems
  o1ContractConcretize o1ContractFmpLowering fmpStageRootRoom
  o1DftStageSsa dftContractGas venomPassSchedule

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
  simp[o1_run_contract_gas_at_shape_def, o1_stage_contract_gas_at_shape_def,
       fmp_variant_def] >>
  rpt gen_tac >> strip_tac >>
  qexists_tac `vs'` >> simp[gas_variant_refl] >>
  strip_tac >> fs[o1_run_state_ok_def] >>
  `!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254` by
    (fs[fmp_variant_room_def] >> metis_tac[]) >>
  `ctx_has_dalloca C ==> fmp_variant_room NONE C' vs'` by simp[] >>
  drule_all o1_static_stage_concretize_mem_loc_headroom >>
  strip_tac >> simp[] >>
  fs[o1_pre_def] >>
  rpt strip_tac >>
  irule (Q.INST [`k` |-> `2`] o1_deterministic_row_revert_payload) >>
  simp[o1_fn_passes_def] >>
  qexistsl_tac [`C`, `D`, `rpolicy`] >> fs[o1_fn_passes_def]
QED

Theorem fmp_lowering_run_contract_with_payload:
  o1_run_contract_gas_at_shape ShapeO1 rpolicy D fmp 3
Proof
  simp[o1_run_contract_gas_at_shape_def, o1_stage_contract_gas_at_shape_def,
       o1_fn_passes_def, pass_fuel_def, fmp_variant_def, o1_run_state_ok_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all o1_static_stage_fmp_lowering_fixed >>
  disch_then (qspec_then `fmp` strip_assume_tac) >>
  qexists_tac `vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  simp[] >> strip_tac >>
  `o1_static_inv D C (vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>)` by
    fs[o1_inv_def] >>
  mp_tac (Q.INST [`vs` |-> `vs' with <|vs_fmp := fmp; vs_initial_fmp := fmp|>`]
    fmp_stage_installed_root_room) >>
  impl_tac >- simp[] >>
  strip_tac >>
  qpat_x_assum `_ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _`
    mp_tac >>
  impl_tac >- metis_tac[] >>
  strip_tac >> fs[arithmeticTheory.ADD1] >>
  rpt strip_tac >> drule_all fmp_lowering_stage_revert_payload >> simp[]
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
  simp[o1_run_contract_gas_at_shape_def, o1_stage_contract_gas_at_shape_def,
       o1_fn_passes_def, pass_fuel_def, fmp_variant_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `EVERY wf_ssa C.ctx_functions`
  >- (drule_all dft_stage_fn_rel >> strip_tac >>
      drule ctx_pass_stage_dft >> strip_tac >>
      `ctx_labels_bound C vs'.vs_labels` by
        (irule dft_ctx_labels_bound >> fs[o1_run_state_ok_def]) >>
      drule_all dft_ctx_sim_gas_oracle >>
      disch_then (qspec_then `D` (qx_choosel_then [`vi`, `orc`] strip_assume_tac)) >>
      `EVERY wf_ssa C'.ctx_functions` by metis_tac[dft_stage_wf_ssa] >>
      qexists_tac `vi` >> fs[o1_inv_def, o1_ssa_inv_def]) >>
  qexists_tac `vs'` >>
  simp[gas_variant_refl, o1_inv_def, o1_ssa_inv_def]
QED

Theorem cfg_norm_run_contract_with_payload:
  o1_run_contract_at_shape ShapeO1 rpolicy D 8
Proof
  irule deterministic_run_contract_at_shape_o1 >>
  simp[o1_fn_passes_def, o1_contract_cfg_normalization]
QED
