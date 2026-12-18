# Pipeline restatement: names, users at d94c82766d, proposed fate

Users are found by exact identifier with git grep at d94c82766d; uses in *Texts theories are excluded. Full table: users-d94c.tsv.
A fate marked (read) rests on a statement read. One marked (proposal) rests on the conclusion's shape only; I did not read which conjunct each user takes.

## Pipeline theorems
- run_venom_pipeline_correct (o1PipelineCorrect:125). RETIRED. Users switch to the three-case plain theorem: vyper_call_gas_sufficient_identity, vyper_call_gas_sufficient_asm_opt, vyper_call_gas_sufficient_mods, e2e_deploy_correctness_mods, e2e_deploy_gas_sufficient_mods, run_venom_pipeline_mem_inv. (read)
- run_venom_pipeline_correct_static_abort (o1StaticPipelineCorrect:433). RESTATED as the three-case corollary under the plain name (pipeline_plain_free_text). Users: vyper_call_reverts, vyper_call_gas_sufficient_identity, vyper_call_gas_sufficient_asm_opt, vyper_call_correct_guarded_mods, vyper_call_gas_sufficient_mods. (read)
- run_venom_pipeline_correct_all_dead_revert_payload (o1PipelineCorrect:152). RESTATED as the all-dead root (pipeline_root_free_text). User: deploy_gas_optimized_result. (read)
- run_venom_pipeline_fuel (o1PipelineCorrect:67). Corollary of the root or DELETED. Users: run_venom_pipeline_correct (retired), run_venom_pipeline_run_bounded_raw (goes into the merged bounded text). (proposal)
- o1_pipeline_stage_facts_all_dead (o1PipelineCompose:1121) and o1_pipeline_stage_facts (:1179), the stage-facts pair. RESTATED as stage_facts_root_free_text plus a corollary. Users: run_venom_pipeline_correct_all_dead_revert_payload, run_venom_pipeline_fuel, run_venom_pipeline_output_shape, and one toplevel use. (proposal)
- o1_walk_sim_revert_payload_all_dead (:964), o1_pipeline_sim_revert_payload_all_dead (:1046), o1_pipeline_sim_revert_payload (:1152), o1_pipeline_sim_revert_empty (:1200). RESTATED: the o1_lowered_inv conjunct becomes the three cases. Last outside user: o1_pipeline_reverts_empty_from_raw. (proposal)
- run_venom_pipeline_run_bounded_raw (o1PipelineCorrect:323). Proof moves to raw_reachable_package (contextRawReachable:147), statement unchanged. Users: e2e_deploy_gas_sufficient_identity, _asm_opt, e2e_deploy_gas_sufficient_mods, run_venom_pipeline_run_bounded (0 users). (read)
- o1_pipeline_code_end_offset_ok (o1CodeEndOffset:10) has 0 users at d94c and origin/main. o1_code_end_pipeline_from_walk (o1CodeEndPipelineLift:9), o1_code_end_walk_stages_sim (o1CodeEndWalkCompose:13), dft_code_end_stage_contract_gas (o1CodeEndDftTransport:128) and dft_ctx_code_end_sim_gas (:99) are used only along that chain. All five DELETED as one dead chain. (read: users)

## DFT stage
- dft_ev_lowered_inv (dftGasOracleInv:121) and dft_ev_lowered_inv_under_requests (:66). RETIRED. Non-static users switch to lowered_inv_under_requests (dftWaveStaticMemoryInv:139); the static ones go through the wave forms. Users: dft_ev_context_revert_payload, dft_ctx_sim_gas_oracle, dft_ctx_replay_rq_gas, dft_ev_lowered_mem_violation_source_write_available, and one toplevel use. (proposal)
- dft_ev_lowered_inv_wave_static_abort(_under_requests) (dftWaveStaticMemoryInv:216/191). Not static-only: it splits on cc_static (:202), and its non-static half comes from dft_ev_lowered_inv_under_requests (:212). RESTATED with the excuse in the non-static half. Users: focus_static_replay_invariants (:7347, passes through), dft_ctx_replay_gas_wave_static (dftWaveStaticGasContract:144), request_cut_dft_cfg_invariants (requestCutReplaySuffix:49, passes through to its stage-9 conjunct). (read)
- dft_ev_lowered_mem_violation_source_write_available (:231). RESTATED to its static half (violation_static_text). Users: focus_stopped_filling_replay_for, dft_ctx_replay_gas_wave_static_abort. (read)
- dft_ctx_sim_gas_oracle (dftContractGas:1080). REPLACED by dft_ctx_sim_gas_oracle_excuse (:1149, 0 users today), then DELETED. User that switches: o1_run_contracts_revert_payload_all_dead (o1PipelineCompose:259, puts C3 into o1_inv D 8). (read)
- dft_ctx_replay_rq_gas (dftGasRequestContract:14), dft_ctx_sim_rq_gas_conditional (:91), dft_stage_replay_rq_gas (dftRequestsGas:17) and dft_ctx_sim_rq_gas (:44). DELETED as one chain: the last two have 0 users, and the first two are used only inside the chain. rq_gas_excuse_text stands only if a user turns up. (read: users)
- dft_ctx_code_end_sim_gas (o1CodeEndDftTransport:99). DELETED with the dead code-end chain (see Pipeline theorems). The tops take o1_pipeline_code_end_offset_ok_static_abort, which crosses DFT by o1_code_end_dft_exit_fixed (:331) with no o1_lowered_inv. (read)
- dft_ctx_replay_gas_wave_static_abort (dftWaveStaticGasContract:37). KEPT (static). (read)

## CFG normalization
- cfg_norm_stage_mem_inv_lowered_abort(_under_requests) (o1ContractCfgNorm:2330/2307). KEPT, users unchanged: focus_static_replay_invariants, o1_cfg_norm_after_dft_static_abort, request_cut_dft_cfg_invariants. cfg_norm_mem_inv_create_halt_text (782e80eee0) is not proved and leaves the list (ruling: the excuse crosses CFG per configuration). (read)
- request_cut_window_evidence_cfg_norm (requestCutCfgWindowEvidence:339, 0 users). KEPT and used per configuration. RESTATED with `vs_gas_readings := … ++ pad` on both sides, as request_cut_pinned_window_cfg_norm (:494) already has. Open: the replay's whole-context stage-9 mem_inv (requestCutSelectedReplay:127-150) needs a cursor pair at every reachable stage-9 state; no such lemma at d94c. (proposal)

## Request-cut chain and guard
- request_cut_dft_cfg_invariants, request_cut_covered_invariants, request_cut_recording_through_o1. RESTATED with the ?pad exemption. (read)
- focus_finalizer_selected_request_replay_own: H1, H2. guard_selected_request_replay: H1, H2, H7, H8. call_guard_gas_link_stmt_def: H5, H6. codegen_request_cut_outcome: H3. (read)

## Focus route and e2e (unconditional o1_lowered_inv conclusions)
- focus_producer_finalizer (gasFocusPrefixDriver:953), focus_producer_finalizer_own_exit (:1038), replay_exit_lowered_nonstatic (gasFocusReplayExit:9), focus_v3_exit_from_replay_for (:23), focus_v3_exit_from_replay (:164). RESTATED with the real-state exemption, as in focus_static_invariants_text. Outside users: focus_finalizer_select_replay_own, e2e_deploy_correctness_mods_linked_present_deploy_accepted_value_body_lifted, and one toplevel use. (proposal)
- focus_producer_finalizer_own (:1138), focus_producer (:1238), call_gas_static_lowered_inv (e2eGasSufficient:1627). 0 users, DELETED. (read: users)
- deploy_gas_optimized_result (e2eGasSufficient:1191). RESTATED. Users: e2e_deploy_gas_sufficient_identity and _asm_opt, whose texts stay. (proposal)
- request_cut_clipped_pre_dft_facts (requestCutClippedPipeline:61). KEPT: it holds before DFT, where there is no excuse. User: request_cut_pre_dft. (proposal)
- focus_static_replay_invariants ([local], gasFocusWalkInventoryReplay:7308). RESTATED (focus_static_invariants_text). User: focus_stopped_filling_replay_for. (read)

