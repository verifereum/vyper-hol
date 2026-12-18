# Pipeline restatement: names, users at d94c82766d, proposed fate

Users are found by exact identifier with git grep at d94c82766d; uses in *Texts theories are excluded. Full table: users-d94c.tsv.
A fate marked (read) rests on a statement read. One marked (proposal) rests on the conclusion's shape only; I did not read which conjunct each user takes.

## Pipeline theorems
- run_venom_pipeline_correct (o1PipelineCorrect:125). RETIRED. Users switch to the three-case plain theorem: vyper_call_gas_sufficient_identity, vyper_call_gas_sufficient_asm_opt, vyper_call_gas_sufficient_mods, e2e_deploy_correctness_mods, e2e_deploy_gas_sufficient_mods, run_venom_pipeline_mem_inv. (read)
- run_venom_pipeline_correct_static_abort (o1StaticPipelineCorrect:433). RESTATED as the three-case corollary under the plain name (pipeline_plain_free_text). Users: vyper_call_reverts, vyper_call_gas_sufficient_identity, vyper_call_gas_sufficient_asm_opt, vyper_call_correct_guarded_mods, vyper_call_gas_sufficient_mods. (read)
- run_venom_pipeline_correct_all_dead_revert_payload (o1PipelineCorrect:152). RESTATED as the all-dead root (pipeline_root_free_text). User: deploy_gas_optimized_result. (read)
- run_venom_pipeline_fuel (o1PipelineCorrect:67). After the run_bounded_raw restatement its only use left is run_bounded_raw's termination (ctx_sim_fuel at cfg_norm_fuel, :351-357); run_venom_pipeline_correct is retired. If that proof takes termination from the root's termination conjunct instead, run_venom_pipeline_fuel has no user and is DELETED in that change; otherwise KEPT as a corollary of the root. (read)
- o1_pipeline_stage_facts_all_dead (o1PipelineCompose:1121) and o1_pipeline_stage_facts (:1179), the stage-facts pair. RESTATED as stage_facts_root_free_text plus a corollary. Users: run_venom_pipeline_correct_all_dead_revert_payload, run_venom_pipeline_fuel, run_venom_pipeline_output_shape, and one toplevel use. (proposal)
- o1_walk_sim_revert_payload_all_dead (:964), o1_pipeline_sim_revert_payload_all_dead (:1046), o1_pipeline_sim_revert_payload (:1152), o1_pipeline_sim_revert_empty (:1200). RESTATED: the o1_lowered_inv conjunct becomes the three cases. Last outside user: o1_pipeline_reverts_empty_from_raw. (proposal)
- run_venom_pipeline_run_bounded_raw (o1PipelineCorrect:323). RESTATED in place (ruling): memory taken from raw_reachable_package (contextRawReachable:147) instead of o1_lowered_inv; the memory hypothesis dropped, same conclusion, no twin. Its three users (e2e_deploy_gas_sufficient_identity, _asm_opt, e2e_deploy_gas_sufficient_mods) rebuilt in the same change; run_venom_pipeline_run_bounded has 0 users. Termination still comes from run_venom_pipeline_fuel's ctx_sim_fuel (:351-357). (ruled)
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
- request_cut_window_evidence_cfg_norm (requestCutCfgWindowEvidence:339, 0 users). KEPT and used per configuration. RESTATED with `vs_gas_readings := … ++ pad` on both sides, as request_cut_pinned_window_cfg_norm (:494) already has. The replay's whole-context stage-9 mem_inv takes cfg_norm_joint_trace_cursors (below). (ruled: accepted, internal statement; sol's observation session edits)

## Request-cut chain and guard
- request_cut_dft_cfg_invariants, request_cut_covered_invariants, request_cut_recording_through_o1. RESTATED with the ?pad exemption. (read)
- focus_finalizer_selected_request_replay_own: H1, H2. guard_selected_request_replay: H1, H2, H7, H8. call_guard_gas_link_stmt_def: H5, H6. codegen_request_cut_outcome: H3. (read)

## Focus route and e2e (unconditional o1_lowered_inv conclusions)
- focus_producer_finalizer (gasFocusPrefixDriver:953), focus_producer_finalizer_own_exit (:1038), replay_exit_lowered_nonstatic (gasFocusReplayExit:9), focus_v3_exit_from_replay_for (:23), focus_v3_exit_from_replay (:164). RESTATED with the real-state exemption, as in focus_static_invariants_text. Outside users: focus_finalizer_select_replay_own, e2e_deploy_correctness_mods_linked_present_deploy_accepted_value_body_lifted, and one toplevel use. (proposal)
- focus_producer_finalizer_own (:1138), focus_producer (:1238), call_gas_static_lowered_inv (e2eGasSufficient:1627). 0 users, DELETED. (read: users)
- deploy_gas_optimized_result (e2eGasSufficient:1191). RESTATED. Users: e2e_deploy_gas_sufficient_identity and _asm_opt, whose texts stay. (proposal)
- request_cut_clipped_pre_dft_facts (requestCutClippedPipeline:61). KEPT: it holds before DFT, where there is no excuse. User: request_cut_pre_dft. (proposal)
- focus_static_replay_invariants ([local], gasFocusWalkInventoryReplay:7308). Text KEPT; focus_static_invariants_text dropped; proof redone under cc_static after the entry-17 restatement. User: focus_stopped_filling_replay_for. Condition: the redone proof makes the exemption false at every state it meets by raw_reachable_call_ctx (dftGasInvOracleFrame:99, s.vs_call_ctx = v.vs_call_ctx); a state with another call context under it goes to the plan session. (ruled)


- cfg_norm_joint_trace_cursors (NEW lemma, text R43 in requestCutCreateHaltTexts, 0cc46fddbe). Cursor pair at every stage-9 joint-trace end with a stage-8 joint trace ending at the pair; induction over the stage-9 trace from cfg_norm_joint_cursors_initial (:86) and _step (:339). cfg_norm_mem_inv_create_halt_text is its corollary only if the replay takes that form. (ruled, sol proves)
- o1_pipeline_reverts_empty_from_raw. Restated without the memory conjunct only after a build shows the proof closes without it. (proposal)- OPEN, gate item for calls and deploys: "the compiled frame fails in the excuse case". No proof on either side today. (ruled)
- pin_runs_agree (createHaltRunPin): exported at 233597a2bb, text unchanged; two readers (createWindowExitRequest and the existing one). Export list keeps it. (ruled)
- Case B walk, R44 texts (requestCutCreateHaltTexts): six per-pass statements (MakeSSA for passes 0 and 4, LowerDload, ConcretizeMemLoc, FmpLowering, SimplifyCFG, SingleUseExpansion) under oversized_create_walk_text, each with the request-recording hypothesis; the count comes from the reach invariant. (texts, sol proves)
- raw_reachable_oracle_length NEW (R45): raw form of frame_reachable_oracle_length through ptr_raw_reachable_frame. (text, sol proves)
- o1_pre_walk_reached_external_operands (o1CreateSizeTransport:673, Triviality): conclusion gains s.vs_outcomes = t.vs_outcomes (R45 text); its last step already has it. (restated triviality, sol)
- no_outcome_create_fails NEW (R46, text beside asm_frame_create_failure_starved): non-static CREATE/CREATE2 with no outcome left makes step_create fail. (text, sol proves)
