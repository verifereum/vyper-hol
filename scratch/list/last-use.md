# Deletion list: each name's last use and the change that removes it (d94c82766d)

Users by exact identifier with git grep at d94c82766d. Comments, strings and the scratch *Texts theories are not counted.

## Already dead: one change deletes each chain top-down
- Code-end chain:
  - o1_pipeline_code_end_offset_ok (o1CodeEndOffset:10) has 0 users.
  - o1_code_end_pipeline_from_walk (o1CodeEndPipelineLift:9) is used only at o1CodeEndOffset:70.
  - o1_code_end_walk_stages_sim (o1CodeEndWalkCompose:13) is used only at o1CodeEndOffset:72.
  - dft_code_end_stage_contract_gas (o1CodeEndDftTransport:128) is used only at o1CodeEndWalkCompose:62.
  - dft_ctx_code_end_sim_gas ([local], :99) is used only at :148.
  - This empties o1CodeEndOffsetScript and o1CodeEndPipelineLiftScript. The same change drops o1CodeEndOffset from the Ancestors of e2eCorrectness, e2eGasSufficientTop and venomPassesHol.
- Request-contract chain:
  - dft_ctx_sim_rq_gas (dftRequestsGas:44) and dft_stage_replay_rq_gas (:17) have 0 users.
  - dft_ctx_sim_rq_gas_conditional (dftGasRequestContract:91) is used only at dftRequestsGas:55.
  - dft_ctx_replay_rq_gas (:14) is used only at dftGasRequestContract:121 and dftRequestsGas:39.
  - This empties dftRequestsGasScript and dftGasRequestContractScript. The same change drops dftRequestsGas from vyperHolScript's Ancestors. rq_gas_excuse_text goes with it.
- Focus chain:
  - focus_producer (gasFocusPrefixDriver:1238) has 0 users.
  - focus_producer_finalizer (:953) is used only by focus_producer (:1314).
  - focus_v3_exit_from_replay (gasFocusReplayExit:164) is used only by focus_producer_finalizer (:1035).
  - focus_producer_finalizer_own (:1138) has 0 users.
  - No file is emptied.
- call_gas_static_lowered_inv (e2eGasSufficient:1627) has 0 users.

## Deleted with the restatement that removes the last use
- dft_ctx_sim_gas_oracle (dftContractGas:1080).
  - Users: dft_ctx_code_end_sim_gas (o1CodeEndDftTransport:108, dead chain) and o1_run_contracts_revert_payload_all_dead (o1PipelineCompose:259, which switches to _excuse).
  - The last use goes with the switch at :259, made with or after the code-end chain's deletion.
- dft_ev_lowered_inv (dftGasOracleInv:121).
  - Users: dft_ctx_sim_gas_oracle (dftContractGas:1141), dft_ctx_replay_rq_gas (dftGasRequestContract:81), and dft_ev_lowered_mem_violation_source_write_available (dftWaveStaticMemoryInv:253, non-static branch).
  - The last use goes with whichever of these lands last: the request-contract chain's deletion, dft_ctx_sim_gas_oracle's deletion, or the violation lemma's restatement to its static half.
- dft_ev_lowered_inv_under_requests (dftGasOracleInv:66).
  - Users: dft_ev_lowered_inv (:131) and dft_ev_lowered_inv_wave_static_abort_under_requests (dftWaveStaticMemoryInv:212, non-static half).
  - The last use goes with the wave lemma's restatement, once dft_ev_lowered_inv is gone.
- run_venom_pipeline_correct (o1PipelineCorrect:125).
  - Users: run_venom_pipeline_mem_inv (:246), e2eGasSufficient:1065, e2eGasSufficientTop:287, and e2eModsTopsDraft:2521/10688/11579/11826/12416/12825.
  - The last use goes with those tops' switch to the three-case plain theorem.
- run_venom_pipeline_fuel (o1PipelineCorrect:67).
  - Users: run_venom_pipeline_correct (:146, retired) and run_venom_pipeline_run_bounded_raw (:353).
  - It goes only if the bounded text stops using it. Its memory use can move to raw_reachable_package (contextRawReachable:147), but it still gives termination through ctx_sim_fuel. Otherwise it stays as a corollary of the root.
