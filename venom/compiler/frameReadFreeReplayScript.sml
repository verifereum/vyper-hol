Theory frameReadFreeReplay
Ancestors
  gasCount gasOracleReplay instIdxIndep
  venomExecSemantics venomState list
  frameGasOrdinaryBaseErrors frameGasExternalBaseErrors frameReadFreeReplayLayers

Theorem gas_base_read_free_replay[local]:
  i.inst_opcode <> GAS ==>
  step_inst_base i (s with vs_gas_readings := zs) =
  exec_result_map (\u. u with vs_gas_readings := zs) (step_inst_base i s)
Proof
  strip_tac >> reverse (Cases_on `step_inst_base i s`)
  >- (simp[exec_result_map_def] >>
      Cases_on `MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
      >- metis_tac[gas_base_external_error_replay] >>
      metis_tac[gas_base_ordinary_error_replay]) >>
  drule gas_base_non_gas >> simp[gas_replay_at_def] >>
  disch_then (qspecl_then [`s`, `zs`] mp_tac) >>
  Cases_on `step_inst_base i (s with vs_gas_readings := zs)` >>
  simp[stateEquivTheory.lift_result_def, exec_result_map_def]
QED

Theorem frame_read_free_replay:
  (!k C i s zs. gas_count_step k C i s = 0 ==>
     step_inst k C i (s with vs_gas_readings := zs) =
     exec_result_map (\u. u with vs_gas_readings := zs) (step_inst k C i s)) /\
  (!k C b s zs. gas_count_block k C b s = 0 ==>
     exec_block k C b (s with vs_gas_readings := zs) =
     exec_result_map (\u. u with vs_gas_readings := zs) (exec_block k C b s)) /\
  (!k C fn s zs. gas_count_blocks k C fn s = 0 ==>
     run_blocks k C fn (s with vs_gas_readings := zs) =
     exec_result_map (\u. u with vs_gas_readings := zs) (run_blocks k C fn s))
Proof
  `(!k C i s. gas_count_step k C i s = 0 ==>
      !zs. step_inst k C i (s with vs_gas_readings := zs) =
        exec_result_map (\u. u with vs_gas_readings := zs) (step_inst k C i s)) /\
   (!k C b s. gas_count_block k C b s = 0 ==>
      !zs. exec_block k C b (s with vs_gas_readings := zs) =
        exec_result_map (\u. u with vs_gas_readings := zs) (exec_block k C b s)) /\
   (!k C fn s. gas_count_blocks k C fn s = 0 ==>
      !zs. run_blocks k C fn (s with vs_gas_readings := zs) =
        exec_result_map (\u. u with vs_gas_readings := zs) (run_blocks k C fn s))`
    suffices_by metis_tac[] >>
  ho_match_mp_tac gas_count_defs_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `i.inst_opcode = INVOKE`
      >- (strip_tac >> irule gas_read_free_invoke_layer >> gvs[]) >>
      Cases_on `i.inst_opcode = GAS`
      >- simp[Once gas_count_step_def] >>
      simp[step_inst_non_invoke, gas_base_read_free_replay])
  >- (rpt gen_tac >> ntac 2 strip_tac >>
      irule gas_read_free_block_layer >> gvs[]) >>
  rpt gen_tac >> ntac 2 strip_tac >> irule gas_read_free_blocks_layer >> gvs[]
QED
