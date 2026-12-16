Theory decodeAbortProps
Ancestors
  decodeAbortDefs gasOracleReplay stateEquiv

Theorem decode_base_ok_gas_readings[local]:
  inst.inst_opcode <> GAS ==>
  (step_inst_base inst (s with vs_gas_readings := gs) = OK t <=>
   ?t'. step_inst_base inst s = OK t' /\ t = (t' with vs_gas_readings := gs))
Proof
  strip_tac >> drule gas_base_non_gas >>
  simp[gas_replay_at_def, gas_prefix_def] >>
  disch_then (qspecl_then [`s`, `gs`] mp_tac) >>
  Cases_on `step_inst_base inst s` >> Cases_on `step_inst_base inst (s with vs_gas_readings := gs)` >>
  simp[lift_result_def] >> metis_tac[]
QED

Triviality decode_abort_prefix_overwrite_gas_readings:
  decode_abort_prefix_at bb s ==> decode_abort_prefix_at bb (s with vs_gas_readings := gs)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`move` |-> `\s. s with vs_gas_readings := gs`]
    decode_abort_prefix_at_state_map)) >>
  impl_tac
  >- (simp[decode_fault_at_def, venomStateTheory.update_var_def,
           venomStateTheory.venom_state_fupdcanon] >>
      rpt gen_tac >> strip_tac >>
      `inst.inst_opcode <> GAS` by fs[pure_decode_opcode_def, operand_only_opcode_def] >>
      simp[decode_base_ok_gas_readings] >> metis_tac[]) >>
  disch_then (qspecl_then [`bb`, `s`] mp_tac) >> simp[]
QED

Theorem decode_abort_prefix_at_gas_readings[local,simp]:
  decode_abort_prefix_at bb (s with vs_gas_readings := gs) <=>
  decode_abort_prefix_at bb s
Proof
  eq_tac
  >- (mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := gs`,
       `gs` |-> `s.vs_gas_readings`] decode_abort_prefix_overwrite_gas_readings) >> simp[]) >>
  simp[decode_abort_prefix_overwrite_gas_readings]
QED

Theorem decode_read_at_gas_readings:
  decode_read_at fn inst (s with vs_gas_readings := gs) <=> decode_read_at fn inst s
Proof
  simp[decode_read_at_def]
QED
