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

Theorem pure_decode_run_gas_readings[local,simp]:
  !insts s gs. pure_decode_run insts (s with vs_gas_readings := gs) <=>
              pure_decode_run insts s
Proof
  `!xs u gs. pure_decode_run xs u ==>
            pure_decode_run xs (u with vs_gas_readings := gs)` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`R` |-> `\s t. t = s with vs_gas_readings := gs`]
       pure_decode_run_state_transport) >>
     simp[] >> impl_tac
     >- (conj_tac >- simp[decode_fault_at_def] >>
         rpt gen_tac >> strip_tac >>
         rename1 `step_inst_base inst u0 = OK next` >>
         `inst.inst_opcode <> GAS` by
           gvs[pure_decode_opcode_def, operand_only_opcode_def, listTheory.MEM] >>
         qexists_tac `next with vs_gas_readings := gs` >>
         simp[decode_base_ok_gas_readings, venomStateTheory.venom_state_fupdcanon]) >>
     disch_then (qspecl_then [`xs`, `u`] mp_tac) >>
     simp[]) >>
  rpt gen_tac >> eq_tac >> strip_tac
  >- (first_x_assum (qspecl_then [`insts`, `s with vs_gas_readings := gs`,
         `s.vs_gas_readings`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem decode_abort_prefix_at_gas_readings[local,simp]:
  decode_abort_prefix_at bb (s with vs_gas_readings := gs) <=>
  decode_abort_prefix_at bb s
Proof
  simp[decode_abort_prefix_at_def] >> IF_CASES_TAC >> simp[] >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> GAS` by fs[listTheory.MEM] >>
  `!xs u i. pure_decode_run xs
              (u with <|vs_inst_idx := i; vs_gas_readings := gs|>) <=>
            pure_decode_run xs (u with vs_inst_idx := i)` by
    (rpt gen_tac >>
     qspecl_then [`xs`, `u with vs_inst_idx := i`, `gs`] mp_tac
       pure_decode_run_gas_readings >>
     pure_rewrite_tac[venomStateTheory.venom_state_fupdcanon] >>
     disch_then ACCEPT_TAC) >>
  simp[decode_base_ok_gas_readings, PULL_EXISTS, venomStateTheory.venom_state_fupdcanon] >>
  metis_tac[]
QED

Theorem decode_read_at_gas_readings:
  decode_read_at fn inst (s with vs_gas_readings := gs) <=> decode_read_at fn inst s
Proof
  simp[decode_read_at_def]
QED
