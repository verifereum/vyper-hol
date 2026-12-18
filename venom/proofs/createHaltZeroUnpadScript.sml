Theory createHaltZeroUnpad
Ancestors
  createHaltDefs gasOracleReplay stateEquiv venomExecSemantics venomExecProofs
  venomInst venomState venomEffects pred_set
  list rich_list arithmetic

Overload with_zero_pad[local] =
  ``\n (s:venom_state). s with vs_gas_readings := s.vs_gas_readings ++ REPLICATE n 0w``

Overload zero_padded[local] = ``\a b. ?n. b = with_zero_pad n a``

Triviality step_inst_base_zero_pad:
  lift_result zero_padded zero_padded zero_padded
    (step_inst_base i s) (step_inst_base i (with_zero_pad n s))
Proof
  Cases_on `i.inst_opcode = GAS`
  >- (simp[step_inst_base_opcode_eqs, exec_gas_def] >>
      Cases_on `i.inst_outputs` >> simp[lift_result_def] >>
      rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> simp[lift_result_def] >>
      Cases_on `s.vs_gas_readings` >> Cases_on `n` >>
      simp[lift_result_def, REPLICATE, update_var_def, venom_state_fupdcanon]
      >- (qexists_tac `0` >> simp[REPLICATE])
      >- (qexists_tac `n'` >> simp[])
      >- (qexists_tac `0` >> simp[REPLICATE]) >>
      qexists_tac `SUC n'` >> simp[REPLICATE]) >>
  drule gas_base_non_gas >>
  simp[gas_replay_at_def] >>
  disch_then (qspecl_then [`s`, `s.vs_gas_readings ++ REPLICATE n 0w`] mp_tac) >>
  Cases_on `step_inst_base i s` >>
  Cases_on `step_inst_base i (with_zero_pad n s)` >>
  simp[lift_result_def] >> metis_tac[]
QED

Theorem block_step_zero_pad:
  SND (block_step bb s) = SND (block_step bb (with_zero_pad n s)) /\
  lift_result zero_padded zero_padded zero_padded
    (FST (block_step bb s)) (FST (block_step bb (with_zero_pad n s)))
Proof
  simp[block_step_def] >> Cases_on `get_instruction bb s.vs_inst_idx` >>
  simp[lift_result_def] >> rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  mp_tac (Q.INST [`i` |-> `i`, `s` |-> `s`, `n` |-> `n`] step_inst_base_zero_pad) >>
  Cases_on `step_inst_base i s` >> Cases_on `step_inst_base i (with_zero_pad n s)` >>
  simp[lift_result_def] >> rw[] >> simp[lift_result_def] >>
  qexists_tac `n'` >> simp[next_inst_def, venom_state_fupdcanon]
QED

Theorem create_halt_run_zero_unpad:
  (!f i u m. (M : ir_function -> instruction -> venom_state -> bool) f i
     (u with vs_gas_readings := u.vs_gas_readings ++ REPLICATE m 0w) <=> M f i u) /\
  create_halt_run M fn bb j tv (s with vs_gas_readings := s.vs_gas_readings ++ REPLICATE n 0w) ==>
  create_halt_run M fn bb j tv s
Proof
  qid_spec_tac `n` >> qid_spec_tac `tv` >>
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qpat_x_assum `create_halt_run M _ _ _ _ _`
        (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  `!u ts k. u.vs_inst_idx = SUC s.vs_inst_idx /\
     create_halt_run M fn bb j ts (with_zero_pad k u) ==> create_halt_run M fn bb j ts u` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!y:num. _` (qspec_then `u.vs_inst_idx` mp_tac) >>
     impl_tac >- (fs[get_instruction_def, AllCaseEqs()] >> decide_tac) >>
     disch_then (qspec_then `u` mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!y:num. _` kall_tac >>
  ONCE_REWRITE_TAC [create_halt_run_def] >>
  qpat_x_assum `create_halt_run M _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >>
  simp[] >>
  mp_tac (Q.INST [`s` |-> `s`, `n` |-> `n`, `bb` |-> `bb`] block_step_zero_pad) >>
  Cases_on `block_step bb s` >> Cases_on `block_step bb (with_zero_pad n s)` >>
  rename1 `block_step bb s = (res,done)` >>
  rename1 `block_step bb (with_zero_pad n s) = (resPad,donePad)` >>
  Cases_on `res` >> Cases_on `resPad` >> simp[lift_result_def] >>
  disch_then strip_assume_tac >> gvs[] >>
  Cases_on `s.vs_inst_idx = j` >> fs[] >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE` >> fs[] >>
  all_tac
  >>~- ([`create_halt_run M fn bb j tv (next_inst s)`],
    strip_tac >> first_x_assum irule >>
    conj_tac >- simp[next_inst_def] >>
    qexists_tac `n` >> fs[next_inst_def, venom_state_fupdcanon]) >>
  rename1 `block_step bb s = (OK u,done)` >>
  Cases_on `done` >> simp[] >>
  `u.vs_inst_idx = SUC s.vs_inst_idx` by metis_tac[block_step_increments_idx] >>
  Cases_on `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2`
  >- (fs[] >> strip_tac >> metis_tac[]) >>
  fs[] >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects i.inst_opcode /\ ~M fn i s` >> fs[]
  >- (Cases_on `i.inst_outputs` >> fs[] >>
      rename1 `i.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >>
      qx_gen_tac `w` >> first_x_assum irule >>
      conj_tac >- simp[update_var_def] >>
      qexists_tac `n'` >>
      qpat_assum `!w. create_halt_run M _ _ _ _ _` (qspec_then `w` mp_tac) >>
      fs[update_var_def, venom_state_fupdcanon]) >>
  metis_tac[]
QED
