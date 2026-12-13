Theory dftGasInvCreateCrossingTrial
Ancestors
  dftGasInvCrossingProbe dftGasInvFlexibleTrace dftGasOracleDefs
  dftGasSimLocalBoundary dftRunRel dftScheduleOrder venomEffects
  venomExecSemantics venomInst venomInstProofs3 venomState venomCallOracleDefs
  oracleExecProps extCallOracle pred_set list rich_list arithmetic

Theorem inv_crossed_memory_effect:
  inv_memory_observation obs.inst_opcode /\
  dft_gas_swap_pair x obs ==>
  Eff_MEMORY NOTIN write_effects x.inst_opcode
Proof
  strip_tac >> drule inv_memory_observation_touches_memory >> strip_tac >>
  gvs[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT] >>
  metis_tac[]
QED

Theorem inv_ev_crossed_memory_step:
  inv_memory_observation obs.inst_opcode /\ dft_gas_swap_pair x obs /\
  ev_step orc p d fuel ctx x s = OK t ==> t.vs_memory = s.vs_memory
Proof
  strip_tac >> drule_all inv_crossed_memory_effect >> strip_tac >>
  Cases_on `x.inst_opcode = GAS`
  >- gvs[ev_step_def, ev_gas_def, update_var_def, AllCaseEqs()] >>
  `x.inst_opcode <> INVOKE` by
    (strip_tac >> gvs[write_effects_def, all_effects_def]) >>
  gvs[ev_step_ordinary, step_inst_non_invoke, dft_gas_swap_pair_def] >>
  metis_tac[step_inst_base_preserves_memory]
QED

Theorem inv_ev_crossed_memory_trace:
  !xs s t. inv_memory_observation obs.inst_opcode /\
    EVERY (\x. dft_gas_swap_pair x obs) xs /\
    inv_ev_ftrace orc p d ctx xs s t ==> t.vs_memory = s.vs_memory
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[] >>
  metis_tac[inv_ev_crossed_memory_step]
QED

Theorem inv_crossed_request_opcode:
  inv_memory_observation obs.inst_opcode /\ dft_gas_swap_pair x obs ==>
  x.inst_opcode <> INVOKE /\
  (is_ext_call_op x.inst_opcode ==> MEM x.inst_opcode [CREATE; CREATE2])
Proof
  strip_tac >> drule_all inv_crossed_memory_effect >> strip_tac >>
  Cases_on `x.inst_opcode` >>
  gvs[is_ext_call_op_def, write_effects_def, all_effects_def]
QED

Theorem inv_crossed_creates_have_order:
  MEM x.inst_opcode [CREATE; CREATE2] /\ MEM y.inst_opcode [CREATE; CREATE2] ==>
  dft_must_order x y
Proof
  simp[] >> rpt strip_tac >>
  gvs[dft_must_order_def, read_effects_def, write_effects_def,
      all_effects_def, DISJOINT_INSERT]
QED

Theorem inv_ev_create_request_step:
  MEM x.inst_opcode [CREATE; CREATE2] /\
  ev_step orc p d fuel ctx x s = OK t ==>
  ?rq. t.vs_requests = s.vs_requests ++ [rq] /\
       t.vs_outcomes = DROP 1 s.vs_outcomes
Proof
  simp[] >> rpt strip_tac >>
  gvs[ev_step_ordinary, step_inst_non_invoke, step_inst_base_opcode_eqs,
      AllCaseEqs()] >>
  gvs[exec_create_def, AllCaseEqs(), update_var_def,
      consume_create_outcome_eq, record_request_def, take_outcome_rest]
QED

Theorem inv_ev_crossed_request_step[local]:
  dft_gas_swap_pair x obs /\ inv_memory_observation obs.inst_opcode /\
  ev_step orc p d fuel ctx x s = OK t ==>
  ?extra. t.vs_requests = s.vs_requests ++ extra /\
    LENGTH extra = (if MEM x.inst_opcode [CREATE; CREATE2] then 1 else 0) /\
    t.vs_outcomes = DROP (LENGTH extra) s.vs_outcomes
Proof
  strip_tac >> drule_all inv_crossed_request_opcode >> strip_tac >>
  Cases_on `MEM x.inst_opcode [CREATE; CREATE2]`
  >- (drule_all inv_ev_create_request_step >> strip_tac >>
      qexists_tac `[rq]` >> simp[]) >>
  `x.inst_opcode <> CALL /\ x.inst_opcode <> STATICCALL /\
   x.inst_opcode <> DELEGATECALL /\ x.inst_opcode <> CREATE /\
   x.inst_opcode <> CREATE2` by (Cases_on `x.inst_opcode` >> gvs[is_ext_call_op_def]) >>
  qexists_tac `[]` >> simp[] >> Cases_on `x.inst_opcode = GAS`
  >- gvs[ev_step_def, ev_gas_def, update_var_def, AllCaseEqs()] >>
  gvs[ev_step_ordinary] >> metis_tac[step_inst_noninvoke_oracle]
QED

Theorem inv_ev_crossed_request_trace:
  !xs s t. inv_memory_observation obs.inst_opcode /\
    EVERY (\x. dft_gas_swap_pair x obs) xs /\
    inv_ev_ftrace orc p d ctx xs s t ==>
    ?extra. t.vs_requests = s.vs_requests ++ extra /\
      LENGTH extra = LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) xs) /\
      t.vs_outcomes = DROP (LENGTH extra) s.vs_outcomes
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  drule_all inv_ev_crossed_request_step >> strip_tac >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >>
  simp[] >>
  disch_then (qx_choose_then `tail_extra` strip_assume_tac) >>
  qexists_tac `extra ++ tail_extra` >> simp[APPEND_ASSOC] >>
  Cases_on `h.inst_opcode = CREATE \/ h.inst_opcode = CREATE2` >>
  simp[DROP_DROP_T] >> simp[Once ADD_COMM]
QED

Theorem inv_ev_observation_common_cut:
  inv_memory_observation obs.inst_opcode /\
  EVERY (\x. dft_gas_swap_pair x obs) missing /\
  EVERY (\x. dft_gas_swap_pair x obs) early /\
  inv_ev_ftrace orc p d ctx missing scheduled common /\
  inv_ev_ftrace orc p d ctx early source common ==>
  source.vs_memory = scheduled.vs_memory /\
  (source.vs_requests <<= scheduled.vs_requests \/
   scheduled.vs_requests <<= source.vs_requests) /\
  LENGTH source.vs_requests <= LENGTH scheduled.vs_requests +
    LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) missing)
Proof
  strip_tac >>
  `common.vs_memory = scheduled.vs_memory /\ common.vs_memory = source.vs_memory` by
    metis_tac[inv_ev_crossed_memory_trace] >>
  `?extra. common.vs_requests = scheduled.vs_requests ++ extra /\
    LENGTH extra = LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) missing)` by
    metis_tac[inv_ev_crossed_request_trace] >>
  `?extra. common.vs_requests = source.vs_requests ++ extra` by
    metis_tac[inv_ev_crossed_request_trace] >>
  `source.vs_requests <<= common.vs_requests /\ scheduled.vs_requests <<= common.vs_requests` by
    metis_tac[IS_PREFIX_APPEND] >>
  conj_tac >- metis_tac[] >> conj_tac
  >- metis_tac[prefixes_is_prefix_total] >>
  qpat_assum `source.vs_requests <<= common.vs_requests`
    (mp_tac o MATCH_MP IS_PREFIX_LENGTH) >>
  qpat_assum `common.vs_requests = scheduled.vs_requests ++ extra`
    (fn th => PURE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [LENGTH_APPEND] >> gvs[MEM]
QED
