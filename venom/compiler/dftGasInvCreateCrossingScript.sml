Theory dftGasInvCreateCrossing
Ancestors
  dftGasInvCrossingProbe dftGasInvFlexibleTrace dftGasOracleDefs
  dftGasSimLocalBoundary dftRunRel dftScheduleOrder venomEffects
  venomExecSemantics venomInst venomInstProofs3 venomState venomCallOracleDefs
  oracleExecProps extCallOracle pred_set list rich_list arithmetic sorting

Theorem inv_crossed_memory_effect:
  inv_memory_observation obs.inst_opcode /\
  dft_gas_swap_pair x obs ==>
  Eff_MEMORY NOTIN write_effects x.inst_opcode
Proof
  strip_tac >> drule inv_memory_observation_touches_memory >> strip_tac >>
  gvs[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT] >>
  metis_tac[]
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

Theorem inv_create_crossings_one_side:
  dftScheduleOrder$dft_block_rel bb bb' /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb'.bb_instructions) /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  FILTER (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost = [] \/
  FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpre = []
Proof
  strip_tac >> Cases_on `FILTER
    (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost`
  >- simp[] >> simp[FILTER_EQ_NIL, EVERY_MEM] >> qx_gen_tac `x` >> strip_tac >>
  spose_not_then strip_assume_tac >>
  rename1 `FILTER
    (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost = y::ys` >>
  `MEM y (FILTER
    (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost)` by
    (pure_asm_rewrite_tac[] >> simp[]) >>
  qpat_x_assum `MEM y (FILTER _ srcpost)`
    (strip_assume_tac o SIMP_RULE bool_ss [MEM_FILTER]) >>
  `x <> obs` by (gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `MEM x later` by
    (drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >> simp[]) >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id y.inst_id /\
   id_before (MAP (\i. i.inst_id) bb'.bb_instructions) y.inst_id x.inst_id` by
    (asm_rewrite_tac[MAP_APPEND] >>
     simp[dftSsaPreserveTheory.id_before_append,
          dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
  `MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
    ~is_pseudo x.inst_opcode /\ ~is_pseudo y.inst_opcode` by
    (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  mp_tac (Q.INST [`x` |-> `x`, `y` |-> `y`] dft_inversion_not_must_order) >>
  asm_simp_tac bool_ss [MAP_APPEND] >>
  `dft_must_order x y` by (irule inv_crossed_creates_have_order >> simp[] >> metis_tac[]) >>
  asm_simp_tac bool_ss []
QED

Theorem inv_create_external_effects:
  MEM x.inst_opcode [CREATE; CREATE2] /\ is_ext_call_op y.inst_opcode ==>
  Eff_RETURNDATA IN write_effects x.inst_opcode /\
  Eff_RETURNDATA IN read_effects y.inst_opcode
Proof
  simp[] >> rpt strip_tac >> Cases_on `y.inst_opcode` >>
  gvs[is_ext_call_op_def, read_effects_def, write_effects_def, all_effects_def]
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

Theorem inv_ev_crossed_create_request:
  !xs s t. inv_memory_observation obs.inst_opcode /\
    EVERY (\x. dft_gas_swap_pair x obs) xs /\
    inv_ev_ftrace orc p d ctx xs s t /\
    LENGTH s.vs_requests <= k /\ k < LENGTH t.vs_requests ==>
    ?pre y tail sy. xs = pre ++ y::tail /\
      inv_ev_ftrace orc p d ctx pre s sy /\
      MEM y.inst_opcode [CREATE; CREATE2] /\ LENGTH sy.vs_requests = k
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt gen_tac >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx xs _ t` >>
  drule_all inv_ev_crossed_request_step >> strip_tac >>
  Cases_on `k < LENGTH u.vs_requests`
  >- (`MEM h.inst_opcode [CREATE; CREATE2] /\ LENGTH s.vs_requests = k` by
        (qpat_assum `u.vs_requests = _`
           (assume_tac o REWRITE_RULE [LENGTH_APPEND] o
             AP_TERM ``LENGTH : call_request list -> num``) >>
         Cases_on `MEM h.inst_opcode [CREATE; CREATE2]` >>
         gvs[MEM] >> decide_tac) >>
      qexistsl_tac [`[]`, `h`, `xs`, `s`] >> fs[inv_ev_ftrace_def, MEM]) >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >>
  impl_tac >- (REWRITE_TAC [venom_state_accfupds] >>
               rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, decide_tac]) >>
  disch_then (qx_choosel_then [`pre`, `y`, `tail`, `sy`] strip_assume_tac) >>
  qexistsl_tac [`h::pre`, `y`, `tail`, `sy`] >>
  fs[Once inv_ev_ftrace_def, MEM] >> qexistsl_tac [`fuel`, `u`] >> simp[]
QED

Theorem inv_ev_crossed_trace_same_oracle:
  inv_memory_observation obs.inst_opcode /\
  EVERY (\x. dft_gas_swap_pair x obs) xs /\
  FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) xs = [] /\
  inv_ev_ftrace orc p d ctx xs s t ==>
  t.vs_requests = s.vs_requests /\ t.vs_outcomes = s.vs_outcomes
Proof
  strip_tac >> drule_all (SPEC_ALL inv_ev_crossed_request_trace) >>
  simp[] >> strip_tac >> gvs[LENGTH_NIL]
QED
