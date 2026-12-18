Theory dftGasInvCreateStop
Ancestors
  dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace
  dftGasInvCreateCrossing dftCreateHaltSchedule
  dftGasSimSwapStop dftGasSimLocalBoundary dftGasOracleDefs instIdxIndep
  dftRunRel dftSsaPreserve venomExecSemantics venomInst venomState list sorting

Triviality halt_after_commuting_trace:
  !xs s t.
  EVERY (\i. dft_gas_swap_pair i create) xs /\
  MEM create.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d ctx xs s t /\
  (?u. step_inst_base create t = Abort ExHalt_abort u) ==>
  ?u. step_inst_base create s = Abort ExHalt_abort u
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  `create.inst_opcode <> GAS /\ create.inst_opcode <> INVOKE` by fs[] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >>
  simp[] >> strip_tac >>
  `~is_terminator create.inst_opcode` by fs[is_terminator_def] >>
  `?w. step_inst_base create u = Abort ExHalt_abort w` by
    (qpat_x_assum `step_inst_base create (u with vs_inst_idx := _) = _` mp_tac >>
     simp[step_inst_inst_idx_indep] >>
     Cases_on `step_inst_base create u` >> simp[exec_result_map_def]) >>
  drule_all (Q.INST [`a` |-> `ExHalt_abort`] ev_pair_abort_iff) >>
  simp[ev_step_ordinary, step_inst_non_invoke]
QED

Theorem inv_lookup_crossed_create_prefix:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = ps ++ (a ++ x::rest) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (a ++ x::rest) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) ps ++ MAP (\i. i.inst_id) (consumed ++ later) /\
  ALL_DISTINCT (a ++ x::rest) /\ PERM (consumed ++ later) (a ++ x::rest) /\
  ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C
    (consumed ++ FILTER (\i. ~MEM i consumed) a) s0 u ==>
  ?sX. inv_ev_ftrace orc p d C a s0 sX /\
    inv_ev_ftrace orc p d C (FILTER (\i. MEM i consumed) rest) sX u /\
    EVERY (\i. dft_gas_swap_pair i x) (FILTER (\i. MEM i consumed) rest) /\
    sX.vs_requests = u.vs_requests
Proof
  strip_tac >>
  drule_all inv_lookup_completed_prefix_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C a s0 sX` >>
  `EVERY (\i. dft_gas_swap_pair i x) (FILTER (\i. MEM i consumed) rest)` by
    (simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
     `MEM x bb.bb_instructions /\ MEM i bb.bb_instructions /\
      ~is_pseudo x.inst_opcode /\ ~is_pseudo i.inst_opcode` by
       (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     `MEM x later` by
       (drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >> simp[]) >>
     `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id i.inst_id /\
      id_before (MAP (\i. i.inst_id) bb'.bb_instructions) i.inst_id x.inst_id` by
       (asm_rewrite_tac[MAP_APPEND, MAP] >>
        simp[dftSsaPreserveTheory.id_before_append,
             dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
     drule_all inv_lookup_inversion_swap >> simp[dft_gas_swap_pair_sym]) >>
  qexists_tac `sX` >> asm_simp_tac bool_ss [] >>
  `inv_memory_observation x.inst_opcode` by fs[dftGasInvCrossingProbeTheory.inv_memory_observation_def] >>
  `FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
      (FILTER (\i. MEM i consumed) rest) = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >>
     fs[EVERY_MEM] >>
     metis_tac[SIMP_RULE bool_ss [MEM] create_halt_swap_after_create,
               dft_gas_swap_pair_sym]) >>
  drule_all inv_ev_crossed_trace_same_oracle >> simp[]
QED

Theorem halt_source_prefix_stop:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = ps ++ (a ++ x::rest) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (a ++ x::rest) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) ps ++ MAP (\i. i.inst_id) (consumed ++ later) /\
  ALL_DISTINCT (a ++ x::rest) /\ PERM (consumed ++ later) (a ++ x::rest) /\
  ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C
    (consumed ++ FILTER (\i. ~MEM i consumed) a) s0 u /\
  (?w. step_inst_base x u = Abort ExHalt_abort w) ==>
  ?sX. inv_ev_ftrace orc p d C a s0 sX /\
    sX.vs_requests = u.vs_requests /\
    ?w. step_inst_base x sX = Abort ExHalt_abort w
Proof
  strip_tac >>
  drule_all inv_lookup_crossed_create_prefix >> strip_tac >>
  qexists_tac `sX` >> asm_simp_tac bool_ss [] >>
  irule halt_after_commuting_trace >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`C`, `d`, `orc`, `p`, `u`, `FILTER (\i. MEM i consumed) rest`] >>
  simp[]
QED

Theorem inv_create_exhalt_from_base:
  MEM x.inst_opcode [CREATE; CREATE2] /\ step_inst_base x s = Abort ExHalt_abort u ==>
  ev_step orc p d 0 ctx x s = Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  simp[MEM, DISJ_IMP_THM] >> rpt strip_tac >>
  simp[ev_step_ordinary, step_inst_non_invoke] >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_abort_iff]
QED
