Theory dftCreateStopRequests
Ancestors
  dftCreateHaltedPositions dftCreateHaltPrefix dftCreateHaltSchedule
  dftGasInvTraceOrder dftGasInvFlexibleTrace dftGasInvCreateCrossing dftGasInvCrossingProbe
  dftGasOracleDefs dftRunRel dftSsaPreserve dftCorrectness venomExecSemantics
  venomInst venomState list sorting

Triviality stop_sort_source_prefix:
  ALL_DISTINCT (pre ++ tail) /\ PERM (consumed ++ later) (pre ++ tail) /\
  (!i j. id_before (pre ++ tail) i j /\ id_before (consumed ++ later) j i ==>
         dft_gas_swap_pair i j /\ inst_wf i /\ inst_wf j) /\
  inv_ev_ftrace orc p d C pre s0 u ==>
  inv_ev_ftrace orc p d C
    (FILTER (\i. MEM i consumed) pre ++ FILTER (\i. ~MEM i consumed) pre) s0 u
Proof
  strip_tac >>
  `ALL_DISTINCT pre` by fs[ALL_DISTINCT_APPEND] >>
  `ALL_DISTINCT (FILTER (\i. MEM i consumed) pre ++ FILTER (\i. ~MEM i consumed) pre)` by
    simp[ALL_DISTINCT_APPEND, FILTER_ALL_DISTINCT, MEM_FILTER] >>
  `PERM pre (FILTER (\i. MEM i consumed) pre ++ FILTER (\i. ~MEM i consumed) pre)` by
    (irule PERM_ALL_DISTINCT >> simp[MEM_APPEND, MEM_FILTER] >> metis_tac[]) >>
  MATCH_MP_TAC (Q.SPECL
    [`FILTER (\i. MEM i consumed) pre ++ FILTER (\i. ~MEM i consumed) pre`, `pre`, `s0`, `u`]
    inv_ftrace_source_sort) >>
  asm_rewrite_tac[] >>
  qx_gen_tac `i` >> qx_gen_tac `j` >> strip_tac >>
  `i <> j` by metis_tac[id_before_asym] >>
  `MEM i consumed /\ MEM j pre /\ ~MEM j consumed` by
    (qpat_x_assum `id_before (FILTER _ _ ++ FILTER _ _) i j` mp_tac >>
     simp[id_before_append, MEM_FILTER] >> strip_tac >>
     metis_tac[inv_id_before_filter_reflect, id_before_asym]) >>
  `MEM j later` by metis_tac[PERM_MEM_EQ, MEM_APPEND] >>
  `id_before (pre ++ tail) j i /\ id_before (consumed ++ later) i j` by
    simp[id_before_append] >>
  metis_tac[dft_gas_swap_pair_sym]
QED

Triviality stop_sort_consumed_prefix:
  ALL_DISTINCT (pre ++ tail) /\ PERM (consumed ++ later) (pre ++ tail) /\
  (!i j. id_before (pre ++ tail) i j /\ id_before (consumed ++ later) j i ==>
         dft_gas_swap_pair i j /\ inst_wf i /\ inst_wf j) /\
  inv_ev_ftrace orc p d C consumed s0 u ==>
  inv_ev_ftrace orc p d C
    (FILTER (\i. MEM i consumed) pre ++ FILTER (\i. MEM i consumed) tail) s0 u
Proof
  strip_tac >> rewrite_tac[GSYM FILTER_APPEND_DISTRIB] >>
  `ALL_DISTINCT consumed` by metis_tac[ALL_DISTINCT_PERM, ALL_DISTINCT_APPEND] >>
  `PERM consumed (FILTER (\i. MEM i consumed) (pre ++ tail))` by
    (irule PERM_ALL_DISTINCT >> simp[FILTER_ALL_DISTINCT, MEM_FILTER] >>
     metis_tac[PERM_MEM_EQ, MEM_APPEND]) >>
  MATCH_MP_TAC (Q.SPECL
    [`FILTER (\i. MEM i consumed) (pre ++ tail)`, `consumed`, `s0`, `u`]
    inv_ftrace_source_sort) >>
  simp[FILTER_ALL_DISTINCT] >>
  ntac 2 gen_tac >> strip_tac >>
  metis_tac[inv_id_before_filter_reflect, id_before_append]
QED

Theorem stop_requests_prefix:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost)) /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (pre ++ x::(post ++ inst::srcpost)) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
  ALL_DISTINCT (pre ++ x::(post ++ inst::srcpost)) /\
  PERM (consumed ++ inst::later) (pre ++ x::(post ++ inst::srcpost)) /\
  ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C consumed s0 tOracle /\
  inv_ev_ftrace orc p d C pre s0 sX ==>
  isPREFIX tOracle.vs_requests sX.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!i j. id_before (pre ++ x::(post ++ inst::srcpost)) i j /\
         id_before (consumed ++ inst::later) j i ==>
         dft_gas_swap_pair i j /\ inst_wf i /\ inst_wf j` by
    (mp_tac (Q.INST [`source` |-> `pre ++ x::(post ++ inst::srcpost)`,
                     `target` |-> `consumed ++ inst::later`, `ps` |-> `pseudos`,
                     `name` |-> `s0.vs_current_bb`] create_halt_schedule_swaps) >>
     asm_rewrite_tac[MAP_APPEND]) >>
  `?sr. inv_ev_ftrace orc p d C (FILTER (\i. MEM i consumed) pre) s0 sr /\
        inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) pre) sr sX` by
    (drule_all stop_sort_source_prefix >> simp[inv_ev_ftrace_append]) >>
  `?tr. inv_ev_ftrace orc p d C (FILTER (\i. MEM i consumed) pre) s0 tr /\
        inv_ev_ftrace orc p d C (FILTER (\i. MEM i consumed) (post ++ inst::srcpost)) tr tOracle` by
    (drule_all stop_sort_consumed_prefix >> simp[inv_ev_ftrace_append]) >>
  `tr = sr` by metis_tac[create_halt_ftrace_unique] >>
  `EVERY (\i. dft_gas_swap_pair i x /\ ~MEM i.inst_opcode [CREATE; CREATE2])
     (FILTER (\i. MEM i consumed) (post ++ inst::srcpost))` by
    (simp[EVERY_MEM, MEM_FILTER] >> qx_gen_tac `i` >> strip_tac >>
     `MEM x (inst::later)` by metis_tac[PERM_MEM_EQ, MEM_APPEND, MEM] >>
     `id_before (pre ++ x::(post ++ inst::srcpost)) x i /\
      id_before (consumed ++ inst::later) i x` by simp[id_before_append, id_before_cons] >>
     `dft_gas_swap_pair x i` by metis_tac[] >>
     drule_all create_halt_swap_after_create >> simp[MEM] >> metis_tac[dft_gas_swap_pair_sym]) >>
  `inv_memory_observation x.inst_opcode` by fs[inv_memory_observation_def] >>
  `tOracle.vs_requests = tr.vs_requests` by
    (mp_tac (Q.INST [`obs` |-> `x`, `xs` |-> `FILTER (\i. MEM i consumed) (post ++ inst::srcpost)`,
                     `ctx` |-> `C`, `s` |-> `tr`, `t` |-> `tOracle`]
       inv_ev_crossed_trace_same_oracle) >>
     fs[EVERY_MEM, MEM_FILTER, FILTER_EQ_NIL] >> metis_tac[]) >>
  qpat_assum `inv_ev_ftrace _ _ _ _ (FILTER (\i. ~MEM i consumed) pre) sr sX`
    (mp_tac o MATCH_MP halted_ftrace_requests_prefix) >>
  simp[]
QED
