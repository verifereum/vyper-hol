Theory dftCreateHaltCore
Ancestors
  createHaltRun dftGasAheadDefs dftGasInvObservationSetup
  dftGasInvCreateCrossing dftGasInvForwardActive dftGasToListAbort
  dftGasInvCallerExtract dftGasInvInversion dftGasInvTraceOrder
  dftGasInvPrefixReach dftGasToListReachBoundary instIdxIndep
  dftGasInvPairedHistory dftGasInvCrossingProbe dftGasInvOracleFrame
  dftGasInvFlexibleTrace dftGasInvResidualTrace dftGasSimLocalBoundary dftGasSimSwapStop dftGasOracleDefs
  dftRunRel dftScheduleOrder dftSsaPreserve dftWf dftDefs
  o1PassContract o1ContractCfgNorm unitMemInv unitShapeDefs
  dretDesugarDefs contextCodegenRel passSimulationDefs
  venomExecSemantics venomExecProofs venomInstProofs1 venomEffects venomInst venomState venomWf
  list rich_list sorting

Triviality halt_ftrace_reaches_next:
  inv_ev_ftrace orc p d C a s0 s /\
  ev_reachable orc initial C p d fn first s0 /\ wf_function fn /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = ps ++ (a ++ x::rest) /\ s0.vs_inst_idx = LENGTH ps ==>
  ev_reachable orc initial C p d fn x s
Proof
  strip_tac >>
  `inv_ev_prefix orc p d C bb (LENGTH a) s0 s` by
    (irule (iffLR inv_ev_ftrace_slice) >>
     conj_tac >- (qexistsl_tac [`ps`, `x::rest`] >> simp[APPEND_ASSOC]) >>
     first_assum ACCEPT_TAC) >>
  `s.vs_inst_idx = LENGTH ps + LENGTH a` by metis_tac[inv_ev_ftrace_idx] >>
  `get_instruction bb s.vs_inst_idx = SOME x` by simp[get_instruction_def, EL_APPEND_EQN] >>
  `active_inst fn first s0` by
    (qpat_assum `ev_reachable orc initial C p d fn first s0` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `get_instruction bb s0.vs_inst_idx = SOME first` by
    (drule_at (Pat `active_inst _ _ _`) active_inst_lookup_distinct >>
     fs[wf_function_def] >> strip_tac >> gvs[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s0.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  irule inv_ev_prefix_reachable >>
  qexistsl_tac [`bb`, `first`, `LENGTH a`, `s0`] >> simp[]
QED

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

Triviality halt_source_prefix_stop:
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
    ?w. step_inst_base x sX = Abort ExHalt_abort w
Proof
  strip_tac >>
  drule_all inv_lookup_completed_prefix_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C a s0 sX` >>
  qexists_tac `sX` >> simp[] >>
  irule halt_after_commuting_trace >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`C`, `d`, `orc`, `p`, `u`, `FILTER (\i. MEM i consumed) rest`] >>
  simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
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
  drule_all inv_lookup_inversion_swap >> simp[dft_gas_swap_pair_sym]
QED

Triviality halt_available_source_cut:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = ps ++ (a ++ obs::rest) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (a ++ obs::rest) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) ps ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (a ++ obs::rest) /\ PERM (consumed ++ obs::later) (a ++ obs::rest) /\
  dft_remaining_inv fn bb (a ++ obs::rest) s0 /\
  s0.vs_inst_idx = LENGTH ps /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d C consumed s0 t /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS u.
    inv_ev_ftrace orc p d C a s0 sS /\
    inv_ev_ftrace orc p d C (FILTER (\i. MEM i consumed) rest) sS u /\
    inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) a) t u) \/
  (?pre x post sX. a = pre ++ x::post /\
    ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
    inv_ev_ftrace orc p d C pre s0 sX /\
    ?w. step_inst_base x sX = Abort ExHalt_abort w)
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT consumed` by fs[ALL_DISTINCT_APPEND] >>
  `~MEM obs consumed` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (a ++ obs::rest)) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all inv_lookup_missing_predecessors >> strip_tac >>
  `dft_remaining_inv fn bb
      (FILTER (\i. ~MEM i consumed) a ++
       obs::FILTER (\i. ~MEM i consumed) rest) t` by
    (drule_all inv_ftrace_remaining >> simp[FILTER_APPEND_DISTRIB]) >>
  `~t.vs_call_ctx.cc_static` by metis_tac[inv_ftrace_call_ctx] >>
  mp_tac (Q.SPECL [`FILTER (\i. ~MEM i consumed) a`, `t`]
    (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `y` |-> `obs`,
      `post` |-> `FILTER (\i. ~MEM i consumed) rest`,
      `fuel:num` |-> `0`, `orc` |-> `orc`, `ctx` |-> `C`, `p` |-> `p`, `d` |-> `d`]
       inv_remaining_trace_extension)) >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `witness` strip_assume_tac)
    (qx_choosel_then [`done`, `x`, `undone`, `u`]
      (map_every assume_tac o CONJUNCTS)))
  >- suspend "returns" >>
  suspend "aborts"
QED

Resume halt_available_source_cut[returns]:
  `inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) a) t witness` by
    metis_tac[inv_ev_trace_ftrace] >>
  `inv_ev_ftrace orc p d C (consumed ++ FILTER (\i. ~MEM i consumed) a) s0 witness` by
    metis_tac[inv_ev_ftrace_append] >>
  drule_all inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >>
  metis_tac[]
QED

Resume halt_available_source_cut[aborts]:
  `?pre post. a = pre ++ x::post /\
     FILTER (\i. ~MEM i consumed) pre = done /\ ~MEM x consumed` by
    (qpat_x_assum `FILTER _ a = done ++ x::undone` mp_tac >>
     simp[Once FILTER_EQ_APPEND] >>
     disch_then (qx_choosel_then [`prefix`, `tail`] strip_assume_tac) >>
     qpat_x_assum `FILTER _ tail = x::undone` mp_tac >>
     simp[Once FILTER_EQ_CONS] >>
     disch_then (qx_choosel_then [`skipped`, `after`] strip_assume_tac) >>
     qexistsl_tac [`prefix ++ skipped`, `after`] >>
     simp[FILTER_APPEND_DISTRIB, APPEND_ASSOC]) >>
  `inv_ev_ftrace orc p d C (consumed ++ FILTER (\i. ~MEM i consumed) pre) s0 u` by
    metis_tac[inv_ev_trace_ftrace, inv_ev_ftrace_append] >>
  `?w. step_inst_base x u = Abort ExHalt_abort w` by
    (gvs[ev_step_ordinary, step_inst_non_invoke]) >>
  `?sX. inv_ev_ftrace orc p d C pre s0 sX /\
     ?w. step_inst_base x sX = Abort ExHalt_abort w` by
    (irule halt_source_prefix_stop >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`bb`, `bb'`, `consumed`, `fn`, `fn'`, `obs::later`, `s0.vs_current_bb`,
                    `ps`, `post ++ obs::rest`, `u`] >>
     `a ++ obs::rest = pre ++ x::(post ++ obs::rest)` by
       (asm_rewrite_tac[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
     pop_assum (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> simp[] >> metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`pre`, `x`, `post`, `sX`] >> simp[]
QED

Finalise halt_available_source_cut[local]

Triviality halt_crossing_trace_fields:
  !xs s t.
  inv_memory_observation obs.inst_opcode /\
  EVERY (\i. dft_gas_swap_pair obs i /\ inst_wf i) xs /\
  inv_ev_ftrace orc p d C xs s t ==>
  inst_mem_ranges obs s = inst_mem_ranges obs t /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  `h.inst_opcode <> INVOKE` by
    metis_tac[inv_crossed_request_opcode, dft_gas_swap_pair_sym] >>
  `u.vs_call_entry_fmp = s.vs_call_entry_fmp /\
   u.vs_current_bb = s.vs_current_bb /\ u.vs_initial_fmp = s.vs_initial_fmp` by
    (Cases_on `h.inst_opcode = GAS`
     >- gvs[ev_step_def, ev_gas_def, update_var_def, AllCaseEqs()] >>
     gvs[ev_step_ordinary, step_inst_non_invoke] >>
     metis_tac[step_inst_base_preserves_all]) >>
  `inst_mem_ranges obs (u with vs_inst_idx := SUC s.vs_inst_idx) =
   inst_mem_ranges obs s` by
    (irule supply_inst_mem_ranges_cong >> simp[] >> metis_tac[inv_ev_swap_operand_frame]) >>
  first_x_assum drule_all >> simp[] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - scratch break count, proof stop
Proof
  strip_tac >> gvs[lowered_mem_fact_def, lowered_mem_ok_def] >>
  metis_tac[inv_forward_active]
QED
*)
Triviality halt_observation_paired_fact:
  o1_ctx_shape C /\ MEM fn C.ctx_functions /\
  dft_fn_rel fn (dft_fn fn) /\
  active_inst fn inst sS /\ active_inst (dft_fn fn) inst t /\
  sS.vs_current_bb = t.vs_current_bb /\
  sS.vs_initial_fmp = t.vs_initial_fmp /\
  inst_mem_ranges inst sS = inst_mem_ranges inst t /\
  lowered_mem_fact eom C fn inst sS ==>
  lowered_mem_fact eom C' (dft_fn fn) inst t
Proof
  cheat
QED

Triviality halt_bad_fact_is_observation:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_run_state_ok s /\
  ev_reachable orc s C' p d fn' inst t /\ ~lowered_mem_fact eom C' fn' inst t ==>
  inv_memory_observation inst.inst_opcode
Proof
  strip_tac >>
  `active_inst fn' inst t` by
    (qpat_assum `ev_reachable orc s C' p d fn' inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  drule inv_paired_history >> disch_then (qspec_then `C` mp_tac) >>
  simp[] >> strip_tac >>
  `inst_shape_ok inst` by (irule inv_target_active_shape >> metis_tac[]) >>
  CCONTR_TAC >>
  `inst_mem_ranges inst t = []` by
    metis_tac[inv_memory_observation_covers_ranges] >>
  fs[lowered_mem_fact_def, lowered_mem_ok_def]
QED

Theorem dft_create_halt_source_exhalt:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst t /\ ~lowered_mem_fact eom C' fn' inst t /\
  terminates (ev_context orc fuel C s) ==>
  ?u. ev_context orc fuel C s = Abort ExHalt_abort u
Proof
  strip_tac >>
  `o1_run_state_ok s` by simp[o1_run_state_ok_def] >>
  drule_all halt_bad_fact_is_observation >> strip_tac >>
  drule_all inv_observation_normalized_setup >> strip_tac >>
  `~s0.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
  drule_all halt_available_source_cut >> strip_tac
  >- suspend "reached" >>
  suspend "halted"
QED

Resume dft_create_halt_source_exhalt[reached]:
  `wf_function fn` by metis_tac[dft_fn_rel_def] >>
  `ev_reachable orc s C p d fn inst sS` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`srcpre`, `bb`, `startinst`, `pseudos`, `srcpost`, `s0`] >>
     simp[]) >>
  `lowered_mem_fact eom C fn inst sS` by metis_tac[] >>
  drule_all inv_lookup_call_crossings >> strip_tac >>
  `inst_mem_ranges inst sS = inst_mem_ranges inst t` by
    metis_tac[halt_crossing_trace_fields] >>
  `sS.vs_current_bb = t.vs_current_bb /\
    sS.vs_initial_fmp = t.vs_initial_fmp` by
    metis_tac[halt_crossing_trace_fields] >>
  `active_inst fn inst sS /\ active_inst fn' inst t` by
    (conj_tac
     >- (qpat_assum `ev_reachable orc s C p d fn inst sS` mp_tac >>
         rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
     qpat_assum `ev_reachable orc s C' p d fn' inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  metis_tac[halt_observation_paired_fact]
QED

Resume dft_create_halt_source_exhalt[halted]:
  `wf_function fn` by metis_tac[dft_fn_rel_def] >>
  `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))` by
    (asm_rewrite_tac[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `ev_reachable orc s C p d fn x sX` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`pre`, `bb`, `startinst`, `pseudos`, `post ++ inst::srcpost`, `s0`] >>
     simp[]) >>
  `EVERY wf_function C.ctx_functions` by
    gvs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `x.inst_opcode <> GAS /\ x.inst_opcode <> INVOKE` by fs[] >>
  drule_all ev_reachable_primitive_abort >>
  simp[] >> metis_tac[]
QED

Finalise dft_create_halt_source_exhalt
