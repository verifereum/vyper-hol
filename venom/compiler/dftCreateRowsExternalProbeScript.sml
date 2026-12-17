Theory dftCreateRowsExternalProbe
Ancestors
  dftGasInvObservationSetup dftGasInvExtraction dftGasInvInversion dftGasInvTraceOrder
  dftGasInvRequestFields dftGasInvPrefixReach dftGasInvFlexibleTrace
  dftGasInvCrossingProbe dftGasInvOracleFrame dftGasInvCreateCrossing
  dftGasInvCallerExtract dftGasInvResidualTrace
  dftRunRel dftGasOracleDefs dftGasToListReachBoundary
  o1PassContract unitShapeDefs contextCodegenRel venomEffects
  venomExecSemantics venomExecProofs venomWf venomInst venomState
  list sorting pred_set

Theorem request_cut_dft_external_fields_nonstatic_probe:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_initial_state_ok initial /\
  initial.vs_fmp = initial.vs_initial_fmp /\ code_layout_valid initial /\
  EVERY (\fn. EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)) C.ctx_functions /\
  ev_reachable orc initial C' p d fn' inst t /\ is_ext_call_op inst.inst_opcode /\
  ~initial.vs_call_ctx.cc_static ==>
  ?fn s.
    ev_reachable orc initial C p d fn inst s /\
    (!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t) /\
    s.vs_memory = t.vs_memory /\ s.vs_accounts = t.vs_accounts /\
    s.vs_transient = t.vs_transient /\ s.vs_call_ctx = t.vs_call_ctx /\
    s.vs_requests = t.vs_requests /\ s.vs_outcomes = t.vs_outcomes
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `inv_memory_observation inst.inst_opcode` by
    (Cases_on `inst.inst_opcode` >> gvs[is_ext_call_op_def, inv_memory_observation_def]) >>
  drule_all inv_observation_normalized_setup >>
  disch_then (qx_choosel_then [`fn`,`s0`,`start`,`bb`,`bb'`,`pseudos`,
    `srcpre`,`srcpost`,`consumed`,`later`] strip_assume_tac) >>
  `o1_run_state_ok initial` by simp[o1_run_state_ok_def] >>
  `~s0.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
  drule_all inv_lookup_call_crossings >> strip_tac >>
  `FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpre = [] /\
   FILTER (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost = []` by
    (fs[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >> rpt strip_tac >>
     imp_res_tac inv_create_external_effects >>
     fs[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT] >> metis_tac[]) >>
  `ALL_DISTINCT (consumed ++ inst::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT consumed /\ ~MEM inst consumed` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (srcpre ++ inst::srcpost)) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all dftGasInvExtractionTheory.inv_lookup_missing_predecessors >>
  strip_tac >>
  `~t.vs_call_ctx.cc_static` by metis_tac[inv_ftrace_call_ctx] >>
  `dft_remaining_inv fn bb
    (FILTER (\i. ~MEM i consumed) srcpre ++
      inst::FILTER (\i. ~MEM i consumed) srcpost) t` by
    (drule_all inv_ftrace_remaining >> simp[FILTER_APPEND_DISTRIB]) >>
  `?u. inv_ev_trace orc p d 0 C (FILTER (\i. ~MEM i consumed) srcpre) t u` by
    (mp_tac (Q.SPECL [`FILTER (\i. ~MEM i consumed) srcpre`, `t`]
       (Q.INST [`y` |-> `inst`, `post` |-> `FILTER (\i. ~MEM i consumed) srcpost`,
                `fuel` |-> `0`, `ctx` |-> `C`]
         inv_remaining_trace_extension)) >>
     simp[] >> strip_tac >- metis_tac[] >>
     `MEM x (FILTER (\i. ~MEM i consumed) srcpre)` by simp[] >>
     fs[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `inv_ev_ftrace orc p d C
    (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s0 u` by
    metis_tac[inv_ev_trace_ftrace, inv_ev_ftrace_append] >>
  drule_all dftGasInvExtractionTheory.inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C srcpre s0 sS` >>
  `inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `inst::srcpost`, `ctx` |-> `C`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  `sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre` by
    metis_tac[inv_ev_ftrace_idx] >>
  `get_instruction bb sS.vs_inst_idx = SOME inst` by
    simp[get_instruction_def, EL_APPEND_EQN] >>
  `active_inst fn start s0` by
    (qpat_assum `ev_reachable orc initial C p d fn start s0`
      (mp_tac o ONCE_REWRITE_RULE [ev_reachable_cases]) >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[dft_fn_rel_def, wf_function_def] >>
  drule_all active_inst_lookup_distinct >> strip_tac >>
  `get_instruction bb s0.vs_inst_idx = SOME start` by metis_tac[optionTheory.SOME_11] >>
  `bb.bb_label = s0.vs_current_bb` by metis_tac[lookup_block_label] >>
  `ev_reachable orc initial C p d fn inst sS` by
    (irule inv_ev_prefix_reachable >> qexistsl_tac [`bb`,`start`,`LENGTH srcpre`,`s0`] >>
     simp[]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) bb.bb_instructions` by
    (simp[EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
     `MEM i (fn_insts fn)` by (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists_tac `bb` >> simp[]) >>
     qpat_x_assum `EVERY _ C.ctx_functions`
       (mp_tac o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >> simp[] >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  drule_all inv_lookup_normalized_external_request_fields >>
  strip_tac >> qexistsl_tac [`fn`,`sS`] >> simp[]
QED
