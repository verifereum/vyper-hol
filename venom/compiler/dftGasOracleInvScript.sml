(*
 * DFT keeps the lowered memory fact (o1PassContract's lowered_mem_fact) on
 * the oracle-reachable states (dftGasOracleDefs) of one oracle and initial
 * state: every memory access C' reaches, C reaches at the same event frame
 * with the same operand values, and DFT keeps revert forwardings.
 *
 * TOP-LEVEL:
 *   dft_ev_lowered_inv - the fact on C's oracle-reachable states gives it
 *                        on C''s
 *)
Theory dftGasOracleInv
Ancestors
  dftGasInvMemoryRanges dftGasInvForwardActive dftGasInvCrossingProbe
  dftGasInvPairedHistory dftDecodePairedRead
  dftGasOracleDefs dftRunRel dftScheduleOrder dftDefs o1PassContract
  unitMemInv unitShapeDefs contextCodegenRel venomExecSemantics

Triviality inv_reachable_memory_observation_decode:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn sS bb bb'. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc initial C p d fn inst sS /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    sS.vs_current_bb = t.vs_current_bb /\
    (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
    sS.vs_initial_fmp = t.vs_initial_fmp /\
    sS.vs_outcomes = t.vs_outcomes /\ sS.vs_requests = t.vs_requests /\
    (decode_read_at fn inst sS ==> decode_read_at fn' inst t)
Proof
  strip_tac >> drule inv_paired_history >> disch_then (qspec_then `C` mp_tac) >>
  simp[] >> strip_tac >>
  drule_all dftGasInvPairedPrefixTheory.inv_paired_prefix_cut >> strip_tac
  >- metis_tac[dftGasInvMemoryObservationTheory.inv_memory_observation_nonpseudo] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos /\
   FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = sourcebody` by
    (`FILTER (\i. is_pseudo i.inst_opcode) pseudos = pseudos /\
      FILTER (\i. ~is_pseudo i.inst_opcode) pseudos = [] /\
      FILTER (\i. is_pseudo i.inst_opcode) sourcebody = [] /\
      FILTER (\i. ~is_pseudo i.inst_opcode) sourcebody = sourcebody` by
       (simp[listTheory.FILTER_EQ_ID, listTheory.FILTER_EQ_NIL, listTheory.EVERY_MEM] >> fs[listTheory.EVERY_MEM]) >>
     asm_rewrite_tac[listTheory.FILTER_APPEND_DISTRIB, listTheory.APPEND_NIL, listTheory.APPEND]) >>
  `from_block bb.bb_instructions inst` by
    (drule_all dft_fn_rel_lookup_order >> simp[dft_block_rel_def] >>
     strip_tac >> gvs[listTheory.EVERY_MEM] >> metis_tac[listTheory.MEM_APPEND, listTheory.MEM]) >>
  `MEM inst bb.bb_instructions` by metis_tac[dftGasInvMemoryObservationTheory.inv_memory_observation_original] >>
  `MEM inst sourcebody` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[listTheory.MEM_APPEND, dftGasInvMemoryObservationTheory.inv_memory_observation_nonpseudo]) >>
  `?srcpre srcpost. sourcebody = srcpre ++ inst::srcpost` by metis_tac[listTheory.MEM_SPLIT] >>
  `EVERY inst_shape_ok bb.bb_instructions` by
    (fs[o1_ctx_shape_def, listTheory.EVERY_MEM] >>
     first_x_assum (drule_then assume_tac) >>
     fs[o1_fn_shape_def, fn_shape_ok_def, listTheory.EVERY_MEM, venomInstTheory.fn_insts_def] >>
     rpt strip_tac >> first_x_assum irule >>
     simp[fn_insts_blocks_MEM] >> qexists_tac `bb` >> simp[]) >>
  `~s0.vs_call_ctx.cc_static` by
    (irule dftGasInvOracleFrameTheory.inv_ev_reachable_nonstatic >> goal_assum (drule_at Any) >>
     gvs[o1_run_state_ok_def]) >>
  `dft_remaining_inv fn bb sourcebody s0` by
    (`s0.vs_inst_idx = LENGTH (FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions)` by simp[] >>
     drule_all dftGasInvReachAvailabilityTheory.inv_ev_reachable_source_initialized >> simp[]) >>
  `?sS. inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
    sS.vs_initial_fmp = t.vs_initial_fmp /\
    sS.vs_outcomes = t.vs_outcomes /\ sS.vs_requests = t.vs_requests` by
    (irule dftGasInvObservationOracleTheory.inv_lookup_scheduled_observation_oracle >> simp[] >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`bb'`, `fn'`, `s0.vs_current_bb`, `scheduled`, `inst`, `targetpost`] >>
     gvs[] >>
     rule_assum_tac (PURE_REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
     pure_asm_rewrite_tac [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]) >>
  `sS.vs_current_bb = s0.vs_current_bb` by
    (qpat_x_assum `inv_ev_prefix _ _ _ C bb _ s0 sS` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     qid_spec_tac `sS` >> qid_spec_tac `s0` >>
     Q.SPEC_TAC (`LENGTH srcpre`, `nn:num`) >>
     Induct >> simp[dftGasInvPrefixRunTheory.inv_ev_prefix_suc] >>
     rpt strip_tac >> drule_all dftGasToListVisitEdgeTheory.ev_step_nonterm_current_bb >>
     strip_tac >> first_x_assum drule >> simp[]) >>
  `bb.bb_label = s0.vs_current_bb` by metis_tac[venomExecPropsTheory.lookup_block_label] >>
  `get_instruction bb sS.vs_inst_idx = SOME inst` by
    simp[venomInstTheory.get_instruction_def, listTheory.EL_APPEND_EQN] >>
  `ev_reachable orc initial C p d fn inst sS` by
    (irule dftGasInvPrefixReachTheory.inv_ev_prefix_reachable >>
     qexistsl_tac [`bb`, `startinst`, `LENGTH srcpre`, `s0`] >> simp[]) >>
  `t.vs_current_bb = s0.vs_current_bb` by
    metis_tac[dftGasInvTerminalReachTheory.inv_ev_ftrace_current_bb] >>
  qexistsl_tac [`fn`, `sS`, `bb`, `bb'`] >> gvs[] >>
  strip_tac >>
  `t.vs_inst_idx = LENGTH pseudos + LENGTH scheduled` by
    metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_idx] >>
  irule dft_paired_cut_decode_read_transfer >>
  qexistsl_tac [`C`, `bb`, `bb'`, `d`, `s0.vs_current_bb`, `orc`, `p`,
                 `pseudos`, `s0`, `sS`, `scheduled`, `fn`, `srcpost`,
                 `srcpre`, `inst`, `targetpost`] >> fs[] >>
  qpat_assum `dft_remaining_inv fn bb _ s0`
    (ACCEPT_TAC o PURE_REWRITE_RULE [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND])
QED


(* The hypotheses before the last are dft_ctx_sim_gas_oracle's (dftContractGas).
   o1_ctx_shape C gives inst_shape_ok for every instruction (no DJMP or
   OFFSET); a memory access crosses only instructions that step OK
   (dftGasInvCrossingProbe's inv_crossed_predecessor_total). *)
Theorem dft_ev_lowered_inv_under_requests:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_run_state_ok s /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ P t.vs_requests ==>
     lowered_mem_fact eom C fn inst t) ==>
  !p d fn inst t. ev_reachable orc s C' p d fn inst t /\ P t.vs_requests ==>
    lowered_mem_fact eom C' fn inst t
Proof
  rpt strip_tac >> rename1 `ev_reachable orc s C' p d fn' inst t` >>
  `active_inst fn' inst t` by
    (qpat_x_assum `ev_reachable orc s C' p d fn' inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  Cases_on `inv_memory_observation inst.inst_opcode`
  >- (Cases_on `inst.inst_opcode = DRET`
      >- (drule_all dftGasInvTerminalReachTheory.inv_reachable_dret_exact >>
          strip_tac >>
          `active_inst fn inst t` by metis_tac[ev_reachable_cases] >>
          `lowered_mem_fact eom C fn inst t` by metis_tac[] >>
          qpat_x_assum `lowered_mem_fact eom C fn inst t` mp_tac >>
          simp[lowered_mem_fact_def, lowered_mem_ok_def,
               decodeAbortDefsTheory.decode_read_at_def] >>
          metis_tac[inv_forward_active]) >>
      drule_all inv_reachable_memory_observation_decode >> strip_tac >>
      `inst_mem_ranges inst sS = inst_mem_ranges inst t` by
        metis_tac[inv_non_dret_ranges_cong] >>
      `P sS.vs_requests` by gvs[] >>
      `lowered_mem_fact eom C fn inst sS` by metis_tac[] >>
      `active_inst fn inst sS` by
        (qpat_x_assum `ev_reachable orc s C p d fn inst sS` mp_tac >>
         rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
      qpat_x_assum `lowered_mem_fact eom C fn inst sS` mp_tac >>
      simp[lowered_mem_fact_def, lowered_mem_ok_def] >> strip_tac
      >- (simp[lowered_mem_fact_def, lowered_mem_ok_def] >> disj1_tac >>
          irule inv_forward_active >> metis_tac[])
      >- gvs[lowered_mem_fact_def, lowered_mem_ok_def] >>
      gvs[lowered_mem_fact_def, lowered_mem_ok_def]) >>
  drule inv_paired_history >> disch_then (qspec_then `C` mp_tac) >>
  simp[] >> strip_tac >>
  `inst_shape_ok inst` by (irule inv_target_active_shape >> metis_tac[]) >>
  `inst_mem_ranges inst t = []` by metis_tac[inv_memory_observation_covers_ranges] >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def]
QED

Theorem dft_ev_lowered_inv:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_run_state_ok s /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) ==>
  !p d fn inst t. ev_reachable orc s C' p d fn inst t ==>
    lowered_mem_fact eom C' fn inst t
Proof
  mp_tac (Q.INST [`P` |-> `\xs:call_request list. T`] dft_ev_lowered_inv_under_requests) >>
  simp[]
QED
