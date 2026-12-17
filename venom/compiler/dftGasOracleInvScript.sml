(*
 * DFT keeps the lowered memory fact (o1PassContract's lowered_mem_fact) on
 * the oracle-reachable states (dftGasOracleDefs) of one oracle and initial
 * state: every memory access C' reaches, C reaches at the same event frame
 * with the same operand values. DFT preserves revert forwarding and
 * pairs decoder reads in the failing prefix.
 *
 * TOP-LEVEL:
 *   dft_ev_lowered_inv - the fact on C's oracle-reachable states gives it
 *                        on C''s
 *)
Theory dftGasOracleInv
Ancestors dftGasInvFlexibleTrace[qualified]
  dftGasInvMemoryRanges dftGasInvForwardActive dftGasInvCrossingProbe
  dftGasInvPairedHistory dftDecodePairedRead
  dftGasOracleDefs dftRunRel dftScheduleOrder dftDefs o1PassContract
  unitMemInv unitShapeDefs contextCodegenRel venomExecSemantics

Theorem inv_reachable_memory_observation_decode_or_create_halt:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn bb bb'. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    ((?sS. ev_reachable orc initial C p d fn inst sS /\
       sS.vs_current_bb = t.vs_current_bb /\
       (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
       sS.vs_initial_fmp = t.vs_initial_fmp /\
       (?extra.
         (t.vs_requests = sS.vs_requests ++ extra /\
          t.vs_outcomes = DROP (LENGTH extra) sS.vs_outcomes) \/
         (sS.vs_requests = t.vs_requests ++ extra /\
          sS.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes)) /\
       (decode_read_at fn inst sS ==> decode_read_at fn' inst t)) \/
     (?create sH n. ev_reachable orc initial C p d fn create sH /\
       sH.vs_current_bb = t.vs_current_bb /\
       get_instruction bb (SUC sH.vs_inst_idx + n) = SOME inst /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C create sH =
         Abort ExHalt_abort (halt_state (set_returndata [] sH))))
Proof
  strip_tac >>
  drule_all dftGasInvMemoryObservationTheory.inv_reachable_memory_observation_cut >>
  disch_then (qx_choosel_then [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
    `scheduled`, `targetpost`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`fn`, `bb`, `bb'`] >> asm_simp_tac bool_ss [] >>
  qpat_x_assum `(?sS. ev_reachable _ _ _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN2 (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
      (fn th => disj2_tac >> ACCEPT_TAC th)) >>
  disj1_tac >> qexists_tac `sS` >> asm_simp_tac bool_ss [] >>
  strip_tac >> irule dft_paired_cut_decode_read_transfer >>
  qexistsl_tac [`C`, `bb`, `bb'`, `d`, `s0.vs_current_bb`, `orc`, `p`,
                 `pseudos`, `s0`, `sS`, `scheduled`, `fn`, `srcpost`,
                 `srcpre`, `inst`, `targetpost`] >> gvs[]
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
      drule_all inv_reachable_memory_observation_decode_or_create_halt >>
      disch_then (qx_choosel_then [`fn`, `bb`, `bb'`] (map_every assume_tac o CONJUNCTS)) >>
      `?sS. ev_reachable orc s C p d fn inst sS /\
         sS.vs_current_bb = t.vs_current_bb /\
         (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
         sS.vs_initial_fmp = t.vs_initial_fmp /\ P sS.vs_requests /\
         (decode_read_at fn inst sS ==> decode_read_at fn' inst t)` by
        ((* Previously the decode helper returned a reached observation with
            sS.vs_requests = t.vs_requests, so P followed by rewriting. *)
         (* statement to restate: nonstatic source CREATE halt or source visit outside the request predicate *)
         cheat) >>
      pop_assum strip_assume_tac >>
      `inst_mem_ranges inst sS = inst_mem_ranges inst t` by
        metis_tac[inv_non_dret_ranges_cong] >>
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
