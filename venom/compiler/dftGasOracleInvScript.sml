(*
 * For one oracle and initial state, each reachable scheduled memory
 * observation has either a source observation at
 * the same event frame with the same operand values, including paired decoder
 * reads, or an earlier source CREATE/CREATE2 that halts exceptionally in
 * the same block.
 *)
Theory dftGasOracleInv
Ancestors o2PassContract o2UnitShapeDefs dftGasInvFlexibleTrace[qualified]
  dftGasInvMemoryRanges dftGasInvForwardActive dftGasInvCrossingProbe
  dftGasInvPairedHistory dftDecodePairedRead
  dftGasOracleDefs dftRunRel dftScheduleOrder dftDefs o1PassContract
  unitMemInv unitShapeDefs contextCodegenRel venomExecSemantics

Theorem inv_reachable_memory_observation_decode_or_create_halt_at:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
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
  strip_tac >> irule dft_paired_cut_decode_read_transfer_at >>
  qexistsl_tac [`C`, `bb`, `bb'`, `d`, `s0.vs_current_bb`, `orc`, `p`,
                 `pseudos`, `s0`, `sS`, `scheduled`, `fn`, `shape`, `srcpost`,
                 `srcpre`, `inst`, `targetpost`] >> gvs[]
QED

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
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_reachable_memory_observation_decode_or_create_halt_at))
QED
