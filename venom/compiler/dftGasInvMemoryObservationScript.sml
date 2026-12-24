Theory dftGasInvMemoryObservation
Ancestors
  o2PassContract o2UnitShapeDefs
  dftPacketShapeFacts
  dftGasInvObservationOracle dftGasInvObservationSetup
  dftGasInvPairedHistory dftGasInvPairedPrefix dftGasInvExtraction
  dftGasInvCrossingProbe dftGasInvReachAvailability dftGasInvOracleFrame
  dftGasInvPrefixReach dftGasInvPrefixRun dftGasInvFlexibleTrace
  dftGasInvReachSlice
  dftGasOracleDefs dftRunRel dftScheduleOrder dftStructural dftDefs
  dftGasInvCreateCrossing dftGasInvInversion dftGasInvTraceOrder
  dftGasInvResidualTrace dftGasToListReachBoundary dftGasInvCallerExtract
  venomEffects passSharedDefs sorting pred_set
  o1PassContract unitShapeDefs venomExecSemantics venomExecProofs
  venomInst venomState venomWf contextCodegenRel list rich_list

Theorem inv_reachable_memory_observation_crossed_requests_at:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn bb bb' s0 pseudos srcpre srcpost scheduled targetpost.
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    MEM bb fn.fn_blocks /\
    bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
    bb'.bb_instructions = pseudos ++ (scheduled ++ inst::targetpost) /\
    EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
    EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
    EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
    dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
    s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
    t.vs_inst_idx = LENGTH pseudos + LENGTH scheduled /\
    inv_ev_ftrace orc p d C scheduled s0 t /\
    ((?sS. ev_reachable orc initial C p d fn inst sS /\
       sS.vs_current_bb = t.vs_current_bb /\
       (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
       sS.vs_initial_fmp = t.vs_initial_fmp /\
       (?extra.
         (t.vs_requests = sS.vs_requests ++ extra /\
          t.vs_outcomes = DROP (LENGTH extra) sS.vs_outcomes) \/
         (sS.vs_requests = t.vs_requests ++ extra /\
          sS.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes)) /\
       inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS) \/
     (?create sH n. ev_reachable orc initial C p d fn create sH /\
       sH.vs_current_bb = t.vs_current_bb /\
       get_instruction bb (SUC sH.vs_inst_idx + n) = SOME inst /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C create sH =
         Abort ExHalt_abort (halt_state (set_returndata [] sH)) /\
       !k. LENGTH t.vs_requests <= k /\ k < LENGTH sH.vs_requests ==>
         ?y sy u m.
           ev_reachable orc initial C p d fn y sy /\
           sy.vs_current_bb = t.vs_current_bb /\
           get_instruction bb (SUC sy.vs_inst_idx + m) = SOME inst /\
           MEM y.inst_opcode [CREATE; CREATE2] /\
           LENGTH sy.vs_requests = k /\ ev_step orc p d 0 C y sy = OK u /\
           k < LENGTH u.vs_requests))
Proof
  strip_tac >> drule inv_paired_history >>
  disch_then (qspecl_then [`shape`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all dftGasInvPairedPrefixTheory.inv_paired_prefix_cut >> strip_tac
  >- metis_tac[inv_memory_observation_nonpseudo] >>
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
  `MEM inst bb.bb_instructions` by metis_tac[inv_memory_observation_original] >>
  `MEM inst sourcebody` by
    (gvs[listTheory.EVERY_MEM] >> metis_tac[listTheory.MEM_APPEND, inv_memory_observation_nonpseudo]) >>
  `?srcpre srcpost. sourcebody = srcpre ++ inst::srcpost` by metis_tac[listTheory.MEM_SPLIT] >>
  `EVERY (inst_shape_ok_at shape) bb.bb_instructions` by
    (drule_all dft_packet_shape_member_block >> simp[]) >>
  `~s0.vs_call_ctx.cc_static` by
    (irule dftGasInvOracleFrameTheory.inv_ev_reachable_nonstatic >> goal_assum (drule_at Any) >>
     gvs[o1_run_state_ok_def]) >>
  `dft_remaining_inv fn bb sourcebody s0` by
    (`s0.vs_inst_idx = LENGTH (FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions)` by simp[] >>
     drule_all dftGasInvReachAvailabilityTheory.inv_ev_reachable_source_initialized >> simp[]) >>
  qpat_x_assum `sourcebody = srcpre ++ inst::srcpost` SUBST_ALL_TAC >>
  `t.vs_current_bb = s0.vs_current_bb` by
    metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_current_bb] >>
  `t.vs_inst_idx = LENGTH pseudos + LENGTH scheduled` by
    metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_idx] >>
  `bb.bb_label = s0.vs_current_bb` by metis_tac[venomExecPropsTheory.lookup_block_label] >>
  mp_tac (Q.INST [`ctx` |-> `C`, `name` |-> `s0.vs_current_bb`, `obs` |-> `inst`,
     `targetobs` |-> `inst`, `sT` |-> `t`] inv_lookup_scheduled_observation_oracle) >>
  (impl_tac >-
     (asm_simp_tac bool_ss [] >>
      rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
      asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND])) >>
  disch_then (qx_choose_then `originals` (CONJUNCTS_THEN2 assume_tac
    (DISJ_CASES_THEN2 (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
      (qx_choosel_then [`done`, `create`, `rest`, `sH`]
        (map_every assume_tac o CONJUNCTS)))))
  >- (qexistsl_tac [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
                    `scheduled`, `targetpost`] >>
      asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND] >>
      conj_tac >- metis_tac[] >> conj_tac >- fs[EVERY_APPEND] >>
      `sS.vs_current_bb = s0.vs_current_bb` by
        (drule_then assume_tac inv_ev_prefix_ftrace >>
         metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_current_bb]) >>
      `get_instruction bb sS.vs_inst_idx = SOME inst` by
        simp[get_instruction_def, EL_APPEND_EQN] >>
      `ev_reachable orc initial C p d fn inst sS` by
        (irule inv_ev_prefix_reachable >>
         qexistsl_tac [`bb`, `startinst`, `LENGTH srcpre`, `s0`] >> simp[]) >>
      disj1_tac >> qexists_tac `sS` >> asm_simp_tac bool_ss [] >>
      qpat_x_assum `(?extra. FILTER _ srcpre = [] /\ _) \/ _` strip_assume_tac >>
      qexists_tac `extra` >> asm_simp_tac bool_ss [])
  >> qexistsl_tac [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
                   `scheduled`, `targetpost`] >>
  asm_simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND] >>
  conj_tac >- metis_tac[] >> conj_tac >- fs[EVERY_APPEND] >> disj2_tac >>
  `sH.vs_current_bb = s0.vs_current_bb /\
   sH.vs_inst_idx = LENGTH pseudos + LENGTH done` by
    metis_tac[dftGasInvFlexibleTraceTheory.inv_ev_ftrace_current_bb,
              dftGasInvFlexibleTraceTheory.inv_ev_ftrace_idx] >>
  `get_instruction bb sH.vs_inst_idx = SOME create` by
    simp[get_instruction_def, EL_APPEND_EQN, APPEND_ASSOC] >>
  `inv_ev_prefix orc p d C bb (LENGTH done) s0 sH` by
    (irule (iffLR dftGasInvFlexibleTraceTheory.inv_ev_ftrace_slice) >>
     conj_tac >- (qexistsl_tac [`pseudos`, `create::(rest ++ inst::srcpost)`] >>
                  simp[APPEND_ASSOC]) >> simp[]) >>
  `ev_reachable orc initial C p d fn create sH` by
    (irule inv_ev_prefix_reachable >>
     qexistsl_tac [`bb`, `startinst`, `LENGTH done`, `s0`] >> simp[]) >>
  `LENGTH rest + SUC sH.vs_inst_idx = LENGTH pseudos + LENGTH srcpre` by
    (simp[] >> decide_tac) >>
  `get_instruction bb (LENGTH pseudos + LENGTH srcpre) = SOME inst` by
    (qpat_x_assum `srcpre = done ++ create::rest` kall_tac >>
     simp[get_instruction_def, EL_APPEND_EQN]) >>
  qexistsl_tac [`create`, `sH`, `LENGTH rest`] >>
  asm_simp_tac bool_ss [] >> conj_tac
  >- metis_tac[arithmeticTheory.ADD_COMM] >>
  conj_tac >- fs[MEM] >>
  qx_gen_tac `k` >> strip_tac >>
  qpat_assum `!k. LENGTH t.vs_requests <= k /\ k < LENGTH sH.vs_requests ==> _`
    (qspec_then `k` (drule_all_then
      (qx_choosel_then [`pre`, `y`, `tail`, `sy`, `u`]
        (map_every assume_tac o CONJUNCTS)))) >>
  `sy.vs_current_bb = s0.vs_current_bb /\
   sy.vs_inst_idx = LENGTH pseudos + LENGTH pre` by
    metis_tac[inv_ev_ftrace_current_bb, inv_ev_ftrace_idx] >>
  `bb.bb_instructions = pseudos ++ (pre ++ y::(tail ++ create::(rest ++ inst::srcpost)))` by
    simp[APPEND_ASSOC] >>
  `get_instruction bb sy.vs_inst_idx = SOME y` by
    (qpat_assum `bb.bb_instructions = _ ++ (_ ++ y::_)` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[get_instruction_def, EL_APPEND_EQN]) >>
  `inv_ev_prefix orc p d C bb (LENGTH pre) s0 sy` by
    (irule (iffLR inv_ev_ftrace_slice) >>
     conj_tac
     >- (qexistsl_tac [`pseudos`, `y::(tail ++ create::(rest ++ inst::srcpost))`] >>
         simp[APPEND_ASSOC]) >> simp[]) >>
  `ev_reachable orc initial C p d fn y sy` by
    (irule inv_ev_prefix_reachable >>
     qexistsl_tac [`bb`, `startinst`, `LENGTH pre`, `s0`] >> simp[]) >>
  `get_instruction bb (LENGTH tail + SUC (LENGTH rest) + SUC sy.vs_inst_idx) =
   SOME inst` by
    (`LENGTH tail + SUC (LENGTH rest) + SUC sy.vs_inst_idx =
      LENGTH pseudos + LENGTH srcpre` by (simp[] >> decide_tac) >>
     pop_assum (fn eq => PURE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`y`, `sy`, `u`, `LENGTH tail + SUC (LENGTH rest)`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[MEM]]
QED

Theorem inv_reachable_memory_observation_crossed_requests:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn bb bb' s0 pseudos srcpre srcpost scheduled targetpost.
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    MEM bb fn.fn_blocks /\
    bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
    bb'.bb_instructions = pseudos ++ (scheduled ++ inst::targetpost) /\
    EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
    EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
    EVERY inst_shape_ok bb.bb_instructions /\
    dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
    s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
    t.vs_inst_idx = LENGTH pseudos + LENGTH scheduled /\
    inv_ev_ftrace orc p d C scheduled s0 t /\
    ((?sS. ev_reachable orc initial C p d fn inst sS /\
       sS.vs_current_bb = t.vs_current_bb /\
       (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
       sS.vs_initial_fmp = t.vs_initial_fmp /\
       (?extra.
         (t.vs_requests = sS.vs_requests ++ extra /\
          t.vs_outcomes = DROP (LENGTH extra) sS.vs_outcomes) \/
         (sS.vs_requests = t.vs_requests ++ extra /\
          sS.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes)) /\
       inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS) \/
     (?create sH n. ev_reachable orc initial C p d fn create sH /\
       sH.vs_current_bb = t.vs_current_bb /\
       get_instruction bb (SUC sH.vs_inst_idx + n) = SOME inst /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C create sH =
         Abort ExHalt_abort (halt_state (set_returndata [] sH)) /\
       !k. LENGTH t.vs_requests <= k /\ k < LENGTH sH.vs_requests ==>
         ?y sy u m.
           ev_reachable orc initial C p d fn y sy /\
           sy.vs_current_bb = t.vs_current_bb /\
           get_instruction bb (SUC sy.vs_inst_idx + m) = SOME inst /\
           MEM y.inst_opcode [CREATE; CREATE2] /\
           LENGTH sy.vs_requests = k /\ ev_step orc p d 0 C y sy = OK u /\
           k < LENGTH u.vs_requests))
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_reachable_memory_observation_crossed_requests_at))
QED

Theorem inv_reachable_memory_observation_cut:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape_at shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn bb bb' s0 pseudos srcpre srcpost scheduled targetpost.
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    MEM bb fn.fn_blocks /\
    bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
    bb'.bb_instructions = pseudos ++ (scheduled ++ inst::targetpost) /\
    EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
    EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
    EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
    dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
    s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
    t.vs_inst_idx = LENGTH pseudos + LENGTH scheduled /\
    inv_ev_ftrace orc p d C scheduled s0 t /\
    ((?sS. ev_reachable orc initial C p d fn inst sS /\
       sS.vs_current_bb = t.vs_current_bb /\
       (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
       sS.vs_initial_fmp = t.vs_initial_fmp /\
       (?extra.
         (t.vs_requests = sS.vs_requests ++ extra /\
          t.vs_outcomes = DROP (LENGTH extra) sS.vs_outcomes) \/
         (sS.vs_requests = t.vs_requests ++ extra /\
          sS.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes)) /\
       inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS) \/
     (?create sH n. ev_reachable orc initial C p d fn create sH /\
       sH.vs_current_bb = t.vs_current_bb /\
       get_instruction bb (SUC sH.vs_inst_idx + n) = SOME inst /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C create sH =
         Abort ExHalt_abort (halt_state (set_returndata [] sH))))
Proof
  strip_tac >> drule_all inv_reachable_memory_observation_crossed_requests_at >>
  disch_then (qx_choosel_then [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
    `scheduled`, `targetpost`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
    `scheduled`, `targetpost`] >>
  asm_simp_tac bool_ss [] >> metis_tac[]
QED

Theorem inv_reachable_memory_observation_oracle:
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
          sS.vs_outcomes = DROP (LENGTH extra) t.vs_outcomes))) \/
     (?create sH n. ev_reachable orc initial C p d fn create sH /\
       sH.vs_current_bb = t.vs_current_bb /\
       get_instruction bb (SUC sH.vs_inst_idx + n) = SOME inst /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C create sH =
         Abort ExHalt_abort (halt_state (set_returndata [] sH))))
Proof
  strip_tac >> drule_all (REWRITE_RULE [o1_ctx_shape_at_o1, inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_reachable_memory_observation_cut)) >>
  disch_then (qx_choosel_then [`fn`, `bb`, `bb'`, `s0`, `pseudos`, `srcpre`, `srcpost`,
     `scheduled`, `targetpost`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`fn`, `bb`, `bb'`] >> asm_simp_tac bool_ss [] >>
  qpat_x_assum `(?sS. ev_reachable _ _ _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN2 (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
      (fn th => disj2_tac >> ACCEPT_TAC th)) >>
  disj1_tac >> qexists_tac `sS` >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inv_reachable_memory_observation:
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
       sS.vs_initial_fmp = t.vs_initial_fmp) \/
     (?create sH n. ev_reachable orc initial C p d fn create sH /\
       sH.vs_current_bb = t.vs_current_bb /\
       get_instruction bb (SUC sH.vs_inst_idx + n) = SOME inst /\
       MEM create.inst_opcode [CREATE; CREATE2] /\
       ev_step orc p d 0 C create sH =
         Abort ExHalt_abort (halt_state (set_returndata [] sH))))
Proof
  strip_tac >> drule_all inv_reachable_memory_observation_oracle >>
  disch_then (qx_choosel_then [`fn`, `bb`, `bb'`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`fn`, `bb`, `bb'`] >> asm_simp_tac bool_ss [] >>
  qpat_x_assum `(?sS. ev_reachable _ _ _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN2 (qx_choose_then `sS` (map_every assume_tac o CONJUNCTS))
      (fn th => disj2_tac >> ACCEPT_TAC th)) >>
  disj1_tac >> qexists_tac `sS` >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* A memory write or external call is ordered with either CREATE opcode. *)
Theorem inv_reachable_ordered_memory_observation:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode /\
  (is_ext_call_op inst.inst_opcode \/ Eff_MEMORY IN write_effects inst.inst_opcode) ==>
  ?fn sS s0 bb bb' pseudos srcpre srcpost consumed later.
    MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc initial C p d fn inst sS /\
    lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
    s0.vs_current_bb = t.vs_current_bb /\ s0.vs_inst_idx = LENGTH pseudos /\
    MEM bb fn.fn_blocks /\
    bb.bb_instructions = pseudos ++ (srcpre ++ inst::srcpost) /\
    EVERY inst_shape_ok bb.bb_instructions /\
    EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ inst::srcpost) /\
    MAP (\i. i.inst_id) bb'.bb_instructions =
      MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ inst::later) /\
    ALL_DISTINCT (srcpre ++ inst::srcpost) /\
    PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost) /\
    dft_remaining_inv fn bb (srcpre ++ inst::srcpost) s0 /\
    inv_ev_ftrace orc p d C consumed s0 t /\
    inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
    (!op. MEM op inst.inst_operands ==> eval_operand op sS = eval_operand op t) /\
    sS.vs_requests = t.vs_requests /\ sS.vs_outcomes = t.vs_outcomes
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[o1_run_state_ok_def] >> drule_all inv_observation_normalized_setup >>
  disch_then (qx_choosel_then [`fn`,`s0`,`start`,`bb`,`bb'`,`pseudos`,
    `srcpre`,`srcpost`,`consumed`,`later`] strip_assume_tac) >>
  `~s0.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
  drule_all inv_lookup_call_crossings >> strip_tac >>
  `!x. MEM x.inst_opcode [CREATE; CREATE2] ==> ~dft_gas_swap_pair inst x` by
    (gen_tac >> strip_tac >>
     Cases_on `is_ext_call_op inst.inst_opcode`
     >- (drule_all inv_create_external_effects >> strip_tac >>
         simp[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT] >>
         metis_tac[]) >>
     `Eff_MEMORY IN read_effects x.inst_opcode` by
       gvs[MEM, read_effects_def, all_effects_def] >>
     simp[dft_gas_swap_pair_def, effects_independent_def, IN_DISJOINT] >>
     metis_tac[]) >>
  `FILTER (\i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpre = [] /\
   FILTER (\i. MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]) srcpost = []` by
    (fs[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `ALL_DISTINCT (consumed ++ inst::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT consumed /\ ~MEM inst consumed` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (srcpre ++ inst::srcpost)) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all dftGasInvTraceOrderTheory.inv_lookup_missing_predecessors >>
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
  drule_all dftGasInvTraceOrderTheory.inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C srcpre s0 sS` >>
  `inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `inst::srcpost`, `ctx` |-> `C`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  `ev_reachable orc initial C p d fn inst sS` by
    (irule inv_ev_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`srcpre`, `bb`, `start`, `pseudos`, `srcpost`, `s0`] >>
     simp[]) >>
  drule_all inv_lookup_normalized_observation_success >> strip_tac >>
  `EVERY (\x. dft_gas_swap_pair x inst) (FILTER (\i. ~MEM i consumed) srcpre) /\
   EVERY (\x. dft_gas_swap_pair x inst) (FILTER (\i. MEM i consumed) srcpost)` by
    (fs[EVERY_MEM] >> metis_tac[dft_gas_swap_pair_sym]) >>
  `inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) srcpre) t u` by
    metis_tac[inv_ev_trace_ftrace] >>
  `u.vs_requests = t.vs_requests /\ u.vs_outcomes = t.vs_outcomes` by
    (irule inv_ev_crossed_trace_same_oracle >>
     qexistsl_tac [`C`, `d`, `inst`, `orc`, `p`, `FILTER (\i. ~MEM i consumed) srcpre`] >>
     fs[FILTER_FILTER, CONJ_COMM]) >>
  `u.vs_requests = sS.vs_requests /\ u.vs_outcomes = sS.vs_outcomes` by
    (irule inv_ev_crossed_trace_same_oracle >>
     qexistsl_tac [`C`, `d`, `inst`, `orc`, `p`, `FILTER (\i. MEM i consumed) srcpost`] >>
     fs[FILTER_FILTER, CONJ_COMM]) >>
  qexistsl_tac [`fn`,`sS`,`s0`,`bb`,`bb'`,`pseudos`,`srcpre`,`srcpost`,`consumed`,`later`] >>
  gvs[]
QED
