(*
 * ConcretizeMemLoc's stage contract, row 3's run-time pointer conjunct
 * with DALLOCA: every access of the output reached before a decode stop
 * is at a stop, or in a site of its provenance, or below the layout end,
 * and its taint use is allowed.
 *
 * TOP-LEVEL:
 *   concretize_stage_frame_ptr_ok
 *)
Theory concretizeStageFramePtr
Ancestors
  ptrSafeRun[qualified]
  concretizePtrForwardingTaintHistory
  concretizePtrDallocaFrameEndpoint concretizePtrChronologicalHistory
  concretizePtrStructuralTrace concretizePtrHistoryObservation
  concretizePtrOwnerPath
  concretizePtrDallocaRuntimeHistory concretizePtrDallocaGhostHistory
  concretizeStageStatic concretizePtrDallocaHistoricalPersistent
  concretizePtrDallocaHistoricalMemory concretizePtrDallocaHistoricalRead
  concretizePtrDallocaMemorySteps concretizePtrDallocaStageCoverage
  o1PassContract ptrDiscipline unitMemInv stackPlanGen concretizeMemLocDefs
  venomPassDispatcher cfgWf
  concretizePtrStagePairedBridge concretizePtrHistoryCoverage
  concretizePtrUniversalExtension concretizePtrCoverageStaticMem
  concretizePtrFrameRetpcShape
  concretizeAllocationFree ptrStaticDiscipline pointerConfinedDefs
  pointerConfinedProps pointerClosure lowerDloadPtrClosure passSharedDefs
  concretizeStepContract concretizeStepShape concretizePtrPairedFields
  lowerDloadPtrForward memSafeRun venomWf venomExecProofs
  frameAllocationOwnership contextCodegenRel codegenRel
  passSharedProps passTransform venomInst list pred_set arithmetic words

(* Safe coverage supplies paired endpoints; the exceptional forwarding
   interval uses the actual opener and ASSIGN chronology. *)
Theorem concretize_stage_frame_ptr_ok_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> !eom. max_live_eom C' = SOME eom ==> eom <= w2n vs.vs_initial_fmp) /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 ==>
  !stk PG G tn fn inst s.
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C' stk PG G tn fn inst s ==>
    ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp)` by metis_tac[] >>
  `EVERY wf_function C'.ctx_functions /\
   EVERY (\fn. EVERY inst_wf (fn_insts fn)) C'.ctx_functions` by
    (mp_tac ptr_stage_paired_bridge_static >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qx_choose_then `shape_R`
       (qx_choose_then `shape_lp`
         (qx_choose_then `shape_positions` strip_assume_tac))) >>
     `!k. k < LENGTH C'.ctx_functions ==>
       o1_fn_shape C (EL k C'.ctx_functions)` by
       (qx_gen_tac `k` >> disch_tac >>
        `k < LENGTH C.ctx_functions` by fs[LIST_REL_EL_EQN] >>
        `ptr_paired_code shape_R shape_lp shape_positions
          (EL k C.ctx_functions) (EL k C'.ctx_functions)` by
          fs[LIST_REL_EL_EQN] >>
        `o1_fn_shape C (EL k C.ctx_functions)` by
          fs[o1_ctx_shape_def, EVERY_EL] >>
        `o1_fn_shape C (concretize_function_with_positions
           (shape_lp (EL k C.ctx_functions)) (EL k C.ctx_functions))` by
          simp[concretize_positions_o1_fn_shape] >>
        `o1_fn_shape C (EL k C'.ctx_functions) =
          o1_fn_shape C (concretize_function_with_positions
            (shape_lp (EL k C.ctx_functions)) (EL k C.ctx_functions))` by
          (irule concretize_blocks_o1_shape >>
           fs[ptr_paired_code_def, concretize_function_with_positions_def] >>
           metis_tac[]) >> simp[]) >>
     fs[EVERY_EL, o1_fn_shape_def, fn_inst_wf_def, fn_insts_def,
        fn_insts_blocks_MEM, EVERY_MEM] >>
     metis_tac[MEM_EL, fn_insts_blocks_MEM]) >>
  mp_tac ptr_dalloca_stage_frame_coverage_safe_static >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qpat_assum `?names. callee_first names C.ctx_functions` strip_assume_tac >>
  `!n. max_live_eom C' = SOME n ==> n < 2 ** 254` by fs[] >>
  `!stk PG G tn fn inst s.
    frame_reachable vs C' stk PG G tn fn inst s /\
    inst.inst_opcode = RETURNDATACOPY ==>
    !op. MEM op inst.inst_operands ==> op_taint tn op = {}` by
    (rpt gen_tac >> strip_tac >>
     `frame_reachable_while (\G tn f inst s. ~decode_stop G tn f s)
        vs C' stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
       (drule (REWRITE_RULE [GSYM AND_IMP_INTRO]
          decodeStopReachTheory.frame_reachable_while_not_decode_stop) >>
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ ==> _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
     >- (`~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
           (strip_tac >>
            drule_all concretizeDecodeCutStopTheory.ptr_paired_prefix_decode_stop_relocated >>
            fs[ptr_observe_def]) >>
         `access_ok eom G fn inst s /\ taint_ok fn tn inst s` by
           (mp_tac (Q.INST [`at` |-> `ptr_observe stk PG G tn fn inst s`]
             ptr_dalloca_paired_frame_ptr_static) >>
            (impl_tac >- (simp[ptr_observe_def] >>
              rpt conj_tac >> first_assum ACCEPT_TAC)) >>
            simp[ptr_observe_def]) >>
         qpat_assum `taint_ok fn tn inst s`
           (mp_tac o CONJUNCT1 o REWRITE_RULE[taint_ok_def]) >>
         qpat_assum `inst.inst_opcode = RETURNDATACOPY` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
         qpat_x_assum `!operand. _` (qspec_then `op` mp_tac) >>
         qpat_x_assum `inst.inst_opcode = RETURNDATACOPY` SUBST1_TAC >> simp[]) >>
     `active_inst fn inst s` by
       (drule ptr_owner_frame_active >> simp[]) >>
     `ALL_DISTINCT (fn_labels fn)` by
       (drule ptrSafeRunTheory.frame_reachable_functions_member >>
        fs[EVERY_MEM, wf_function_def]) >>
     `get_instruction bb s.vs_inst_idx = SOME inst` by
       (qpat_assum `active_inst fn inst s`
          (qx_choose_then `active_bb` strip_assume_tac o
            REWRITE_RULE[active_inst_def]) >>
        `lookup_block s.vs_current_bb fn.fn_blocks = SOME active_bb` by
          (irule MEM_lookup_block >> fs[fn_labels_def]) >>
        gvs[get_instruction_def]) >>
     `i <= s.vs_inst_idx` by decide_tac >>
     drule_all revert_forward_pair_interval_opcode >> strip_tac >> gvs[]) >>
  rpt gen_tac >> disch_tac >>
  Cases_on `decode_stop G tn fn s` >- simp[] >>
  simp[ptr_state_ok_def] >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  qpat_assum `!stk PG G tn fn inst s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ ==> _`
    (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
  >- (`~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
           (strip_tac >>
            drule_all concretizeDecodeCutStopTheory.ptr_paired_prefix_decode_stop_relocated >>
            fs[ptr_observe_def]) >>
      mp_tac (Q.INST [`at` |-> `ptr_observe stk PG G tn fn inst s`]
        ptr_dalloca_paired_frame_ptr_static) >>
      (impl_tac >- (simp[ptr_observe_def] >>
        rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      simp[ptr_observe_def]) >>
  `active_inst fn inst s` by
    (drule ptr_owner_frame_active >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule ptrSafeRunTheory.frame_reachable_functions_member >>
     fs[EVERY_MEM, wf_function_def]) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (qpat_assum `active_inst fn inst s`
       (qx_choose_then `active_bb` strip_assume_tac o
         REWRITE_RULE[active_inst_def]) >>
     `lookup_block s.vs_current_bb fn.fn_blocks = SOME active_bb` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >> gvs[]
  >- simp[access_ok_def, taint_ok_def, source_memory_read_ranges_def,
          source_memory_write_ranges_def] >>
  `in_revert_forward fn s` by
    (simp[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  drule ptr_reachable_has_chrono_history >> strip_tac >>
  suspend "closing_revert"
QED

Resume concretize_stage_frame_ptr_ok_static[closing_revert]:
  markerLib.RESUME_TAC >> rpt disch_tac >>
  `!b op. MEM b h /\ b.po_inst.inst_opcode = RETURNDATACOPY /\
    MEM op b.po_inst.inst_operands ==> op_taint b.po_taint op = {}` by
    (rpt gen_tac >> strip_tac >>
     `frame_reachable vs C' b.po_stack b.po_params b.po_prov b.po_taint
       b.po_fn b.po_inst b.po_state` by
       (drule ptr_chrono_history_reachable >>
        fs[EVERY_MEM, ptr_observation_reachable_def]) >>
     qpat_assum `!stk PG G tn fn inst s.
       frame_reachable vs C' stk PG G tn fn inst s /\
       inst.inst_opcode = RETURNDATACOPY ==> _`
       (qspecl_then [`b.po_stack`,`b.po_params`,`b.po_prov`,`b.po_taint`,
         `b.po_fn`,`b.po_inst`,`b.po_state`] mp_tac) >>
     simp[]) >>
  `!op. MEM op inst.inst_operands ==> op_taint tn op = {}` by
    (mp_tac (Q.INST [`C` |-> `C'`, `j` |-> `s.vs_inst_idx`,
      `a` |-> `ptr_observe stk PG G tn fn inst s`]
      concretizePtrForwardingTaintHistoryTheory.ptr_chrono_forward_revert_operands_clean) >>
     (impl_tac >- (simp[ptr_observe_def] >>
       rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     simp[ptr_observe_def]) >>
  `DISJOINT (range_bytes (source_memory_read_ranges inst s)) tn.t_mem` by
    (mp_tac (Q.INST [`C` |-> `C'`, `j` |-> `s.vs_inst_idx`,
      `a` |-> `ptr_observe stk PG G tn fn inst s`]
      concretizePtrForwardingTaintHistoryTheory.ptr_chrono_forward_revert_range_clean) >>
     (impl_tac >- (simp[ptr_observe_def] >>
       rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     simp[ptr_observe_def]) >>
  simp[access_ok_def, taint_ok_def] >>
  conj_tac
  >- (qpat_assum `!op. MEM op inst.inst_operands ==> _`
        (fn clean => POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[clean])) >>
  qpat_x_assum `DISJOINT _ _`
    (fn clean => POP_ASSUM_LIST (K ALL_TAC) >> mp_tac clean) >>
  simp[DISJOINT_ALT, range_bytes_def] >> metis_tac[ADD_COMM]
QED

Finalise concretize_stage_frame_ptr_ok_static

Theorem concretize_stage_frame_block_access:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
                     code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\ ctx_inst_ids_distinct C /\
  (?names. callee_first names C.ctx_functions) /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> !eom. max_live_eom C' = SOME eom ==> eom <= w2n vs.vs_initial_fmp) /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 /\
  C'.ctx_entry = SOME entry /\ lookup_function entry C'.ctx_functions = SOME output /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C' stk PG G tn fn inst s /\
  FLOOKUP output.fn_bb_eom
    (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) = SOME bound ==>
  decode_stop G tn fn s \/ access_ok bound G fn inst s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp)` by metis_tac[] >>
  mp_tac ptr_dalloca_stage_frame_coverage_safe_static >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qpat_assum `?names. callee_first names C.ctx_functions` strip_assume_tac >>
  `!n. max_live_eom C' = SOME n ==> n < 2 ** 254` by fs[] >>
  Cases_on `decode_stop G tn fn s` >- simp[] >>
  simp[] >>
  drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
  qpat_assum `!stk PG G tn fn inst s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ ==> _`
    (drule_then strip_assume_tac)
  >- (`~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
           (strip_tac >>
            drule_all concretizeDecodeCutStopTheory.ptr_paired_prefix_decode_stop_relocated >>
            fs[ptr_observe_def]) >>
      mp_tac (Q.INST [`at` |-> `ptr_observe stk PG G tn fn inst s`]
        ptr_dalloca_paired_frame_block_static) >>
      (impl_tac >- (simp[ptr_observe_def] >>
        rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (qspecl_then [`entry`, `output`, `bound`] mp_tac o cj 3) >>
      Cases_on `stk` >> fs[ptr_owner_view_def, ptr_observe_def, LAST_EL]) >>
  `active_inst fn inst s` by (drule ptr_owner_frame_active >> simp[]) >>
  `EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions` by
    (mp_tac ptr_stage_paired_bridge_static >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule ptrSafeRunTheory.frame_reachable_functions_member >> fs[EVERY_MEM] >> metis_tac[]) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (irule frameJointRevertTheory.forwarding_active_lookup >>
     qexists_tac `fn` >> simp[]) >>
  `i <= s.vs_inst_idx` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac >> gvs[]
  >- simp[access_ok_def, source_memory_read_ranges_def, source_memory_write_ranges_def] >>
  `in_revert_forward fn s` by
    (simp[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  gvs[access_ok_def]
QED

Theorem concretize_stage_frame_ptr_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline lo C vs /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> !eom. max_live_eom C' = SOME eom ==> eom <= w2n vs.vs_initial_fmp) /\
  max_live_eom C' = SOME eom /\ eom < 2 ** 254 ==>
  !stk PG G tn fn inst s.
    frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C' stk PG G tn fn inst s ==>
    ptr_state_ok eom G tn fn inst s \/ decode_stop G tn fn s
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL concretize_stage_frame_ptr_ok_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
