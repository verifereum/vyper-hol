(*
 * ConcretizeMemLoc's stage contract, row 3's taint containment with
 * DALLOCA: the output's taint at call requests and halts stays within
 * the dead bytes, as the input's does.
 *
 * TOP-LEVEL:
 *   concretize_stage_taint_within
 *)
Theory concretizeStageTaint
Ancestors
  ptrSafeRun[qualified]
  decodeStopReach[qualified]
  concretizeStageStatic
  o1PassContract ptrDiscipline unitMemInv stackPlanGen concretizeMemLocDefs
  venomPassDispatcher cfgWf
  concretizePtrStagePairedBridge concretizePtrHistoryCoverage concretizeDecodeCutStop
  concretizePtrUniversalExtension concretizePtrCoverageStaticMem
  concretizePtrFrameRetpcShape
  concretizePtrDallocaNoEom concretizePtrDallocaPairedObservation
  concretizePtrChronologicalHistory lowerDloadRevertSuffix
  lowerDloadPtrRawReachable frameAllocationOwnership
  venomExecSemantics venomState contextCodegenRel unitTransformDefs
  concretizeAllocationFree ptrStaticDiscipline pointerConfinedDefs
  pointerConfinedProps pointerClosure lowerDloadPtrClosure passSharedDefs
  passSharedProps passTransform venomInst list pred_set

Theorem concretize_stage_taint_source_not_stop[local]:
  frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
  inst = concretize_inst_with_positions p a.po_inst /\
  ~(pure_decode_opcode inst.inst_opcode \/
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state
Proof
  strip_tac >> strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (drule decodeStopReachTheory.frame_reachable_while_unrestricted >>
     disch_then (mp_tac o MATCH_MP concretizePtrOwnerPathTheory.ptr_owner_frame_active) >>
     simp[]) >>
  mp_tac (Q.INST [`G` |-> `a.po_prov`, `tn` |-> `a.po_taint`,
    `fn` |-> `a.po_fn`, `inst` |-> `a.po_inst`, `s` |-> `a.po_state`]
    decodeStopReachTheory.decode_frame_window) >>
  impl_tac >- simp[] >> strip_tac >>
  `a.po_inst.inst_opcode <> ALLOCA` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  gvs[concretizeStepStructureTheory.concretize_positions_unchanged]
QED

(* Coverage and both consumers retain one choice of the stage bridge. *)
Theorem concretize_stage_taint_within_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  dead_wf D /\ taint_within F D C vs /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> !eom. max_live_eom C' = SOME eom ==> eom <= w2n vs.vs_initial_fmp) /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) ==>
  taint_within F D C' vs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `?names. callee_first names C.ctx_functions`
    (qx_choose_then `names` assume_tac) >>
  Cases_on `max_live_eom C'`
  >- (irule ptr_dalloca_no_eom_taint_within_static >> simp[] >> metis_tac[]) >>
  rename1 `max_live_eom C' = SOME eom` >>
  `(ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp)` by simp[] >>
  drule ptr_stage_paired_bridge_static >>
  disch_then (qspecl_then [`vs`,`lo`,`eom`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  `C.ctx_entry = C'.ctx_entry` by fs[ctx_pass_stage_def] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!ht at. ptr_chrono_history vs C' ht at ==>
    (?h a done tokens registry births PT TG saved entries H calls ws.
      ptr_paired_prefix R lp positions lo vs C C'
        h a ht at done tokens registry births PT TG saved entries H calls ws /\
      EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
      EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                             (EL n h).po_fn (EL n h).po_state) done /\
      frame_reachable_while F (\G tn f inst s. ~decode_stop G tn f s)
        vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
      a.po_state.vs_inst_idx = at.po_state.vs_inst_idx /\
      at.po_inst = concretize_inst_with_positions (lp a.po_fn) a.po_inst) \/
    (?bb i j. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
      revert_forward_pair bb i j /\ i < at.po_state.vs_inst_idx /\
      at.po_state.vs_inst_idx <= j) \/
    (?bb. lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bb /\
      pure_decode_run (DROP at.po_state.vs_inst_idx bb.bb_instructions) at.po_state /\
      EXISTS (\x. decode_stop x.po_prov x.po_taint x.po_fn x.po_state) (FRONT ht))` by
    (rpt gen_tac >> disch_tac >> irule ptr_paired_history_coverage_safe >>
     rpt conj_tac
     >~ [`ptr_chrono_step`]
     >- (rpt strip_tac >> drule_all ptr_paired_universal_extension_static >> simp[])
     >~ [`decode_stop _ _ _ _`]
     >- (rpt strip_tac >>
         `!n. max_live_eom C' = SOME n ==> n < 2 ** 254` by fs[] >>
         drule_all ptr_paired_prefix_decode_stop_relocated >> simp[]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  rewrite_tac[taint_within_def] >> conj_tac
  >- (map_every qx_gen_tac [`stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`,`fuel`,`post`] >>
      strip_tac >>
      `MEM fn C'.ctx_functions` by
        (drule ptrSafeRunTheory.frame_reachable_functions_member >> simp[]) >>
      `ALL_DISTINCT (fn_labels fn)` by
        (qpat_assum `EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions`
           (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
      `MEM inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
        (drule_all lowerDloadRequestObservationTheory.ld_request_growth_external >> simp[]) >>
      drule ptr_reachable_has_chrono_history >>
      disch_then (qx_choose_then `ht` assume_tac) >>
      qpat_assum `!ht at. ptr_chrono_history _ _ _ _ ==> _`
        (drule_then strip_assume_tac)
      >- (`~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
            (mp_tac (Q.INST [`a` |-> `a`, `inst` |-> `(ptr_observe stk PG G tn fn inst s).po_inst`,
               `p` |-> `lp a.po_fn`, `vs` |-> `vs`, `C` |-> `C`]
               (SPEC_ALL concretize_stage_taint_source_not_stop)) >>
             impl_tac >- gvs[ptr_observe_def, decodeAbortDefsTheory.pure_decode_opcode_def,
                             decodeAbortDefsTheory.operand_only_opcode_def] >>
             simp[]) >>
          `a.po_inst.inst_opcode <> NOP` by
            (strip_tac >>
             fs[ptr_observe_def, concretizeStepStructureTheory.concretize_positions_unchanged]) >>
          mp_tac (Q.INST [`at` |-> `ptr_observe stk PG G tn fn inst s`]
            ptr_dalloca_paired_observation_taint_static) >>
          (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
          disch_then (mp_tac o CONJUNCT1) >>
          disch_then (qspecl_then [`fuel`,`post`] mp_tac) >>
          simp[NoAsms, ptr_observe_def] >>
          (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
          disch_then ACCEPT_TAC)
      >- (fs[ptr_observe_def] >>
          drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
          mp_tac (Q.INST [`ctx` |-> `C'`, `t` |-> `post`] ld_revert_pair_suffix_step) >>
          (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
          simp[next_inst_def] >> strip_tac >> fs[]) >>
      fs[ptr_observe_def] >>
      drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
      drule_all decodeStopReachTheory.decode_suffix_pure_head >>
      gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  map_every qx_gen_tac [`th`,`tt`,`Rt`] >> rewrite_tac[final_taint_def] >>
  disch_then (qx_choose_then `stk` (qx_choose_then `PG` (qx_choose_then `G`
    (qx_choose_then `tn` (qx_choose_then `fn` (qx_choose_then `inst`
      (qx_choose_then `s` (qx_choose_then `fuel` strip_assume_tac)))))))) >>
  qpat_x_assum `tt = step_taint inst s th tn` SUBST_ALL_TAC >>
  qpat_x_assum `Rt = ret_taint tn inst s` SUBST_ALL_TAC >>
  `MEM fn C'.ctx_functions` by
    (drule ptrSafeRunTheory.frame_reachable_functions_member >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (qpat_assum `EVERY (\g. ALL_DISTINCT (fn_labels g)) C'.ctx_functions`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `~(pure_decode_opcode inst.inst_opcode \/
      MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
    (drule opcodeClassTheory.step_inst_halt_opcodes >>
     strip_tac >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def]) >>
  drule ptr_reachable_has_chrono_history >>
  disch_then (qx_choose_then `ht` assume_tac) >>
  qpat_assum `!ht at. ptr_chrono_history _ _ _ _ ==> _`
    (drule_then strip_assume_tac)
  >- (`~decode_stop a.po_prov a.po_taint a.po_fn a.po_state` by
        (mp_tac (Q.INST [`a` |-> `a`, `inst` |-> `(ptr_observe stk PG G tn fn inst s).po_inst`,
           `p` |-> `lp a.po_fn`, `vs` |-> `vs`, `C` |-> `C`]
           (SPEC_ALL concretize_stage_taint_source_not_stop)) >>
         impl_tac >- fs[ptr_observe_def] >>
         simp[]) >>
      `a.po_inst.inst_opcode <> NOP` by
        (strip_tac >>
         fs[ptr_observe_def, concretizeStepStructureTheory.concretize_positions_unchanged]) >>
      mp_tac (Q.INST [`at` |-> `ptr_observe stk PG G tn fn inst s`]
        ptr_dalloca_paired_observation_taint_static) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (mp_tac o CONJUNCT2) >>
      disch_then (qspecl_then [`fuel`,`th`] mp_tac) >>
      simp[NoAsms, ptr_observe_def] >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then ACCEPT_TAC)
  >- (fs[ptr_observe_def] >>
      drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
      mp_tac (Q.INST [`ctx` |-> `C'`, `t` |-> `th`] ld_revert_pair_suffix_step) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  fs[ptr_observe_def] >>
  drule_all active_inst_block_lookup >> strip_tac >> gvs[] >>
  drule_all decodeStopReachTheory.decode_suffix_pure_head >> strip_tac >>
  gvs[]
QED

Theorem concretize_stage_taint_within:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  dead_wf D /\ taint_within F D C vs /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> !eom. max_live_eom C' = SOME eom ==> eom <= w2n vs.vs_initial_fmp) /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) ==>
  taint_within F D C' vs
Proof
  rpt gen_tac >> mp_tac (SPEC_ALL concretize_stage_taint_within_static) >>
  pure_rewrite_tac[o1PassContractTheory.o1_run_state_ok_def] >>
  tautLib.TAUT_TAC
QED
