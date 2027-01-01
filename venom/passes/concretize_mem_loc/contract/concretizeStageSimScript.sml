(*
 * ConcretizeMemLoc's stage contract, the semantic half: every
 * terminating run of C (every function before the pass) is matched by
 * C' (every function after it, each computed on a unit whose callees are
 * in their final form, o1_walk_view), up to the dead bytes D.
 *
 * TOP-LEVEL:
 *   concretize_stage_sim
 *)
Theory concretizeStageSim
Ancestors
  o2ConcretizeSharedPilotScratch[qualified]
  o1PassContract ptrDiscipline unitMemInv concretizeMemLocDefs
  venomPassDispatcher cfgWf concretizeLayoutStageSimulation

(* Why it holds (intuition, not a prescribed proof).

   The pass rewrites `p = ALLOCA sz` to `p = ASSIGN pos`, where pos comes
   from a static layout of the whole call tree: callee allocations are
   imported from the callees' fn_mems_used, and allocations whose
   memory-liveness sets (liveat ∩ used, from the base-pointer and
   MemLiveness analyses) don't intersect may share space.  INVOKE counts
   the callee's fn_mems_used and the base allocations of its operands as
   live at the call.

   Relate a source state (with the frame_reachable ghosts) to a target
   state at the same function, block and index: a variable whose
   provenance is the site of ALLOCA a differs by the relocation (static
   position of a minus its runtime base), every other variable is equal;
   for every site live in some frame of the stack, its bytes agree at the
   relocated address; every other field is equal except vs_memory,
   vs_allocas and vs_alloca_next.  access_ok keeps every access inside
   its operand's site, reading only written bytes; MemLiveness soundness
   keeps a live site's bytes from being clobbered through a site sharing
   its space.  Observable state holds no memory, and external-call and
   RETURN data is read inside sites; unwritten bytes are tainted, and
   taint_within D C vs places them in D. *)
Theorem concretize_stage_sim:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  dead_wf D /\ taint_within F D C vs /\ EVERY ssa_form C.ctx_functions /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions ==>
  ctx_sim D C C' vs vs
Proof
  simp[ctx_sim_def] >> rpt strip_tac >>
  irule layout_stage_terminating_context >> simp[] >> metis_tac[]
QED

(* Gas sufficiency S6b fuel leaf: ConcretizeMemLoc keeps the fuel.
   The pass only rewrites ALLOCA (to ASSIGN of its position, or NOP) and
   drops NOPs inside each block; blocks, labels, terminators and INVOKEs
   are unchanged, and no block becomes empty.  So the output runs on the
   input's fuel. The shared selected fuel driver carries both the actual
   matching result and GAS-event agreement through the same execution. *)
Theorem concretize_stage_sim_fuel_headroom_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  dead_wf D /\ taint_within F D C vs /\ EVERY ssa_form C.ctx_functions /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions ==>
  ctx_sim_fuel I D C C' vs vs
Proof
  simp[ctx_sim_fuel_def] >> rpt strip_tac >>
  imp_res_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  `EVERY wf_function C.ctx_functions` by
    (simp[listTheory.EVERY_MEM] >> metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_wf,
                                o2PassContractTheory.o1_ctx_shape_at_o1]) >>
  `alloca_frontier_upto (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[o1SafeUptoTheory.mem_inv_raw_alloca_frontier_upto] >>
  `ptr_discipline_upto F lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[o1SafeUptoTheory.ptr_discipline_upto_whole] >>
  imp_res_tac o1SafeUptoOfTheory.ptr_discipline_upto_implies_of >>
  imp_res_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] o1SafeUptoOfTheory.ptr_discipline_upto_of_mono)
    (Q.GENL [`P`,`fn`] concretizePtrRowTheory.fn_ptr_ok_concretize_ptr_ok)) >>
  `taint_within_upto F D (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[o1SafeUptoTheory.taint_within_upto_whole] >>
  `concretize_view_mems_kept (o1_walk_view rpolicy 2) C'` by
    simp[concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept] >>
  `ends_before (SUC (LENGTH vs.vs_gas_readings)) vs (run_context fuel C vs)` by
    (Cases_on `run_context fuel C vs` >> fs[concretizeLayoutCutSafeTheory.ends_before_def, passSimulationDefsTheory.terminates_def]) >>
  irule layout_stage_terminating_context_fuel_headroom_static >> simp[] >> metis_tac[]
QED


Theorem concretize_stage_revert_payload:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\
  (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
   code_layout_valid vs) /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\
  fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  dead_wf D /\ taint_within F D C vs /\ EVERY ssa_form C.ctx_functions /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  (ctx_has_dalloca C ==>
     ?eom. max_live_eom C' = SOME eom /\ eom <= w2n vs.vs_initial_fmp) /\
  ctx_inst_ids_distinct C /\ (?names. callee_first names C.ctx_functions) /\
  EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  run_context fuel C vs = Abort Revert_abort post ==>
  ?tpost. run_context fuel C' vs = Abort Revert_abort tpost /\
    dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs) /\
    tpost.vs_returndata = post.vs_returndata
Proof
  strip_tac >>
  imp_res_tac o2ConcretizeSharedPilotScratchTheory.o1_ctx_shape_implies_o2 >>
  `EVERY wf_function C.ctx_functions` by
    (simp[listTheory.EVERY_MEM] >> metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_wf,
                                o2PassContractTheory.o1_ctx_shape_at_o1]) >>
  `alloca_frontier_upto (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[o1SafeUptoTheory.mem_inv_raw_alloca_frontier_upto] >>
  `ptr_discipline_upto F lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[o1SafeUptoTheory.ptr_discipline_upto_whole] >>
  imp_res_tac o1SafeUptoOfTheory.ptr_discipline_upto_implies_of >>
  imp_res_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] o1SafeUptoOfTheory.ptr_discipline_upto_of_mono)
    (Q.GENL [`P`,`fn`] concretizePtrRowTheory.fn_ptr_ok_concretize_ptr_ok)) >>
  `taint_within_upto F D (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    metis_tac[o1SafeUptoTheory.taint_within_upto_whole] >>
  `concretize_view_mems_kept (o1_walk_view rpolicy 2) C'` by
    simp[concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept] >>
  `ends_before (SUC (LENGTH vs.vs_gas_readings)) vs (run_context fuel C vs)` by
    simp[concretizeLayoutCutSafeTheory.ends_before_def] >>
  `dead_result_rel D (run_context fuel C vs) (run_context fuel C' vs)` by
    (irule layout_stage_terminating_context_fuel_headroom_static >>
     simp[passSimulationDefsTheory.terminates_def] >> metis_tac[]) >>
  `?tpost. run_context fuel C' vs = Abort Revert_abort tpost` by
    (Cases_on `run_context fuel C' vs` >> gvs[dead_result_rel_def]) >>
  qexists `tpost` >> simp[] >>
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`,
    `view` |-> `o1_walk_view rpolicy 2`]
    layout_stage_context_revert_payload) >> simp[] >> metis_tac[]
QED
