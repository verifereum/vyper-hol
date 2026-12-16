(* Local memmerging phase: final stage correctness. *)
Theory mmLocalScanProofs
Ancestors
  venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  mmLocalPhaseWfProofs mmLocalStructureProofs mmLocalPrefix mmDfgProofs mmSupplySsaProofs
  mmLocalPayloadExecutionProofs
  venomTransformStructureProps venomWriteReplayProps venomExecutionReplayProps irSupplyFreshProps
Libs
  wordsLib finite_mapLib stepInstBaseLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Theorem mm_local_stage_correct:
  !fn0 supply index k bb sk fn bb' sk' fn'.
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
  ir_supply_covers_fn sk' fn' /\
  fn_entry_label fn' = fn_entry_label fn0 /\
  (!fuel ctx eom s.
    fn_entry_state fn s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
    eom < dimword (:256) /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> static_mem_ok eom ctx f i t)
      (trace_function fuel ctx fn s) /\
    ~(?err. run_function fuel ctx fn s = Error err) ==>
    lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
      (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> static_mem_ok eom ctx f i t)
      (trace_function fuel ctx fn' s))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_dfg_matches (mm_local_prefix_dfg fn0 supply index k) (fn_insts fn)` by
    metis_tac[mm_local_prefix_dfg_matches, wf_ssa_def] >>
  `fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
   ir_supply_covers_fn sk' fn' /\ fn_entry_label fn' = fn_entry_label fn0` by
    (irule mm_local_phase_structure >> metis_tac[]) >>
  asm_rewrite_tac[] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]`
  >- (`k = 0` by
        (`k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
      `bb = EL index fn0.fn_blocks /\ sk = supply` by
        gvs[mm_local_prefix_zero] >>
      `fn = fn0` by gvs[LUPDATE_SAME] >>
      fs[mm_local_prefix_dfg_def, mm_local_prefix_state_def] >>
      mp_tac (Q.INST [`supply'` |-> `sk'`] mm_local_zero_function_correct) >>
      (impl_tac >- gvs[mm_local_phase_def,LUPDATE_SAME]) >>
      gvs[LUPDATE_SAME]) >>
  irule mm_local_mode_function_correct >>
  gvs[mm_local_phase_def] >> metis_tac[]
QED
