(* Local memmerging phase: final stage correctness. *)
Theory mmLocalScanProofs
Ancestors
  venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  mmLocalStructureProofs mmLocalPrefix mmDfgProofs mmSupplySsaProofs
  mmLocalPayloadExecutionProofs
  venomTransformStructureProps venomWriteReplayProps venomExecutionReplayProps irSupplyFreshProps
Libs
  wordsLib finite_mapLib stepInstBaseLib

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
  (EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn) ==> EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn')) /\
  (!fuel ctx eom s L.
    fn_entry_state fn s /\ LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
    (k = 0 ==> (EL index fn0.fn_blocks).bb_label NOTIN L) /\
    EVERY (\((p,d,id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
      (trace_function fuel ctx fn s) ==>
    (~(?err. run_function fuel ctx fn s = Error err) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) revert_equiv
            (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
          EVERY (\((p,d,id),f,i,t). p = [] ==>
              mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
            (trace_function fuel ctx fn' s)) /\
    ((k <> 2 \/ EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES)
      (fn_insts fn)) ==>
      lift_result (state_equiv UNIV) (execution_equiv UNIV) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
            (run_function fuel ctx fn s) (run_function fuel ctx fn' s) /\
          EVERY (\((p,d,id),f,i,t). p = [] ==>
              mm_mem_ok ((EL index fn0.fn_blocks).bb_label INSERT L) eom ctx f i t)
            (trace_function fuel ctx fn' s) /\
        gas_events_blocks fuel ctx fn' s =
          gas_events_blocks fuel ctx fn s))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_dfg_matches (mm_local_prefix_dfg fn0 supply index k) (fn_insts fn)` by
    metis_tac[mm_local_prefix_dfg_matches, wf_ssa_def] >>
  `fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
   ir_supply_covers_fn sk' fn' /\ fn_entry_label fn' = fn_entry_label fn0` by
    (irule mm_local_phase_structure >> metis_tac[]) >>
  asm_rewrite_tac[] >> reverse conj_tac >-
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]`
     >- (`k = 0` by
           (`k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
         `bb = EL index fn0.fn_blocks /\ sk = supply` by
           gvs[mm_local_prefix_zero] >>
         `fn = fn0` by gvs[LUPDATE_SAME] >>
         fs[mm_local_prefix_dfg_def, mm_local_prefix_state_def] >>
         mp_tac (Q.INST [`supply'` |-> `sk'`, `L` |-> `L`] mm_local_zero_function_correct) >>
         (impl_tac >- gvs[mm_local_phase_def,LUPDATE_SAME]) >>
         strip_tac >> gvs[LUPDATE_SAME] >> strip_tac >>
         irule passSimulationProofsTheory.lift_result_mono_proof >>
         qexistsl [`\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`,
           `state_equiv UNIV`,`execution_equiv UNIV`] >>
         simp[stateEquivTheory.revert_equiv_def]) >>
     rename1 `EL k _ = SOME mode` >>
     `k = 2 <=> mode = DloadMerge` by
       (`k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> gvs[]) >>
     mp_tac (Q.INST [`phase_dfg` |-> `mm_local_prefix_dfg fn0 supply index k`]
       mm_local_mode_function_correct) >>
     (impl_tac >- (gvs[mm_local_phase_def] >> metis_tac[])) >>
     strip_tac >>
     qpat_x_assum `fn = _` SUBST_ALL_TAC >>
     qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     conj_tac >> strip_tac >> fs[] >>
     irule mm_root_trace_mem_ok_mono >>
     qexists_tac `L` >> simp[pred_setTheory.SUBSET_DEF]) >>
  metis_tac[mm_local_phase_no_dload]
QED
