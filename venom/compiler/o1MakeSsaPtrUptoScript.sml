(* MakeSSA preserves pointer discipline at the same gas cut and filling.
   The frame lockstep identifies the source cut before source safety is used. *)
Theory o1MakeSsaPtrUpto
Ancestors
  makeSsaCurrentPlacementDefs
  o1ContractMakeSsaReplay
  o1ContractMakeSsa o1SafeUpto o1ContractMakeSsaPtrOk
  o1ContractMakeSsaPtrRows o1ContractMakeSsaPtrPos o1FrameLockstep
  makeSsaCurrentLockstep makeSsaCurrentRevertForward makeSsaCurrentOrigin
  o1PassContract ptrDiscipline unitMemInv list makeSsaCurrentSim
  makeSsaCurrentProps o1PassLift contextCodegenRel

Theorem make_ssa_stage_ptr_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  ptr_discipline_upto F lo n C vs ==>
  ptr_discipline_upto F lo n C' vs
Proof
  rpt strip_tac >>
  drule make_ssa_stage_length >> strip_tac >>
  qpat_x_assum `ptr_discipline_upto F lo n C vs` mp_tac >>
  rewrite_tac[ptr_discipline_upto_def] >> strip_tac >>
  simp[ptr_discipline_upto_def] >> conj_tac
  >- (qexists `P` >> simp[EVERY_EL] >> rpt gen_tac >> strip_tac >>
      drule_all make_ssa_stage_el >> strip_tac >>
      `fn_ptr_ok P (EL n' C.ctx_functions)` by
        (qpat_x_assum `EVERY (\fn. fn_ptr_ok P fn /\ _) _` mp_tac >>
         simp[EVERY_EL] >> disch_then (qspec_then `n'` mp_tac) >> simp[]) >>
      drule_all make_ssa_current_fn_ptr_ok >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all o1ContractMakeSsaPtrTheory.make_ssa_stage_stopped_frame >>
  disch_then (qspec_then `lo` (qx_choosel_then [`src_stk`, `src_G`, `src_tn`,
    `src_fn`, `src_inst`, `src`] (map_every assume_tac o CONJUNCTS))) >>
  `gas_cut n vs src` by
    (irule gas_cut_execution_frame >> metis_tac[]) >>
  metis_tac[]
QED
