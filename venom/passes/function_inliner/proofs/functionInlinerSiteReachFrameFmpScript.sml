Theory functionInlinerSiteReachFrameFmp
Ancestors
  functionInlinerSiteGuard o1PassContract rawReachableFmp taintAgree
  fmpStageFmpStepsDallocaExec fmpStageReclaimSound ptrDisciplineEmptyTaint
  ctxLookupAgreeHelpers contextCodegenRel venomExecProofs venomExecSemantics allocaFrontierBound
  venomState venomInst unitTransformDefs passSimulationDefs sorting words list

Theorem guarded_pre_fmp_order[local]:
  w2n s.vs_fmp <= w2n t.vs_fmp /\
  SORTED (\f g. w2n g.vs_fmp <= w2n f.vs_fmp) (s::xs) ==>
  SORTED (\f g. w2n g.vs_fmp <= w2n f.vs_fmp) (t::xs)
Proof
  Cases_on `xs` >> simp[SORTED_DEF] >> decide_tac
QED

Theorem inl_reach_guarded_stack_fmp:
  !vs C stk PG G tn fn i s. guarded_frame_reachable vs C stk PG G tn fn i s ==>
    fmp_free_ctx C ==>
    MEM fn C.ctx_functions /\ EVERY (\cf. MEM cf.cf_fn C.ctx_functions) stk /\
    SORTED (\f g. w2n g.vs_fmp <= w2n f.vs_fmp) (s::MAP (\cf. cf.cf_state) stk)
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> simp[SORTED_DEF] >> metis_tac[lookup_function_MEM])
  >- (rpt strip_tac >> gvs[] >>
      `pre_fmp_opcode i.inst_opcode` by metis_tac[inl_active_pre_fmp] >>
      drule_all guarded_pre_fmp_step >> strip_tac >>
      irule guarded_pre_fmp_order >> qexists_tac `s` >> simp[])
  >- (rpt strip_tac >> gvs[] >>
      `i.inst_opcode <> INVOKE` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
      `pre_fmp_opcode i.inst_opcode` by metis_tac[inl_active_pre_fmp] >>
      drule_all guarded_pre_fmp_step >> strip_tac >>
      drule fmp_enters_block_frontier >> strip_tac >>
      irule guarded_pre_fmp_order >> qexists_tac `s` >> simp[])
  >- (rpt strip_tac >> gvs[] >> drule setup_callee_frame >> strip_tac >>
      drule fmp_enters_block_frontier >> strip_tac >>
      simp[SORTED_DEF, EVERY_MEM, MEM_MAP] >> metis_tac[lookup_function_MEM]) >>
  rpt strip_tac >> gvs[] >>
  `pre_fmp_opcode i.inst_opcode` by metis_tac[inl_active_pre_fmp] >>
  `i.inst_opcode <> RETFMP /\ i.inst_opcode <> DRET` by fs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  drule_all (CONJUNCT1 run_defs_adopt_fmp_none) >> strip_tac >>
  `s'.vs_fmp = f.cf_state.vs_fmp` by
    (drule bind_outputs_allocation_frame >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  irule guarded_pre_fmp_order >> qexists_tac `f.cf_state` >> fs[SORTED_DEF]
QED
