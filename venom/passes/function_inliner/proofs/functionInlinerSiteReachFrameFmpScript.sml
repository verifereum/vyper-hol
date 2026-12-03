Theory functionInlinerSiteReachFrameFmp
Ancestors
  functionInlinerSiteGuard o1PassContract rawReachableFmp taintAgree
  fmpStageFmpStepsDallocaExec fmpStageReclaimSound ptrDisciplineEmptyTaint
  ctxLookupAgreeHelpers contextCodegenRel venomExecProofs venomExecSemantics allocaFrontierBound
  venomState venomInst unitTransformDefs passSimulationDefs sorting words list

Theorem guarded_pre_fmp_step[local]:
  pre_fmp_opcode i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  inliner_allocation_fits vs C i s /\ step_inst fuel C i s = OK t ==>
  w2n s.vs_fmp <= w2n t.vs_fmp
Proof
  strip_tac >> Cases_on `i.inst_opcode = DALLOCA`
  >- (`dalloca_no_wrap i s` by fs[inliner_allocation_fits_def] >>
      `terminates (OK t)` by simp[terminates_def] >>
      drule_all fmp_dalloca_source >>
      simp[update_var_def, w2n_n2w] >> rpt strip_tac >> simp[]) >>
  `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
  `i.inst_opcode <> SETFMP /\ i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  drule_all step_inst_base_OK_fmp_frame >> simp[]
QED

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
      `pre_fmp_opcode i.inst_opcode` by
        (fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
         metis_tac[allocaFrontierBoundTheory.active_inst_mem_fn_insts]) >>
      drule_all guarded_pre_fmp_step >> strip_tac >>
      irule guarded_pre_fmp_order >> qexists_tac `s` >> simp[])
  >- (rpt strip_tac >> gvs[] >>
      `i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      `pre_fmp_opcode i.inst_opcode` by
        (fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
         metis_tac[allocaFrontierBoundTheory.active_inst_mem_fn_insts]) >>
      drule_all guarded_pre_fmp_step >> strip_tac >>
      drule fmp_enters_block_frontier >> strip_tac >>
      irule guarded_pre_fmp_order >> qexists_tac `s` >> simp[])
  >- (rpt strip_tac >> gvs[] >> drule setup_callee_frame >> strip_tac >>
      drule fmp_enters_block_frontier >> strip_tac >>
      simp[SORTED_DEF, EVERY_MEM, MEM_MAP] >> metis_tac[lookup_function_MEM]) >>
  rpt strip_tac >> gvs[] >>
  `pre_fmp_opcode i.inst_opcode` by
    (fs[fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  `i.inst_opcode <> RETFMP /\ i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  drule_all (CONJUNCT1 run_defs_adopt_fmp_none) >> strip_tac >>
  `s'.vs_fmp = f.cf_state.vs_fmp` by
    (drule bind_outputs_allocation_frame >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  irule guarded_pre_fmp_order >> qexists_tac `f.cf_state` >> fs[SORTED_DEF]
QED
