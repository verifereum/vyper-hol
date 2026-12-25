Theory gasFocusFmpCutSites
Ancestors frameExecutionHistory[qualified,ignore_grammar] frameOriginReachable[qualified,ignore_grammar] concretizePtrChronologicalHistory[qualified,ignore_grammar] o1LowerDloadOccurrence[qualified,ignore_grammar] frameOriginHistory[qualified,ignore_grammar] frameJointTransition[qualified,ignore_grammar] fmpStageReclaimSound[qualified,ignore_grammar] ptrSafeRun[qualified,ignore_grammar]
  contextActiveInstProps[qualified] fmpStageRel fmpStageOpBase fmpStageFmpStepsDallocaExec fmpStageDallocaInput frameAllocationOwnership
  concretizeLayoutCutSafe gasOracleReplay lowerDloadPtrRawReachable
  lowerDloadLifetime rawReachableFmp ptrDisciplineEmptyTaint ptrDiscipline
  ptrStaticDiscipline[qualified]
  o1PassContract ctxLookupAgreeHelpers venomExecProofs venomExecSemantics
  venomState venomInst opcodeClass unitTransformDefs contextCodegenRel
  o1SafeUpto passSimulationDefs list finite_map words
  arithmetic pair pred_set livenessDefs fmpRestoreErase

Theorem fmp_cut_stage_point_rel:
  frame_reachable F vs C stk PG G tn fn inst s /\
  access_ok eom G fn inst s /\
  (!entry output bound.
    C.ctx_entry = SOME entry /\ lookup_function entry C.ctx_functions = SOME output /\
    FLOOKUP output.fn_bb_eom
      (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) = SOME bound ==>
    bound <= eom /\ access_ok bound G fn inst s) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  fmp_stage_point_rel inst D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts
Proof
  strip_tac >> irule fmp_stage_point_from_access >> simp[] >>
  gen_tac >> strip_tac >>
  mp_tac (INST_TYPE [alpha |-> ``:venom_state``] fmp_locked_floor_access) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
     drule fmp_entry_snapshot_source >> strip_tac >>
     drule frame_reachable_entry_frame >> strip_tac >>
     Cases_on `stk = []` >> gvs[] >> metis_tac[]) >>
  simp[]
QED

Theorem focus_fmp_frame_sites_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable F vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  raw0 = w2n vs.vs_fmp /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
               dalloca_no_wrap inst s) /\
  frame_reachable F vs C stk PG G tn fn inst s /\ gas_cut n vs s ==>
  raw0 <= fmp_frame_base raw0 stk /\
  fmp_frame_base raw0 stk <= w2n s.vs_fmp /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk /\
  (!v b z. FLOOKUP G v = SOME (b,z) /\ 0 < z /\
      MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
        s.vs_current_bb (fmp_erased_index
          (case lookup_block s.vs_current_bb fn.fn_blocks of
             SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)) ==>
      raw0 <= b /\ b + z <= w2n s.vs_fmp) /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==>
              b + z <= fmp_frame_base raw0 stk) PG
Proof
  strip_tac >> drule fmpStageReclaimSoundTheory.fmp_frame_sites_invariant_upto >>
  disch_then (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     metis_tac[ptrStaticDisciplineTheory.fn_static_ptr_ok_o2])) >> strip_tac >>
  qpat_x_assum `!pre f rest. _` kall_tac >>
  gvs[prov_sites_def, param_sites_def, EVERY_MEM] >>
  conj_tac >> rpt gen_tac >> strip_tac
  >- (qpat_assum `!v site. _` (qspecl_then [`v`, `(b,z)`] mp_tac) >>
      simp[FLOOKUP_DRESTRICT]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  qpat_assum `MEM (SOME (b,z)) PG` (fn mem =>
    qpat_assum `!site. MEM (SOME site) PG ==> _`
      (qspec_then `(b,z)` (mp_tac o BETA_RULE o C MATCH_MP mem))) >>
  qpat_assum `0 < z` (fn pos => simp[NoAsms, pos])
QED
