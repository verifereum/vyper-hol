(*
 * MakeSSA's first O1 run keeps the pointer discipline above the same
 * fixed region.  It renames variables and adds PHIs and ASSIGNs between
 * them, and touches no memory operation.
 *)
Theory o1ContractMakeSsaPtr
Ancestors
  o2PassContract
  o2PtrRunDriver o2PtrRow taintAgreeReadWindow
  makeSsaCurrentPlacementDefs
  o1PassContract ptrDiscipline unitMemInv venomPassSchedule list
  o1ContractMakeSsaReplay o1ContractMakeSsaPtrOk o1ContractMakeSsaPresort
  o1MakeSsaPresortPtr o1MakeSsaOrderStopped o1FrameLockstep
  unitTransformDefs contextCodegenRel

Theorem make_ssa_stage_stopped_frame_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C' stk' PG G' tn' fn' inst' s' ==>
  ?stk G tn fn inst s.
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    execution_frame s' = execution_frame s /\
    (((ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)) ==>
     (ptr_state_ok lo G' tn' fn' inst' s' \/ decode_stop G' tn' fn' s') /\
     allocas_from lo s' /\ (ctx_has_dalloca C' ==> allocas_below_fmp s'))
Proof
  strip_tac >> drule_all make_ssa_stage_presort_at >>
  disch_then (qx_choose_then `C0` strip_assume_tac) >>
  qpat_x_assum `C' = ordered_ctx C0` SUBST_ALL_TAC >>
  drule make_ssa_presort_wf >> strip_tac >>
  drule_all make_ssa_order_stopped_frame >>
  disch_then (qspec_then `lo`
    (qx_choosel_then [`stk0`,`G0`,`tn0`,`fn0`,`inst0`,`s0`] strip_assume_tac)) >>
  drule_all make_ssa_presort_stopped_frame_at >>
  disch_then (qspec_then `lo`
    (qx_choosel_then [`stk`,`G`,`tn`,`fn`,`inst`,`s`] strip_assume_tac)) >>
  qexistsl_tac [`stk`,`G`,`tn`,`fn`,`inst`,`s`] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- metis_tac[] >>
  strip_tac >> metis_tac[]
QED

Theorem make_ssa_stage_stopped_frame:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C' stk' PG G' tn' fn' inst' s' ==>
  ?stk G tn fn inst s.
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    execution_frame s' = execution_frame s /\
    (((ptr_state_ok lo G tn fn inst s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)) ==>
     (ptr_state_ok lo G' tn' fn' inst' s' \/ decode_stop G' tn' fn' s') /\
     allocas_from lo s' /\ (ctx_has_dalloca C' ==> allocas_below_fmp s'))
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_stopped_frame_at))
QED

Theorem make_ssa_stage_ptr_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ ptr_run_ok F lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  rewrite_tac[ptr_run_ok_def] >> strip_tac >> simp[] >>
  rpt gen_tac >> strip_tac >>
  drule_all make_ssa_stage_stopped_frame_at >>
  disch_then (qspec_then `lo` mp_tac) >> strip_tac >>
  metis_tac[]
QED

Theorem make_ssa_stage_ptr:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ ptr_run_ok F lo C vs ==>
  ptr_run_ok F lo C' vs
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_ptr_at))
QED

Theorem make_ssa_stage_ptr_initial:
  !rpolicy D view C C' vs names lo.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions /\
    fixed_region_reserved lo C /\ ptr_discipline F lo C vs ==>
    ptr_discipline F lo C' vs
Proof
  rpt strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by gvs[o1_initial_state_ok_def] >>
  qpat_x_assum `ptr_discipline F lo C vs` mp_tac >>
  simp[GSYM ptr_discipline_of_fn_ptr_ok, ptr_discipline_of_run_ok] >> strip_tac >>
  simp[GSYM ptr_discipline_of_fn_ptr_ok, ptr_discipline_of_run_ok] >> conj_tac
  >- metis_tac[make_ssa_stage_ptr] >>
  qexists_tac `P` >>
  drule make_ssa_stage_length >> strip_tac >>
  simp[EVERY_EL] >> rpt strip_tac >>
  `n < LENGTH C.ctx_functions` by fs[] >>
  drule_all make_ssa_stage_el >> strip_tac >>
  `fn_ptr_ok P (EL n C.ctx_functions)` by fs[EVERY_EL] >>
  drule_all make_ssa_current_fn_ptr_ok >> simp[]
QED
