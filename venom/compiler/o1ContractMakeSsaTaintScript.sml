Theory o1ContractMakeSsaTaint
Ancestors
  o2PassContract o2PtrAddrScratch o2PtrAddr o2PtrRow
  makeSsaCurrentPlacementDefs
  o1PassContract ptrDiscipline unitMemInv venomPassSchedule list
  o1ContractMakeSsaPresort o1FrameLockstep unitTransformDefs o1MakeSsaOrderRequests

Triviality taint_within_ordered:
  EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions /\
  taint_within F D C vs ==> taint_within F D (ordered_ctx C) vs
Proof
  rewrite_tac[taint_within_def] >> strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all make_ssa_order_request_frame >> strip_tac >>
      first_x_assum drule_all >>
      imp_res_tac execution_frame_fields >> simp[]) >>
  simp[Once final_taint_def] >> rpt gen_tac >> strip_tac >>
  drule_all make_ssa_order_halt_frame >> strip_tac >>
  rename1 `frame_reachable F vs C stk0 PG G0 tn0 fn0 i u` >>
  `final_taint F vs C h (step_taint i u h tn0) (ret_taint tn0 i u)` by
    (simp[final_taint_def] >>
     qexistsl [`stk0`, `PG`, `G0`, `tn0`, `fn0`, `i`, `u`, `fuel`] >> simp[]) >>
  first_x_assum drule >> imp_res_tac execution_frame_fields >> gvs[]
QED

Theorem make_ssa_stage_taint_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ taint_within F D C vs ==>
  taint_within F D C' vs
Proof
  strip_tac >>
  drule_all make_ssa_stage_presort_at >> strip_tac >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  drule_all make_ssa_presort_lockstep_at >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  `taint_within F D C0 vs` by metis_tac[taint_within_lockstep] >>
  metis_tac[taint_within_ordered]
QED

Theorem make_ssa_stage_taint_initial_addr[local]:
  !rpolicy D view C C' vs.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    src_inv_of F fn_ptr_addr_ok D C vs /\ EVERY make_ssa_precondition C.ctx_functions ==>
    taint_within F D C' vs
Proof
  rpt strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ taint_within F D C vs` by
    fs[src_inv_of_def, o1_initial_state_ok_def] >>
  drule_all (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_taint_at)) >> simp[]
QED

Theorem make_ssa_stage_taint_initial:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    taint_within F D C' vs
Proof
  rpt strip_tac >>
  `src_inv_of F fn_ptr_addr_ok D C vs` by
    metis_tac[o1_src_inv_of_fn_ptr_ok, src_inv_of_mono, fn_ptr_ok_addr] >>
  drule_all make_ssa_stage_taint_initial_addr >> simp[]
QED

Theorem make_ssa_stage_taint:
  !rpolicy D view C C' vs.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
    src_inv_of F fn_ptr_addr_ok D C vs /\ EVERY make_ssa_precondition C.ctx_functions ==>
    taint_within F D C' vs
Proof
  rw[o1_run_state_ok_def] >>
  drule_all make_ssa_stage_taint_initial_addr >> simp[]
QED
