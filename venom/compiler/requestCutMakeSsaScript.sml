Theory requestCutMakeSsa
Ancestors
  requestCutReplayLockstep o1ContractMakeSsaPresort o1MakeSsaOrderRequests
  o1PassContract e2eRequestCutDefs ptrDiscipline contextCodegenRel
  o1FrameLockstep stateFrame venomExecSemantics venomWf list finite_map
  makeSsaCurrentPlacementDefs

Theorem make_ssa_stage_taint_rq_upto:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  taint_within_rq_upto D k C vs ==> taint_within_rq_upto D k C' vs
Proof
  strip_tac >> drule_all make_ssa_stage_presort >> strip_tac >>
  `EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  drule_all make_ssa_presort_lockstep >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  `taint_within_rq_upto D k C0 vs` by metis_tac[lockstep_taint_within_rq_upto] >>
  qpat_x_assum `C' = _` SUBST_ALL_TAC >>
  fs[taint_within_rq_upto_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all make_ssa_order_request_frame >> strip_tac >>
      rename1 `step_inst fuel C0 inst pre = OK post` >>
      imp_res_tac execution_frame_fields >>
      `request_cut k pre` by fs[request_cut_def] >>
      first_x_assum drule_all >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  drule_all make_ssa_order_halt_frame >> strip_tac >>
  rename1 `step_inst fuel C0 inst pre = Halt post` >>
  imp_res_tac execution_frame_fields >>
  `request_cut k pre` by fs[request_cut_def] >>
  first_x_assum drule_all >> simp[]
QED

Theorem make_ssa_stage_recording_pair:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  frame_reachable F vs C' stk' PG G' tn' fn' i' t /\
  i'.inst_opcode <> INVOKE /\ step_inst fuel C' i' t = OK t' /\
  LENGTH t.vs_requests < LENGTH t'.vs_requests /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted ==>
  ?stk G tn fn i s s'.
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
    i.inst_opcode = i'.inst_opcode /\ step_inst fuel C i s = OK s' /\
    s.vs_requests = t.vs_requests /\ s.vs_outcomes = t.vs_outcomes /\
    s'.vs_requests = t'.vs_requests /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans
Proof
  strip_tac >> drule_all make_ssa_stage_presort >> strip_tac >>
  `EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  drule_all make_ssa_presort_lockstep >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  qpat_x_assum `C' = _` SUBST_ALL_TAC >>
  drule_all make_ssa_order_request_frame >>
  disch_then (qx_choosel_then [`stk0`, `G0`, `tn0`, `fn0`, `u`, `u'`] strip_assume_tac) >>
  drule_all lockstep_recording_pair >> strip_tac >>
  imp_res_tac execution_frame_fields >> metis_tac[]
QED
