(*
 * MakeSSA's first O1 run keeps the output's taint within the dead
 * bytes D: each output function runs in lockstep with its input
 * (makeSsaCurrentLockstep), and o1FrameLockstep carries taint_within over
 * such a context.
 *)
Theory o1ContractMakeSsaTaint
Ancestors
  makeSsaCurrentPlacementDefs
  o1PassContract ptrDiscipline unitMemInv venomPassSchedule list makeSsaCurrentLockstep
  makeSsaCurrentSim o1ContractMakeSsaReplay o1PassLift o1FrameLockstep unitTransformDefs

Theorem make_ssa_stage_taint_initial:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    taint_within D C' vs
Proof
  rpt strip_tac >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    gvs[o1_initial_state_ok_def] >>
  `taint_within D C vs` by gvs[o1_src_inv_def] >>
  drule make_ssa_stage_length >> strip_tac >>
  drule make_ssa_stage_functions >> strip_tac >>
  drule_all make_ssa_stage_bisim >> strip_tac >>
  `lockstep_ctx (\fn fn' pos. T) vs.vs_labels C C'` by
    (simp[lockstep_ctx_def, LIST_REL_EL_EQN] >> rpt strip_tac >>
     drule_all make_ssa_stage_el >> strip_tac >>
     `fn_bisim (EL n C.ctx_functions) (EL n C'.ctx_functions)` by
       (irule make_ssa_current_fn_fn_bisim >>
        gvs[make_ssa_precondition_def] >> metis_tac[]) >>
     fs[fn_bisim_def] >>
     qexists `make_ssa_pos (EL n C.ctx_functions) (EL n C'.ctx_functions)` >>
     irule make_ssa_current_fn_frame_lockstep >> metis_tac[]) >>
  drule_all taint_within_lockstep >> simp[]
QED

Theorem make_ssa_stage_taint:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
    o1_src_inv D C vs /\ EVERY make_ssa_precondition C.ctx_functions /\
    callee_first names C.ctx_functions ==>
    taint_within D C' vs
Proof
  rw[o1_run_state_ok_def] >>
  drule_all make_ssa_stage_taint_initial >> simp[]
QED
