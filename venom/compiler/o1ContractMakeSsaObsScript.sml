Theory o1ContractMakeSsaObs
Ancestors
  o2PassContract
  o1ContractMakeSsaPresort makeSsaOrderFrame makeSsaOrderCuts o1FrameLockstep
  concretizePtrCoverageStaticMemReachability frameRawProjection o1PassLift
  o1PassContract ptrDiscipline callLayoutDefs venomWf venomInst stateFrame
  list finite_map pred_set
  makeSsaCurrentPlacementDefs

Theorem make_ssa_stage_raw_frame_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ raw_reachable vs C' fn' i' s' ==>
  ?fn i s. raw_reachable vs C fn i s /\ execution_frame s' = execution_frame s
Proof
  strip_tac >> drule_all make_ssa_stage_presort_at >> strip_tac >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  `?stk0 G0 tn0 fn0 i0 s0 ps.
      frame_reachable F vs C0 stk0 PG G0 tn0 fn0 i0 s0 /\
      make_ssa_order_cut fn0 s0 s' ps` by
    (drule make_ssa_order_frame_reachable >>
     disch_then (qspec_then `C0` mp_tac) >> simp[] >> metis_tac[]) >>
  drule_all make_ssa_order_cut_control >> strip_tac >>
  drule_all make_ssa_presort_lockstep_at >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  qpat_assum `frame_reachable F vs C0 stk0 PG G0 tn0 fn0 i0 s0`
    (mp_tac o MATCH_MP frame_reachable_lockstep) >>
  disch_then (qspecl_then
    [`\fn fn0 pos. pos = make_ssa_pos fn fn0 /\ o1_fn_shape_at shape C fn /\
        make_ssa_precondition fn /\ make_ssa_presort_run fn fn0`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all lockstep_rel >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (Cases_on `shape` >> fs[o1_ctx_shape_at_def, o1_ctx_shape_def, o1_fn_shape_at_def,
                             o1_fn_shape_def, EVERY_MEM]) >>
  qexistsl [`fn`, `inst`, `s`] >>
  conj_tac >- metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  fs[state_rel_def]
QED

Theorem make_ssa_stage_raw_frame:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ raw_reachable vs C' fn' i' s' ==>
  ?fn i s. raw_reachable vs C fn i s /\ execution_frame s' = execution_frame s
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_raw_frame_at))
QED

Theorem make_ssa_src_stage_observation_at:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  raw_reachable vs C' fn' inst' s' /\
  inst'.inst_opcode <> ASSIGN /\ inst'.inst_opcode <> NOP /\
  ~is_pseudo inst'.inst_opcode ==>
  ?fn inst s. raw_reachable vs C fn inst s /\
    inst.inst_opcode = inst'.inst_opcode /\
    execution_frame s' = execution_frame s /\
    LIST_REL (\op op'. eval_operand op' s' = eval_operand op s)
      inst.inst_operands inst'.inst_operands
Proof
  strip_tac >> drule_all make_ssa_stage_presort_at >> strip_tac >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  `EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C0.ctx_functions` by
    metis_tac[make_ssa_presort_wf] >>
  `~is_param_opcode inst'.inst_opcode` by
    (fs[is_param_opcode_iff] >> rpt strip_tac >> fs[is_pseudo_def]) >>
  gvs[] >>
  drule_all make_ssa_order_frame_observe >>
  disch_then (qx_choosel_then [`stk0`, `G0`, `tn0`, `fn0`, `s0`, `ps`] strip_assume_tac) >>
  `ops_pair (FUN_FMAP I (set (operand_vars inst'.inst_operands))) s0 s'
      inst'.inst_operands inst'.inst_operands` by metis_tac[inst_pair_ops] >>
  `!op. MEM op inst'.inst_operands ==> eval_operand op s' = eval_operand op s0` by
    (fs[ops_pair_def, LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]) >>
  drule_all make_ssa_presort_lockstep_at >>
  disch_then (qspec_then `vs.vs_labels` assume_tac) >>
  qpat_assum `frame_reachable F vs C0 stk0 PG G0 tn0 fn0 inst' s0`
    (mp_tac o MATCH_MP frame_reachable_lockstep) >>
  disch_then (qspecl_then
    [`\fn fn0 pos. pos = make_ssa_pos fn fn0 /\ o1_fn_shape_at shape C fn /\
        make_ssa_precondition fn /\ make_ssa_presort_run fn fn0`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  drule_all lockstep_paired >> strip_tac >>
  drule_all inst_pair_ops >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (Cases_on `shape` >> fs[o1_ctx_shape_at_def, o1_ctx_shape_def, o1_fn_shape_at_def,
                             o1_fn_shape_def, EVERY_MEM]) >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  rename1 `raw_reachable vs C fn i s` >>
  qexistsl [`fn`, `i`, `s`] >>
  gvs[inst_pair_def, state_rel_def, ops_pair_def, LIST_REL_EL_EQN, MEM_EL] >>
  metis_tac[]
QED

Theorem make_ssa_src_stage_observation:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  raw_reachable vs C' fn' inst' s' /\
  inst'.inst_opcode <> ASSIGN /\ inst'.inst_opcode <> NOP /\
  ~is_pseudo inst'.inst_opcode ==>
  ?fn inst s. raw_reachable vs C fn inst s /\
    inst.inst_opcode = inst'.inst_opcode /\
    execution_frame s' = execution_frame s /\
    LIST_REL (\op op'. eval_operand op' s' = eval_operand op s)
      inst.inst_operands inst'.inst_operands
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_src_stage_observation_at))
QED
