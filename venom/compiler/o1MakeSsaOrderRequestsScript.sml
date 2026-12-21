Theory o1MakeSsaOrderRequests
Ancestors
  makeSsaOrderFrame makeSsaOrderCuts makeSsaOrder opcodeClass callLayoutDefs
  o1ContractSimplifyCfgSrcFrame ptrDiscipline o1FrameLockstep instIdxIndep
  venomWf venomInst venomInstProofs1 venomExecSemantics venomExecProofs
  venomState stateFrame runInstsExecBlockProps list

Triviality param_step_requests:
  is_param_opcode i.inst_opcode /\ step_inst fuel C i s = OK t ==>
  t.vs_requests = s.vs_requests
Proof
  simp[is_param_opcode_iff] >> strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs(), update_var_def]
QED

Theorem make_ssa_order_request_frame:
  frame_reachable F vs (ordered_ctx C) stk' PG G' tn' fn' i t /\
  EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions /\
  i.inst_opcode <> INVOKE /\ step_inst fuel (ordered_ctx C) i t = OK t1 /\
  LENGTH t.vs_requests < LENGTH t1.vs_requests ==>
  ?stk G tn fn s s1.
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
    step_inst fuel C i s = OK s1 /\ LENGTH s.vs_requests < LENGTH s1.vs_requests /\
    execution_frame t = execution_frame s /\
    execution_frame t1 = execution_frame s1 /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans
Proof
  strip_tac >>
  `~is_param_opcode i.inst_opcode` by
    (strip_tac >> drule_all param_step_requests >> strip_tac >> fs[]) >>
  drule_all make_ssa_order_frame_observe >> strip_tac >>
  mp_tac (Q.INST [`C'` |-> `ordered_ctx C`, `ps` |-> `pending`]
    make_ssa_order_cut_step_frame) >>
  impl_tac >- metis_tac[] >>
  simp[] >>
  Cases_on `step_inst fuel C i s` >> simp[exec_result_map_def] >> strip_tac >>
  rename1 `step_inst fuel C i s = OK s1` >>
  fs[ghost_rel_def, state_rel_def] >>
  imp_res_tac execution_frame_fields >>
  qexistsl [`stk`, `G`, `tn`, `fn`, `s`, `s1`] >>
  simp[] >> metis_tac[scfg_frame_reachable_active]
QED

Theorem make_ssa_order_halt_frame:
  frame_reachable F vs (ordered_ctx C) stk' PG G' T0' fn' i t /\
  EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions /\
  i.inst_opcode <> INVOKE /\ step_inst fuel (ordered_ctx C) i t = Halt h' ==>
  ?stk G tn fn s h.
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
    step_inst fuel C i s = Halt h /\
    execution_frame t = execution_frame s /\ execution_frame h' = execution_frame h /\
    step_taint i t h' T0' = step_taint i s h tn /\
    ret_taint T0' i t = ret_taint tn i s
Proof
  strip_tac >>
  `is_terminator i.inst_opcode /\ ~is_param_opcode i.inst_opcode` by
    (drule step_inst_halt_opcodes >>
     strip_tac >> fs[is_terminator_def, is_param_opcode_iff]) >>
  drule_all make_ssa_order_frame_observe >> strip_tac >>
  `wf_function fn` by fs[EVERY_MEM] >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  drule_all make_ssa_order_cut_last >> simp[] >> strip_tac >>
  `step_inst fuel C i t = Halt h'` by metis_tac[step_inst_non_invoke] >>
  `result_idx_zero (step_inst fuel C i t) = result_idx_zero (step_inst fuel C i s)` by
    (qpat_assum `t = _ with vs_inst_idx := _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[step_inst_idx_zero]) >>
  `?h. step_inst fuel C i s = Halt h /\ scfg_data_agree h h'` by
    (qpat_x_assum `result_idx_zero _ = _` mp_tac >>
     Cases_on `step_inst fuel C i s` >>
     simp[result_idx_zero_def, exec_result_map_def, scfg_data_agree_def] >>
     disch_then (fn th =>
       mp_tac (Q.AP_TERM `execution_frame` th) >>
       mp_tac (Q.AP_TERM `\x:venom_state. x.vs_vars` th)) >> simp[]) >>
  `scfg_data_agree s t` by
    (qpat_assum `t = _ with vs_inst_idx := _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[scfg_data_agree_def]) >>
  `ret_taint T0' i t = ret_taint tn i s` by metis_tac[ret_taint_pair] >>
  `T0' = tn` by fs[] >>
  qpat_x_assum `T0' = tn` SUBST_ALL_TAC >>
  `step_taint i t h' tn = step_taint i s h tn` by
    (irule EQ_SYM >> irule scfg_data_agree_step_taint >> simp[]) >>
  qexistsl [`stk`, `G`, `tn`, `fn`, `s`, `h`] >>
  fs[scfg_data_agree_def] >> metis_tac[]
QED
