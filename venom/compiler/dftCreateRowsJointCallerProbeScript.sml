Theory dftCreateRowsJointCallerProbe
Ancestors
  jointRequestCut frameRawProjection frameJointTrace frameJointTransition
  dftGasFromListLookup e2eRequestCutDefs contextCodegenRel staticAbortDefs
  venomState venomInst venomWf list rich_list

Theorem request_cut_trace_config:
  EVERY wf_function ctx.ctx_functions /\
  joint_trace vs0 ctx q0 evs qs
    (JointConfig stk PG G tn fn inst t oms om hs h) /\
  active_inst fn inst t /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
  raw_reachable vs0 ctx fn1 inst1 s1 /\ ~in_revert_forward fn1 s1 /\
  ~in_static_abort_prefix fn1 s1 /\
  request_cut (LENGTH t.vs_requests) s1
Proof
  strip_tac >>
  `joint_config_reachable vs0 ctx
     (JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1)` by
    metis_tac[joint_trace_reachable_at] >>
  drule_all joint_config_raw >> strip_tac >>
  `wf_function fn1` by metis_tac[raw_reachable_wf] >>
  `ALL_DISTINCT (fn_labels fn1)` by fs[wf_function_def] >>
  `~MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> rw[] >> simp[]) >>
  `~in_revert_forward fn1 s1` by
    (irule joint_trace_nonforward_endpoint >> metis_tac[]) >>
  `~in_static_abort_prefix fn1 s1` by
    (irule joint_trace_call_not_static_prefix >> conj_tac >- simp[] >>
     qexistsl_tac [`ctx`, `G`, `G1`, `PG`, `PG1`, `evs`, `h`, `h1`, `hs`,
       `hs1`, `inst1`, `j`, `fn`, `inst`, `t`, `om`, `om1`, `oms`, `oms1`,
       `q0`, `qs`, `stk`, `stk1`, `tn`, `tn1`, `vs0`] >> simp[]) >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn inst t oms om hs h` by
    metis_tac[joint_trace_endpoint] >>
  `s1.vs_requests <<= t.vs_requests` by
    (irule joint_trace_requests_prefix >>
     qexistsl_tac [`ctx`, `G1`, `G`, `PG1`, `PG`, `evs`, `fn1`, `fn`, `h1`,
       `h`, `hs1`, `hs`, `inst1`, `inst`, `LENGTH evs`, `j`, `om1`, `om`,
       `oms1`, `oms`, `JointConfig stk PG G tn fn inst t oms om hs h`,
       `q0`, `qs`, `stk1`, `stk`, `tn1`, `tn`, `vs0`] >> simp[]) >>
  simp[request_cut_def] >> metis_tac[IS_PREFIX_LENGTH]
QED
