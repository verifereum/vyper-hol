Theory requestCutAbortBound
Ancestors
  jointRequestCut requestCutNativeAbortVisit dftGasFromListLocator
  requestCutNativeTraceOrder dftGasFromListTracePrefix arithmetic
  dftGasFromListTraceDefs frameJointTrace frameJointTransition frameRawProjection
  dftGasRequestObservation contextCodegenRel venomExecSemantics
  venomState venomInst venomWf list rich_list

Theorem joint_trace_primitive_abort_request_bound:
  EVERY wf_function C.ctx_functions /\
  joint_trace vs0 C q0 es qs (JointConfig stk PG G tn fn inst s oms om hs h) /\
  inst.inst_opcode <> INVOKE /\ step_inst fuel C inst s = Abort ab post /\
  raw_reachable vs0 C fn' inst' t ==>
  LENGTH t.vs_requests <= LENGTH s.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule raw_reachable_joint_trace >> strip_tac >>
  `raw_reachable vs0 C fn inst s` by
    metis_tac[joint_trace_reachable, joint_config_raw] >>
  spose_not_then assume_tac >>
  `LENGTH s.vs_requests < LENGTH t.vs_requests` by decide_tac >>
  rename1 `joint_trace vs0 C r0 fs rs
    (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h')` >>
  mp_tac (Q.INST [`k` |-> `LENGTH s.vs_requests`,
    `fn` |-> `fn'`, `inst` |-> `inst'`, `last` |-> `t`,
    `q0` |-> `r0`, `es` |-> `fs`, `qs` |-> `rs`,
    `stk` |-> `stk'`, `PG` |-> `PG'`, `G` |-> `G'`, `tn` |-> `tn'`,
    `oms` |-> `oms'`, `om` |-> `om'`, `hs` |-> `hs'`, `h` |-> `h'`,
    `g` |-> `fn`, `j` |-> `inst`, `s` |-> `s`]
    raw_reachable_request_cut_visit) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >>
  disch_then (qx_choosel_then [`i`, `stki`, `PGi`, `Gi`, `tni`, `omsi`,
    `omi`, `hsi`, `hi`] strip_assume_tac) >>
  mp_tac (Q.INST [`n` |-> `i`, `ctx` |-> `C`, `q0` |-> `r0`, `es` |-> `fs`, `qs` |-> `rs`,
    `q` |-> `JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h'`]
    (SPEC_ALL joint_trace_edge_at)) >>
  (impl_tac >- simp[]) >>
  disch_then (mp_tac o CONJUNCT1 o CONJUNCT2) >>
  qpat_assum `EL i (r0::rs) = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
  rewrite_tac[Once joint_transition_cases] >>
  strip_tac >> gvs[step_inst_non_invoke]
QED

(* A primitive abort closes the native root run with the request history
   at the stopped cursor. *)
Theorem raw_reachable_primitive_abort:
  EVERY wf_function C.ctx_functions /\
  raw_reachable v C fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = Abort ab post ==>
  ?n. run_context n C v = Abort ab post /\ post.vs_requests = s.vs_requests
Proof
  strip_tac >> drule_all raw_reachable_trace >> strip_tac >>
  `step_inst_base inst s = Abort ab post` by
    gvs[step_inst_non_invoke] >>
  drule_all native_trace_context_primitive_abort >> strip_tac >>
  goal_assum (drule_at Any) >>
  metis_tac[step_inst_abort_requests]
QED

Theorem raw_reachable_abort_step_requests_bound:
  !vs C f j u fuel' a h fn inst s fuel s'.
  EVERY wf_function C.ctx_functions /\
  raw_reachable vs C f j u /\ j.inst_opcode <> INVOKE /\
  step_inst fuel' C j u = Abort a h /\
  raw_reachable vs C fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = OK s' ==>
  LENGTH s'.vs_requests <= LENGTH u.vs_requests
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?n p d. MEM ((p,d,j.inst_id),f,j,u) (trace_context n C vs)` by
    metis_tac[raw_reachable_trace] >>
  `?m q e. MEM ((q,e,inst.inst_id),fn,inst,s) (trace_context m C vs)` by
    metis_tac[raw_reachable_trace] >>
  `n <= MAX n m /\ m <= MAX n m` by simp[] >>
  `MEM ((p,d,j.inst_id),f,j,u) (trace_context (MAX n m) C vs) /\
   MEM ((q,e,inst.inst_id),fn,inst,s) (trace_context (MAX n m) C vs)` by
    metis_tac[trace_context_prefix, MEM_APPEND] >>
  `step_inst_base j u = Abort a h /\ step_inst_base inst s = OK s'` by
    metis_tac[step_inst_non_invoke] >>
  drule_all native_trace_context_primitive_abort >> strip_tac >>
  `MEM ((q,e,inst.inst_id),fn,inst,s) pre` by
    (qpat_x_assum `MEM ((q,e,inst.inst_id),fn,inst,s)
       (trace_context (MAX n m) C vs)` mp_tac >>
     simp[MEM_APPEND] >> metis_tac[exec_result_distinct]) >>
  qpat_x_assum `MEM _ pre` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `i < LENGTH pre` >>
  irule native_trace_requests_after_step >>
  qexistsl_tac [`C`, `i`, `LENGTH pre`, `fn`, `f`, `MAX n m`,
    `inst`, `j`, `(q,e,inst.inst_id)`, `(p,d,j.inst_id)`, `fuel`,
    `pre ++ [((p,d,j.inst_id),f,j,u)]`, `s`, `vs`] >>
  simp[EL_APPEND_EQN]
QED
