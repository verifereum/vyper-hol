Theory requestCutAbortBound
Ancestors
  jointRequestCut requestCutNativeAbortVisit dftGasFromListLocator
  dftGasFromListTraceLift dftGasFromListOpenTrace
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

Overload shadow_abort_visit = ``\vs a u.
  ?p d fn i t. MEM ((p,d,i.inst_id),fn,i,t) vs /\
               i.inst_opcode <> INVOKE /\ step_inst_base i t = Abort a u``

Theorem shadow_abort_visit_exists[local]:
  (!p d fuel C fn i s a u.
     i.inst_opcode = INVOKE /\ step_inst fuel C i s = Abort a u ==>
     shadow_abort_visit (trace_step p d fuel C fn i s) a u) /\
  (!p d fuel C fn bb s a u.
     exec_block fuel C bb s = Abort a u ==>
     shadow_abort_visit (trace_block p d fuel C fn bb s) a u) /\
  (!p d fuel C fn s a u.
     run_blocks fuel C fn s = Abort a u ==>
     shadow_abort_visit (trace_blocks p d fuel C fn s) a u)
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume shadow_abort_visit_exists[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[step_inst_def, cj 1 trace_defs] >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >>
  rename1 `decode_invoke i = SOME decoded` >> PairCases_on `decoded` >> simp[] >>
  Cases_on `lookup_function decoded0 C.ctx_functions` >> simp[] >>
  rename1 `lookup_function _ _ = SOME g` >>
  Cases_on `eval_operands decoded1 s` >> simp[] >>
  rename1 `eval_operands _ _ = SOME args` >>
  Cases_on `setup_callee g args s` >> simp[] >>
  rename1 `setup_callee _ _ _ = SOME cs` >>
  Cases_on `run_blocks fuel C g cs` >> simp[AllCaseEqs()] >>
  strip_tac >> first_x_assum drule_all >> simp[]
QED

Resume shadow_abort_visit_exists[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  once_rewrite_tac[exec_block_def, cj 2 trace_defs] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction _ _ = SOME i` >>
  Cases_on `step_inst fuel C i s` >> simp[listTheory.MEM_APPEND]
  >- (IF_CASES_TAC >> simp[AllCaseEqs()] >> strip_tac >>
      rename1 `step_inst _ _ _ _ = OK next` >>
      qpat_x_assum `!inst s''. _` (qspecl_then [`i`, `next`] mp_tac) >>
      simp[] >> strip_tac >> metis_tac[]) >>
  strip_tac >> Cases_on `i.inst_opcode = INVOKE`
  >- (qpat_x_assum `!i'. _` (qspec_then `i` mp_tac) >> simp[] >>
      strip_tac >> metis_tac[]) >>
  qexistsl_tac [`p`, `d`, `fn`, `i`, `s`] >> fs[step_inst_non_invoke]
QED

Resume shadow_abort_visit_exists[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  once_rewrite_tac[run_blocks_def, cj 3 trace_defs] >>
  Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  reverse (qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs)
  >- simp[] >>
  rename1 `eval_phis _ _ = OK phi_state` >>
  Cases_on `exec_block n C bb
    (phi_state with vs_inst_idx := phi_prefix_length bb.bb_instructions)` >>
  simp[listTheory.MEM_APPEND]
  >- (IF_CASES_TAC >> simp[] >> strip_tac >>
      rename1 `run_blocks n C fn next = Abort a u` >>
      qpat_x_assum `!fuel' bb' sp s''. _`
        (qspecl_then [`n`, `bb`, `phi_state`, `next`] mp_tac) >>
      simp[] >> strip_tac >> metis_tac[]) >>
  strip_tac >>
  qpat_x_assum `!fuel' bb' sp. _` (qspecl_then [`n`, `bb`, `phi_state`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[]
QED

Finalise shadow_abort_visit_exists

Theorem raw_reachable_abort_run_context:
  EVERY wf_function C.ctx_functions /\ raw_reachable vs C fn i s /\
  step_inst k C i s = Abort a u ==>
  ?n. run_context n C vs = Abort a u
Proof
  strip_tac >> drule_all raw_reachable_trace >> strip_tac >>
  Cases_on `i.inst_opcode <> INVOKE`
  >- (fs[step_inst_non_invoke] >>
      drule_all native_trace_context_primitive_abort >> metis_tac[]) >>
  drule trace_context_cofinal >> strip_tac >>
  qpat_x_assum `!k b. _` (qspecl_then [`k`, `0`] strip_assume_tac) >>
  `shadow_abort_visit (trace_step p d k C fn i s) a u` by
    (irule (cj 1 shadow_abort_visit_exists) >> fs[]) >>
  pop_assum strip_assume_tac >>
  `MEM ((p',d',i'.inst_id),fn',i',t) (trace_context m C vs)` by
    (first_x_assum irule >> simp[open_trace_def, Once (cj 2 trace_defs), listTheory.MEM_APPEND]) >>
  drule_all native_trace_context_primitive_abort >> metis_tac[]
QED

(* A primitive abort closes the native root run with the request history
   at the stopped cursor. *)
Theorem raw_reachable_primitive_abort:
  EVERY wf_function C.ctx_functions /\
  raw_reachable v C fn inst s /\ inst.inst_opcode <> INVOKE /\
  step_inst fuel C inst s = Abort ab post ==>
  ?n. run_context n C v = Abort ab post /\ post.vs_requests = s.vs_requests
Proof
  strip_tac >> drule_all raw_reachable_abort_run_context >> strip_tac >>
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
