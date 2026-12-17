Theory guardRequestCutCreateHalt
Ancestors
  guardRequestCutOpt createHaltRun createHaltDefs unitMemInv o1PassContract
  contextPlanLayoutProps contextCodegenRel memSafeRun e2eRequestCutDefs
  frameJointTrace frameRawProjection contextRawReachable ctxLookupAgree
  unitLabelMapIdentity venomExecProofs venomExecSemantics venomState
  list words pred_set finite_map

Theorem create_halt_exempt_codegen_pred:
  generate_context_plan ctx = SOME cplan /\
  EVERY wf_function ctx.ctx_functions /\
  vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
  max_live_eom ctx = SOME eom /\
  mem_inv
    (\ctx fn inst u.
       request_cut (LENGTH t.vs_requests) u /\ ~in_static_abort_prefix fn u ==>
       lowered_mem_ok eom (w2n u.vs_initial_fmp) ctx fn inst u \/
       create_halt_exempt (lowered_mem_fact eom ctx) fn
         (u with vs_outcomes :=
            TAKE (LENGTH t.vs_requests - LENGTH u.vs_requests) u.vs_outcomes))
    ctx vs0 /\
  code_end_offset_ok
    (\ctx fn inst u.
       raw_reachable vs0 ctx fn inst u /\
       request_cut (LENGTH t.vs_requests) u /\ ~in_static_abort_prefix fn u)
    ctx /\
  joint_trace vs0 ctx q0 evs qs
    (JointConfig stk PG G tn fn inst t oms om hs h) /\
  active_inst fn inst t /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  ~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2]) /\
  j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
  EVERY (\f. EVERY inst_wf (fn_insts f)) ctx.ctx_functions /\
  create_halt_exempt (lowered_mem_fact eom ctx) fn1
    (s1 with vs_outcomes :=
       TAKE (LENGTH t.vs_requests - LENGTH s1.vs_requests) s1.vs_outcomes) ==>
  create_halt_exempt
    (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cplan i u)
    fn1
    (s1 with vs_outcomes :=
       TAKE (LENGTH t.vs_requests - LENGTH s1.vs_requests) s1.vs_outcomes)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `MEM inst.inst_opcode _` kall_tac >>
  qpat_x_assum `~(t.vs_call_ctx.cc_static /\ _)` kall_tac >>
  `joint_config_reachable vs0 ctx
     (JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1)` by
    (drule_all joint_trace_reachable_at >> simp[]) >>
  drule_all_then assume_tac joint_config_raw >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_then assume_tac raw_reachable_initial_fmp >>
  drule_then strip_assume_tac generate_context_plan_spill_gap >>
  fs[create_halt_exempt_def] >>
  rename1 `create_halt_run (lowered_mem_fact eom ctx) fn1 bb idx {} _` >>
  qexists_tac `idx` >>
  irule create_halt_run_mono >>
  conj_tac >-
    (drule_then assume_tac lookup_block_MEM >>
     fs[EVERY_MEM] >> metis_tac[fn_insts_MEM]) >>
  map_every qexists_tac [`lowered_mem_fact eom ctx`,`{}`] >> simp[] >>
  rpt strip_tac >>
  Cases_on `decode_read_at fn1 i u` >> simp[] >>
  `~in_revert_forward fn1 u` by
    (simp[in_revert_forward_def] >> strip_tac >>
     drule_all revert_forward_at_opcode >> fs[]) >>
  irule lowered_reads_disjoint >>
  map_every qexists_tac [`ctx`, `eom`, `w2n u.vs_initial_fmp`, `fn1`] >>
  gvs[lowered_mem_fact_def, w2n_n2w]
QED
