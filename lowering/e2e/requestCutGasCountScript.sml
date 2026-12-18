Theory requestCutGasCount
Ancestors
  guardRequestCutIdentity jointRequestCut contextPlanLayoutProps
  contextRawReachable contextCodegenRel e2eRequestCutDefs unitMemInv
  fnFrameSymbolicPrefix codegenSymRel o1PassLift ctxLookupAgree
  dftGasFromListLookup staticAbortDefs frameJointTrace venomWf
  list words arithmetic finite_map

Theorem request_cut_guard_before_j0:
  !ctx cplan vs0 lo eom k t q0 evs qs stk PG G tn fn inst oms om hs h j0 i
   stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    generate_context_plan ctx = SOME cplan /\
    EVERY wf_function ctx.ctx_functions /\
    vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP lo l)) /\
    max_live_eom ctx = SOME eom /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1) /\
    code_end_offset_ok (\ctx fn inst u.
      raw_reachable vs0 ctx fn inst u /\
      request_cut k u /\ ~in_static_abort_prefix fn u) ctx /\
    joint_trace vs0 ctx q0 evs qs (JointConfig stk PG G tn fn inst t oms om hs h) /\
    LENGTH t.vs_requests = k /\ active_inst fn inst t /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    ~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2]) /\
    i < j0 /\ j0 <= LENGTH evs /\
    EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    ~in_revert_forward fn1 s1 /\ focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `i <= LENGTH evs` by decide_tac >>
  drule_all request_cut_trace_config >> strip_tac >>
  `request_cut k s1` by metis_tac[] >>
  `lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1` by
    (qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1. _ ==> lowered_mem_ok _ _ _ _ _ _`
       (qspecl_then [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`, `s1`,
         `oms1`, `om1`, `hs1`, `h1`] mp_tac) >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rewrite_tac[focus_s7_symbolic_guard_own_def] >> conj_tac
  >- (strip_tac >>
      `ALL_DISTINCT (fn_labels fn1)` by
        (drule_all raw_reachable_wf >> simp[wf_function_def]) >>
      `~decode_read_at fn1 inst1 s1` by
        (irule joint_trace_call_not_decode_read >> conj_tac >- simp[] >>
         qexistsl_tac [`ctx`, `G`, `G1`, `PG`, `PG1`, `evs`, `h`, `h1`, `hs`,
           `hs1`, `i`, `fn`, `inst`, `t`, `om`, `om1`, `oms`, `oms1`,
           `q0`, `qs`, `stk`, `stk1`, `tn`, `tn1`, `vs0`] >> simp[]) >>
      drule generate_context_plan_spill_gap >> strip_tac >> gvs[] >>
      `s1.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
        metis_tac[raw_reachable_initial_fmp] >>
      `w2n s1.vs_initial_fmp = cplan.cp_initial_fmp` by gvs[w2n_n2w, LESS_MOD] >>
      metis_tac[lowered_reads_disjoint, lowered_writes_disjoint]) >>
  rpt strip_tac >>
  `FLOOKUP s1.vs_labels "code_end" = SOME (n2w off)` by
    (drule raw_reachable_labels >> disch_then SUBST1_TAC >>
     qpat_x_assum `!l. FLOOKUP vs0.vs_labels l = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `FLOOKUP lo _ = _` (fn th => rewrite_tac[th]) >> simp[]) >>
  qpat_x_assum `code_end_offset_ok _ _`
    (mp_tac o SIMP_RULE bool_ss [code_end_offset_ok_def]) >>
  disch_then (qspecl_then [`fn1`, `inst1`, `s1`, `dst`, `x`, `sz`, `src`,
                           `n2w off`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED
