Theory requestCutTraceRoute
Ancestors
  dftContractGas venomPassSchedule createHaltDefs venomRunBounded
  jointRequestCut frameJointTransition unitMemInv venomState venomInst
  list arithmetic

Theorem o1_stage8_wf_functions:
  !stage. (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) ==>
          EVERY wf_function (stage 8).ctx_functions
Proof
  rpt strip_tac >>
  irule o1_ctx_shape_wf_functions >>
  first_x_assum irule >> simp[o1_fn_passes_def]
QED

Theorem create_halt_exempt_full_outcomes:
  !(C:venom_context) eom (X:bool) k fn s.
    LENGTH s.vs_requests + LENGTH s.vs_outcomes <= k /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom C fn' i u /\ (X \/ inst_create_size_ok i u)) fn
      (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) ==>
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom C fn' i u /\ (X \/ inst_create_size_ok i u)) fn s
Proof
  rpt strip_tac >>
  `LENGTH s.vs_outcomes <= k - LENGTH s.vs_requests` by decide_tac >>
  `s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes = s` by
    simp[TAKE_LENGTH_TOO_LONG, venom_state_component_equality] >>
  fs[]
QED

Theorem joint_trace_first_create_exemption:
  !(C:venom_context) (vs:venom_state) eom (X:bool)
    q0 evs qs qlast i1 stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    max_live_eom C = SOME eom /\
    joint_trace vs C q0 evs qs qlast /\ i1 <= LENGTH evs /\
    EL i1 (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
    ~lowered_mem_fact eom C fn1 inst1 s1 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i <= i1 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom C fn inst s \/
       create_halt_exempt
         (\fn' i u. lowered_mem_fact eom C fn' i u /\ (X \/ inst_create_size_ok i u)) fn s) /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < i1 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       inst_create_size_ok inst s) ==>
    ?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
      max_live_eom C = SOME eom /\
      joint_trace vs C q0 evs qs qlast /\ j0 <= LENGTH evs /\
      EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         lowered_mem_fact eom C fn inst s /\ inst_create_size_ok inst s) /\
      ~lowered_mem_fact eom C fn0 inst0 s0 /\
      create_halt_exempt
        (\fn' i u. lowered_mem_fact eom C fn' i u /\ (X \/ inst_create_size_ok i u)) fn0 s0
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`vs`, `C`, `q0`, `evs`, `qs`, `qlast`,
    `\q. case q of JointConfig stk PG G tn fn inst s oms om hs h =>
      lowered_mem_fact eom C fn inst s`, `i1`] mp_tac joint_trace_least_failing >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >>
  Cases_on `EL j0 (q0::qs)` >>
  rename1 `EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0` >>
  qexistsl [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`,
            `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`] >>
  fs[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (qpat_assum `!i. i < j0 ==> _` (qspec_then `i` mp_tac) >>
          qpat_assum `EL i (q0::qs) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
            (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
      `i < i1` by decide_tac >>
      first_x_assum irule >>
      qexistsl [`G`, `PG`, `fn`, `h`, `hs`, `i`, `om`, `oms`, `stk`, `tn`] >> simp[]) >>
  qpat_assum `!i stk PG G tn fn inst s oms om hs h. i <= i1 /\ _ ==> _`
    (qspecl_then [`j0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`,
                  `oms0`, `om0`, `hs0`, `h0`] mp_tac) >>
  simp[]
QED
