Theory requestCutTraceRoute
Ancestors
  dftContractGas venomPassSchedule createHaltDefs venomRunBounded
  jointRequestCut frameJointTransition unitMemInv venomState venomInst
  o1ContractCfgNorm dftGasInvOracleFrame staticAbortDefs finite_map
  o1ContractCfgNormJointTraceCursors requestCutCfgWindowEvidence
  o1PassContract o1PassLift frameJointTrace frameRawProjection
  concretizePtrCoverageStaticMemReachability requestCutOracleFrames extCallOracle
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

Theorem cfg_norm_create_exempt_join:
  !(X:bool) (vs_out:venom_state) eom C9 C8 view rp.
    ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
    o1_ctx_shape C8 /\ o1_ctx_shape C9 /\ EVERY wf_ssa C8.ctx_functions /\
    max_live_eom C8 = SOME eom /\
    vs_out.vs_vars = FEMPTY /\ ~vs_out.vs_halted /\
    mem_inv (\ctx fn inst s.
      create_halt_exempt (\fn' i u. lowered_mem_fact eom ctx fn' i u /\
                                     (X \/ inst_create_size_ok i u)) fn s \/
      lowered_mem_fact eom ctx fn inst s) C8 vs_out ==>
    (?eom. max_live_eom C9 = SOME eom /\
       mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                 lowered_mem_fact eom ctx fn inst s) C9 vs_out) \/
    ?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
      max_live_eom C9 = SOME eom /\
      joint_trace vs_out C9 q0 evs qs qlast /\ j0 <= LENGTH evs /\
      EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         lowered_mem_fact eom C9 fn inst s /\ inst_create_size_ok inst s) /\
      ~lowered_mem_fact eom C9 fn0 inst0 s0 /\
      create_halt_exempt (\fn' i u. lowered_mem_fact eom C9 fn' i u /\
                                     (X \/ inst_create_size_ok i u)) fn0 s0
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `max_live_eom C9 = SOME eom` by metis_tac[cfg_norm_stage_max_live_eom] >>
  Cases_on `vs_out.vs_call_ctx.cc_static`
  >- suspend "static" >>
  Cases_on `mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                                     lowered_mem_fact eom ctx fn inst s) C9 vs_out`
  >- (DISJ1_TAC >> qexists_tac `eom` >> simp[]) >>
  DISJ2_TAC >> suspend "first_failure"
QED

Resume cfg_norm_create_exempt_join[static]:
  DISJ1_TAC >> qexists_tac `eom` >> simp[] >>
  `mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
             lowered_mem_fact eom ctx fn inst s) C8 vs_out` by
    (qpat_assum `mem_inv _ C8 vs_out`
       (map_every assume_tac o CONJUNCTS o BETA_RULE o
          REWRITE_RULE [mem_inv_raw_reachable]) >>
     PURE_REWRITE_TAC [mem_inv_raw_reachable] >> BETA_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     drule raw_reachable_call_ctx >> strip_tac >>
     `s.vs_call_ctx.cc_static` by metis_tac[] >>
     DISJ2_TAC >>
     qpat_assum `!fn inst s. raw_reachable _ _ _ _ _ ==> _` drule >>
     strip_tac >> fs[create_halt_exempt_def]) >>
  irule cfg_norm_stage_mem_inv_lowered_abort >>
  simp[] >> qexistsl [`C8`, `rp`, `view`] >> simp[]
QED

Resume cfg_norm_create_exempt_join[first_failure]:
  `?name fn lbl. C9.ctx_entry = SOME name /\
       lookup_function name C9.ctx_functions = SOME fn /\
       fn_entry_label fn = SOME lbl` by
    (qpat_assum `mem_inv _ C8 vs_out`
       (strip_assume_tac o CONJUNCT1 o REWRITE_RULE [mem_inv_raw_reachable]) >>
     drule_all cfg_norm_stage_bisim >> strip_tac >>
     drule cfg_norm_stage_functions >> strip_tac >>
     fs[ctx_bisim_def] >> metis_tac[]) >>
  qpat_x_assum `~mem_inv _ C9 vs_out` mp_tac >>
  simp[mem_inv_raw_reachable] >> strip_tac >>
  rename1 `raw_reachable vs_out C9 fn1 inst1 s1` >>
  drule raw_reachable_joint_trace >> strip_tac >>
  rename1 `joint_trace vs_out C9 q0 evs qs
    (JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1)` >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1`
    by metis_tac[joint_trace_endpoint] >>
  qspecl_then [`vs_out`, `C9`, `q0`, `evs`, `qs`,
    `JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1`,
    `\q. case q of JointConfig stk PG G tn fn inst s oms om hs h =>
      lowered_mem_fact eom C9 fn inst s`, `LENGTH evs`] mp_tac joint_trace_least_failing >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `j0` strip_assume_tac) >>
  Cases_on `EL j0 (q0::qs)` >>
  rename1 `EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0` >>
  fs[] >>
  `raw_reachable vs_out C9 fn0 inst0 s0` by
    (irule joint_config_raw >>
     conj_tac >- metis_tac[o1_ctx_shape_wf_functions] >>
     qexistsl [`G0`, `PG0`, `h0`, `hs0`, `om0`, `oms0`, `stk0`, `tn0`] >>
     metis_tac[joint_trace_reachable_at]) >>
  `~in_static_abort_prefix fn0 s0` by
    (drule raw_reachable_call_ctx >> strip_tac >>
     `~s0.vs_call_ctx.cc_static` by metis_tac[] >>
     simp[in_static_abort_prefix_def]) >>
  suspend "transport"
QED

Resume cfg_norm_create_exempt_join[transport]:
  drule_all cfg_norm_joint_trace_cursors >>
  disch_then (qx_choose_then `schedules` assume_tac) >>
  qpat_x_assum `!vs0 q9_0 es9 qs9 q9. _`
    (qspecl_then [`vs_out`, `q0`, `TAKE j0 evs`, `TAKE j0 qs`,
      `JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`q8_0`, `es8`, `qs8`, `q8`, `current`, `saved`] strip_assume_tac) >>
  Cases_on `q8` >>
  rename1 `joint_trace vs_out C8 q8_0 es8 qs8
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)` >>
  `raw_reachable vs_out C8 fn8 inst8 s8` by
    (irule joint_config_raw >>
     conj_tac >- metis_tac[o1_ctx_shape_wf_functions] >>
     qexistsl [`G8`, `PG8`, `h8`, `hs8`, `om8`, `oms8`, `stk8`, `tn8`] >>
     metis_tac[joint_trace_reachable_at, joint_trace_endpoint, LESS_EQ_REFL]) >>
  qabbrev_tac `k = LENGTH vs_out.vs_requests + LENGTH vs_out.vs_outcomes` >>
  `LENGTH s8.vs_requests + LENGTH s8.vs_outcomes = k` by
    (qpat_assum `raw_reachable vs_out C8 fn8 inst8 s8`
       (strip_assume_tac o MATCH_MP (SPEC_ALL ptr_raw_reachable_frame)) >>
     drule frame_reachable_oracle_length >> simp[Abbr `k`, record_request_def]) >>
  `LENGTH s0.vs_requests + LENGTH s0.vs_outcomes = k` by
    (qpat_assum `raw_reachable vs_out C9 fn0 inst0 s0`
       (strip_assume_tac o MATCH_MP (SPEC_ALL ptr_raw_reachable_frame)) >>
     drule frame_reachable_oracle_length >> simp[Abbr `k`, record_request_def]) >>
  `LENGTH s8.vs_requests <= k` by decide_tac >>
  `~in_static_abort_prefix fn8 s8 ==>
    lowered_mem_fact eom C8 fn8 inst8 s8 \/
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom C8 fn' i u /\ (X \/ inst_create_size_ok i u)) fn8
      (s8 with vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes)` by
    (strip_tac >>
     qpat_assum `mem_inv _ C8 vs_out`
       (assume_tac o CONJUNCT2 o BETA_RULE o REWRITE_RULE [mem_inv_raw_reachable]) >>
     qpat_assum `!fn inst s. raw_reachable _ _ _ _ _ ==> _`
       (qspecl_then [`fn8`, `inst8`, `s8`] mp_tac) >>
     simp[] >>
     `LENGTH s8.vs_outcomes <= k - LENGTH s8.vs_requests` by decide_tac >>
     `s8 with vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes = s8` by
       simp[TAKE_LENGTH_TOO_LONG, venom_state_component_equality] >>
     fs[] >> metis_tac[]) >>
  `create_halt_exempt
     (\fn' i u. lowered_mem_fact eom C9 fn' i u /\ (X \/ inst_create_size_ok i u)) fn0 s0` by
    (irule create_halt_exempt_full_outcomes >> qexists_tac `k` >> simp[] >>
     drule_all_then mp_tac
       (SIMP_RULE (srw_ss()) [venom_state_fupdcanon]
          (Q.INST [`pad` |-> `[]`] request_cut_window_evidence_cfg_norm)) >>
     simp[GSYM lowered_mem_fact_def]) >>
  suspend "assemble"
QED

Resume cfg_norm_create_exempt_join[assemble]:
  qexistsl [`q0`, `evs`, `qs`,
    `JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1`, `j0`,
    `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  conj_tac
  >- (qpat_assum `!i. i < j0 ==> _` (qspec_then `i` mp_tac) >>
      qpat_assum `EL i (q0::qs) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
        (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  `i < LENGTH evs` by decide_tac >>
  drule_all joint_trace_create_size_ok >> simp[]
QED

Finalise cfg_norm_create_exempt_join
