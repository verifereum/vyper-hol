Theory requestCutTraceRoute
Ancestors
  dftContractGas venomPassSchedule createHaltDefs venomRunBounded
  jointRequestCut frameJointTransition unitMemInv venomState venomInst
  o1ContractCfgNorm dftGasInvOracleFrame staticAbortDefs finite_map
  o1ContractCfgNormJointTraceCursors requestCutCfgWindowEvidence
  o1PassContract o1PassLift frameJointTrace frameRawProjection
  concretizePtrCoverageStaticMemReachability requestCutOracleFrames extCallOracle
  dftWaveStaticGasContract dftGasOracleDefs dftGasAheadDefs dftGasInvCrossingProbe
  dftDefs dftRunRel lowerDloadDefs irSupply
  o1DftStageSsa requestCutCfgFrontierGuard createHaltRun contextRawReachable
  venomPipelineRunner fcgDefs fcgPruning venomWf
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

Theorem focus_create_exempt_at_padded_stop:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  (!k. k < LENGTH o1_fn_passes ==>
    ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
      (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  LIST_REL (\fn fn'. fn' = dft_fn fn) (stage 7).ctx_functions (stage 8).ctx_functions /\
  LIST_REL dft_fn_rel (stage 7).ctx_functions (stage 8).ctx_functions /\
  (stage 8).ctx_entry = (stage 7).ctx_entry /\
  ctx_labels_bound (stage 7) vs0.vs_labels /\ o1_initial_state_ok vs0 /\
  vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0 /\
  ~vs0.vs_call_ctx.cc_static /\
  (!a e fn inst s. ev_reachable orc vs0 (stage 7) a e fn inst s ==>
    lowered_mem_fact cpl.cp_max_static_eom (stage 7) fn inst s) /\
  (!a e fn inst s. ev_reachable orc vs0 (stage 7) a e fn inst s ==>
    ?ws. raw_reachable (vs0 with vs_gas_readings := raw ++ [0w]) (stage 7)
      fn inst (s with vs_gas_readings := ws)) /\
  ev_reachable orc vs0 (stage 8) p d fn8 inst8 (s8 with vs_gas_readings := vs0.vs_gas_readings) /\
  ~lowered_mem_fact cpl.cp_max_static_eom (stage 8) fn8 inst8 s8 /\
  cfg_norm_joint_cursors (stage 8) (stage 9) (schedules,current,saved)
    (JointConfig stk8 PG8 G8 tn8 fn8 inst8 s8 oms8 om8 hs8 h8)
    (JointConfig stk9 PG9 G9 tn9 fn9 inst9 s9 oms9 om9 hs9 h9) /\
  raw_reachable vs0 (stage 9) fn9 inst9 s9 /\
  ~lowered_mem_fact cpl.cp_max_static_eom (stage 9) fn9 inst9 s9 /\
  inv_memory_observation inst9.inst_opcode /\
  lookup_block s8.vs_current_bb fn8.fn_blocks = SOME bb /\
  (!gas_bb os.
    inv_memory_observation inst8.inst_opcode /\ ~in_revert_forward fn8 s8 /\
    lookup_block s8.vs_current_bb fn8.fn_blocks = SOME gas_bb ==>
    gas_ahead_agree orc p d fn8
      (s8 with <|vs_gas_readings := s8.vs_gas_readings ++ gas_pad orc p d gas_bb s8;
                 vs_outcomes := os|>)) ==>
  create_halt_exempt
    (\fn' i u. lowered_mem_fact cpl.cp_max_static_eom (stage 9) fn' i u /\
      ((?pre supply entry stage' gs f j u.
          run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
            (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
          stage' 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
          (!k. k < LENGTH o1_fn_passes ==>
            ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
              (stage' k) (stage' (SUC k))) /\
          (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage' k)) /\
          (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage' k).ctx_functions) /\
          stage' (LENGTH o1_fn_passes) = stage 9 /\
          raw_reachable (vs0 with vs_gas_readings := gs) (stage' 7) f j u /\
          MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
       inst_create_size_ok i u)) fn9
    (s9 with vs_gas_readings := s9.vs_gas_readings ++ gas_pad orc p d bb s8)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  qpat_assum `!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape _`
    (fn th => map_every (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def] o
      (fn n => Q.SPEC n th)) [`7`, `8`, `9`]) >>
  qpat_assum `!k. k < LENGTH o1_fn_passes ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def] o
      (fn n => Q.SPEC n th)) [`7`, `8`]) >>
  `o1_pre 7 (stage 7) (stage 8) /\ EVERY wf_ssa (stage 7).ctx_functions` by
    (qpat_assum `!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) _`
       (fn th => map_every (assume_tac o SIMP_RULE (srw_ss())
         [o1_fn_passes_def] o (fn n => Q.SPEC n th)) [`7`, `8`]) >>
     simp[o1_pre_def] >>
     qpat_assum `EVERY (o1_fn_row 7) (stage 7).ctx_functions` mp_tac >>
     simp[NoAsms, o1_fn_row_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all_then assume_tac dft_stage_wf_ssa >>
  `~in_revert_forward fn9 s9 /\ inst_mem_ranges inst9 s9 <> []` by
    (qpat_assum `~lowered_mem_fact _ (stage 9) fn9 inst9 s9` mp_tac >>
     simp[NoAsms, lowered_mem_fact_def, lowered_mem_ok_def] >>
     Cases_on `inst_mem_ranges inst9 s9` >> simp[]) >>
  drule_all_then (assume_tac o CONJUNCT1) request_cut_cfg_guard_projection >>
  `~in_revert_forward fn8 s8` by
    (qpat_assum `~lowered_mem_fact _ (stage 8) fn8 inst8 s8` mp_tac >>
     simp[NoAsms, lowered_mem_fact_def, lowered_mem_ok_def]) >>
  qabbrev_tac `pad = gas_pad orc p d bb s8` >>
  qabbrev_tac `s8_pad = s8 with vs_gas_readings := s8.vs_gas_readings ++ pad` >>
  qabbrev_tac `s9_pad = s9 with vs_gas_readings := s9.vs_gas_readings ++ pad` >>
  `gas_ahead_agree orc p d fn8 s8_pad` by
    (`s8_pad = s8 with <|vs_gas_readings := s8.vs_gas_readings ++ gas_pad orc p d bb s8;
                         vs_outcomes := s8.vs_outcomes|>` by
       simp[Abbr `s8_pad`, Abbr `pad`, venom_state_component_equality] >>
     pop_assum SUBST1_TAC >>
     qpat_assum `!gas_bb os. _ ==> gas_ahead_agree _ _ _ _ _`
       (qspecl_then [`bb`,`s8.vs_outcomes`] MATCH_MP_TAC) >> simp[]) >>
  qabbrev_tac `X = ?f j w.
    raw_reachable (vs0 with vs_gas_readings := raw ++ [0w]) (stage 7) f j w /\
    MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j w` >>
  suspend "dft"
QED

Resume focus_create_exempt_at_padded_stop[dft]:
  `create_halt_exempt
     (\fn' i u. lowered_mem_fact cpl.cp_max_static_eom (stage 8) fn' i u /\
                (X \/ inst_create_size_ok i u)) fn8 s8_pad` by
    (mp_tac (Q.INST [`C` |-> `stage 7`, `C'` |-> `stage 8`, `s` |-> `vs0`,
       `t` |-> `s8_pad`, `orc` |-> `orc`, `rds` |-> `raw ++ [0w]`,
       `targetFn` |-> `fn8`, `inst` |-> `inst8`, `eom` |-> `cpl.cp_max_static_eom`,
       `p` |-> `p`, `d` |-> `d`] dft_wave_create_exempt) >>
     qpat_assum `Abbrev (X = _)`
       (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     impl_tac
     >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         simp[Abbr `s8_pad`, venom_state_fupdcanon, lowered_mem_fact_gas_readings]) >>
     DISCH_THEN ACCEPT_TAC) >>
  suspend "cfg"
QED

Resume focus_create_exempt_at_padded_stop[cfg]:
  qabbrev_tac `k = MAX (LENGTH s8.vs_requests + LENGTH s8.vs_outcomes)
                       (LENGTH s9.vs_requests + LENGTH s9.vs_outcomes)` >>
  `LENGTH s8.vs_requests <= k /\ LENGTH s8.vs_outcomes <= k - LENGTH s8.vs_requests /\
   LENGTH s9.vs_requests + LENGTH s9.vs_outcomes <= k` by
    (simp[Abbr `k`, MAX_DEF] >> decide_tac) >>
  `~in_static_abort_prefix fn9 s9` by
    (drule raw_reachable_call_ctx >> simp[in_static_abort_prefix_def]) >>
  `(s8 with <|vs_gas_readings := s8.vs_gas_readings ++ pad;
              vs_outcomes := TAKE (k - LENGTH s8.vs_requests) s8.vs_outcomes|>) = s8_pad` by
    simp[TAKE_LENGTH_TOO_LONG, Abbr `s8_pad`, venom_state_component_equality] >>
  `create_halt_exempt
     (\fn' i u. lowered_mem_fact cpl.cp_max_static_eom (stage 9) fn' i u /\
                (X \/ inst_create_size_ok i u)) fn9 s9_pad` by
    (irule create_halt_exempt_full_outcomes >> qexists_tac `k` >>
     conj_tac >- simp[Abbr `s9_pad`] >>
     mp_tac (Q.INST [`C8` |-> `stage 8`, `C9` |-> `stage 9`, `k` |-> `k`,
       `view` |-> `o1_walk_view rpolicy 8`,
       `X` |-> `X`, `pad` |-> `pad`, `eom` |-> `cpl.cp_max_static_eom`]
       request_cut_window_evidence_cfg_norm) >>
     impl_tac
     >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
     simp[GSYM lowered_mem_fact_def, Abbr `s9_pad`, venom_state_fupdcanon]) >>
  suspend "cause"
QED

Resume focus_create_exempt_at_padded_stop[cause]:
  qpat_assum `raw_reachable vs0 (stage 9) fn9 inst9 s9`
    (assume_tac o CONJUNCT1 o MATCH_MP (SPEC_ALL raw_reachable_members)) >>
  `fn_inst_wf fn9` by
    (qpat_assum `o1_ctx_shape (stage 9)`
       (mp_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [o1_ctx_shape_def]) >>
     simp[EVERY_MEM, o1_fn_shape_def]) >>
  irule create_halt_exempt_mono >>
  conj_tac
  >- (qpat_assum `fn_inst_wf fn9` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `create_halt_exempt _ fn9 s9_pad`
    (EXISTS_TAC o hd o snd o strip_comb o concl) >>
  qpat_assum `Abbrev (s9_pad = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  BETA_TAC >>
  qpat_assum `Abbrev (X = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
    (qx_choosel_then [`f7`,`j7`,`w7`] (map_every assume_tac o CONJUNCTS)) ASSUME_TAC))
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disj1_tac >>
      qexistsl [`pre`,`supply`,`entry`,`stage`,`raw ++ [0w]`,`f7`,`j7`,`w7`] >>
      asm_rewrite_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj2_tac >> first_assum ACCEPT_TAC
QED

Finalise focus_create_exempt_at_padded_stop
