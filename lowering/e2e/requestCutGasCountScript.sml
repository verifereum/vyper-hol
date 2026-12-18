Theory requestCutGasCount
Ancestors
  guardRequestCutIdentity jointRequestCut contextPlanLayoutProps
  createHaltWindowInduction asmOptOwnReadTraceRecordingExit
  contextRawReachable contextCodegenRel e2eRequestCutDefs unitMemInv
  fnFrameSymbolicPrefix codegenSymRel o1PassLift ctxLookupAgree
  dftGasFromListLookup staticAbortDefs frameJointTrace venomWf
  list words arithmetic finite_map
  asmOptimizer asmOptNonemptyFinalizer asmFinalizerPrefixStatic
  asmDataEnv asmSymOwnStep asmRelocDataEnv fnPlanPlaceRevertPostamble
  asmWf asmSem asmIR asmFrameRel asmSymSem asmSpliceOwn asmOwnReadTrace
  codegenAsmStaticWf codegenAsmProgOk codegenEntryRel codegenLabelDisciplined codegenRequestPrefix
  stackOpSim stackPlanGen frameRawProjection frameOutcome callTrace rich_list
  e2eProducers e2eDefs e2eEntry e2eOptEntry loweringMemCorrect
  vyperLoweringCorrect ownSymSrcUnit gasFocusOptLabelFlow o1PipelineCorrect
  o1PassContract unitShapeDefs compileVyper createHaltRun createHaltDefs
  decodeAbortDefs decodeStopReach venomEffects venomCallOracleDefs venomExecSemantics venomExecProofs
  venomInst venomState extCallOracle ptrDiscipline
  o1PipelineCompose o1ComposeSupport o1FnScheduleDecompHelpers
  o1LabelFlowStaticContracts venomPipelineRunner fcgDefs fcgPostorder irSupply
  createHaltRunPin venomRunBounded

Theorem request_cut_trace_take:
  joint_trace vs0 ctx q0 evs qs qlast /\ j0 <= LENGTH evs ==>
  joint_trace vs0 ctx q0 (TAKE j0 evs) (TAKE j0 qs) (EL j0 (q0::qs))
Proof
  simp[joint_trace_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all joint_chain_split >>
  disch_then (qx_choose_then `u` (map_every assume_tac o CONJUNCTS)) >>
  `EL j0 (q0::qs) = u` by
    (qpat_assum `joint_chain ctx q0 (TAKE j0 evs) _ u`
       (mp_tac o MATCH_MP joint_chain_endpoint) >>
     simp[] >> Cases_on `j0` >> gvs[EL_TAKE]) >>
  asm_rewrite_tac[]
QED

Theorem opt_entry_state_own_count:
  !prog prog' cplan es.
    (opt_entry_state_own prog prog' cplan es).vs_requests = [] /\
    LENGTH (opt_entry_state_own prog prog' cplan es).vs_outcomes =
      LENGTH (call_requests es)
Proof
  simp[opt_entry_state_own_def, entry_venom_state_def, call_requests_def]
QED

Theorem request_cut_guard_before_j0:
  !ctx cplan vs0 lo eom k q0 evs qs qlast j0
   stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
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
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1) ctx) /\
    joint_trace vs0 ctx q0 evs qs qlast /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
    LENGTH u0.vs_requests <= k /\
    active_inst fn0 inst0 u0 /\
    ~MEM inst0.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT] /\
    ~in_decode_abort_prefix fn0 u0 /\
    ~in_static_abort_prefix fn0 u0 /\
    i < j0 /\
    EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    ~in_revert_forward fn1 s1 /\ focus_s7_symbolic_guard_own lo cplan fn1 inst1 s1
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `i <= j0 /\ i <= LENGTH evs` by decide_tac >>
  `s1.vs_requests <<= u0.vs_requests` by
    (irule joint_trace_requests_prefix >>
     qexistsl_tac [`ctx`, `G1`, `G0`, `PG1`, `PG0`, `evs`,
       `fn1`, `fn0`, `h1`, `h0`, `hs1`, `hs0`, `inst1`, `inst0`, `j0`, `i`,
       `om1`, `om0`, `oms1`, `oms0`, `qlast`, `q0`, `qs`, `stk1`, `stk0`, `tn1`,
       `tn0`, `vs0`] >> asm_rewrite_tac[]) >>
  `request_cut k s1` by
    (drule IS_PREFIX_LENGTH >> simp[request_cut_def] >> decide_tac) >>
  `joint_config_reachable vs0 ctx (JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1)` by
    metis_tac[joint_trace_reachable_at] >>
  drule_all joint_config_raw >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn1)` by
    (drule_all raw_reachable_wf >> simp[wf_function_def]) >>
  `~in_revert_forward fn1 s1` by
    (`joint_trace vs0 ctx q0 (TAKE j0 evs) (TAKE j0 qs)
        (JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0)` by
       (mp_tac request_cut_trace_take >> simp[]) >>
     `i <= LENGTH (TAKE j0 evs)` by simp[] >>
     `EL i (q0::TAKE j0 qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1` by
       (Cases_on `i` >> gvs[EL_TAKE]) >>
     irule joint_trace_nonforward_endpoint >> metis_tac[]) >>
  `~in_static_abort_prefix fn1 s1` by
    (CCONTR_TAC >> fs[in_static_abort_prefix_def, static_abort_at_def] >>
     qspecl_then [`j0`, `i`] (fn th => drule_all (GEN_ALL th)) joint_trace_static_prefix >>
     rpt strip_tac >> gvs[] >>
     fs[in_static_abort_prefix_def, static_abort_at_def]) >>
  `lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1` by
    (qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1. _ ==> lowered_mem_ok _ _ _ _ _ _`
       (qspecl_then [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`, `s1`,
         `oms1`, `om1`, `hs1`, `h1`] mp_tac) >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rewrite_tac[focus_s7_symbolic_guard_own_def] >> conj_tac
  >- (strip_tac >>
      `~decode_read_at fn1 inst1 s1` by
        (CCONTR_TAC >> fs[] >>
         `?bb. lookup_block s1.vs_current_bb fn1.fn_blocks = SOME bb` by
           metis_tac[decode_read_at_abort_prefix, in_decode_abort_prefix_def] >>
         pop_assum strip_assume_tac >>
         qspecl_then [`j0`, `i`] (fn th => drule_all (GEN_ALL th)) joint_trace_decode_read_suffix >>
         rpt strip_tac >> gvs[] >>
         metis_tac[decode_read_at_abort_prefix, decode_pure_suffix_abort_prefix]) >>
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
  qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1. _ ==> code_end_offset_ok _ _`
    (qspecl_then [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`, `s1`,
      `oms1`, `om1`, `hs1`, `h1`] mp_tac) >>
  impl_tac >- simp[] >>
  simp[code_end_offset_ok_def] >>
  simp[]
QED

Theorem request_cut_code_end_before_j0:
  !ctx vs0 eom k q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0.
    (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
       joint_trace vs0 ctx q0 evs qs qlast /\ j <= LENGTH evs /\
       EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
       request_cut k s /\ ~in_static_abort_prefix fn s /\
       (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
          i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
          lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1) ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) ctx) /\
    EVERY wf_function ctx.ctx_functions /\
    joint_trace vs0 ctx q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
    LENGTH u0.vs_requests <= k /\ ~in_static_abort_prefix fn0 u0 /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1) ==>
    !i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
      i < j0 /\
      EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
      request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
      code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1) ctx
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h. _`
    (qspecl_then [`q0`, `evs`, `qs`, `qlast`, `i`, `stk1`, `PG1`, `G1`, `tn1`,
                  `fn1`, `inst1`, `s1`, `oms1`, `om1`, `hs1`, `h1`] mp_tac) >>
  `i <= LENGTH evs` by decide_tac >>
  simp[] >> impl_tac >-
    (rpt gen_tac >> strip_tac >>
     `i' <= j0 /\ i' <= LENGTH evs` by decide_tac >>
     `s1'.vs_requests <<= u0.vs_requests` by
       (qspecl_then [`j0`, `i'`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`,
         `u0`, `oms0`, `om0`, `hs0`, `h0`]
         (fn th => drule_all (GEN_ALL th)) joint_trace_requests_prefix >> simp[]) >>
     `request_cut k s1'` by
       (drule IS_PREFIX_LENGTH >> simp[request_cut_def] >> decide_tac) >>
     `~in_static_abort_prefix fn1' s1'` by
       (`joint_config_reachable vs0 ctx (EL i' (q0::qs))` by
          metis_tac[joint_trace_reachable_at] >>
        `raw_reachable vs0 ctx fn1' inst1' s1'` by metis_tac[joint_config_raw] >>
        `ALL_DISTINCT (fn_labels fn1')` by
          (drule_all raw_reachable_wf >> simp[wf_function_def]) >>
        CCONTR_TAC >>
        qpat_x_assum `~~in_static_abort_prefix fn1' s1'`
          (strip_assume_tac o SIMP_RULE bool_ss [in_static_abort_prefix_def, static_abort_at_def]) >>
        qspecl_then [`j0`, `i'`] (fn th => drule_all (GEN_ALL th)) joint_trace_static_prefix >>
        strip_tac >> gvs[] >> fs[in_static_abort_prefix_def, static_abort_at_def] >>
        qpat_x_assum `!j. ~static_abort_pair _ _ j` (qspec_then `j` mp_tac) >>
        simp[]) >>
     qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1. _ ==> lowered_mem_ok _ _ _ _ _ _`
       (qspecl_then [`i'`, `stk1'`, `PG1'`, `G1'`, `tn1'`, `fn1'`, `inst1'`, `s1'`,
         `oms1'`, `om1'`, `hs1'`, `h1'`] mp_tac) >> simp[]) >>
  simp[]
QED

Theorem request_cut_not_revert_forward[local]:
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb u.vs_inst_idx = SOME i /\
  ~MEM i.inst_opcode [RETURNDATACOPY; REVERT] ==>
  ~in_revert_forward fn u
Proof
  simp[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
  metis_tac[]
QED

Theorem request_cut_pipeline_shape[local]:
  o1PipelineCorrect$o1_pipeline rp unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\ entry_fn_first out.po_unit.cu_context
Proof
  rewrite_tac[o1PipelineCorrectTheory.o1_pipeline_def] >> strip_tac >>
  drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  drule unit_labels_wf_namespace >> strip_tac >>
  `entry_fn_first pre.cu_context` by metis_tac[source_entry_first, entry_fn_first_names] >>
  mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`]
    o1_walk_callee_first) >> simp[] >> strip_tac >>
  `o1_ctx_shape (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
   ALL_DISTINCT (unit_label_namespace (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)))` by
    metis_tac[o1_ctx_shape_prune] >>
  `entry_fn_first (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
    (simp[prune_unit_fcg_unreachable_def] >>
     irule entry_fn_first_filter >> simp[] >>
     metis_tac[fcg_analyze_entry_reachable, o1_ctx_shape_wf]) >>
  fs[run_callee_first_def] >>
  drule_at (Pat `run_named_fn_schedules _ _ _ _ _ _ = _`)
    (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  impl_tac >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every] >>
  strip_tac >>
  qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> _`
    (qspec_then `LENGTH o1_fn_passes` mp_tac) >>
  simp[] >> metis_tac[entry_fn_first_names]
QED

Theorem request_cut_codegen_setup:
  !rpolicy unit out prog cplan fin prog' vs0 es.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
    label_flow_own_ok unit.cu_context /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "code_end") inst.inst_operands) /\
    EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                      ds.ds_items) unit.cu_data_segment /\
    ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    vs0.vs_code = assemble prog' ++ vs0.vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs0
      (entry_asm_state vs0 es) /\
    asm_frame_rel prog' vs0.vs_data_section es (entry_asm_state vs0 es) es ==>
    unit_shape_ok out.po_unit /\
    codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cplan /\
    focus_s7_symbolic_context_own T out.po_unit prog /\
    asm_static_wf prog /\
    asm_frame_prog_ok prog' /\
    code_labels_agree prog (lo_reloc prog prog') /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM (asm_data_env prog' vs0.vs_code)) /\
    asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code) vs0.vs_code /\
    vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all request_cut_pipeline_shape >> strip_tac >>
  `unit_shape_ok out.po_unit` by metis_tac[o1_ctx_shape_unit_shape_ok] >>
  `codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cplan` by
    (irule o1_pipeline_codegen_obligations >>
     simp[codegen_memory_obligations_def] >> metis_tac[]) >>
  drule_all focus_opt_label_flow_own >> strip_tac >>
  drule_all o1_pipeline_sym_unit_static_ok >> strip_tac >>
  `asm_static_wf prog` by
    metis_tac[codegen_context_obligations_def, codegen_asm_static_wf] >>
  qspecl_then [`fin`, `rpolicy`, `prog`, `prog'`, `vs0.vs_data_section`]
    mp_tac finalizer_prefix_static >>
  (impl_tac >- simp[]) >> strip_tac >>
  mp_tac (Q.INST [`p` |-> `prog`, `q` |-> `prog'`, `code` |-> `vs0.vs_code`] lo_reloc_data_env) >>
  (impl_tac >- simp[]) >> strip_tac >>
  gvs[focus_s7_symbolic_context_own_def, lo_reloc_code_labels_agree] >>
  fs[codegen_asm_entry_rel_reloc_def]
QED

Theorem request_cut_window_codegen_walk:
  !j Q bb fn s eom cplan ctx.
    generate_context_plan ctx = SOME cplan /\ max_live_eom ctx = SOME eom /\
    s.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY inst_wf bb.bb_instructions /\
    create_halt_run (\fn i u. lowered_mem_fact eom ctx fn i u /\ Q fn i u) fn bb j {} s ==>
    create_halt_run
      (\fn i u. (decode_read_at fn i u \/ source_memory_reads_disjoint cplan i u) /\ Q fn i u)
      fn bb j {} s
Proof
  rpt gen_tac >> strip_tac >>
  drule generate_context_plan_spill_gap >> strip_tac >> gvs[] >>
  irule create_halt_run_mono >> simp[] >>
  qexistsl_tac [`\fn i u. lowered_mem_fact cplan.cp_max_static_eom ctx fn i u /\ Q fn i u`, `{}`] >>
  simp[] >>
  rpt strip_tac >>
  `~in_revert_forward fn u` by
    (irule request_cut_not_revert_forward >> qexistsl_tac [`bb`, `i`] >> simp[]) >>
  Cases_on `decode_read_at fn i u` >> simp[] >>
  `w2n u.vs_initial_fmp = cplan.cp_initial_fmp` by gvs[w2n_n2w, LESS_MOD] >>
  irule lowered_reads_disjoint >>
  qexistsl_tac [`ctx`, `cplan.cp_max_static_eom`, `cplan.cp_initial_fmp`, `fn`] >>
  fs[lowered_mem_fact_def] >>
  metis_tac[]
QED

fun window_exit env own = ``
  \p r.
    ((?out. r = SymRevert out /\ out.sym_base.as_requests <<= RQ) \/
     (?out. r = SymFault out /\ out.sym_base.as_requests <<= RQ) \/
     (?c c' v off stk.
        r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val (SZ:bytes32) :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p ^env ^own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
    (?a. r = SymOK a /\ a.sym_base.as_pc < LENGTH p /\
         EL a.sym_base.as_pc p = AsmOp "GAS" /\ a.sym_base.as_gas_readings = [])``;

val window_induction = ``
  !rpolicy unit cpl prog lo env vs0 es0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0
   ast0 ss0 bb j n pad.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
    codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
    codegen_asm_entry_rel_reloc lo cpl prog vs0 (entry_asm_state vs0 es0) /\
    code_labels_agree prog lo /\
    (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
    asm_data_env_lo_ok lo prog env vs0.vs_code /\
    focus_s7_symbolic_context_own T unit prog /\
    joint_config_reachable vs0 unit.cu_context
      (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) /\
    normal_frame_symbolic_plan_own T lo env vs0.vs_code rpolicy unit cpl prog vs0 es0
      (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) ast0 ss0 /\
    lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
    create_halt_run (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cpl i u)
      fn0 bb j {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad;
                            vs_outcomes := TAKE n s0.vs_outcomes|>) /\
    n < LENGTH s0.vs_outcomes ==>
    ((LENGTH (FILTER (\i. i.inst_opcode = GAS)
          (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
        <= LENGTH s0.vs_gas_readings) ==>
     ?ht RQ SZ rq RD.
       asm_own_read_trace ^(window_exit ``env:string |-> word8 list`` ``vs0.vs_code``)
         (\a. T) prog env vs0.vs_code ht ss0 /\
       create_halt_run (\fn (i:instruction) st.
         (decode_read_at fn i st \/ source_memory_reads_disjoint cpl i st) /\
         (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
          st.vs_gas_readings = RD ++ pad /\
          ?value off.
            eval_operand (EL 0 i.inst_operands) st = SOME value /\
            eval_operand (EL 1 i.inst_operands) st = SOME off /\
            venom_create_request st value off SZ
              (if i.inst_opcode = CREATE then NONE
               else eval_operand (EL 3 i.inst_operands) st) = rq))
         fn0 bb j {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad;
                               vs_outcomes := TAKE n s0.vs_outcomes|>)) /\
    (~(LENGTH (FILTER (\i. i.inst_opcode = GAS)
          (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
        <= LENGTH s0.vs_gas_readings) ==>
     ?ht RQ. LENGTH RQ <= LENGTH s0.vs_requests + n /\
       !SZ rq RD. asm_own_read_trace ^(window_exit ``env:string |-> word8 list`` ``vs0.vs_code``)
         (\a. T) prog env vs0.vs_code ht ss0)``;

Theorem request_cut_window_outcomes:
  !vs0 C q0 evs qs q j0 stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 k.
    joint_trace vs0 C q0 evs qs q /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
    vs0.vs_requests = [] /\
    LENGTH u0.vs_requests <= k /\ k < LENGTH vs0.vs_outcomes ==>
    k - LENGTH u0.vs_requests < LENGTH u0.vs_outcomes
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all request_cut_trace_take >> simp[] >> strip_tac >>
  drule (SIMP_RULE (srw_ss()) [record_request_def] joint_trace_recorded_oracle_drop) >>
  strip_tac >> asm_rewrite_tac [LENGTH, SUB_0, LENGTH_DROP] >> decide_tac
QED

val window_lineup = ``
  !fin rp prog prog' (E:asm_state) env data es0 h k RQ SZ rq RD.
    (fin IN accepted_finalizers /\ fin rp prog = SOME prog' /\
     asm_static_wf prog /\ E.as_pc = 0 /\
     env = asm_data_env prog' E.as_code /\
     asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code /\
     asm_frame_prog_ok prog' /\ asm_frame_rel prog' data es0 E es0 /\
     asm_own_read_trace ^(window_exit ``env:string |-> word8 list`` ``(E:asm_state).as_code``)
       (\a. T) prog env E.as_code h (sym_init E) /\
     k < LENGTH (call_requests es0) /\ LENGTH RQ <= k) /\
    (run_call es0 = SOME (r0,final) /\ ~frame_resource_starved es0 r0 final) ==>
    ?m cb cb'.
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
        prog' m E = AsmOK cb /\
      asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
        prog' (m + 1) E = AsmOK cb' /\
      LENGTH cb.as_requests = LENGTH RQ /\ cb.as_gas_readings = RD /\
      cb'.as_requests = RQ ++ [rq]``;

fun close_term t = list_mk_forall (free_vars t, t);

val window_lineup_thm =
  GENL (free_vars (concl accepted_finalizer_read_trace_recording_exit))
    accepted_finalizer_read_trace_recording_exit;

Theorem request_cut_window_lineup[local]:
  ^(close_term window_lineup) /\
  fin IN accepted_finalizers /\ fin rp prog = SOME prog' /\
  asm_static_wf prog /\ asm_frame_prog_ok prog' /\
  asm_frame_rel prog' vs0.vs_data_section es (entry_asm_state vs0 es) es /\
  run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' /\
  k < LENGTH (call_requests es) /\ LENGTH RQ <= k /\
  asm_own_read_trace ^(window_exit ``asm_data_env prog' vs0.vs_code`` ``vs0.vs_code``)
    (\a. T) prog (asm_data_env prog' vs0.vs_code) vs0.vs_code h
    (sym_init (entry_asm_state vs0 es)) ==>
  ?m c.
    asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
      prog' m (entry_asm_state vs0 es) = AsmOK c /\
    c.as_requests = RQ ++ [rq]
Proof
  strip_tac >>
  `asm_static_wf prog'` by
    (qspecl_then [`fin`, `rp`, `prog`, `prog'`, `vs0.vs_data_section`]
       mp_tac finalizer_prefix_static >> simp[]) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog'
     (asm_data_env prog' vs0.vs_code) vs0.vs_code` by
    simp[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  `(entry_asm_state vs0 es).as_pc = 0 /\
   (entry_asm_state vs0 es).as_code = vs0.vs_code` by simp[entry_asm_state_def] >>
  qpat_x_assum `^(close_term window_lineup)`
    (qspecl_then [`es'`, `r`, `fin`, `rp`, `prog`, `prog'`, `entry_asm_state vs0 es`,
      `asm_data_env prog' vs0.vs_code`, `vs0.vs_data_section`, `es`, `h`, `k`,
      `RQ`, `SZ`, `rq`, `RD`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`m`, `cb`, `cb'`] strip_assume_tac) >>
  qexistsl_tac [`m + 1`, `cb'`] >> simp[]
QED

Theorem request_cut_window_entry:
  EVERY wf_function ctx.ctx_functions /\
  joint_trace vs0 ctx q0 evs qs qlast /\
  j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
  lookup_block u0.vs_current_bb fn0.fn_blocks = SOME bb /\
  ~lowered_mem_ok eom (w2n u0.vs_initial_fmp) ctx fn0 inst0 u0 /\
  ~u0.vs_call_ctx.cc_static ==>
  get_instruction bb u0.vs_inst_idx = SOME inst0 /\
  active_inst fn0 inst0 u0 /\ ~in_static_abort_prefix fn0 u0 /\
  ~in_decode_abort_prefix fn0 u0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all joint_trace_reachable_at >> simp[] >> strip_tac >>
  drule_all joint_config_raw >> strip_tac >>
  `active_inst fn0 inst0 u0` by metis_tac[raw_reachable_active] >>
  `wf_function fn0` by metis_tac[raw_reachable_wf] >>
  `get_instruction bb u0.vs_inst_idx = SOME inst0` by
    (drule_all wf_active_lookup >> simp[]) >>
  asm_rewrite_tac[] >>
  conj_tac >- fs[in_static_abort_prefix_def] >>
  simp[in_decode_abort_prefix_def] >> strip_tac >>
  Cases_on `MEM inst0.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (`decode_read_at fn0 inst0 u0` by simp[decode_read_at_def] >>
      fs[lowered_mem_ok_def]) >>
  `u0.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL u0.vs_inst_idx bb.bb_instructions = inst0` by fs[get_instruction_def] >>
  `pure_decode_run (DROP u0.vs_inst_idx bb.bb_instructions) u0` by
    fs[decode_abort_prefix_at_def] >>
  drule_all decode_suffix_pure_head >> strip_tac >>
  `inst_mem_ranges inst0 u0 = []` by
    fs[pure_decode_opcode_def, operand_only_opcode_def, inst_mem_ranges_def,
       source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def] >>
  fs[lowered_mem_ok_def]
QED

Theorem request_cut_window_start_opcode:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s /\
  create_halt_run M fn bb j {} (s with <|vs_gas_readings := gs; vs_outcomes := outs|>) ==>
  ~MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[] >> rpt conj_tac >> strip_tac
  >- (qpat_x_assum `create_halt_run _ _ _ _ _ _` mp_tac >>
      simp[Once create_halt_run_def, write_effects_def, all_effects_def, empty_effects_def])
  >- fs[lowered_mem_ok_def, inst_mem_ranges_def, source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def] >>
  qpat_x_assum `create_halt_run _ _ _ _ _ _` mp_tac >>
  simp[Once create_halt_run_def, block_step_def, is_terminator_def] >>
  Cases_on `step_inst_base inst (s with <|vs_gas_readings := gs; vs_outcomes := outs|>)` >>
  gvs[]
QED

Theorem excuse_surplus_premises_from_excuse:
  !h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0 qlast evs eom s0 qs q0 j0 prog'
      prog vs0 cpl unit.
    generate_context_plan unit.cu_context = SOME cpl /\
    codegen_context_obligations (\_0 _1 _2 _3. F) unit.cu_context cpl /\
    vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp /\
    (!l. FLOOKUP vs0.vs_labels l =
         OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) /\
    (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
       i < j0 /\
       EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
       request_cut (LENGTH s0.vs_requests) s1 /\ ~in_static_abort_prefix fn1 s1 ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1)
         unit.cu_context) /\ max_live_eom unit.cu_context = SOME eom /\
    joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    (!i stk PG G tn fn inst s oms om hs h.
       i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
       lowered_mem_fact eom unit.cu_context fn inst s /\
       inst_create_size_ok inst s) /\
    ~lowered_mem_fact eom unit.cu_context fn0 inst0 s0 /\
    create_halt_exempt
      (\fn' i u.
         lowered_mem_fact eom unit.cu_context fn' i u /\ inst_create_size_ok i u)
      fn0 s0 ==>
    ?j bb.
      lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
      create_halt_run
        (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v)
        fn0 bb j {} s0 /\
      (?RQ SZ rq RD.
         create_halt_run
           (\fn inst s.
              (decode_read_at fn inst s \/
               source_memory_reads_disjoint cpl inst s) /\
              (s.vs_inst_idx = j ==>
               s.vs_requests = RQ /\
               eval_operand (EL 2 inst.inst_operands) s = SOME SZ /\
               s.vs_gas_readings = RD ++ [] /\
               ?value off.
                 eval_operand (EL 0 inst.inst_operands) s = SOME value /\
                 eval_operand (EL 1 inst.inst_operands) s = SOME off /\
                 venom_create_request s value off SZ
                   (if inst.inst_opcode = CREATE then NONE
                    else eval_operand (EL 3 inst.inst_operands) s) = rq)) fn0 bb j
           {}
           (s0 with
            <|vs_gas_readings := s0.vs_gas_readings ++ [];
              vs_outcomes := TAKE (LENGTH s0.vs_outcomes) s0.vs_outcomes|>) /\
         w2n SZ <= 2 * max_code_size) /\
      joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         ~in_revert_forward fn s /\
         focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s) /\
      (!i stk PG G tn fn inst s oms om hs h.
         i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
         inst_create_size_ok inst s) /\
      EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `C = unit.cu_context` >>
  fs[create_halt_exempt_def] >>
  `EVERY wf_function C.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def, EVERY_MEM] >>
  `raw_reachable vs0 C fn0 inst0 s0` by
    (drule_all joint_trace_reachable_at >> simp[] >>
     metis_tac[joint_config_raw]) >>
  `s0.vs_initial_fmp = n2w cpl.cp_initial_fmp` by
    metis_tac[raw_reachable_initial_fmp] >>
  `EVERY inst_wf bb.bb_instructions` by
    (`MEM fn0 C.ctx_functions /\ MEM bb fn0.fn_blocks` by
       metis_tac[raw_reachable_members, lookup_block_MEM] >>
     fs[codegen_context_obligations_def, codegen_ready_def, EVERY_MEM] >>
     qpat_assum `!fn. MEM fn C.ctx_functions ==> codegen_ready_fn fn`
       (qspec_then `fn0` (mp_tac o REWRITE_RULE [codegen_ready_fn_def, fn_inst_wf_def])) >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `M = \fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cpl i u` >>
  `create_halt_run (\fn i u. M fn i u /\ inst_create_size_ok i u) fn0 bb j {} s0` by
    (qspecl_then [`j`, `\fn i u. inst_create_size_ok i u`, `bb`, `fn0`, `s0`,
       `eom`, `cpl`, `C`] mp_tac request_cut_window_codegen_walk >>
     simp[Abbr `M`]) >>
  `create_halt_run M fn0 bb j {} s0` by
    (irule create_halt_run_mono >> simp[] >>
     first_assum (irule_at Any) >> simp[]) >>
  `~lowered_mem_ok eom (w2n s0.vs_initial_fmp) C fn0 inst0 s0` by
    fs[lowered_mem_fact_def] >>
  drule_all request_cut_window_entry >> strip_tac >>
  `~MEM inst0.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (mp_tac (Q.INST [`s` |-> `s0`, `inst` |-> `inst0`, `fn` |-> `fn0`,
       `ctx` |-> `C`, `gs` |-> `s0.vs_gas_readings`, `outs` |-> `s0.vs_outcomes`]
       request_cut_window_start_opcode) >>
     simp[venom_state_fupdcanon]) >>
  qexists_tac `j` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (drule_all (BETA_RULE (Q.INST [`M` |-> `M`] (SPEC_ALL create_halt_run_pin_size))) >>
      simp[Abbr `M`, venom_state_fupdcanon])
  >-
    (map_every qx_gen_tac [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`,
       `inst1`, `s1`, `oms1`, `om1`, `hs1`, `h1`] >> strip_tac >>
     qspecl_then [`C`, `cpl`, `vs0`, `lo_reloc prog prog'`, `eom`, `LENGTH s0.vs_requests`,
       `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`,
       `s0`, `oms0`, `om0`, `hs0`, `h0`, `i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`,
       `inst1`, `s1`, `oms1`, `om1`, `hs1`, `h1`] mp_tac request_cut_guard_before_j0 >>
     simp[GSYM lowered_mem_fact_def] >>
     impl_tac >-
       (conj_tac >-
          (rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >> simp[]) >>
        first_assum ACCEPT_TAC) >>
     simp[]) >>
  rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >> simp[]
QED

val count_at_request_cut = close_term ``
  (fin IN accepted_finalizers /\
   supported_program tops /\ source_typing_ok tops am tx /\
   lower_vyper_runtime_unit tops rpolicy = SOME unit /\
   o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
   codegen_assembly rpolicy out.po_unit = SOME prog /\
   generate_context_plan out.po_unit.cu_context = SOME cplan /\
   fin rpolicy prog = SOME prog' /\
   call_state_rel tops (assemble prog') am tx es /\
   run_call es = SOME (r,es') /\ ~frame_resource_starved es r es' /\
   vs0 = opt_entry_state_own prog prog' cplan es /\
   raw_safe_rq_upto D 0 k unit.cu_context vs /\
   ctx_rq_upto D k unit.cu_context out.po_unit.cu_context vs vs0 /\
   (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
     mem_inv (\ctx fn inst u.
       (request_cut k u /\ ~in_static_abort_prefix fn u) ==>
       lowered_mem_ok eom (w2n u.vs_initial_fmp) ctx fn inst u \/
       ?pad. create_halt_exempt (lowered_mem_fact eom ctx) fn
         (u with <|vs_gas_readings := u.vs_gas_readings ++ pad;
                   vs_outcomes := TAKE (k - LENGTH u.vs_requests) u.vs_outcomes|>))
       out.po_unit.cu_context vs0) /\
   code_end_offset_ok (\ctx fn inst u.
     raw_reachable vs0 ctx fn inst u /\
     request_cut k u /\ ~in_static_abort_prefix fn u) out.po_unit.cu_context /\
   raw_reachable vs unit.cu_context fn inst s /\
   inst.inst_opcode <> INVOKE /\ LENGTH s.vs_requests = k /\
   step_inst fuel unit.cu_context inst s = OK s' /\
   k < LENGTH s'.vs_requests) /\
  max_live_eom out.po_unit.cu_context = SOME eom /\
  joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
  LENGTH u0.vs_requests <= k /\ k < LENGTH (call_requests es) /\
  (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    i < j0 /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
    request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) /\
  j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
  ~lowered_mem_ok eom (w2n u0.vs_initial_fmp) out.po_unit.cu_context fn0 inst0 u0 /\
  ~u0.vs_call_ctx.cc_static /\
  lookup_block u0.vs_current_bb fn0.fn_blocks = SOME bb /\
  create_halt_run (lowered_mem_fact eom out.po_unit.cu_context) fn0 bb j {}
    (u0 with <|vs_gas_readings := u0.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH u0.vs_requests) u0.vs_outcomes|>) ==>
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (j - u0.vs_inst_idx) (DROP u0.vs_inst_idx bb.bb_instructions)))
  <= LENGTH u0.vs_gas_readings``;

Theorem request_cut_gas_count:
  ^count_at_request_cut
Proof
  map_every assume_tac
    [create_window_induction, window_lineup_thm] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?art. check_contract F am.layouts tx.target [(NONE, tops)] = SOME art` by
    fs[source_typing_ok_def] >>
  drule_all lower_vyper_runtime_unit_checked_source_shape >> strip_tac >>
  drule_all lower_vyper_runtime_unit_defs_reach_uses >> strip_tac >>
  drule_all lower_vyper_runtime_unit_sym_src_ok_own >> strip_tac >>
  `assemble prog' <> []` by
    (Cases_on `fin = asm_opt_finalizer` >- metis_tac[codegen_assembly_finalizer_nonempty] >>
     `fin = K SOME` by fs[accepted_finalizers_def] >>
     gvs[combinTheory.K_THM] >>
     metis_tac[codegen_assembly_nonempty]) >>
  qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `es`, `cplan`]
    mp_tac opt_entry_asm_rels_own >>
  (impl_tac >- simp[]) >>
  disch_then (fn th =>
    qpat_assum `vs0 = opt_entry_state_own _ _ _ _` (fn eq =>
      strip_assume_tac (REWRITE_RULE [GSYM eq] th))) >>
  drule_all request_cut_codegen_setup >> strip_tac >>
  qpat_x_assum `vs0.vs_code = assemble prog' ++ vs0.vs_data_section` kall_tac >>
  `EVERY wf_function out.po_unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def, EVERY_MEM] >>
  drule_all request_cut_window_entry >> strip_tac >>
  drule_all request_cut_window_start_opcode >> strip_tac >>
  qabbrev_tac `lo = lo_reloc prog prog'` >>
  qabbrev_tac `env = asm_data_env prog' vs0.vs_code` >>
  qabbrev_tac `qwindow = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0` >>
  `joint_config_reachable vs0 out.po_unit.cu_context qwindow` by
    metis_tac[joint_trace_reachable_at] >>
  `?prefix_len ast0 ss0.
     sym_steps_own prog env vs0.vs_code prefix_len (sym_init (entry_asm_state vs0 es)) = SymOK ss0 /\
     normal_frame_symbolic_plan_own T lo env vs0.vs_code rpolicy out.po_unit cplan prog vs0 es
       qwindow ast0 ss0` by
    (mp_tac (Q.INST [`unit` |-> `out.po_unit`, `cpl` |-> `cplan`, `es0` |-> `es`,
       `qlast` |-> `qlast`]
       (Q.SPECL [`T`, `lo`, `vs0.vs_code`, `j0`] normal_frame_symbolic_trace_prefix_own)) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
         map_every qx_gen_tac [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`,
           `s1`, `oms1`, `om1`, `hs1`, `h1`] >> strip_tac >>
         qspecl_then [`out.po_unit.cu_context`, `cplan`, `vs0`, `lo`, `eom`, `k`,
           `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`,
           `inst0`, `u0`, `oms0`, `om0`, `hs0`, `h0`, `i`, `stk1`, `PG1`, `G1`,
           `tn1`, `fn1`, `inst1`, `s1`, `oms1`, `om1`, `hs1`, `h1`]
           mp_tac request_cut_guard_before_j0 >>
         (impl_tac >-
           (rpt conj_tac >> fs[Abbr `qwindow`] >>
            rpt gen_tac >> strip_tac >>
            rename1 `EL idx (q0::qs) = JointConfig _ _ _ _ fn' inst' u _ _ _ _` >>
            `idx <= LENGTH evs` by decide_tac >>
            `joint_config_reachable vs0 out.po_unit.cu_context (EL idx (q0::qs))` by
              metis_tac[joint_trace_reachable_at] >>
            `raw_reachable vs0 out.po_unit.cu_context fn' inst' u` by
              metis_tac[joint_config_raw] >>
            simp[code_end_offset_ok_def] >>
            map_every qx_gen_tac [`dst`, `x`, `sz`, `src`, `codeBase`] >> strip_tac >>
            qpat_assum `code_end_offset_ok _ _`
              (qspecl_then [`fn'`, `inst'`, `u`, `dst`, `x`, `sz`, `src`, `codeBase`] mp_tac o
               REWRITE_RULE [code_end_offset_ok_def]) >>
            qpat_x_assum `vs0 = opt_entry_state_own _ _ _ _` SUBST_ALL_TAC >>
            simp[])) >> simp[]) >>
     simp[sym_steps_mode_def] >> metis_tac[]) >>
  `raw_reachable vs0 out.po_unit.cu_context fn0 inst0 u0` by
    metis_tac[joint_config_raw, markerTheory.Abbrev_def] >>
  `EVERY inst_wf bb.bb_instructions` by
    (`MEM fn0 out.po_unit.cu_context.ctx_functions` by metis_tac[raw_reachable_members] >>
     `MEM bb fn0.fn_blocks` by metis_tac[lookup_block_MEM] >>
     fs[codegen_context_obligations_def, codegen_ready_def, EVERY_MEM] >>
     qpat_assum `!fn. MEM fn out.po_unit.cu_context.ctx_functions ==> codegen_ready_fn fn`
       (qspec_then `fn0` (mp_tac o REWRITE_RULE [codegen_ready_fn_def, fn_inst_wf_def])) >>
     simp[] >> metis_tac[]) >>
  `u0.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
    metis_tac[raw_reachable_initial_fmp] >>
  qabbrev_tac `n = k - LENGTH u0.vs_requests` >>
  `create_halt_run (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cplan i u)
     fn0 bb j {} (u0 with <|vs_gas_readings := u0.vs_gas_readings ++ pad;
                           vs_outcomes := TAKE n u0.vs_outcomes|>)` by
    (qspecl_then [`j`, `\fn i u. T`, `bb`, `fn0`,
       `u0 with <|vs_gas_readings := u0.vs_gas_readings ++ pad;
                  vs_outcomes := TAKE n u0.vs_outcomes|>`,
       `eom`, `cplan`, `out.po_unit.cu_context`]
       (mp_tac o CONV_RULE (DEPTH_CONV ETA_CONV) o SIMP_RULE bool_ss [])
       request_cut_window_codegen_walk >>
     fs[Abbr `n`]) >>
  `vs0.vs_requests = [] /\ LENGTH vs0.vs_outcomes = LENGTH (call_requests es)` by
    (qpat_assum `vs0 = opt_entry_state_own _ _ _ _` (fn th => rewrite_tac[th]) >>
     simp[opt_entry_state_own_count]) >>
  `n < LENGTH u0.vs_outcomes` by
    (qspecl_then [`vs0`, `out.po_unit.cu_context`, `q0`, `evs`, `qs`, `qlast`,
       `j0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `u0`, `oms0`, `om0`,
       `hs0`, `h0`, `k`] mp_tac request_cut_window_outcomes >>
     fs[Abbr `n`, Abbr `qwindow`]) >>
  CCONTR_TAC >>
  qpat_x_assum `^window_induction`
    (qspecl_then [`rpolicy`, `out.po_unit`, `cplan`, `prog`, `lo`, `env`, `vs0`, `es`, `stk0`,
      `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `u0`, `oms0`, `om0`, `hs0`, `h0`, `ast0`, `ss0`,
      `bb`, `j`, `n`, `pad`] mp_tac) >>
  (impl_tac >- fs[Abbr `qwindow`]) >>
  disch_then (fn th => first_assum
    (qx_choosel_then [`ht`, `RQ`] strip_assume_tac o MATCH_MP (CONJUNCT2 th))) >>
  `LENGTH RQ <= k` by (fs[Abbr `n`] >> decide_tac) >>
  `!rq. ?m c.
     asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
       prog' m (entry_asm_state vs0 es) = AsmOK c /\
     c.as_requests = RQ ++ [rq]` by
    (gen_tac >>
     match_mp_tac (Q.INST [`SZ` |-> `ARB:bytes32`, `RD` |-> `[]:bytes32 list`, `h` |-> `ht`,
        `k` |-> `k`, `rp` |-> `rpolicy`, `r` |-> `r`, `es'` |-> `es'`]
        request_cut_window_lineup) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `vs0 = opt_entry_state_own _ _ _ _` kall_tac >>
     asm_simp_tac bool_ss [] >>
     qpat_x_assum `!SZ rq RD. asm_own_read_trace _ _ _ _ _ _ _`
       (qspecl_then [`ARB:bytes32`, `rq`, `[]:bytes32 list`] assume_tac) >>
     qpat_x_assum `Abbrev (env = _)` (SUBST_ALL_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     irule asm_own_read_trace_prepend >>
     qexistsl_tac [`prefix_len`, `ss0`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!rq. ?m c. _` (fn th =>
    qspec_then `(ARB:call_request) with cr_gas := NONE` strip_assume_tac th >>
    qspec_then `(ARB:call_request) with cr_gas := SOME (g:num)` strip_assume_tac th) >>
  `((ARB:call_request) with cr_gas := NONE) = (ARB with cr_gas := SOME g)` by
    metis_tac[request_cut_recorded_requests_unique] >>
  pop_assum (mp_tac o AP_TERM ``call_request_cr_gas``) >> simp[]
QED
