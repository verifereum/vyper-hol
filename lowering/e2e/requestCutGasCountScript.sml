Theory requestCutGasCount
Ancestors
  guardRequestCutIdentity jointRequestCut contextPlanLayoutProps
  contextRawReachable contextCodegenRel e2eRequestCutDefs unitMemInv
  fnFrameSymbolicPrefix codegenSymRel o1PassLift ctxLookupAgree
  dftGasFromListLookup staticAbortDefs frameJointTrace venomWf
  list words arithmetic finite_map
  asmOptimizer asmOptNonemptyFinalizer asmFinalizerPrefixStatic
  asmDataEnv asmSymOwnStep asmRelocDataEnv fnPlanPlaceRevertPostamble
  asmWf asmSem asmIR asmFrameRel asmSymSem asmSpliceOwn asmOwnReadTrace
  codegenAsmStaticWf codegenEntryRel codegenLabelDisciplined codegenRequestPrefix
  stackOpSim stackPlanGen frameRawProjection frameOutcome callTrace rich_list
  e2eProducers e2eDefs e2eEntry e2eOptEntry loweringMemCorrect
  vyperLoweringCorrect ownSymSrcUnit gasFocusOptLabelFlow o1PipelineCorrect
  o1PassContract unitShapeDefs compileVyper createHaltRun createHaltDefs
  decodeAbortDefs venomCallOracleDefs venomExecSemantics venomExecProofs
  venomInst venomState extCallOracle ptrDiscipline
  o1PipelineCompose o1ComposeSupport o1FnScheduleDecompHelpers
  o1LabelFlowStaticContracts venomPipelineRunner fcgDefs fcgPostorder irSupply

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

Theorem request_cut_codegen_setup_opt[local]:
  supported_program tops /\ source_typing_ok tops am tx /\
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  generate_context_plan out.po_unit.cu_context = SOME cplan /\
  asm_opt_finalizer rpolicy prog = SOME prog' /\
  call_state_rel tops (assemble prog') am tx es /\
  vs0 = opt_entry_state_own prog prog' cplan es ==>
  unit_shape_ok out.po_unit /\
  codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cplan /\
  focus_s7_symbolic_context_own T out.po_unit prog /\
  asm_static_wf prog /\
  asm_frame_prog_ok prog' /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs0
    (entry_asm_state vs0 es) /\
  asm_frame_rel prog' vs0.vs_data_section es (entry_asm_state vs0 es) es /\
  code_labels_agree prog (lo_reloc prog prog') /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM (asm_data_env prog' vs0.vs_code)) /\
  asm_data_env_lo_ok (lo_reloc prog prog') prog (asm_data_env prog' vs0.vs_code) vs0.vs_code /\
  vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l))
Proof
  strip_tac >>
  `?art. check_contract F am.layouts tx.target [(NONE, tops)] = SOME art` by
    fs[source_typing_ok_def] >>
  drule_all lower_vyper_runtime_unit_checked_source_shape >> strip_tac >>
  drule_all lower_vyper_runtime_unit_defs_reach_uses >> strip_tac >>
  drule_all request_cut_pipeline_shape >> strip_tac >>
  `unit_shape_ok out.po_unit` by metis_tac[o1_ctx_shape_unit_shape_ok] >>
  `codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cplan` by
    (irule o1_pipeline_codegen_obligations >>
     simp[codegen_memory_obligations_def] >> metis_tac[]) >>
  drule_all lower_vyper_runtime_unit_sym_src_ok_own >> strip_tac >>
  drule_all focus_opt_label_flow_own >> strip_tac >>
  drule_all o1_pipeline_sym_unit_static_ok >> strip_tac >>
  `asm_static_wf prog` by
    metis_tac[codegen_context_obligations_def, codegen_asm_static_wf] >>
  `assemble prog' <> []` by metis_tac[codegen_assembly_finalizer_nonempty] >>
  qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `es`, `cplan`]
    mp_tac opt_entry_asm_rels_own >>
  (impl_tac >- simp[]) >> strip_tac >>
  qspecl_then [`asm_opt_finalizer`, `rpolicy`, `prog`, `prog'`, `vs0.vs_data_section`]
    mp_tac finalizer_prefix_static >>
  (impl_tac >- simp[accepted_finalizers_def]) >> strip_tac >>
  mp_tac (Q.INST [`p` |-> `prog`, `q` |-> `prog'`, `code` |-> `vs0.vs_code`] lo_reloc_data_env) >>
  (impl_tac >- simp[]) >> strip_tac >>
  gvs[focus_s7_symbolic_context_own_def, lo_reloc_code_labels_agree] >>
  fs[codegen_asm_entry_rel_reloc_def]
QED

Theorem request_cut_window_codegen_walk[local]:
  generate_context_plan ctx = SOME cplan /\
  max_live_eom ctx = SOME eom /\
  s.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions /\
  create_halt_run (lowered_mem_fact eom ctx) fn bb j {} s ==>
  create_halt_run (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cplan i u)
    fn bb j {} s
Proof
  strip_tac >>
  drule generate_context_plan_spill_gap >> strip_tac >> gvs[] >>
  irule create_halt_run_mono >> simp[] >>
  qexistsl_tac [`lowered_mem_fact cplan.cp_max_static_eom ctx`, `{}`] >>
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

val window_outcomes = ``
  !vs0 C q0 evs qs stk PG G tn fn' inst' t oms om hs h fuel' t' k
   j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel' C inst' t = OK t' /\ k < LENGTH t'.vs_requests /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn' inst' t oms om hs h) /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ==>
    k - LENGTH s0.vs_requests < LENGTH s0.vs_outcomes``;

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

Theorem request_cut_recorded_requests_unique[local]:
  asm_steps lo o2pc prog n E = AsmOK a /\
  asm_steps lo o2pc prog m E = AsmOK b /\
  a.as_requests = RQ ++ [rq1] /\ b.as_requests = RQ ++ [rq2] ==>
  rq1 = rq2
Proof
  strip_tac >>
  `!i j x y.
      asm_steps lo o2pc prog i E = AsmOK x /\
      asm_steps lo o2pc prog j E = AsmOK y /\ i <= j ==>
      x.as_requests <<= y.as_requests` by
    (rpt strip_tac >>
     qspecl_then [`lo`, `o2pc`, `prog`, `i`, `j - i`, `E`, `x`] mp_tac
       asm_steps_add_ok >>
     `i + (j - i) = j` by decide_tac >>
     simp[] >> metis_tac[asm_steps_requests]) >>
  `a.as_requests <<= b.as_requests \/ b.as_requests <<= a.as_requests` by
    metis_tac[LESS_EQ_CASES] >>
  `LENGTH a.as_requests = LENGTH b.as_requests` by simp[] >>
  `a.as_requests = b.as_requests` by metis_tac[IS_PREFIX_LENGTH_ANTI] >>
  fs[]
QED

val count_at_request_cut_opt = close_term ``
  fin = asm_opt_finalizer /\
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
   (fin = asm_opt_finalizer ==>
     code_end_offset_ok (\ctx fn inst u.
       raw_reachable vs0 ctx fn inst u /\
       request_cut k u /\ ~in_static_abort_prefix fn u) out.po_unit.cu_context) /\
   raw_reachable vs unit.cu_context fn inst s /\
   inst.inst_opcode <> INVOKE /\ LENGTH s.vs_requests = k /\
   step_inst fuel unit.cu_context inst s = OK s' /\
   k < LENGTH s'.vs_requests /\
   raw_reachable vs0 out.po_unit.cu_context fn' inst' t /\
   inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
   step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
   k < LENGTH t'.vs_requests /\
   request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
   t.vs_outcomes = s.vs_outcomes) /\
  max_live_eom out.po_unit.cu_context = SOME eom /\
  joint_trace vs0 out.po_unit.cu_context q0 evs qs (JointConfig stk PG G tn fn' inst' t oms om hs h) /\
  (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    i < j0 /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
    request_cut k s1 /\ ~in_static_abort_prefix fn1 s1 ==>
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) /\
  j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 u0 oms0 om0 hs0 h0 /\
  lookup_block u0.vs_current_bb fn0.fn_blocks = SOME bb /\
  create_halt_run (lowered_mem_fact eom out.po_unit.cu_context) fn0 bb j {}
    (u0 with <|vs_gas_readings := u0.vs_gas_readings ++ pad;
               vs_outcomes := TAKE (k - LENGTH u0.vs_requests) u0.vs_outcomes|>) ==>
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (j - u0.vs_inst_idx) (DROP u0.vs_inst_idx bb.bb_instructions)))
  <= LENGTH u0.vs_gas_readings``;

Theorem request_cut_gas_count_opt:
  (^(close_term window_induction) /\ ^(close_term window_outcomes) /\
   ^(close_term window_lineup)) ==> ^count_at_request_cut_opt
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `fin = asm_opt_finalizer` SUBST_ALL_TAC >>
  drule_all request_cut_codegen_setup_opt >> strip_tac >>
  `EVERY wf_function out.po_unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def, EVERY_MEM] >>
  `active_inst fn' inst' t` by metis_tac[raw_reachable_active] >>
  `LENGTH t.vs_requests < LENGTH t'.vs_requests` by metis_tac[] >>
  Q.SUBGOAL_THEN `MEM inst'.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
    assume_tac >- metis_tac[step_inst_request_outcomes] >>
  Q.SUBGOAL_THEN `~(t.vs_call_ctx.cc_static /\ MEM inst'.inst_opcode [CREATE; CREATE2])`
    assume_tac >- metis_tac[step_inst_create_ok_nonstatic] >>
  `code_end_offset_ok (\ctx fn inst u.
     raw_reachable vs0 ctx fn inst u /\ request_cut k u /\ ~in_static_abort_prefix fn u)
     out.po_unit.cu_context` by fs[] >>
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
       `qlast` |-> `JointConfig stk PG G tn fn' inst' t oms om hs h`]
       (Q.SPECL [`T`, `lo`, `vs0.vs_code`, `j0`] normal_frame_symbolic_trace_prefix_own)) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
         map_every qx_gen_tac [`i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`,
           `s1`, `oms1`, `om1`, `hs1`, `h1`] >> strip_tac >>
         qspecl_then [`out.po_unit.cu_context`, `cplan`, `vs0`, `lo`, `eom`, `k`,
           `t`, `q0`, `evs`, `qs`, `stk`, `PG`, `G`, `tn`, `fn'`, `inst'`, `oms`, `om`,
           `hs`, `h`, `j0`, `i`, `stk1`, `PG1`, `G1`, `tn1`, `fn1`, `inst1`, `s1`,
           `oms1`, `om1`, `hs1`, `h1`] mp_tac request_cut_guard_before_j0 >>
         (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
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
    (irule request_cut_window_codegen_walk >> simp[] >>
     qexistsl_tac [`out.po_unit.cu_context`, `eom`] >> fs[Abbr `n`]) >>
  `n < LENGTH u0.vs_outcomes` by
    (qpat_x_assum `^window_outcomes`
       (qspecl_then [`vs0`, `out.po_unit.cu_context`, `q0`, `evs`, `qs`, `stk`, `PG`,
         `G`, `tn`, `fn'`, `inst'`, `t`, `oms`, `om`, `hs`, `h`, `fuel'`, `t'`, `k`,
         `j0`, `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `u0`, `oms0`, `om0`,
         `hs0`, `h0`] mp_tac) >>
     simp[Abbr `n`, Abbr `qwindow`]) >>
  CCONTR_TAC >>
  qpat_x_assum `^window_induction`
    (qspecl_then [`rpolicy`, `out.po_unit`, `cplan`, `prog`, `lo`, `env`, `vs0`, `es`, `stk0`,
      `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `u0`, `oms0`, `om0`, `hs0`, `h0`, `ast0`, `ss0`,
      `bb`, `j`, `n`, `pad`] mp_tac) >>
  (impl_tac >- fs[Abbr `qwindow`]) >>
  disch_then (fn th => first_assum
    (qx_choosel_then [`ht`, `RQ`] strip_assume_tac o MATCH_MP (CONJUNCT2 th))) >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn' inst' t oms om hs h` by
    metis_tac[joint_trace_endpoint] >>
  `u0.vs_requests <<= t.vs_requests` by
    (irule joint_trace_requests_prefix >>
     qexistsl_tac [`out.po_unit.cu_context`, `G0`, `G`, `PG0`, `PG`, `evs`,
       `fn0`, `fn'`, `h0`, `h`, `hs0`, `hs`, `inst0`, `inst'`, `LENGTH evs`, `j0`,
       `om0`, `om`, `oms0`, `oms`, `JointConfig stk PG G tn fn' inst' t oms om hs h`,
       `q0`, `qs`, `stk0`, `stk`, `tn0`, `tn`, `vs0`] >> fs[Abbr `qwindow`]) >>
  `LENGTH u0.vs_requests <= k` by metis_tac[IS_PREFIX_LENGTH] >>
  `LENGTH RQ <= k` by (fs[Abbr `n`] >> decide_tac) >>
  `vs0.vs_requests = [] /\ LENGTH vs0.vs_outcomes = LENGTH (call_requests es)` by
    (qpat_x_assum `vs0 = opt_entry_state_own _ _ _ _` SUBST1_TAC >>
     simp[opt_entry_state_own_def, entry_venom_state_def, call_requests_def]) >>
  `k < LENGTH (call_requests es)` by
    (mp_tac (Q.INST [`vs` |-> `vs0`, `C` |-> `out.po_unit.cu_context`, `fn` |-> `fn'`,
       `inst` |-> `inst'`, `s` |-> `t`, `t` |-> `t'`, `fuel` |-> `fuel'`]
       recorded_step_within_oracle_length) >> fs[record_request_def]) >>
  `!rq. ?m c.
     asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
       prog' m (entry_asm_state vs0 es) = AsmOK c /\
     c.as_requests = RQ ++ [rq]` by
    (gen_tac >>
     match_mp_tac (Q.INST [`SZ` |-> `ARB:bytes32`, `RD` |-> `[]:bytes32 list`, `h` |-> `ht`,
        `k` |-> `k`, `fin` |-> `asm_opt_finalizer`, `rp` |-> `rpolicy`, `r` |-> `r`, `es'` |-> `es'`]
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
