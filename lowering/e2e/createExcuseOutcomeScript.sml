Theory createExcuseOutcome
Ancestors
  createExcuseWindowTrace requestCutGasCount createExitCorrectness
  asmOptOwnReadTraceRecordingExit asmFinalizerPrefixStatic asmDataEnv
  asmSymOwnStep asmSem asmIR asmWf asmFrameRel asmOptimizer
  codegenEntryRel contextCodegenRel stackPlanGen createHaltDefs
  frameJointTrace e2eRequestCutDefs unitMemInv decodeAbortDefs
  unitShapeDefs codegenLabelDisciplined codegenSymRel venomState venomWf
  venomInst venomCallOracleDefs e2eDefs callTrace frameOutcome deployFrameReplay
  e2eOptEntry o1PipelineCorrect ownSymSrcUnit symbolResolve codegenSymOwnRel venomRunBounded
  vyperInterpreter vfmExecution vfmContext list finite_map words

fun create_excuse_close_tac es0 met_close unmet_close =
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `E = entry_asm_state vs0 ^es0` >>
  `E.as_pc = 0 /\ E.as_code = vs0.vs_code` by
    simp[Abbr `E`, entry_asm_state_def] >>
  `asm_static_wf prog'` by
    (qspecl_then [`fin`, `rpolicy`, `prog`, `prog'`, `[]:word8 list`]
       mp_tac finalizer_prefix_static >> simp[]) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog'
     (asm_data_env prog' vs0.vs_code) E.as_code` by
    simp[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  qspecl_then [`asm_data_env prog' vs0.vs_code`, `^es0`, `rpolicy`, `Q`,
    `h0`, `hs0`, `om0`, `oms0`, `inst0`, `fn0`, `tn0`, `G0`, `PG0`, `stk0`,
    `qlast`, `evs`, `eom`, `s0`, `qs`, `q0`, `j0`, `prog'`, `prog`,
    `vs0`, `cpl`, `unit`, `pad`]
    (mp_tac o BETA_RULE) excuse_window_read_trace >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, fs[Abbr `E`]]) >>
  disch_then (qx_choosel_then [`j`, `bb`] strip_assume_tac) >>
  Cases_on `LENGTH (FILTER (\i. i.inst_opcode = GAS)
     (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
     <= LENGTH s0.vs_gas_readings`
  >- (qpat_x_assum `_ ==> ?ht RQ SZ rq RD. _`
        (drule_then (qx_choosel_then [`h`, `RQ`, `SZ`, `rq`, `RD`] strip_assume_tac)) >>
      `EVERY wf_function unit.cu_context.ctx_functions` by
        fs[codegen_context_obligations_def, codegen_ready_def, codegen_ready_fn_def,
           EVERY_MEM] >>
      `~s0.vs_call_ctx.cc_static` by
        (qpat_assum `create_halt_exempt _ _ _`
           (ACCEPT_TAC o CONJUNCT1 o SIMP_RULE (srw_ss())
             [create_halt_exempt_def, venom_state_accfupds])) >>
      match_mp_tac met_close >>
      conj_tac >-
        (qspecl_then [`final`, `r0`, `h`, `rq`, `RD`, `SZ`, `RQ`, `^es0`,
          `vs0.vs_data_section`, `asm_data_env prog' vs0.vs_code`, `E`, `prog'`,
          `prog`, `rpolicy`, `fin`] match_mp_tac
          accepted_finalizer_read_trace_general_exit >>
         fs[Abbr `E`]) >>
      rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
        qspecl_then [`rq`, `RD`, `SZ`, `RQ`, `j`,
          `\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v`,
          `bb`, `^es0`, `h0`, `hs0`, `om0`, `oms0`, `s0`, `inst0`, `fn0`,
          `tn0`, `G0`, `PG0`, `stk0`, `j0`, `qlast`, `qs`, `evs`, `q0`,
          `vs0`, `unit.cu_context`] (match_mp_tac o BETA_RULE)
          create_halt_request_count >>
        rpt conj_tac >> first_assum ACCEPT_TAC]) >>
  qpat_x_assum `_ ==> ?ht RQ. _`
    (drule_then (qx_choosel_then [`h`, `RQ`] assume_tac)) >>
  match_mp_tac unmet_close >>
  fs[Abbr `E`]

Theorem call_create_excuse_frame_outcome[local]:
∀final r0 fin es0 rpolicy pad Q h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0
    qlast evs eom s0 qs q0 j0 prog' prog vs0 cpl unit.
  generate_context_plan unit.cu_context = SOME cpl ∧
  codegen_context_obligations (λ_0 _1 _2 _3. F) unit.cu_context cpl ∧
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp ∧
  (∀l. FLOOKUP vs0.vs_labels l =
       OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) ∧
  (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
     i < j0 ∧
     EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ∧
     request_cut (LENGTH s0.vs_requests) s1 ∧ ¬in_static_abort_prefix fn1 s1 ⇒
     code_end_offset_ok (λc fn' inst' u. fn' = fn1 ∧ inst' = inst1 ∧ u = s1)
       unit.cu_context) ∧ max_live_eom unit.cu_context = SOME eom ∧
  joint_trace vs0 unit.cu_context q0 evs qs qlast ∧ j0 ≤ LENGTH evs ∧
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ∧
  (∀i stk PG G tn fn inst s oms om hs h.
     i < j0 ∧ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ⇒
     lowered_mem_fact eom unit.cu_context fn inst s) ∧
  ¬lowered_mem_fact eom unit.cu_context fn0 inst0 s0 ∧
  create_halt_exempt
    (λfn' i u. lowered_mem_fact eom unit.cu_context fn' i u ∧ Q fn' i u) fn0
    (s0 with vs_gas_readings := s0.vs_gas_readings ⧺ pad) ∧
  codegen_assembly rpolicy unit = SOME prog ∧ unit_shape_ok unit ∧
  code_labels_agree prog (lo_reloc prog prog') ∧
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) ∧
  (∀l. MEM (AsmDataHeader l) prog ⇒ l ∈ FDOM (asm_data_env prog' vs0.vs_code)) ∧
  asm_data_env_lo_ok (lo_reloc prog prog') prog
    (asm_data_env prog' vs0.vs_code) vs0.vs_code ∧
  focus_s7_symbolic_context_own T unit prog ∧ fin ∈ accepted_finalizers ∧
  fin rpolicy prog = SOME prog' ∧ asm_static_wf prog ∧
  asm_frame_prog_ok prog' ∧
  asm_frame_rel prog' vs0.vs_data_section es0 (entry_asm_state vs0 es0) es0 ∧
  run_call es0 = SOME (r0,final) ∧ vs0.vs_requests = [] ∧
  LENGTH vs0.vs_outcomes = LENGTH (call_requests es0) ⇒
  ∃exc out lgs. frame_outcome es0 r0 final (SOME exc) out lgs
Proof
  create_excuse_close_tac ``es0:execution_state``
    (Q.SPECL [`rq`, `SZ`, `RD`, `RQ`, `E`, `prog'`, `final`, `r0`, `es0`]
      call_correct_excuse_close)
    (Q.SPECL [`final`, `r0`, `h`, `RQ`, `es0`, `vs0.vs_data_section`,
      `asm_data_env prog' vs0.vs_code`, `E`, `prog'`, `prog`, `rpolicy`, `fin`]
      call_excuse_close_unmet_count)
QED

Theorem call_create_window_frame_outcome:
  !final r0 fin es0 rpolicy h0 hs0 om0 oms0 inst0 fn0 tn0 G0 PG0 stk0
    qlast evs eom s0 qs q0 j0 prog' prog vs0 cplan unit out Q.
  (?pad. create_halt_exempt
    (\fn' i u. lowered_mem_fact eom out.po_unit.cu_context fn' i u /\ Q fn' i u)
    fn0 (s0 with vs_gas_readings := s0.vs_gas_readings ++ pad)) ==>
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
    (entry_asm_state vs0 es0) /\
  asm_frame_rel prog' vs0.vs_data_section es0 (entry_asm_state vs0 es0) es0 /\
  vs0 = opt_entry_state_own prog prog' cplan es0 /\
  run_call es0 = SOME (r0,final) /\
  (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
     i < j0 /\
     EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
     request_cut (LENGTH s0.vs_requests) s1 /\ ~in_static_abort_prefix fn1 s1 ==>
     code_end_offset_ok (\c fn' inst' u. fn' = fn1 /\ inst' = inst1 /\ u = s1)
       out.po_unit.cu_context) /\ max_live_eom out.po_unit.cu_context = SOME eom /\
  joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     lowered_mem_fact eom out.po_unit.cu_context fn inst s /\ inst_create_size_ok inst s) /\
  ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0
  ==> ?exc post lgs. frame_outcome es0 r0 final (SOME exc) post lgs
Proof
  rpt gen_tac >> strip_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`rpolicy`, `unit`, `out`, `prog`, `cplan`, `fin`, `prog'`,
    `vs0`, `es0`] mp_tac request_cut_codegen_setup >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `vs0 = opt_entry_state_own _ _ _ _` (fn entry =>
    qspecl_then [`prog`, `prog'`, `cplan`, `es0`]
      (strip_assume_tac o REWRITE_RULE [GSYM entry]) opt_entry_state_own_count) >>
  `!i stk PG G tn fn inst s oms om hs h.
      i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
      lowered_mem_fact eom out.po_unit.cu_context fn inst s` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!i stk PG G tn fn inst s oms om hs h. _ ==>
         lowered_mem_fact _ _ fn inst s /\ _`
       (drule_all_then (ACCEPT_TAC o CONJUNCT1))) >>
  qspecl_then [`final`, `r0`, `fin`, `es0`, `rpolicy`, `pad`, `Q`,
    `h0`, `hs0`, `om0`, `oms0`, `inst0`, `fn0`, `tn0`, `G0`, `PG0`, `stk0`,
    `qlast`, `evs`, `eom`, `s0`, `qs`, `q0`, `j0`, `prog'`, `prog`, `vs0`,
    `cplan`, `out.po_unit`] match_mp_tac call_create_excuse_frame_outcome >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem deploy_create_excuse_outcome:
∀exc a rest rb entry final r0 fin es rpolicy pad Q h0 hs0 om0 oms0 inst0 fn0
    tn0 G0 PG0 stk0 qlast evs eom s0 qs q0 j0 prog' prog vs0 cpl unit.
  generate_context_plan unit.cu_context = SOME cpl ∧
  codegen_context_obligations (λ_0 _1 _2 _3. F) unit.cu_context cpl ∧
  vs0.vs_initial_fmp = n2w cpl.cp_initial_fmp ∧
  (∀l. FLOOKUP vs0.vs_labels l =
       OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l)) ∧
  (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
     i < j0 ∧
     EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ∧
     request_cut (LENGTH s0.vs_requests) s1 ∧ ¬in_static_abort_prefix fn1 s1 ⇒
     code_end_offset_ok (λc fn' inst' u. fn' = fn1 ∧ inst' = inst1 ∧ u = s1)
       unit.cu_context) ∧ max_live_eom unit.cu_context = SOME eom ∧
  joint_trace vs0 unit.cu_context q0 evs qs qlast ∧ j0 ≤ LENGTH evs ∧
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ∧
  (∀i stk PG G tn fn inst s oms om hs h.
     i < j0 ∧ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ⇒
     lowered_mem_fact eom unit.cu_context fn inst s) ∧
  ¬lowered_mem_fact eom unit.cu_context fn0 inst0 s0 ∧
  create_halt_exempt
    (λfn' i u. lowered_mem_fact eom unit.cu_context fn' i u ∧ Q fn' i u) fn0
    (s0 with vs_gas_readings := s0.vs_gas_readings ⧺ pad) ∧
  codegen_assembly rpolicy unit = SOME prog ∧ unit_shape_ok unit ∧
  code_labels_agree prog (lo_reloc prog prog') ∧
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 (shadow_head es)) ∧
  (∀l. MEM (AsmDataHeader l) prog ⇒ l ∈ FDOM (asm_data_env prog' vs0.vs_code)) ∧
  asm_data_env_lo_ok (lo_reloc prog prog') prog
    (asm_data_env prog' vs0.vs_code) vs0.vs_code ∧
  focus_s7_symbolic_context_own T unit prog ∧ fin ∈ accepted_finalizers ∧
  fin rpolicy prog = SOME prog' ∧ asm_static_wf prog ∧
  asm_frame_prog_ok prog' ∧
  asm_frame_rel prog' vs0.vs_data_section (shadow_head es)
    (entry_asm_state vs0 (shadow_head es)) (shadow_head es) ∧
  run_call (shadow_head es) = SOME (r0,final) ∧ vs0.vs_requests = [] ∧
  LENGTH vs0.vs_outcomes = LENGTH (call_requests (shadow_head es)) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧
  ((∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨
   exc = AssertException "UNREACHABLE") ⇒
  ∃r es'. run_call es = SOME (r,es') ∧ exception_outcome_rel exc es r es'
Proof
  create_excuse_close_tac ``shadow_head es``
    (Q.SPECL [`exc`, `a`, `rest`, `rb`, `entry`, `rq`, `SZ`, `RD`, `RQ`, `E`,
      `prog'`, `final`, `r0`, `es`] deploy_correct_excuse_close)
    (Q.SPECL [`exc`, `a`, `rest`, `rb`, `entry`, `final`, `r0`, `h`, `RQ`, `es`,
      `vs0.vs_data_section`, `asm_data_env prog' vs0.vs_code`, `E`, `prog'`, `prog`,
      `rpolicy`, `fin`] deploy_excuse_close_unmet_count)
QED
