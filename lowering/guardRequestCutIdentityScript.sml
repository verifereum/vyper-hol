(* The identity-finalizer case of the request-cut companion: a lowered
   request step below the cut is the frame's next recorded call, and the
   head of the step's outcomes answers it in the call trace.

   TOP-LEVEL: codegen_request_cut_outcome_identity.
 *)
Theory guardRequestCutIdentity
Ancestors
  fnFrameRequestPrefixOpt fnFrameRequestPrefix jointRequestCut e2eRequestCutDefs requestCutNativeWindow
  createHaltDefs createHaltRun createHaltWindowInduction createHaltRunPin fnFrameSymbolicPrefix finite_map
  stackOpSim venomExecProofs venomEffects venomInst asmWf asmSem asmIR combin pred_set o1PassContract extCallOracle
  e2eOptEntry ownSymSrcUnit gasFocusOptLabelFlow asmOptimizer asmDataEnv asmSymOwnStep
  asmFrameRel asmSymSem asmOwnReadTrace asmOptOwnReadTraceRecordingExit
  asmOptNonemptyFinalizer codegenLabelDisciplined asmRelocDataEnv asmFinalizerPrefixStatic
  codegenAsmStaticWf codegenAsmProgOk codegenSymRel fnPlanPlaceRevertPostamble asmSymBridge
  codegenRequestPrefix[qualified] e2eComposition[qualified] immutableCodeLayout[qualified] e2eProducers e2eEntry e2eDefs
  contextCodegenRel codegenEntryRel contextPlanLayoutProps unitMemInv
  staticAbortDefs ctxLookupAgree stepWriteFootprintBase dftGasFromListLookup
  frameRawProjection frameJointTrace frameJointTransition
  frameOriginReachable frameOriginHistory
  concretizePtrCoverageStaticMemReachability
  callTrace unitTransformDefs o1PipelineCorrect venomExecSemantics
  stackPlanGen vyperLoweringCorrect loweringMemCorrect contextRawReachable
  venomWf venomState list rich_list words arithmetic

(* A configuration of a trace that ends at a call step: it is
   raw-reachable, off the revert-forwarding and static-abort prefixes, and
   below the call's request cut. *)
Theorem request_cut_trace_config:
  EVERY wf_function ctx.ctx_functions /\
  joint_trace vs0 ctx q0 evs qs
    (JointConfig stk PG G tn fn inst t oms om hs h) /\
  active_inst fn inst t /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  ~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2]) /\
  j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
  raw_reachable vs0 ctx fn1 inst1 s1 /\ ~in_revert_forward fn1 s1 /\
  ~in_static_abort_prefix fn1 s1 /\
  request_cut (LENGTH t.vs_requests) s1
Proof
  strip_tac >>
  `joint_config_reachable vs0 ctx
     (JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1)` by
    metis_tac[joint_trace_reachable_at] >>
  drule_all joint_config_raw >> strip_tac >>
  `wf_function fn1` by metis_tac[raw_reachable_wf] >>
  `ALL_DISTINCT (fn_labels fn1)` by fs[wf_function_def] >>
  `~MEM inst.inst_opcode [RETURNDATACOPY; ASSIGN; REVERT]` by
    (qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> rw[] >> simp[]) >>
  `~in_revert_forward fn1 s1` by
    (irule joint_trace_nonforward_endpoint >> metis_tac[]) >>
  `~in_static_abort_prefix fn1 s1` by
    (irule joint_trace_call_not_static_prefix >> conj_tac >- simp[] >>
     qexistsl_tac [`ctx`, `G`, `G1`, `PG`, `PG1`, `evs`, `h`, `h1`, `hs`,
       `hs1`, `inst1`, `j`, `fn`, `inst`, `t`, `om`, `om1`, `oms`, `oms1`,
       `q0`, `qs`, `stk`, `stk1`, `tn`, `tn1`, `vs0`] >>
     asm_simp_tac bool_ss [] >>
     qpat_assum `~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2])`
       (ACCEPT_TAC o REWRITE_RULE [DE_MORGAN_THM])) >>
  `EL (LENGTH evs) (q0::qs) = JointConfig stk PG G tn fn inst t oms om hs h` by
    metis_tac[joint_trace_endpoint] >>
  `s1.vs_requests <<= t.vs_requests` by
    (irule joint_trace_requests_prefix >>
     qexistsl_tac [`ctx`, `G1`, `G`, `PG1`, `PG`, `evs`, `fn1`, `fn`, `h1`,
       `h`, `hs1`, `hs`, `inst1`, `inst`, `LENGTH evs`, `j`, `om1`, `om`,
       `oms1`, `oms`, `JointConfig stk PG G tn fn inst t oms om hs h`,
       `q0`, `qs`, `stk1`, `stk`, `tn1`, `tn`, `vs0`] >> simp[]) >>
  simp[request_cut_def] >> metis_tac[IS_PREFIX_LENGTH]
QED

(* The memory obligations of the frame driver at every configuration of a
   trace that ends at a call step below the cut. *)
Theorem request_cut_trace_lowered_memory[local]:
  generate_context_plan ctx = SOME cplan /\
  EVERY wf_function ctx.ctx_functions /\
  vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  max_live_eom ctx = SOME eom /\
  lowered_mem_ok eom (w2n s1.vs_initial_fmp) ctx fn1 inst1 s1 /\
  joint_trace vs0 ctx q0 evs qs
    (JointConfig stk PG G tn fn inst t oms om hs h) /\
  active_inst fn inst t /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  ~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2]) /\
  j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
  source_memory_reads_disjoint cplan inst1 s1 /\
  context_source_memory_writes_disjoint cplan inst1 s1
Proof
  strip_tac >>
  drule_all request_cut_trace_config >> strip_tac >>
  `ALL_DISTINCT (fn_labels fn1)` by
    (drule_all raw_reachable_wf >> simp[wf_function_def]) >>
  `~decode_read_at fn1 inst1 s1` by
    (irule joint_trace_call_not_decode_read >> conj_tac >- simp[] >>
     qexistsl_tac [`ctx`, `G`, `G1`, `PG`, `PG1`, `evs`, `h`, `h1`, `hs`,
       `hs1`, `j`, `fn`, `inst`, `t`, `om`, `om1`, `oms`, `oms1`,
       `q0`, `qs`, `stk`, `stk1`, `tn`, `tn1`, `vs0`] >> simp[]) >>
  drule generate_context_plan_spill_gap >> strip_tac >> gvs[] >>
  `s1.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
    metis_tac[raw_reachable_initial_fmp] >>
  `w2n s1.vs_initial_fmp = cplan.cp_initial_fmp` by gvs[w2n_n2w, LESS_MOD] >>
  metis_tac[lowered_reads_disjoint, lowered_writes_disjoint]
QED

Theorem codegen_request_cut_outcome_finalizer:
  !fn inst fuel final k.
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  supported_program tops /\ source_typing_ok tops am tx /\
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  generate_context_plan out.po_unit.cu_context = SOME cplan /\
  call_state_rel tops (assemble prog') am tx es /\
  run_call es = SOME (r,final) /\ ~frame_resource_starved es r final /\
  (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
    (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
       joint_trace (opt_entry_state_own prog prog' cplan es) out.po_unit.cu_context q0 evs qs qlast /\
       j <= LENGTH evs /\
       EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
       request_cut k s /\ ~in_static_abort_prefix fn s /\
       (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
          i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
          lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
       lowered_mem_ok eom (w2n s.vs_initial_fmp) out.po_unit.cu_context fn inst s \/
       ?pad. create_halt_exempt (lowered_mem_fact eom out.po_unit.cu_context) fn
         (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                   vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>)) /\
    (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
       joint_trace (opt_entry_state_own prog prog' cplan es) out.po_unit.cu_context q0 evs qs qlast /\
       j <= LENGTH evs /\
       EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
       request_cut k s /\ ~in_static_abort_prefix fn s /\
       (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
          i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
          lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) out.po_unit.cu_context)) /\
  raw_reachable (opt_entry_state_own prog prog' cplan es) out.po_unit.cu_context
    fn inst t /\
  inst.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
  step_inst fuel out.po_unit.cu_context inst t = OK t' /\
  k < LENGTH t'.vs_requests ==>
  k < LENGTH (call_requests es) /\
  EL k (call_requests es) = EL k t'.vs_requests /\
  t.vs_outcomes <> [] /\
  MEM (EL k (call_requests es), HD t.vs_outcomes) (call_trace es)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `LENGTH t.vs_requests = k` (SUBST_ALL_TAC o SYM) >>
  `?art. check_contract F am.layouts tx.target [(NONE, tops)] = SOME art` by
    fs[source_typing_ok_def] >>
  drule_all lower_vyper_runtime_unit_checked_source_shape >> strip_tac >>
  drule_all lower_vyper_runtime_unit_defs_reach_uses >> strip_tac >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  `codegen_context_obligations (\_ _ _ _. F) out.po_unit.cu_context cplan` by
    (irule o1_pipeline_codegen_obligations >>
     simp[codegen_memory_obligations_def] >> metis_tac[]) >>
  `assemble prog' <> []` by
    (qpat_assum `fin IN accepted_finalizers`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [accepted_finalizers_def]) >>
     gvs[] >> metis_tac[codegen_assembly_nonempty, codegen_assembly_finalizer_nonempty]) >>
  qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `es`, `cplan`]
    mp_tac opt_entry_asm_rels_own >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `vs0 = opt_entry_state_own prog prog' cplan es` >>
  `vs0.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   (!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w (FLOOKUP (lo_reloc prog prog') l))` by
    fs[codegen_asm_entry_rel_reloc_def] >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  drule_all lower_vyper_runtime_unit_sym_src_ok_own >> strip_tac >>
  drule_all focus_opt_label_flow_own >> strip_tac >>
  drule_all o1_pipeline_sym_unit_static_ok >> strip_tac >>
  `EVERY wf_function out.po_unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, codegen_ready_def,
       codegen_ready_fn_def, EVERY_MEM] >>
  `active_inst fn inst t` by metis_tac[contextRawReachableTheory.raw_reachable_active] >>
  drule_all step_inst_request_outcomes >> strip_tac >>
  `~(t.vs_call_ctx.cc_static /\ MEM inst.inst_opcode [CREATE; CREATE2])` by
    metis_tac[step_inst_create_ok_nonstatic] >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  drule frame_reachable_has_origins >> strip_tac >>
  drule origin_frame_has_joint_history >> strip_tac >>
  `joint_config_reachable vs0
     out.po_unit.cu_context (JointConfig stk PG G tn fn inst t oms om hs h)` by
    simp[joint_config_reachable_def] >>
  pop_assum (qx_choosel_then [`q0`, `evs`, `qs`] assume_tac o
    REWRITE_RULE [joint_reachable_iff_trace]) >>
  Cases_on `?j stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    j <= LENGTH evs /\
    EL j (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    ~lowered_mem_ok eom (w2n s0.vs_initial_fmp) out.po_unit.cu_context fn0 inst0 s0`
  >- suspend "first_window" >>
  suspend "all_guarded"
QED

Resume codegen_request_cut_outcome_finalizer[first_window]:
  qpat_x_assum `?j stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0. _`
    (mp_tac o HO_MATCH_MP arithmeticTheory.WOP) >>
  disch_then (qx_choose_then `j0` (CONJUNCTS_THEN2
    (qx_choosel_then [`stk0`,`PG0`,`G0`,`tn0`,`fn0`,`inst0`,`s0`,
                     `oms0`,`om0`,`hs0`,`h0`]
      (map_every assume_tac o CONJUNCTS))
    assume_tac)) >>
  `raw_reachable vs0 out.po_unit.cu_context fn0 inst0 s0 /\
   ~in_revert_forward fn0 s0 /\ ~in_static_abort_prefix fn0 s0 /\
   request_cut (LENGTH t.vs_requests) s0` by
    (mp_tac (Q.INST [`ctx` |-> `out.po_unit.cu_context`, `j` |-> `j0`,
       `stk1` |-> `stk0`, `PG1` |-> `PG0`, `G1` |-> `G0`, `tn1` |-> `tn0`,
       `fn1` |-> `fn0`, `inst1` |-> `inst0`, `s1` |-> `s0`,
       `oms1` |-> `oms0`, `om1` |-> `om0`, `hs1` |-> `hs0`, `h1` |-> `h0`]
      request_cut_trace_config) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    i < j0 /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `i <= LENGTH evs` by decide_tac >>
     qpat_assum `!j'. j' < j0 ==> ~(?stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0. _)`
          (qspec_then `i` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (fn no_bad => CCONTR_TAC >> irule (NOT_ELIM no_bad)) >>
        qexistsl_tac [`stk1`,`PG1`,`G1`,`tn1`,`fn1`,`inst1`,`s1`,
                     `oms1`,`om1`,`hs1`,`h1`] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
               _ ==> lowered_mem_ok _ _ _ _ _ _ \/ _`
    (qspecl_then [`q0`,`evs`,`qs`,`JointConfig stk PG G tn fn inst t oms om hs h`,
       `j0`,`stk0`,`PG0`,`G0`,`tn0`,`fn0`,`inst0`,`s0`,`oms0`,`om0`,`hs0`,`h0`]
       mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (fn th => qpat_assum `~lowered_mem_ok _ _ _ _ _ _`
      (fn neg => CONTR_TAC (MP (NOT_ELIM neg) th)))
    (qx_choose_then `pad` assume_tac)) >>
  qpat_x_assum `create_halt_exempt _ fn0 _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [create_halt_exempt_def]) >>
  `LENGTH t.vs_requests - LENGTH s0.vs_requests < LENGTH s0.vs_outcomes` by
    (mp_tac (Q.SPECL [`vs0`, `out.po_unit.cu_context`, `q0`, `evs`, `qs`,
       `stk`, `PG`, `G`, `tn`, `fn`, `inst`, `t`, `oms`, `om`, `hs`, `h`,
       `fuel`, `t'`, `LENGTH t.vs_requests`, `j0`, `stk0`, `PG0`, `G0`,
       `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`]
      create_window_outcome_left) >>
     impl_tac >- (rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC)) >>
     disch_then ACCEPT_TAC) >>
  `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 dst x sz src off.
    i < j0 /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 /\
    inst1.inst_opcode = CODECOPY /\ inst1.inst_operands = [dst; Var x; sz] /\
    code_end_var fn1 x /\ eval_operand (Var x) s1 = SOME src /\
    FLOOKUP (lo_reloc prog prog') "code_end" = SOME off ==>
    w2n (src - n2w off) < dimword (:256) DIV 2` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `i <= LENGTH evs` by decide_tac >>
     `raw_reachable vs0 out.po_unit.cu_context fn1 inst1 s1 /\
      ~in_revert_forward fn1 s1 /\ ~in_static_abort_prefix fn1 s1 /\
      request_cut (LENGTH t.vs_requests) s1` by
       (mp_tac (Q.INST [`ctx` |-> `out.po_unit.cu_context`, `j` |-> `i`]
          request_cut_trace_config) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
     `FLOOKUP s1.vs_labels "code_end" = SOME (n2w off)` by
       (drule o1PassLiftTheory.raw_reachable_labels >> strip_tac >>
        qpat_assum `!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w _`
          (qspec_then `"code_end"` mp_tac) >> simp[]) >>
     qpat_assum `!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                  _ ==> code_end_offset_ok _ _`
       (qspecl_then [`q0`,`evs`,`qs`,`JointConfig stk PG G tn fn inst t oms om hs h`,
          `i`,`stk1`,`PG1`,`G1`,`tn1`,`fn1`,`inst1`,`s1`,`oms1`,`om1`,`hs1`,`h1`]
          mp_tac) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                  qx_genl_tac [`a`,`stkA`,`PGA`,`GA`,`tnA`,`fnA`,`instA`,`u`,
                                `omsA`,`omA`,`hsA`,`hA`] >> strip_tac >>
                   `a < j0` by decide_tac >>
                   qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                      _ ==> lowered_mem_ok _ _ _ _ _ _`
                    (qspecl_then [`a`,`stkA`,`PGA`,`GA`,`tnA`,`fnA`,`instA`,`u`,
                       `omsA`,`omA`,`hsA`,`hA`] mp_tac) >>
                   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
                   disch_then ACCEPT_TAC) >>
     disch_then (mp_tac o PURE_REWRITE_RULE [code_end_offset_ok_def]) >>
     disch_then (qspecl_then [`fn1`,`inst1`,`s1`,`dst`,`x`,`sz`,`src`,`n2w off`] mp_tac) >>
     impl_tac >- simp[] >>
     disch_then ACCEPT_TAC) >>
  `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
    i < j0 /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
    ~in_revert_forward fn1 s1 /\
    focus_s7_symbolic_guard_own (lo_reloc prog prog') cplan fn1 inst1 s1` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `i <= LENGTH evs` by decide_tac >>
     `~in_revert_forward fn1 s1` by
       (mp_tac (Q.INST [`ctx` |-> `out.po_unit.cu_context`, `j` |-> `i`]
          request_cut_trace_config) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
     `lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1` by
       (qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1. _ ==> lowered_mem_ok _ _ _ _ _ _`
          (qspecl_then [`i`,`stk1`,`PG1`,`G1`,`tn1`,`fn1`,`inst1`,`s1`,
             `oms1`,`om1`,`hs1`,`h1`] mp_tac) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rewrite_tac[focus_s7_symbolic_guard_own_def] >>
     conj_tac
     >- (strip_tac >> drule_all_then ACCEPT_TAC request_cut_trace_lowered_memory) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 dst x sz src off. _`
       (qspecl_then [`i`,`stk1`,`PG1`,`G1`,`tn1`,`fn1`,`inst1`,`s1`,
         `oms1`,`om1`,`hs1`,`h1`,`dst`,`x`,`sz`,`src`,`off`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `asm_static_wf prog` by
    metis_tac[codegen_context_obligations_def, codegen_asm_static_wf] >>
  `focus_s7_symbolic_context_own T out.po_unit prog` by
    simp[focus_s7_symbolic_context_own_def] >>
  `code_labels_agree prog (lo_reloc prog prog')` by
    simp[lo_reloc_code_labels_agree] >>
  qspecl_then [`fin`, `rpolicy`, `prog`, `prog'`, `vs0.vs_data_section`]
    mp_tac finalizer_prefix_static >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `env = asm_data_env prog' vs0.vs_code` >>
  mp_tac (Q.INST [`p` |-> `prog`, `q` |-> `prog'`, `code` |-> `vs0.vs_code`]
    lo_reloc_data_env) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (env = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env vs0.vs_code` by
    simp[Abbr `env`, asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  `?prefix_len ast0 ss0.
    sym_steps_own prog env vs0.vs_code prefix_len (sym_init (entry_asm_state vs0 es)) = SymOK ss0 /\
    normal_frame_symbolic_plan_own T (lo_reloc prog prog') env vs0.vs_code
      rpolicy out.po_unit cplan prog vs0 es
      (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0) ast0 ss0` by
    (mp_tac (Q.INST [`unit` |-> `out.po_unit`, `cpl` |-> `cplan`, `es0` |-> `es`,
       `qlast` |-> `JointConfig stk PG G tn fn inst t oms om hs h`]
       (Q.SPECL [`T`, `lo_reloc prog prog'`, `vs0.vs_code`, `j0`]
         normal_frame_symbolic_trace_prefix_own)) >>
     impl_tac >- (rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC)) >>
     simp[sym_steps_mode_def] >> metis_tac[]) >>
  `joint_config_reachable vs0 out.po_unit.cu_context
     (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    metis_tac[joint_trace_reachable_at] >>
  `EVERY inst_wf bb.bb_instructions` by
    (`MEM fn0 out.po_unit.cu_context.ctx_functions` by metis_tac[raw_reachable_members] >>
     `MEM bb fn0.fn_blocks` by metis_tac[lookup_block_MEM] >>
     fs[codegen_context_obligations_def, codegen_ready_def, EVERY_MEM] >>
     qpat_assum `!fn. MEM fn out.po_unit.cu_context.ctx_functions ==> codegen_ready_fn fn`
       (qspec_then `fn0` (mp_tac o REWRITE_RULE [codegen_ready_fn_def, fn_inst_wf_def])) >>
     simp[] >> metis_tac[]) >>
  `s0.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
    metis_tac[raw_reachable_initial_fmp] >>
  qabbrev_tac `n = LENGTH t.vs_requests - LENGTH s0.vs_requests` >>
  `create_halt_run (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cplan i u)
     fn0 bb j {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad;
                           vs_outcomes := TAKE n s0.vs_outcomes|>)` by
    (drule generate_context_plan_spill_gap >> strip_tac >> gvs[] >>
     irule create_halt_run_mono >> simp[] >>
     qexistsl_tac [`lowered_mem_fact cplan.cp_max_static_eom out.po_unit.cu_context`, `{}`] >>
     simp[] >> rpt strip_tac >>
     `~in_revert_forward fn0 u` by
       (simp[in_revert_forward_def, revert_forward_at_def, revert_forward_pair_def] >>
        metis_tac[]) >>
     Cases_on `decode_read_at fn0 i u` >> simp[] >>
     `w2n u.vs_initial_fmp = cplan.cp_initial_fmp` by gvs[w2n_n2w, LESS_MOD] >>
     irule lowered_reads_disjoint >>
     qexistsl_tac [`out.po_unit.cu_context`, `cplan.cp_max_static_eom`, `cplan.cp_initial_fmp`, `fn0`] >>
     fs[lowered_mem_fact_def] >> metis_tac[]) >>
  `vs0.vs_requests = [] /\ LENGTH vs0.vs_outcomes = LENGTH (call_requests es)` by
    simp[Abbr `vs0`, opt_entry_state_own_def, entry_venom_state_def, call_requests_def] >>
  `LENGTH t.vs_requests < LENGTH (call_requests es)` by
    (mp_tac (Q.INST [`vs` |-> `vs0`, `C` |-> `out.po_unit.cu_context`, `fn` |-> `fn`,
       `inst` |-> `inst`, `s` |-> `t`, `t` |-> `t'`, `fuel` |-> `fuel`]
       recorded_step_within_oracle_length) >> fs[record_request_def]) >>
  qspecl_then [`rpolicy`, `out.po_unit`, `cplan`, `prog`,
    `lo_reloc prog prog'`, `env`, `vs0`, `es`, `stk0`, `PG0`, `G0`,
    `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`, `ast0`, `ss0`,
    `bb`, `j`, `n`, `pad`] mp_tac create_window_general >>
  impl_tac >- (BETA_TAC >> fs[] >> decide_tac) >>
  disch_then (map_every assume_tac o CONJUNCTS o CONJUNCT1) >>
  `(entry_asm_state vs0 es).as_pc = 0 /\
    (entry_asm_state vs0 es).as_code = vs0.vs_code` by simp[entry_asm_state_def] >>
  `LENGTH s0.vs_requests <= LENGTH t.vs_requests` by
    fs[request_cut_def] >>
  Cases_on `LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
    <= LENGTH s0.vs_gas_readings`
  >- suspend "window_gas_available" >>
  suspend "window_gas_empty"
QED

Resume codegen_request_cut_outcome_finalizer[all_guarded]:
  qspecl_then [`fin`, `rpolicy`, `out.po_unit`, `cplan`, `prog`, `prog'`,
    `vs0`, `q0`, `evs`, `qs`, `es`, `t`, `t'`, `r`, `final`]
    mp_tac codegen_request_step_alignment_opt_own >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `raw_reachable vs0 out.po_unit.cu_context fn1 inst1 s1 /\
       ~in_revert_forward fn1 s1 /\ ~in_static_abort_prefix fn1 s1 /\
       request_cut (LENGTH t.vs_requests) s1` by
        (mp_tac (Q.INST [`ctx` |-> `out.po_unit.cu_context`] request_cut_trace_config) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
      `lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1` by
        (CCONTR_TAC >>
         qpat_assum `~(?j stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0. _)`
           (irule o NOT_ELIM) >>
         qexistsl_tac [`j`,`stk1`,`PG1`,`G1`,`tn1`,`fn1`,`inst1`,`s1`,
                       `oms1`,`om1`,`hs1`,`h1`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rewrite_tac[focus_s7_symbolic_guard_own_def] >> conj_tac
      >- (strip_tac >> drule_all_then ACCEPT_TAC request_cut_trace_lowered_memory) >>
      rpt strip_tac >>
      `FLOOKUP s1.vs_labels "code_end" = SOME (n2w off)` by
        (drule o1PassLiftTheory.raw_reachable_labels >> strip_tac >>
         qpat_assum `!l. FLOOKUP vs0.vs_labels l = OPTION_MAP n2w _`
           (qspec_then `"code_end"` mp_tac) >> simp[]) >>
      qpat_assum `!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                   _ ==> code_end_offset_ok _ _`
        (qspecl_then [`q0`,`evs`,`qs`,`JointConfig stk PG G tn fn inst t oms om hs h`,
           `j`,`stk1`,`PG1`,`G1`,`tn1`,`fn1`,`inst1`,`s1`,`oms1`,`om1`,`hs1`,`h1`]
           mp_tac) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                   qx_genl_tac [`a`,`stkA`,`PGA`,`GA`,`tnA`,`fnA`,`instA`,`u`,
                                  `omsA`,`omA`,`hsA`,`hA`] >> strip_tac >>
                     `a <= LENGTH evs` by decide_tac >>
                     CCONTR_TAC >>
                     qpat_assum `~(?j stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0. _)`
                       (irule o NOT_ELIM) >>
                     qexistsl_tac [`a`,`stkA`,`PGA`,`GA`,`tnA`,`fnA`,`instA`,`u`,
                                  `omsA`,`omA`,`hsA`,`hA`] >>
                     asm_rewrite_tac[]) >>
      disch_then (mp_tac o PURE_REWRITE_RULE [code_end_offset_ok_def]) >>
      disch_then (qspecl_then [`fn1`,`inst1`,`s1`,`dst`,`x`,`sz`,`src`,`n2w off`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then ACCEPT_TAC) >>
  simp[]
QED

Resume codegen_request_cut_outcome_finalizer[window_gas_empty]:
  qpat_x_assum `~_ ==> ?ht RQ. _`
    mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`ht`, `RQ`] strip_assume_tac) >>
  `LENGTH RQ <= LENGTH t.vs_requests` by (fs[Abbr `n`] >> decide_tac) >>
  `!rq. ?m c.
     asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
       prog' m (entry_asm_state vs0 es) = AsmOK c /\
     c.as_requests = RQ ++ [rq]` by
    (gen_tac >>
     qpat_assum `!SZ rq RD. asm_own_read_trace _ _ _ _ _ _ _`
       (qspecl_then [`ARB:bytes32`, `rq`, `[]:bytes32 list`] assume_tac) >>
     (qpat_assum `asm_own_read_trace _ _ prog env vs0.vs_code ht ss0` (fn th =>
       let val exit = hd (snd (strip_comb (concl th))) in
         Q.SUBGOAL_THEN
           `asm_own_read_trace ^exit (\a. T) prog env vs0.vs_code ht
             (sym_init (entry_asm_state vs0 es))`
           assume_tac
       end)
      >- (irule asm_own_read_trace_prepend >>
          qexistsl_tac [`prefix_len`, `ss0`] >> simp[])) >>
     qspecl_then [`fin`, `rpolicy`, `prog`, `prog'`, `entry_asm_state vs0 es`, `env`,
       `vs0.vs_data_section`, `es`, `ht`, `LENGTH t.vs_requests`, `RQ`, `ARB:bytes32`,
       `rq`, `[]:bytes32 list`] mp_tac
       (Q.INST [`r0` |-> `r`, `final` |-> `final`] accepted_finalizer_read_trace_recording_exit) >>
     qpat_assum `(entry_asm_state vs0 es).as_code = vs0.vs_code`
       (fn eq => PURE_REWRITE_TAC [eq]) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
        simp[NoAsms, Abbr `env`] >> NO_TAC,
        qpat_assum `asm_own_read_trace _ _ _ _ _ _ (sym_init _)` mp_tac >>
        simp[MEM, NoAsms]]) >>
     simp_tac bool_ss [] >>
     disch_then (qx_choosel_then [`m`, `cb`, `cb'`] strip_assume_tac) >>
     qexistsl_tac [`m + 1`, `cb'`] >> simp[]) >>
  qpat_x_assum `!rq. ?m c. _` (fn th =>
    qspec_then `(ARB:call_request) with cr_gas := NONE` strip_assume_tac th >>
    qspec_then `(ARB:call_request) with cr_gas := SOME 0` strip_assume_tac th) >>
  `!idxa idxb x y.
    asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
      prog' idxa (entry_asm_state vs0 es) = AsmOK x /\
    asm_steps (SND (compute_label_offsets prog')) (build_offset_to_pc prog')
      prog' idxb (entry_asm_state vs0 es) = AsmOK y /\ idxa <= idxb ==>
    x.as_requests <<= y.as_requests` by
    (rpt strip_tac >>
     qspecl_then [`SND (compute_label_offsets prog')`, `build_offset_to_pc prog'`, `prog'`,
       `idxa`, `idxb - idxa`, `entry_asm_state vs0 es`, `x`] mp_tac asm_steps_add_ok >>
     `idxa + (idxb - idxa) = idxb` by decide_tac >>
     simp[] >> metis_tac[codegenRequestPrefixTheory.asm_steps_requests]) >>
  `((ARB:call_request) with cr_gas := NONE) = (ARB with cr_gas := SOME 0)` by
    (`c.as_requests <<= c'.as_requests \/ c'.as_requests <<= c.as_requests` by
       metis_tac[LESS_EQ_CASES] >>
     `LENGTH c.as_requests = LENGTH c'.as_requests` by simp[] >>
     `c.as_requests = c'.as_requests` by metis_tac[IS_PREFIX_LENGTH_ANTI] >>
     fs[]) >>
  pop_assum (mp_tac o AP_TERM ``call_request_cr_gas``) >> simp[]
QED

Resume codegen_request_cut_outcome_finalizer[window_gas_available]:
  qpat_x_assum `_ ==> ?ht RQ SZ rq RD. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`ht`, `RQ`, `SZ`, `rq`, `RD`] strip_assume_tac) >>
  `LENGTH RQ <= LENGTH t.vs_requests` by
    (mp_tac (BETA_RULE (Q.INST
       [`M` |-> `\f i st. decode_read_at f i st \/ source_memory_reads_disjoint cplan i st`,
        `s` |-> `s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad; vs_outcomes := TAKE n s0.vs_outcomes|>`,
        `fn` |-> `fn0`, `tv` |-> `{}:string set`, `RD` |-> `RD ++ pad`]
       window_pin_observations)) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     simp[LENGTH_TAKE] >> strip_tac >> fs[Abbr `n`] >> decide_tac) >>
  (qpat_assum `asm_own_read_trace _ _ prog env vs0.vs_code ht ss0` (fn th =>
       let val exit = hd (snd (strip_comb (concl th))) in
         Q.SUBGOAL_THEN
           `asm_own_read_trace ^exit (\a. T) prog env vs0.vs_code ht
             (sym_init (entry_asm_state vs0 es))`
           assume_tac
       end)
      >- (irule asm_own_read_trace_prepend >>
          qexistsl_tac [`prefix_len`, `ss0`] >> simp[])) >>
     qspecl_then [`fin`, `rpolicy`, `prog`, `prog'`, `entry_asm_state vs0 es`, `env`,
       `vs0.vs_data_section`, `es`, `ht`, `LENGTH t.vs_requests`, `RQ`, `SZ`,
       `rq`, `RD`] mp_tac
       (Q.INST [`r0` |-> `r`, `final` |-> `final`] accepted_finalizer_read_trace_recording_exit) >>
     qpat_assum `(entry_asm_state vs0 es).as_code = vs0.vs_code`
       (fn eq => PURE_REWRITE_TAC [eq]) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
        simp[NoAsms, Abbr `env`] >> NO_TAC,
        qpat_assum `asm_own_read_trace _ _ _ _ _ _ (sym_init _)` mp_tac >>
        simp[MEM, NoAsms]]) >>
     simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`m`, `cb`, `cb'`] strip_assume_tac) >>
  `asm_frame_rel_tail [] prog' vs0.vs_data_section es (entry_asm_state vs0 es) es` by
    simp[asm_frame_rel_tail_nil] >>
  `?es1 pre. asm_frame_rel_tail [] prog' vs0.vs_data_section es cb' es1 /\
     call_trace es = pre ++ call_trace es1` by
    (mp_tac (Q.INST [`a` |-> `entry_asm_state vs0 es`, `a1` |-> `cb'`,
       `n` |-> `m + 1`, `es0` |-> `es`, `es` |-> `es`,
       `tail` |-> `[]`, `data` |-> `vs0.vs_data_section`, `prog` |-> `prog'`,
       `r` |-> `r`, `t` |-> `final`] asm_frame_prefix_call_trace_tail) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `RQ ++ [rq] <<= call_requests es` by
    (qpat_x_assum `asm_frame_rel_tail [] prog' _ es cb' es1` mp_tac >>
     simp[asm_frame_rel_tail_nil, asm_frame_rel_def, IS_PREFIX_APPEND] >>
     metis_tac[]) >>
  `EL (LENGTH RQ) (call_requests es) = rq` by
    (qpat_assum `RQ ++ [rq] <<= call_requests es` mp_tac >>
     PURE_REWRITE_TAC [IS_PREFIX_APPEND] >>
     disch_then (qx_choose_then `suffix` SUBST1_TAC) >> simp[EL_APPEND_EQN]) >>
  qpat_x_assum `call_trace es = pre ++ call_trace es1` kall_tac >>
  `t.vs_outcomes = DROP (LENGTH t.vs_requests) (MAP SND (call_trace es))` by
    (mp_tac (Q.INST [`vs` |-> `vs0`, `C` |-> `out.po_unit.cu_context`, `s` |-> `t`]
      raw_reachable_recorded_oracle_drop) >>
     impl_tac >- simp[record_request_def] >>
     simp[Abbr `vs0`, opt_entry_state_own_def, entry_venom_state_def]) >>
  `t.vs_outcomes <> [] /\
    MEM (EL (LENGTH t.vs_requests) (call_requests es), HD t.vs_outcomes) (call_trace es)` by
    (`LENGTH t.vs_requests < LENGTH (call_trace es)` by fs[call_requests_def] >>
     conj_tac >- (simp[DROP_EQ_NIL, LENGTH_DROP] >> decide_tac) >>
     simp[call_requests_def, EL_MAP, HD_DROP] >>
     `(FST (EL (LENGTH t.vs_requests) (call_trace es)),
       SND (EL (LENGTH t.vs_requests) (call_trace es))) =
       EL (LENGTH t.vs_requests) (call_trace es)` by simp[] >>
     gvs[EL_MEM]) >>
  `RTC (\x y. block_step bb x = (OK y,F)) s0 t /\
    t.vs_inst_idx = j /\ get_instruction bb j = SOME inst` by
    (mp_tac (Q.SPECL [`vs0`, `out.po_unit.cu_context`, `q0`, `evs`, `qs`, `stk`,
       `PG`, `G`, `tn`, `fn`, `inst`, `t`, `oms`, `om`, `hs`, `h`, `j0`, `stk0`,
       `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`,
       `bb`, `j`, `cplan`, `LENGTH t.vs_requests`, `n`, `pad`, `RQ`, `SZ`, `rq`,
       `RD`, `fuel`, `t'`] request_cut_native_window_path) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `n`])) >>
     disch_then ACCEPT_TAC) >>
  `LENGTH RQ = LENGTH t.vs_requests /\ t'.vs_requests = RQ ++ [rq]` by
    (mp_tac (BETA_RULE (Q.INST
       [`M` |-> `\f i st. decode_read_at f i st \/ source_memory_reads_disjoint cplan i st`,
        `s` |-> `s0`, `fn` |-> `fn0`, `ctx` |-> `out.po_unit.cu_context`,
        `post` |-> `t'`, `k` |-> `LENGTH t.vs_requests`] request_cut_native_window_recorded)) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[Abbr `n`])) >>
     disch_then ACCEPT_TAC) >>
  fs[EL_APPEND_EQN]
QED

Finalise codegen_request_cut_outcome_finalizer

Theorem codegen_request_cut_outcome_identity:
  !fn inst fuel final k.
  supported_program tops /\ source_typing_ok tops am tx /\
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  generate_context_plan out.po_unit.cu_context = SOME cplan /\
  call_state_rel tops (assemble prog) am tx es /\
  run_call es = SOME (r,final) /\ ~frame_resource_starved es r final /\
  (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
    (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
       joint_trace (entry_venom_state prog cplan es) out.po_unit.cu_context q0 evs qs qlast /\
       j <= LENGTH evs /\
       EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
       request_cut k s /\ ~in_static_abort_prefix fn s /\
       (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
          i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
          lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
       lowered_mem_ok eom (w2n s.vs_initial_fmp) out.po_unit.cu_context fn inst s \/
       ?pad. create_halt_exempt (lowered_mem_fact eom out.po_unit.cu_context) fn
         (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                   vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>)) /\
    (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
       joint_trace (entry_venom_state prog cplan es) out.po_unit.cu_context q0 evs qs qlast /\
       j <= LENGTH evs /\
       EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
       request_cut k s /\ ~in_static_abort_prefix fn s /\
       (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
          i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
          lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
       code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) out.po_unit.cu_context)) /\
  raw_reachable (entry_venom_state prog cplan es) out.po_unit.cu_context
    fn inst t /\
  inst.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
  step_inst fuel out.po_unit.cu_context inst t = OK t' /\
  k < LENGTH t'.vs_requests ==>
  k < LENGTH (call_requests es) /\
  EL k (call_requests es) = EL k t'.vs_requests /\
  t.vs_outcomes <> [] /\
  MEM (EL k (call_requests es), HD t.vs_outcomes) (call_trace es)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`fn`, `inst`, `fuel`, `final`, `k`] mp_tac
    (Q.INST [`fin` |-> `K SOME`, `prog'` |-> `prog`] codegen_request_cut_outcome_finalizer) >>
  fs[accepted_finalizers_def, opt_entry_state_own_identity, venom_state_fupdcanon] >>
  disch_then irule >> conj_tac >> first_assum ACCEPT_TAC
QED
