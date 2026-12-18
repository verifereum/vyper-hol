Theory guardRequestCutAlignment
Ancestors
  e2eRequestCutDefs e2eDefs e2eEntry asmOptimizer codegenSymRel
  codegen stackPlanGen unitTransformDefs o1PipelineCorrect
  unitMemInv staticAbortDefs contextRawReachable ptrDiscipline
  venomExecSemantics callTrace frameOutcome vfmExecution
  guardRequestCutIdentity guardRequestCutOpt

(* Match a witnessed request step to the corresponding non-precompile call
   in the EVM frame. The lowered witness lets the simulation stop at the
   request, with no termination or memory obligation beyond that cut. *)
Theorem codegen_request_cut_outcome:
  !fin tops am tx rpolicy unit out prog cplan prog' es r es'
   vs0 D k vs fn inst s fuel s' fn' inst' t fuel' t'.
    fin IN accepted_finalizers /\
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
      (!q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
         joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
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
         joint_trace vs0 out.po_unit.cu_context q0 evs qs qlast /\
         j <= LENGTH evs /\
         EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h /\
         request_cut k s /\ ~in_static_abort_prefix fn s /\
         (!i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
            i < j /\ EL i (q0::qs) = JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ==>
            lowered_mem_ok eom (w2n s1.vs_initial_fmp) out.po_unit.cu_context fn1 inst1 s1) ==>
         code_end_offset_ok (\c fn' inst' u. fn' = fn /\ inst' = inst /\ u = s) out.po_unit.cu_context)) /\
    raw_reachable vs unit.cu_context fn inst s /\
    inst.inst_opcode <> INVOKE /\ LENGTH s.vs_requests = k /\
    step_inst fuel unit.cu_context inst s = OK s' /\
    k < LENGTH s'.vs_requests /\
    raw_reachable vs0 out.po_unit.cu_context fn' inst' t /\
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel' out.po_unit.cu_context inst' t = OK t' /\
    k < LENGTH t'.vs_requests /\
    request_agree_except D (EL k s'.vs_requests) (EL k t'.vs_requests) /\
    t.vs_outcomes = s.vs_outcomes ==>
    k < LENGTH (call_requests es) /\
    request_agree_except D (EL k s'.vs_requests) (EL k (call_requests es)) /\
    s.vs_outcomes <> [] /\
    MEM (EL k (call_requests es), HD s.vs_outcomes) (call_trace es)
Proof
  rpt gen_tac >> strip_tac >>
  `fin = K SOME \/ fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
  gvs[]
  >- (`opt_entry_state_own prog prog cplan es = entry_venom_state prog cplan es` by
        metis_tac[opt_entry_state_own_identity] >>
      pop_assum (fn th => fs[th]) >>
      qspecl_then [`fn'`, `inst'`, `fuel'`, `es'`, `LENGTH s.vs_requests`] mp_tac
        codegen_request_cut_outcome_identity >>
      impl_tac >- (simp[] >> metis_tac[]) >>
      strip_tac >> gvs[]) >>
  qspecl_then [`fn'`, `inst'`, `fuel'`, `es'`, `LENGTH s.vs_requests`] mp_tac
    codegen_request_cut_outcome_opt_own >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >> gvs[]
QED
