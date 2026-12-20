(* The request-cut companion through the assembly optimizer: a lowered
   request step below the cut is the frame's next recorded call, and the
   head of the step's outcomes answers it in the call trace.

   TOP-LEVEL: codegen_request_cut_outcome_opt_own.
 *)
Theory guardRequestCutOpt
Ancestors
  guardRequestCutIdentity e2eRequestCutDefs e2eEntry e2eDefs asmOptimizer
  createHaltDefs unitMemInv staticAbortDefs contextRawReachable
  contextCodegenRel o1PipelineCorrect codegen stackPlanGen unitTransformDefs
  venomExecSemantics venomState callTrace list

Theorem codegen_request_cut_outcome_opt_own:
  !fn inst fuel final k.
  asm_opt_finalizer rpolicy prog = SOME prog' /\
  supported_program tops /\
  source_typing_ok tops am tx /\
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
  qspecl_then [`fn`, `inst`, `fuel`, `final`, `k`] mp_tac
    (Q.INST [`fin` |-> `asm_opt_finalizer`] codegen_request_cut_outcome_finalizer) >>
  fs[accepted_finalizers_def, venom_state_fupdcanon] >>
  disch_then irule >> conj_tac >> first_assum ACCEPT_TAC
QED
