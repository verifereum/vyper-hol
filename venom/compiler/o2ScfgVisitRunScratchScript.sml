(*
 * Scratch statements for the SimplifyCFG run stage at input rows 6, 12 and
 * 22, over the landed per-visit relation dyn_visit_sim.  Every Theorem
 * whose proof is `cheat` is a statement only, not a result.
 *)
Theory o2ScfgVisitRunScratch
Ancestors
  o2RunStagesScratch o2DynSepTransport o2HistoryTraceBridge
  frameExecutionHistory o1ContractSimplifyCfgSrcFrame
  o2RunAssignElimCarry ptrDiscipline decodeStopReach stateFrame
  o1PassLift simplifyCfgDefs cfgTransform venomInst venomState
  venomExecSemantics venomWf o2PtrRunDriver unitTransformDefs list rich_list finite_map

(* scfg_run_stage's antecedent, at the rows with PHIs. *)
val scfg_in = mk_conj (``MEM j [6; 12; 22:num]``,
  fst (dest_imp (concl (SPEC_ALL scfg_run_stage))));

(* ===== F1: the visit pair ===== *)

(* Visit k of the own-frame visits L is the frame boundary (fn,i,s) of ctx
   under the saved frames stk, with the driver's ghosts PG, G and tn.  A
   visit carries no ghosts and a call changes them, so they are read off
   the frame history whose own part is L up to k. *)
Definition visit_frame_def:
  visit_frame vs ctx stk PG G tn fn i s k (L : list_visit list) <=>
    k < LENGTH L /\
    ?hs h. frame_history vs ctx stk PG G tn fn i s hs h /\
           LIST_REL (\(i,u) (e,g,j,t). g = fn /\ j = i /\ t = u) h
             (TAKE (SUC k) L)
End

(* The pass rewrites a matched instruction only at a jump: its labels, and a
   JNZ whose targets meet becomes a JMP. *)
Definition scfg_inst_agree_def:
  scfg_inst_agree i i' <=>
    i' = i \/
    (MEM i.inst_opcode [JMP; JNZ; DJMP] /\
     MEM i'.inst_opcode [JMP; JNZ; DJMP] /\
     i'.inst_id = i.inst_id /\ i'.inst_outputs = i.inst_outputs /\
     !v. MEM (Var v) i'.inst_operands ==> MEM (Var v) i.inst_operands)
End

(* A matched pair: the landed clause, the same ghosts, and O1's agreement in
   full, equal execution frames and equal variables, in the frame and in
   every saved frame. *)
Definition scfg_run_pair_def:
  scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' <=>
    (!e e'. visit_pair_ok $= (e',f',i',s') (e,f,i,s)) /\
    f' = simplify_cfg_fn f /\ scfg_inst_agree i i' /\ scfg_data_agree s s' /\
    PG' = PG /\ G' = G /\ tn' = tn /\
    scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk'
End

(* A target-only visit is an ASSIGN that was a PHI, and its partner is the
   source visit after that block's PHIs.  The variables and their ghosts
   agree except at outputs of PHIs of the source function. *)
Definition scfg_run_partner_def:
  scfg_run_partner stk PG G tn f i s stk' PG' G' tn' f' i' s' <=>
    (!e'. visit_stutter_ok (e',f',i',s')) /\
    f' = simplify_cfg_fn f /\ i'.inst_opcode = ASSIGN /\
    execution_frame s' = execution_frame s /\
    PG' = PG /\ tn' with t_var := tn.t_var = tn /\
    (!v. ~(?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\
               MEM v p.inst_outputs) ==>
         FLOOKUP s'.vs_vars v = FLOOKUP s.vs_vars v /\
         FLOOKUP G' v = FLOOKUP G v /\
         FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v) /\
    scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk'
End

(* The landed relation of target visits L' to source visits L, with every
   target visit that is a frame paired or partnered. *)
Definition scfg_run_visit_sim_def:
  scfg_run_visit_sim vs C C' St m L L' <=>
    dyn_visit_sim $= St m L L' /\
    !k stk' PG' G' tn' f' i' s'.
      visit_frame vs C' stk' PG' G' tn' f' i' s' k L' ==>
      ?stk PG G tn f i s.
        visit_frame vs C stk PG G tn f i s (m k) L /\
        (if St k
         then scfg_run_partner stk PG G tn f i s stk' PG' G' tn' f' i' s'
         else scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s')
End

(* The fields the run legs read, all from scfg_run_pair: alloc_bound_ok,
   mem_corr's five state fields, dalloca_no_wrap, call_corr, and what the
   taint row's frame conjunct reads.  Nothing on access ranges. *)
Theorem scfg_run_pair_fields:
  scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' /\ inst_wf i ==>
  alloc_bound_ok s s' /\
  s'.vs_alloca_next = s.vs_alloca_next /\ s'.vs_allocas = s.vs_allocas /\
  s'.vs_initial_fmp = s.vs_initial_fmp /\
  s'.vs_gas_readings = s.vs_gas_readings /\ s'.vs_fmp = s.vs_fmp /\
  (dalloca_no_wrap i s ==> dalloca_no_wrap i' s') /\ call_corr i s i' s' /\
  s'.vs_requests = s.vs_requests /\ s'.vs_call_ctx = s.vs_call_ctx /\
  s'.vs_accounts = s.vs_accounts /\ s'.vs_transient = s.vs_transient
Proof
  strip_tac >>
  fs[scfg_run_pair_def] >>
  `alloc_bound_ok s s'` by
    (fs[scfg_data_agree_def, execution_frame_def, venom_state_component_equality,
        alloc_bound_ok_def, allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  `dalloca_no_wrap i s ==> dalloca_no_wrap i' s'` by
    (Cases_on `i' = i` >> fs[scfg_inst_agree_def]
     >- (simp[dalloca_no_wrap_def] >>
         `!op. eval_operand op s = eval_operand op s'` by
           metis_tac[scfg_data_agree_eval_operand] >>
         fs[scfg_data_agree_def, execution_frame_def, venom_state_component_equality]) >>
     gvs[dalloca_no_wrap_def]) >>
  `call_corr i s i' s'` by
    (Cases_on `i' = i` >> fs[scfg_inst_agree_def, call_corr_def] >>
     strip_tac >> gvs[inst_wf_def, decode_invoke_def] >>
     conj_tac
     >- fs[scfg_data_agree_def, execution_frame_def, venom_state_component_equality] >>
     metis_tac[scfg_data_agree_eval_operands]) >>
  fs[scfg_data_agree_def, execution_frame_def, venom_state_component_equality]
QED

(* scfg_dyn_visit_sim runs f and its output over contexts that agree on
   every callee; the stage's C and C' differ there.  At X = X' = C this
   closes the gap: the own-frame visits do not see the callees change. *)
Theorem scfg_callee_change_visits:
  ^scfg_in /\ MEM g C'.ctx_functions /\ fn_entry_state g s ==>
  !fuel'. ?fuel.
    frame_visits [] (trace_function fuel' C' g s) <<=
    frame_visits [] (trace_function fuel C g s)
Proof
  cheat
QED

(* F1 at the stage, for each function and entry state. *)
Theorem scfg_run_visit_sim_stage:
  ^scfg_in /\
  lookup_function nm C.ctx_functions = SOME f /\
  lookup_function nm C'.ctx_functions = SOME f' /\ fn_entry_state f s ==>
  !fuel'. ?fuel St m.
    scfg_run_visit_sim vs C C' St m
      (frame_visits [] (trace_function fuel C f s))
      (frame_visits [] (trace_function fuel' C' f' s))
Proof
  cheat
QED
