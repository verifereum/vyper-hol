(*
 * Scratch statements for the SimplifyCFG run stage at input rows 6, 12 and
 * 22, over the landed per-visit relation dyn_visit_sim.  Every Theorem
 * whose proof is `cheat` is a statement only, not a result.
 *)
Theory o2ScfgVisitRunScratch
Ancestors
  lowerDloadPtrTerminal contextCodegenRel codegenRel memLocDefs
  o2RunStagesScratch o2DynSepTransport o2HistoryTraceBridge
  frameExecutionHistory o1ContractSimplifyCfgSrcFrame
  o2RunAssignElimCarry ptrDiscipline decodeStopReach stateFrame
  o1PassLift simplifyCfgDefs cfgTransform venomInst venomState
  venomExecSemantics venomWf o2PtrRunDriver unitTransformDefs list rich_list finite_map

(* scfg_run_stage's antecedent, at the rows with PHIs; its last conjunct is
   the no-DJMP fact at 6 and 12. *)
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
   every saved frame.  The revert-forward fact goes from source to target in
   the frame. *)
Definition scfg_run_pair_def:
  scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' <=>
    (!e e'. visit_pair_ok $= (e',f',i',s') (e,f,i,s)) /\
    f' = simplify_cfg_fn f /\ scfg_inst_agree i i' /\ scfg_data_agree s s' /\
    PG' = PG /\ G' = G /\ tn' = tn /\
    scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk' /\
    (in_revert_forward f s ==> in_revert_forward f' s')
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

Theorem scfg_run_pair_revert_forward:
  scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' ==>
  in_revert_forward f s ==> in_revert_forward f' s'
Proof
  simp[scfg_run_pair_def]
QED

(* The pointer state at the target's own instruction.  It cites
   scfg_run_pair_revert_forward; at one instruction the transports are
   scfg_access_ok_transport and scfg_taint_ok_transport. *)
Theorem scfg_run_pair_ptr_state_ok:
  scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' /\
  ptr_state_ok lo G tn f i s ==>
  ptr_state_ok lo G' tn' f' i' s'
Proof
  strip_tac >> drule scfg_run_pair_revert_forward >> disch_tac >>
  fs[scfg_run_pair_def, ptr_state_ok_def] >> gvs[] >>
  Cases_on `i' = i`
  >- metis_tac[scfg_access_ok_transport, scfg_taint_ok_transport] >>
  fs[scfg_inst_agree_def] >>
  simp[access_ok_def, source_memory_write_ranges_def,
       source_memory_read_ranges_def, mem_write_ops_def, mem_read_ops_def,
       taint_ok_def] >>
  fs[taint_ok_def] >> rpt strip_tac >> Cases_on `op` >>
  gvs[op_taint_def] >> rename1 `MEM (Var v) _` >>
  first_x_assum (qspec_then `Var v` mp_tac) >> simp[op_taint_def] >> metis_tac[]
QED

(* The partner is an ASSIGN and the execution frames are equal, so neither
   part asks for the source's pointer state. *)
Theorem scfg_run_partner_ptr_state_alloc_bound:
  scfg_run_partner stk PG G tn f i s stk' PG' G' tn' f' i' s' ==>
  ptr_state_ok lo G' tn' f' i' s' /\ alloc_bound_ok s s'
Proof
  simp[scfg_run_partner_def, ptr_state_ok_def] >> strip_tac >>
  simp[dload_terminal_assign_access, dload_terminal_assign_taint] >>
  fs[execution_frame_def, venom_state_component_equality, alloc_bound_ok_def,
     allocas_from_def, allocas_below_fmp_def] >> metis_tac[]
QED

(* ===== The landed visit chain, widened by the pair ===== *)

(* The ghosts at visit k of the own visits L of one frame, from G0 and tn0
   at visit 0: frame_history's steps, with call i s PG G tn tn2 standing
   for a callee's run that leaves the taints tn2.  No context is read, so it
   applies to the functions between the pass's input and its output. *)
Inductive own_visit_ghosts:
[~entry:]
  (!call PG G0 tn0 (L : list_visit list).
     L <> [] ==> own_visit_ghosts call PG G0 tn0 L 0 G0 tn0)
[~next:]
  (!call PG G0 tn0 L k G tn e g i s s'.
     own_visit_ghosts call PG G0 tn0 L k G tn /\ SUC k < LENGTH L /\
     EL k L = (e,g,i,s) /\
     ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
     step_inst_base i s = OK s' ==>
     own_visit_ghosts call PG G0 tn0 L (SUC k)
       (step_prov PG G i s') (step_taint i s s' tn))
[~block:]
  (!call PG G0 tn0 L k G tn e g i s s'.
     own_visit_ghosts call PG G0 tn0 L k G tn /\ SUC k < LENGTH L /\
     EL k L = (e,g,i,s) /\
     is_terminator i.inst_opcode /\ step_inst_base i s = OK s' ==>
     own_visit_ghosts call PG G0 tn0 L (SUC k)
       (entry_prov g s' G) (entry_taint_vars g s' tn))
[~ret:]
  (!call PG G0 tn0 L k G tn e g i s tn2.
     own_visit_ghosts call PG G0 tn0 L k G tn /\ SUC k < LENGTH L /\
     EL k L = (e,g,i,s) /\
     i.inst_opcode = INVOKE /\ call i s PG G tn tn2 ==>
     own_visit_ghosts call PG G0 tn0 L (SUC k)
       (DRESTRICT G (COMPL (set i.inst_outputs)))
       (tn2 with t_var := DRESTRICT tn.t_var (COMPL (set i.inst_outputs))))
End

(* scfg_run_pair and scfg_run_partner on one frame's own visits, saved frames
   aside: target visits ws against source visits us of f. *)
Definition scfg_own_sim_def:
  scfg_own_sim f St m (us : list_visit list) (ws : list_visit list) <=>
    let off_phis = \v. ~?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\
                            MEM v p.inst_outputs in
    (!k e' g' i' s' e g i s.
       k < LENGTH ws /\ EL k ws = (e',g',i',s') /\ EL (m k) us = (e,g,i,s) ==>
       if St k then
         i'.inst_opcode = ASSIGN /\ execution_frame s' = execution_frame s /\
         !v. off_phis v ==> FLOOKUP s'.vs_vars v = FLOOKUP s.vs_vars v
       else scfg_inst_agree i i' /\ scfg_data_agree s s') /\
    !call PG G0 tn0 k G' tn'.
      (!i s t. scfg_data_agree s t ==> call i s = call i t) /\
      own_visit_ghosts call PG G0 tn0 ws k G' tn' ==>
      ?G tn. own_visit_ghosts call PG G0 tn0 us (m k) G tn /\
        if St k then
          tn' with t_var := tn.t_var = tn /\
          !v. off_phis v ==> FLOOKUP G' v = FLOOKUP G v /\
                             FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v
        else G' = G /\ tn' = tn
End

(* scfg_dyn_visit_sim's relation between a function and a later form of it in
   the pass, with scfg_own_sim beside dyn_visit_sim.  The body up to
   scfg_own_sim and the PHI clause is the landed file's own notation
   (scfg_visit_relation over scfg_visit_map), spelled out only because that
   notation is local there: at the port the two clauses are added to it and
   this definition goes.  The PHI clause makes scfg_own_sim compose. *)
Definition scfg_visit_relation_pair_def:
  scfg_visit_relation_pair f g <=>
    fn_entry_label g = fn_entry_label f /\
    (!p. MEM p (fn_insts g) /\ p.inst_opcode = PHI ==>
         ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\
             q.inst_outputs = p.inst_outputs) /\
    !C s n. fn_entry_state f s ==> ?k St m.
      let us = frame_visits [] (trace_function k C f s);
          ws = frame_visits [] (trace_function n C g s) in
        dyn_visit_sim $= St m us ws /\
        (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
          visit_stutter_ok (EL j ws)) /\
        (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
          ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
          ?h. h < LENGTH ws /\ ~St h /\ m h = k) /\
        scfg_own_sim f St m us ws
End

(* scfg_dyn_visit_sim with scfg_own_sim beside it, under its own antecedent;
   it is this text's first conjunct.  Its proof is the landed one: the
   relation above through collapse_property_joint, no further induction.
   A converted PHI is a run of ASSIGNs in the target; that none reads the
   output of another PHI of its block is the landed
   scfg_covered_conversion_source_separate, from ssa_weak through
   scfg_fn_ok_weak_ssa. *)
Theorem scfg_dyn_visit_sim_pair:
  ^(fst (dest_imp (concl (SPEC_ALL scfg_dyn_visit_sim)))) ==>
  !fuel'. ?fuel St m.
    let us = frame_visits [] (trace_function fuel X f s);
        ws = frame_visits [] (trace_function fuel' X' f' s) in
      dyn_visit_sim $= St m us ws /\ scfg_own_sim f St m us ws
Proof
  cheat
QED

(* scfg_dyn_visit_sim runs f and its output over contexts that agree on
   every callee; the stage's C and C' differ there.  At X = X' = C this
   closes the gap: the own-frame visits do not see the callees change.  That
   an INVOKE returning under C' returns the same state under C is landed:
   simplify_cfg_djmp_bisim_o2 for each function, at the row's flag,
   fn_bisim_ctx_bisim, then ctx_bisim_step_ok. *)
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
