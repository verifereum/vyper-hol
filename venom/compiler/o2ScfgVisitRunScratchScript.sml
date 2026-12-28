(*
 * Scratch statements for the SimplifyCFG run stage at input rows 6, 12 and
 * 22, over the landed per-visit relation dyn_visit_sim.  Every Theorem
 * whose proof is `cheat` is a statement only, not a result.
 *)
Theory o2ScfgVisitRunScratch
Ancestors
  lowerDloadPtrTerminal contextCodegenRel codegenRel memLocDefs
  o2DynSepTransport o2HistoryTraceBridge
  frameExecutionHistory o1ContractSimplifyCfgSrcFrame
  o2RunAssignElimCarry ptrDiscipline decodeStopReach stateFrame
  o1PassLift simplifyCfgDefs cfgTransform venomInst venomState
  venomExecSemantics venomWf o2PtrRunDriver unitTransformDefs list rich_list finite_map
  o2FnRowCheck
Libs o2RunStageTermsLib

(* scfg_run_stage's antecedent, at the rows with PHIs; its last conjunct is
   the no-DJMP fact at 6 and 12. *)
val scfg_in = mk_conj (``MEM j [0; 6; 12; 22:num]``,
  fst (dest_imp (o2RunStageTermsLib.scfg_run_stage_term)));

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
   every saved frame.  The revert-forward and decode-read facts go from source
   to target in the frame. *)
Definition scfg_run_pair_def:
  scfg_run_pair stk PG G tn f i s stk' PG' G' tn' f' i' s' <=>
    (!e e'. visit_pair_ok $= (e',f',i',s') (e,f,i,s)) /\
    f' = simplify_cfg_fn f /\ scfg_inst_agree i i' /\ scfg_data_agree s s' /\
    PG' = PG /\ G' = G /\ tn' = tn /\
    scfg_saved_stack (\f i s g j t. g = simplify_cfg_fn f) stk stk' /\
    (in_revert_forward f s ==> in_revert_forward f' s') /\
    (decode_read_at f i s ==> decode_read_at f' i' s')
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
       else scfg_inst_agree i i' /\ scfg_data_agree s s' /\
         (decode_read_at g i s ==> decode_read_at g' i' s') /\
         (in_revert_forward g s ==> in_revert_forward g' s')) /\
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

(* The ghost half of scfg_own_sim at a converted PHI, taints: an ASSIGN of op
   writes what phis_taint writes for a PHI p selecting op, and nothing else.
   Its last hypothesis is the reading order: op reads the same before the
   block and at the ASSIGN. *)
Theorem scfg_assign_step_taint[local]:
  i.inst_opcode = ASSIGN /\ i.inst_operands = [op] /\
  step_inst_base i s = OK s' /\
  p.inst_outputs = i.inst_outputs /\
  resolve_phi lbl p.inst_operands = SOME op /\
  op_taint tn op = op_taint T0 op ==>
  step_taint i s s' tn =
    tn with t_var :=
      set_var_taint tn.t_var p.inst_outputs (phi_taint (SOME lbl) T0 p)
Proof
  strip_tac >>
  `?out w. i.inst_outputs = [out] /\ eval_operand op s = SOME w /\
           s' = update_var out w s` by
    (qpat_x_assum `step_inst_base i s = OK s'` mp_tac >>
     simp[step_inst_base_def, AllCaseEqs()] >> metis_tac[]) >>
  gvs[phi_taint_def] >>
  metis_tac[cj 2 lowerDloadPtrOrdinaryTheory.assign_ghost_updates]
QED

Triviality scfg_first_prov_single:
  first_prov G [op] = op_prov G op
Proof
  Cases_on `op_prov G op` >> simp[first_prov_def]
QED

Triviality scfg_phi_ghost_write_commute:
  !ps G tn.
    EVERY (\i. !x. MEM x outs ==>
      ~MEM x i.inst_outputs /\
      resolve_phi p i.inst_operands <> SOME (Var x)) ps ==>
    phis_prov (SOME p) (set_prov G outs r) ps =
      set_prov (phis_prov (SOME p) G ps) outs r /\
    phis_taint (SOME p)
      (tn with t_var := set_var_taint tn.t_var outs m) ps =
      set_var_taint (phis_taint (SOME p) tn ps) outs m
Proof
  Induct >> simp[phis_prov_def, phis_taint_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_prov_def,phis_taint_def] >>
  `phi_prov (SOME p) (set_prov G outs r) h = phi_prov (SOME p) G h /\
   phi_taint (SOME p) (tn with t_var := set_var_taint tn.t_var outs m) h =
     phi_taint (SOME p) tn h` by
    (simp[phi_prov_def,phi_taint_def] >>
     Cases_on `resolve_phi p h.inst_operands` >> simp[] >>
     Cases_on `x` >>
     gvs[op_prov_def,op_taint_def,o1FrameLockstepTheory.FLOOKUP_set_prov,
        o2Keep2StepTheory.FLOOKUP_set_var_taint] >> metis_tac[]) >>
  simp[] >> rw[fmap_eq_flookup,o1FrameLockstepTheory.FLOOKUP_set_prov,
    o2Keep2StepTheory.FLOOKUP_set_var_taint] >> metis_tac[]
QED

Triviality scfg_phi_ghost_fold:
  !ps G tn.
    EVERY (\i. i.inst_opcode = PHI) ps /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
    (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
      resolve_phi p j.inst_operands <> SOME (Var x)) ==>
    FOLDL
      (\(G,tn) i. (set_prov G i.inst_outputs (phi_prov (SOME p) G i),
         tn with t_var := set_var_taint tn.t_var i.inst_outputs
                          (phi_taint (SOME p) tn i))) (G,tn) ps =
    (phis_prov (SOME p) G ps, tn with t_var := phis_taint (SOME p) tn ps)
Proof
  Induct >> simp[phis_prov_def,phis_taint_def] >> rpt strip_tac >>
  `EVERY (\i. !x. MEM x h.inst_outputs ==>
       ~MEM x i.inst_outputs /\
       resolve_phi p i.inst_operands <> SOME (Var x)) ps` by
    (fs[EVERY_MEM,ALL_DISTINCT_APPEND,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
  first_x_assum (qspecl_then
    [`set_prov G h.inst_outputs (phi_prov (SOME p) G h)`,
     `tn with t_var := set_var_taint tn.t_var h.inst_outputs (phi_taint (SOME p) tn h)`] mp_tac) >>
  impl_tac >- (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  disch_then SUBST1_TAC >>
  simp[phis_prov_def,phis_taint_def,scfg_phi_ghost_write_commute]
QED

Triviality scfg_phi_assign_ghost_step:
  i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
  MEM p actual_preds /\ resolve_phi p i.inst_operands = SOME op0 /\
  a = fix_phi_inst actual_preds i /\ a.inst_opcode = ASSIGN /\
  step_inst_base a s = OK t ==>
  step_prov PG G a t = set_prov G i.inst_outputs (phi_prov (SOME p) G i) /\
  step_taint a s t tn = tn with t_var :=
    set_var_taint tn.t_var i.inst_outputs (phi_taint (SOME p) tn i)
Proof
  strip_tac >>
  `filter_phi_ops actual_preds i.inst_operands = [Label p;op0]` by
    (irule (cj 3 simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phi_covered_shape) >> gvs[]) >>
  `a.inst_operands = [op0]` by
    (qpat_assum `a = _` (fn th => simp[th,fix_phi_inst_def])) >>
  `a.inst_outputs = i.inst_outputs` by
    (qpat_assum `a = _` (fn th => simp[th,fix_phi_inst_def])) >>
  conj_tac
  >- simp[step_prov_def,out_prov_def,scfg_first_prov_single,phi_prov_def] >>
  irule scfg_assign_step_taint >> metis_tac[]
QED

Triviality scfg_own_ghost_assign_last:
  own_visit_ghosts call PG G0 tn0 L (SUC k) G' tn' /\
  EL k L = (e,g,i,s) /\ i.inst_opcode = ASSIGN ==>
  ?G tn t. own_visit_ghosts call PG G0 tn0 L k G tn /\
    step_inst_base i s = OK t /\
    G' = step_prov PG G i t /\ tn' = step_taint i s t tn
Proof
  strip_tac >>
  qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once own_visit_ghosts_cases,is_terminator_def] >>
  metis_tac[]
QED

Triviality scfg_own_phi_assign_slice:
  !ps G' tn'.
    own_visit_ghosts call PG G0 tn0 L (k + LENGTH ps) G' tn' /\
    EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
      (?op0. resolve_phi p i.inst_operands = SOME op0) /\
      (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
    MEM p actual_preds /\
    (!j. j < LENGTH ps ==> ?e g s.
       EL (k+j) L = (e,g,fix_phi_inst actual_preds (EL j ps),s)) ==>
    ?G tn. own_visit_ghosts call PG G0 tn0 L k G tn /\
      (G',tn') = FOLDL
        (\(G,tn) i. (set_prov G i.inst_outputs (phi_prov (SOME p) G i),
         tn with t_var := set_var_taint tn.t_var i.inst_outputs
                          (phi_taint (SOME p) tn i))) (G,tn) ps
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  simp[SNOC_APPEND,EVERY_APPEND,EL_APPEND,arithmeticTheory.ADD_CLAUSES] >> rpt strip_tac >>
  rename1 `h.inst_opcode = PHI` >>
  `?e g s. EL (k + LENGTH ps) L = (e,g,fix_phi_inst actual_preds h,s)` by
    (first_x_assum (qspec_then `LENGTH ps` mp_tac) >> simp[]) >>
  drule_all scfg_own_ghost_assign_last >> strip_tac >>
  `?G0' tn0'. own_visit_ghosts call PG G0 tn0 L k G0' tn0' /\
      (G,tn) = FOLDL
        (\(G,tn) i. (set_prov G i.inst_outputs (phi_prov (SOME p) G i),
         tn with t_var := set_var_taint tn.t_var i.inst_outputs
                          (phi_taint (SOME p) tn i))) (G0',tn0') ps` by
    (first_x_assum irule >> simp[] >> rpt strip_tac >>
     first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`i` |-> `h`, `a` |-> `fix_phi_inst actual_preds h`] scfg_phi_assign_ghost_step) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`G0'`,`tn0'`] >>
  simp[FOLDL_APPEND] >> qpat_x_assum `(G,tn) = _` (fn th => simp[GSYM th])
QED

Triviality scfg_own_phi_assign_prefix:
  own_visit_ghosts call PG G0 tn0 L (k + LENGTH ps) G' tn' /\
  EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
    (?op0. resolve_phi p i.inst_operands = SOME op0) /\
    (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
  MEM p actual_preds /\ ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
  (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
    resolve_phi p j.inst_operands <> SOME (Var x)) /\
  (!j. j < LENGTH ps ==> ?e g s.
    EL (k+j) L = (e,g,fix_phi_inst actual_preds (EL j ps),s)) ==>
  ?G tn. own_visit_ghosts call PG G0 tn0 L k G tn /\
    G' = phis_prov (SOME p) G ps /\
    tn' = tn with t_var := phis_taint (SOME p) tn ps
Proof
  strip_tac >> drule_all scfg_own_phi_assign_slice >> strip_tac >>
  mp_tac (Q.SPECL [`ps`,`G`,`tn`] scfg_phi_ghost_fold) >>
  simp[] >> impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >> strip_tac >>
  qexistsl_tac [`G`,`tn`] >> gvs[]
QED

Triviality scfg_own_ghost_block_last:
  own_visit_ghosts call PG G0 tn0 L (SUC k) G' tn' /\
  EL k L = (e,g,i,s) /\ is_terminator i.inst_opcode /\
  step_inst_base i s = OK t ==>
  ?G tn. own_visit_ghosts call PG G0 tn0 L k G tn /\
    G' = entry_prov g t G /\ tn' = entry_taint_vars g t tn
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once own_visit_ghosts_cases] >> metis_tac[]
QED

Triviality scfg_selected_phi_ghosts:
  !ps qs. LIST_REL (\i j.
    i.inst_opcode = PHI /\ j.inst_opcode = PHI /\
    i.inst_outputs = j.inst_outputs /\
    OPTION_BIND prev (\p. resolve_phi p i.inst_operands) =
    OPTION_BIND next (\q. resolve_phi q j.inst_operands)) ps qs ==>
  phis_prov prev G ps = phis_prov next G qs /\
  phis_taint prev tn ps = phis_taint next tn qs
Proof
  Induct >> Cases_on `qs` >> simp[phis_prov_def, phis_taint_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `i.inst_outputs = j.inst_outputs` >>
  simp[phis_prov_def, phis_taint_def] >>
  `phi_prov prev G i = phi_prov next G j /\
   phi_taint prev tn i = phi_taint next tn j` by
    (Cases_on `prev` >> Cases_on `next` >>
     fs[phi_prov_def, phi_taint_def, optionTheory.OPTION_BIND_def] >>
     CASE_TAC >> gvs[]) >>
  first_x_assum drule >> simp[]
QED

Triviality scfg_retained_phi_operands:
  MEM p actual_preds /\
  EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
    (fix_phi_inst actual_preds i).inst_opcode = PHI) ps ==>
  LIST_REL (\i j. i.inst_opcode = PHI /\ j.inst_opcode = PHI /\
    i.inst_outputs = j.inst_outputs /\
    OPTION_BIND (SOME p) (\q. resolve_phi q i.inst_operands) =
    OPTION_BIND (SOME p) (\q. resolve_phi q j.inst_operands))
    ps (MAP (fix_phi_inst actual_preds) ps)
Proof
  simp[EVERY_MEM] >> strip_tac >>
  simp[LIST_REL_EL_EQN, EL_MAP, optionTheory.OPTION_BIND_def] >>
  qx_gen_tac `n` >> strip_tac >>
  `MEM (EL n ps) ps` by simp[EL_MEM] >>
  first_x_assum drule >> strip_tac >>
  `((fix_phi_inst actual_preds (EL n ps)).inst_opcode <> NOP)` by simp[] >>
  simp[simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phi_outputs,
       simplifyCfgPhiSemanticsTheory.scfg_fix_phi_retained_resolve]
QED

Triviality scfg_phi_entry_snapshot:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ s.vs_prev_bb = prev /\
  ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions ==>
  entry_prov f s G = phis_prov prev G ps /\
  entry_taint_vars f s tn = tn with t_var := phis_taint prev tn ps
Proof
  strip_tac >> simp[entry_prov_def, entry_taint_vars_def] >>
  CONV_TAC (LAND_CONV (LAND_CONV (ONCE_REWRITE_CONV [ptrPhiUpdateTheory.phis_prov_prefix]))) >>
  CONV_TAC (RAND_CONV (LAND_CONV (ONCE_REWRITE_CONV [ptrPhiUpdateTheory.phis_taint_prefix]))) >>
  simp[]
QED

(* Retained PHIs can read a different predecessor label after a merge or
   bypass. Their output names and selected operands are the comparison. *)
Triviality scfg_retained_phi_entry_ghosts:
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME fb /\
  LIST_REL (\i j. i.inst_opcode = PHI /\ j.inst_opcode = PHI /\
    i.inst_outputs = j.inst_outputs /\
    OPTION_BIND s.vs_prev_bb (\p. resolve_phi p i.inst_operands) =
    OPTION_BIND t.vs_prev_bb (\q. resolve_phi q j.inst_operands))
    (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
    (TAKE (phi_prefix_length fb.bb_instructions) fb.bb_instructions) ==>
  entry_prov f s G = entry_prov g t G /\
  entry_taint_vars f s tn = entry_taint_vars g t tn
Proof
  strip_tac >> simp[entry_prov_def, entry_taint_vars_def] >>
  pure_once_rewrite_tac[ptrPhiUpdateTheory.phis_prov_prefix, ptrPhiUpdateTheory.phis_taint_prefix] >>
  metis_tac[scfg_selected_phi_ghosts]
QED

Triviality scfg_phi_repair_mode:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  all_reachable f /\ MEM bb f.fn_blocks /\
  ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
  actual_preds = pred_labels f bb.bb_label /\ MEM p actual_preds /\
  (!i. MEM i ps ==> ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) ==>
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
  (EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
     (?op. resolve_phi p i.inst_operands = SOME op) /\
     (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
   (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
      resolve_phi p j.inst_operands <> SOME (Var x)) \/
   EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
     (fix_phi_inst actual_preds i).inst_opcode = PHI) ps)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode = PHI) ps` by
    simp[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  `!i. MEM i ps ==> MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
       phi_well_formed i.inst_operands /\
       EVERY (\q. ?op. resolve_phi q i.inst_operands = SOME op) actual_preds` by
    (gen_tac >> strip_tac >>
     `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
       (conj_tac
        >- metis_tac[TAKE_DROP, MEM_APPEND] >>
        fs[EVERY_MEM]) >>
     `inst_wf i` by (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     simp[] >> conj_tac >- gvs[inst_wf_def] >>
     gvs[] >> irule simplifyCfgPhiBlockSemanticsTheory.scfg_reachable_pred_coverage >>
     fs[cfgWfTheory.all_reachable_def]) >>
  conj_tac
  >- (gvs[] >> irule simplifyCfgPhiSemanticsTheory.scfg_phi_prefix_outputs_distinct >>
      qexists_tac `f` >> fs[cfgWfTheory.all_reachable_def]) >>
  `ALL_DISTINCT actual_preds` by
    metis_tac[simplifyCfgPhiBlockSemanticsTheory.scfg_pred_labels_distinct] >>
  `EVERY (\i. (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps \/
   EVERY (\i. (fix_phi_inst actual_preds i).inst_opcode = PHI) ps` by
    (irule scfg_phi_uniform_repair >> simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (disj1_tac >> fs[EVERY_MEM] >>
      rpt strip_tac >>
      mp_tac (Q.INST [`fn` |-> `f`, `bb` |-> `bb`, `i` |-> `j`, `j` |-> `i`, `v` |-> `x`]
        simplifyCfgPhiBlockSemanticsTheory.scfg_covered_conversion_source_separate) >>
      fs[cfgWfTheory.all_reachable_def, EVERY_MEM] >> metis_tac[]) >>
  disj2_tac >> fs[EVERY_MEM] >> metis_tac[]
QED

Triviality scfg_chain_selected_phi_ghosts:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ can_merge_blocks f a b /\
  MEM a f.fn_blocks /\ MEM b f.fn_blocks /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\ s.vs_current_bb <> b.bb_label /\
  (!i l. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
    MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label) /\
  s.vs_prev_bb = SOME p /\ fn_cfg_edge f p s.vs_current_bb ==>
  phis_prov (SOME (if p = b.bb_label then a.bb_label else p)) G
    (scfg_chain_block a b bb).bb_instructions = phis_prov (SOME p) G bb.bb_instructions /\
  phis_taint (SOME (if p = b.bb_label then a.bb_label else p)) tn
    (scfg_chain_block a b bb).bb_instructions = phis_taint (SOME p) tn bb.bb_instructions
Proof
  strip_tac >>
  `bb.bb_label = s.vs_current_bb /\ bb_well_formed bb` by
    metis_tac[lookup_block_member_label, venomExecProofsTheory.wf_function_bb_well_formed] >>
  `phi_prefix_length (scfg_chain_block a b bb).bb_instructions =
     phi_prefix_length bb.bb_instructions` by
    (mp_tac (Q.INST [`n` |-> `0`] o2ScfgDjumpMergeEntryTheory.scfg_djmp_chain_eval_phis) >>
     simp[] >> metis_tac[]) >>
  qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  `TAKE n (scfg_chain_block a b bb).bb_instructions =
     MAP (scfg_phi_image a b bb.bb_label) (TAKE n bb.bb_instructions)` by
    (simp[simplifyCfgMergePathsTheory.scfg_chain_block_def, GSYM MAP_TAKE] >>
     Cases_on `s.vs_current_bb = a.bb_label` >> simp[] >>
     `bb = a` by metis_tac[wf_function_def, venomExecProofsTheory.same_label_same_block,
                           lookup_block_member_label] >>
     qpat_x_assum `bb = a` SUBST_ALL_TAC >>
     `n <= LENGTH (FRONT a.bb_instructions)` by
       (imp_res_tac venomExecProofsTheory.phi_prefix_length_lt_wf >>
        fs[Abbr `n`, bb_well_formed_def, LENGTH_FRONT] >> decide_tac) >>
     AP_TERM_TAC >>
     `TAKE n (FRONT a.bb_instructions ++ b.bb_instructions) =
        TAKE n (FRONT a.bb_instructions)` by (irule TAKE_APPEND1 >> first_assum ACCEPT_TAC) >>
     pop_assum SUBST1_TAC >> irule TAKE_FRONT >>
     fs[bb_well_formed_def, LENGTH_FRONT] >> Cases_on `a.bb_instructions` >> fs[] >> decide_tac) >>
  pure_once_rewrite_tac[ptrPhiUpdateTheory.phis_prov_prefix, ptrPhiUpdateTheory.phis_taint_prefix] >>
  simp[] >> irule scfg_selected_phi_ghosts >>
  simp[LIST_REL_EL_EQN, EL_MAP, optionTheory.OPTION_BIND_def] >>
  rpt strip_tac >> rename1 `j < LENGTH (TAKE n bb.bb_instructions)` >>
  `j < n /\ j < LENGTH bb.bb_instructions` by fs[LENGTH_TAKE_EQ, AllCaseEqs()] >>
  simp[EL_TAKE] >>
  `MEM (EL j bb.bb_instructions) bb.bb_instructions /\
   (EL j bb.bb_instructions).inst_opcode = PHI` by
    (simp[EL_MEM] >> metis_tac[venomExecProofsTheory.phi_prefix_length_el_phi, Abbr `n`]) >>
  simp[] >>
  qpat_x_assum `bb.bb_label = s.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
  match_mp_tac (Q.INST [`f` |-> `f`, `bb` |-> `bb`]
    o2ScfgDjumpMergeEntryTheory.chain_phi_resolve) >>
  `inst_wf (EL j bb.bb_instructions)` by
    (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[lookup_block_member_label]) >>
  gvs[can_merge_blocks_def, inst_wf_def] >> metis_tac[]
QED

Triviality scfg_bypass_selected_phi_ghosts:
  scfg_bypass_hyp f a b f' /\ MEM bb f.fn_blocks /\ fn_cfg_edge f p bb.bb_label ==>
  phis_prov (SOME (if p = b.bb_label then a.bb_label else p)) G
    (scfg_bypass_block a b bb).bb_instructions = phis_prov (SOME p) G bb.bb_instructions /\
  phis_taint (SOME (if p = b.bb_label then a.bb_label else p)) tn
    (scfg_bypass_block a b bb).bb_instructions = phis_taint (SOME p) tn bb.bb_instructions
Proof
  strip_tac >>
  pure_once_rewrite_tac[ptrPhiUpdateTheory.phis_prov_prefix, ptrPhiUpdateTheory.phis_taint_prefix] >>
  simp[simplifyCfgBypassEntryTheory.scfg_bypass_phi_prefix_length,
       simplifyCfgBypassClosureTheory.scfg_bypass_block_def, GSYM MAP_TAKE] >>
  irule scfg_selected_phi_ghosts >>
  simp[LIST_REL_EL_EQN, EL_MAP, optionTheory.OPTION_BIND_def] >>
  rpt strip_tac >> rename1 `j < LENGTH (TAKE _ bb.bb_instructions)` >>
  `j < phi_prefix_length bb.bb_instructions /\ j < LENGTH bb.bb_instructions` by
    fs[LENGTH_TAKE_EQ, AllCaseEqs()] >>
  simp[EL_TAKE] >> qabbrev_tac `i = EL j bb.bb_instructions` >>
  `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
    simp[Abbr `i`, EL_MEM, venomExecProofsTheory.phi_prefix_length_el_phi] >>
  simp[simplifyCfgBypassPhiClosureTheory.scfg_bypass_image_phi,
       simplifyCfgStructTheory.update_phi_bypass_shape] >>
  `scfg_normalized f /\ wf_function f` by
    metis_tac[simplifyCfgBypassClosureTheory.scfg_bypass_hyp_def,
              simplifyCfgBypassClosureTheory.scfg_bypass_old_static,
              simplifyCfgStaticInterfaceTheory.scfg_static_wf] >>
  Cases_on `bb.bb_label = HD (bb_succs b)`
  >- (`bb_well_formed bb /\ phi_values_agree a.bb_label b.bb_label bb.bb_instructions /\
       a.bb_label <> b.bb_label` by
        (fs[simplifyCfgBypassClosureTheory.scfg_bypass_hyp_def] >> gvs[] >>
         metis_tac[lookup_block_member_label, venomExecProofsTheory.same_label_same_block,
                   wf_function_def, simplifyCfgDataflowTheory.can_bypass_jump_labels_distinct]) >>
      `phi_well_formed i.inst_operands /\ ?op. resolve_phi p i.inst_operands = SOME op` by
        metis_tac[simplifyCfgBypassEntryTheory.scfg_normalized_phi_selection] >>
      simp[simplifyCfgStructTheory.update_phi_bypass_shape] >>
      metis_tac[simplifyCfgBypassPhiTheory.scfg_update_phi_bypass_selected]) >>
  `p <> b.bb_label` by
    (fs[simplifyCfgBypassClosureTheory.scfg_bypass_hyp_def] >> gvs[] >>
     metis_tac[simplifyCfgBypassPathsTheory.scfg_bypass_outgoing, wf_function_def]) >>
  simp[]
QED

Triviality scfg_own_retained_phi_entry:
  own_visit_ghosts call PG G0 tn0 ws (SUC k) G' tn' /\
  SUC l < LENGTH us /\ EL k ws = (e',g,j,u) /\ EL l us = (e,f,i,s) /\
  is_terminator j.inst_opcode /\ step_inst_base j u = OK v /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK t /\
  (!G tn. own_visit_ghosts call PG G0 tn0 ws k G tn ==>
          own_visit_ghosts call PG G0 tn0 us l G tn) /\
  (!G tn. entry_prov f t G = entry_prov g v G /\
          entry_taint_vars f t tn = entry_taint_vars g v tn) ==>
  own_visit_ghosts call PG G0 tn0 us (SUC l) G' tn'
Proof
  strip_tac >> drule_all scfg_own_ghost_block_last >>
  disch_then (qx_choosel_then [`G`, `tn`] strip_assume_tac) >>
  metis_tac[cj 3 own_visit_ghosts_rules]
QED

(* The source takes its PHI snapshot at the terminator. The target takes
   the corresponding snapshot at entry or finishes it via its ASSIGNs. *)
Triviality scfg_own_phi_repair_entry:
  own_visit_ghosts call PG G0 tn0 ws (SUC k + LENGTH cs) G' tn' /\
  SUC l < LENGTH us /\
  EL k ws = (e',g,i,s) /\ EL l us = (e,f,i,s) /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK t /\
  (!G tn. own_visit_ghosts call PG G0 tn0 ws k G tn ==>
          own_visit_ghosts call PG G0 tn0 us l G tn) /\
  lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME (fix_phis_in_block actual_preds bb) /\
  t.vs_prev_bb = SOME p /\ wf_function f /\ fn_inst_wf f /\
  simplify_cfg_fn_ok f /\ all_reachable f /\
  actual_preds = pred_labels f bb.bb_label /\ MEM p actual_preds /\
  ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
  (!i. MEM i ps ==> ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) /\
  cs = FILTER (\i. (fix_phi_inst actual_preds i).inst_opcode <> PHI) ps /\
  (!j. j < LENGTH cs ==> ?e h u.
    EL (SUC k + j) ws = (e,h,fix_phi_inst actual_preds (EL j cs),u)) ==>
  own_visit_ghosts call PG G0 tn0 us (SUC l) G' tn'
Proof
  strip_tac >>
  `MEM bb f.fn_blocks /\ bb_well_formed bb` by
    metis_tac[venomExecProofsTheory.wf_function_bb_well_formed, lookup_block_member_label] >>
  mp_tac scfg_phi_repair_mode >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qabbrev_tac `tail = DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  `bb.bb_instructions = ps ++ tail /\ EVERY (\i. i.inst_opcode <> PHI) tail` by
    (simp[Abbr `tail`] >> irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >>
     fs[bb_well_formed_def]) >>
  qabbrev_tac `rs = FILTER (\i. (fix_phi_inst actual_preds i).inst_opcode = PHI) ps` >>
  ` (fix_phis_in_block actual_preds bb).bb_instructions =
     MAP (fix_phi_inst actual_preds) rs ++ MAP (fix_phi_inst actual_preds) cs ++ tail` by
     (qpat_x_assum `ps = TAKE _ _` kall_tac >>
      match_mp_tac (Q.INST [`ps` |-> `ps`]
        simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phis_partition_instructions) >>
      simp[Abbr `rs`]) >>
  qpat_x_assum `bb.bb_instructions = ps ++ tail` kall_tac >>
  qpat_x_assum `actual_preds = pred_labels _ _` kall_tac
  >- (`rs = [] /\ cs = ps` by
        (qpat_assum `cs = FILTER _ ps` SUBST1_TAC >>
         qpat_assum `EVERY _ ps` mp_tac >>
         simp_tac (srw_ss()) [Abbr `rs`, FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >>
         metis_tac[]) >>
      pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS) >>
      qpat_x_assum `ps = FILTER _ ps` kall_tac >>
      `EVERY (\i. i.inst_opcode <> PHI) (fix_phis_in_block actual_preds bb).bb_instructions` by
        (qpat_x_assum `ps = TAKE _ _` kall_tac >> fs[EVERY_MAP, EVERY_MEM, MEM_MAP] >>
         rpt strip_tac >> res_tac >> gvs[]) >>
      mp_tac (Q.INST [`k` |-> `SUC k`, `L` |-> `ws`] scfg_own_phi_assign_prefix) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`Gentry`, `tnentry`] strip_assume_tac) >>
      drule_all scfg_own_ghost_block_last >>
      disch_then (qx_choosel_then [`Gprev`, `tnprev`] strip_assume_tac) >>
      `entry_prov g t Gprev = Gprev /\ entry_taint_vars g t tnprev = tnprev` by
        simp[entry_prov_def, entry_taint_vars_def, scfg_phis_prov_no_phi, scfg_phis_taint_no_phi] >>
      `entry_prov f t Gprev = phis_prov (SOME p) Gprev ps /\
       entry_taint_vars f t tnprev = tnprev with t_var := phis_taint (SOME p) tnprev ps` by
        (match_mp_tac (Q.INST [`bb` |-> `bb`] scfg_phi_entry_snapshot) >> simp[]) >>
      `own_visit_ghosts call PG G0 tn0 us (SUC l)
         (entry_prov f t Gprev) (entry_taint_vars f t tnprev)` by
        (irule (cj 3 own_visit_ghosts_rules) >> simp[] >> metis_tac[]) >>
      gvs[]) >>
  `rs = ps /\ cs = []` by
    (qpat_assum `cs = FILTER _ ps` SUBST1_TAC >>
     qpat_assum `EVERY _ ps` mp_tac >>
     simp_tac (srw_ss()) [Abbr `rs`, FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  fs[LENGTH, arithmeticTheory.ADD_0] >>
  match_mp_tac (Q.INST [`e'` |-> `e'`, `g` |-> `g`, `j` |-> `i`, `u` |-> `s`,
    `v` |-> `t`, `e` |-> `e`, `f` |-> `f`, `i` |-> `i`, `s` |-> `s`,
    `t` |-> `t`, `ws` |-> `ws`, `k` |-> `k`] scfg_own_retained_phi_entry) >>
  simp[] >>
  `phi_prefix_length (MAP (fix_phi_inst actual_preds) ps ++ tail) = LENGTH ps` by
    (mp_tac (Q.SPECL [`MAP (fix_phi_inst actual_preds) ps`, `tail`]
       simplifyCfgFixupSemanticsTheory.scfg_phi_prefix_append) >>
     fs[EVERY_MAP, EVERY_MEM]) >>
  rpt gen_tac >>
  match_mp_tac (Q.INST [`bb` |-> `bb`, `fb` |-> `fix_phis_in_block actual_preds bb`]
    scfg_retained_phi_entry_ghosts) >>
  qpat_x_assum `ps = TAKE _ _`
    (fn th => simp[GSYM th, TAKE_APPEND1, listTheory.TAKE_LENGTH_TOO_LONG]) >>
  mp_tac scfg_retained_phi_operands >> simp[optionTheory.OPTION_BIND_def]
QED

(* ===== The three block steps with scfg_own_sim carried ===== *)

(* The landed file's own notation, local there. *)
Overload scfg_visit_map[local] = Term `\us ws St m.
  dyn_visit_sim $= St m us ws /\
  (!j. j < LENGTH ws /\ ~St j /\ visit_stutter_ok (EL (m j) us) ==>
    visit_stutter_ok (EL j ws)) /\
  (!k j. j < LENGTH ws /\ ~St j /\ k < m j /\ k < LENGTH us /\
    ~(case EL k us of (e,f,i,s) => dyn_alloc_site i s = NONE) ==>
    ?h. h < LENGTH ws /\ ~St h /\ m h = k)`

Overload scfg_pair_map[local] = Term `\f us ws St m.
  scfg_visit_map us ws St m /\ scfg_own_sim f St m us ws`

(* At a block boundary: no block yet, or both runs end in the same
   terminator, matched, which steps to s. *)
Overload scfg_phi_fold_prefix[local] = Term `\f s0 s us ws St m.
  scfg_pair_map f us ws St m /\
  (ws <> [] ==> m 0 = 0 /\ ~St 0) /\
  ((us = [] /\ ws = [] /\ s = s0) \/
    (us <> [] /\ ws <> [] /\ ~St (LENGTH ws - 1) /\
     m (LENGTH ws - 1) = LENGTH us - 1 /\
     ?e e' i z. LAST us = (e,f,i,z) /\ LAST ws = (e',fix_all_phis f,i,z) /\
       is_terminator i.inst_opcode /\ step_inst_base i z = OK s))`

(* The landed local notation scfg_visit_normal, with the two it is written in. *)
Overload protected_scfg_label[local] = Term `\f P p.
  ?bb. lookup_block p f.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
    (bb_succs bb = [] \/
     (?c t e. (LAST bb.bb_instructions).inst_opcode = JNZ /\
        (LAST bb.bb_instructions).inst_operands = [c; Label t; Label e] /\
        !x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) \/
     (?i. MEM i (FRONT bb.bb_instructions) /\ i.inst_opcode = ASSERT) \/
     (?d n. d <> n /\ d <> p /\ djmp_lists f d p /\
        fn_entry_label f = SOME n /\ fn_succ f n p /\ fn_succ f n d))`
Overload scfg_table_protection[local] = Term `\f.
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  ?P. (!d bb l. is_djmp_block f d bb /\ LENGTH (bb_succs bb) = 2 /\
                djmp_lists f d l ==> l IN P) /\
      (!p. p IN P ==> protected_scfg_label f P p)`
Overload scfg_visit_normal[local] = Term `\f.
  (scfg_reachuses_inv f /\ EVERY o2_label_positions_ok (fn_insts f) /\
   scfg_table_protection f /\
   (!bb inst. MEM bb f.fn_blocks /\ MEM inst bb.bb_instructions /\
              inst.inst_opcode = PHI ==>
              ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)))) /\
  scfg_phi_preds f /\ fn_phi_labels_preds f /\ all_reachable f`

Triviality scfg_own_ghost_index:
  own_visit_ghosts call PG G0 tn0 L k G tn ==> k < LENGTH L
Proof
  simp[Once own_visit_ghosts_cases] >> Cases_on `L` >> simp[] >>
  strip_tac >> simp[]
QED

Theorem scfg_own_ghost_append_prefix:
  !k G tn. k < LENGTH xs ==>
    (own_visit_ghosts call PG G0 tn0 (xs ++ ys) k G tn <=>
     own_visit_ghosts call PG G0 tn0 xs k G tn)
Proof
  Induct >- (rpt strip_tac >> once_rewrite_tac[own_visit_ghosts_cases] >>
    Cases_on `xs` >> fs[]) >>
  rpt strip_tac >> once_rewrite_tac[own_visit_ghosts_cases] >>
  `k < LENGTH xs` by decide_tac >>
  simp[EL_APPEND] >> metis_tac[]
QED

Theorem scfg_own_ghost_append_suffix:
  ys <> [] ==>
  !k G tn.
    own_visit_ghosts call PG G0 tn0 (xs ++ ys) (LENGTH xs + k) G tn <=>
    ?Ga ta. own_visit_ghosts call PG G0 tn0 (xs ++ ys) (LENGTH xs) Ga ta /\
            own_visit_ghosts call PG Ga ta ys k G tn
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> simp[] >>
      CONV_TAC (RAND_CONV (BINDER_CONV (BINDER_CONV
        (RAND_CONV (REWR_CONV own_visit_ghosts_cases))))) >>
      simp[]) >>
  rpt gen_tac >> simp[arithmeticTheory.ADD_CLAUSES] >>
  CONV_TAC
    (LAND_CONV (REWR_CONV own_visit_ghosts_cases) THENC
     RAND_CONV (BINDER_CONV (BINDER_CONV
       (RAND_CONV (REWR_CONV own_visit_ghosts_cases))))) >>
  simp[EL_APPEND_EQN] >>
  `~(LENGTH xs + k < LENGTH xs) /\ LENGTH xs + k - LENGTH xs = k`
    by decide_tac >>
  simp[] >>
  `(SUC (k + LENGTH xs) < LENGTH xs + LENGTH ys <=> SUC k < LENGTH ys)`
    by decide_tac >>
  qpat_x_assum `!G tn. _ <=> _`
    (assume_tac o ONCE_REWRITE_RULE [arithmeticTheory.ADD_SYM]) >>
  asm_simp_tac bool_ss [] >> rw[EQ_IMP_THM] >> metis_tac[]
QED

Triviality scfg_own_ghost_same_step:
  own_visit_ghosts call PG G0 tn0 ws (SUC k) G' tn' /\
  SUC l < LENGTH us /\ EL k ws = (e',g,i,s) /\ EL l us = (e,f,i,s) /\
  (!G tn. own_visit_ghosts call PG G0 tn0 ws k G tn ==>
      own_visit_ghosts call PG G0 tn0 us l G tn) /\
  (!t G tn. is_terminator i.inst_opcode /\ step_inst_base i s = OK t ==>
     entry_prov g t G = entry_prov f t G /\
     entry_taint_vars g t tn = entry_taint_vars f t tn) ==>
  own_visit_ghosts call PG G0 tn0 us (SUC l) G' tn'
Proof
  strip_tac >>
  qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once own_visit_ghosts_cases] >> strip_tac >> gvs[] >>
  once_rewrite_tac[own_visit_ghosts_cases] >> simp[] >>
  metis_tac[]
QED

Triviality scfg_data_agree_base_ok_back:
  scfg_data_agree s t /\ i.inst_opcode <> INVOKE /\
  step_inst_base i t = OK v ==>
  ?u. step_inst_base i s = OK u /\ scfg_data_agree u v
Proof
  strip_tac >>
  mp_tac (Q.INST [`k` |-> `0`, `C'` |-> `C`]
    scfg_data_agree_ok_back) >>
  simp[step_inst_non_invoke] >> metis_tac[step_inst_non_invoke]
QED

Triviality scfg_own_ghost_ordinary_pair:
  own_visit_ghosts call PG G0 tn0 ws (SUC k) G' tn' /\
  SUC l < LENGTH us /\ EL k ws = (e',g,i,t) /\ EL l us = (e,f,i,s) /\
  ~is_terminator i.inst_opcode /\ scfg_data_agree s t /\
  (!j u v. scfg_data_agree u v ==> call j u = call j v) /\
  (!G tn. own_visit_ghosts call PG G0 tn0 ws k G tn ==>
          own_visit_ghosts call PG G0 tn0 us l G tn) ==>
  own_visit_ghosts call PG G0 tn0 us (SUC l) G' tn'
Proof
  strip_tac >>
  qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once own_visit_ghosts_cases] >> strip_tac >> gvs[]
  >- (drule_all scfg_data_agree_base_ok_back >> strip_tac >>
      rename1 `step_inst_base i t = OK v` >>
      rename1 `step_inst_base i s = OK u` >>
      `step_prov PG G i v = step_prov PG G i u /\
       step_taint i t v tn = step_taint i s u tn` by
        metis_tac[scfg_data_agree_step_prov,scfg_data_agree_step_taint] >>
      asm_simp_tac bool_ss [] >>
      metis_tac[cj 2 own_visit_ghosts_rules]) >>
  irule (cj 4 own_visit_ghosts_rules) >> metis_tac[]
QED

Triviality scfg_own_ghost_skip_jump:
  EL cut us = (e,f,i,s) /\ is_terminator i.inst_opcode /\
  step_inst_base i s = OK t /\ SUC cut < LENGTH us /\
  (!G tn. entry_prov f t G = G /\ entry_taint_vars f t tn = tn) /\
  own_visit_ghosts call PG G0 tn0 us cut G tn ==>
  own_visit_ghosts call PG G0 tn0 us (SUC cut) G tn
Proof
  strip_tac >> metis_tac[cj 3 own_visit_ghosts_rules]
QED

(* Cut is the index of the source jump that the chain splice drops.
   The terminal common visit can be matched without stepping past it. *)
Triviality scfg_own_visit_pair_cut:
  (!j. j < LENGTH ws ==> m j = if j < cut then j else SUC j) /\
  (!j. j < LENGTH ws ==> m j < LENGTH us /\
    ?e e' f g i i' s t. EL (m j) us = (e,f,i,s) /\ EL j ws = (e',g,i',t) /\
      scfg_inst_agree i i' /\ scfg_data_agree s t /\
      (decode_read_at f i s ==> decode_read_at g i' t) /\
      (in_revert_forward f s ==> in_revert_forward g t) /\
      (SUC j < LENGTH ws ==> i' = i /\ ~is_terminator i.inst_opcode)) /\
  (cut < LENGTH ws ==> ?e f i s t. EL cut us = (e,f,i,s) /\
     is_terminator i.inst_opcode /\ step_inst_base i s = OK t /\
     !G tn. entry_prov f t G = G /\ entry_taint_vars f t tn = tn) ==>
  scfg_own_sim fn (K F) m us ws
Proof
  strip_tac >> simp[scfg_own_sim_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!j. j < LENGTH ws ==> m j < LENGTH us /\ _`
        (qspec_then `k` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> gvs[scfg_inst_agree_def]) >>
  qx_genl_tac [`call`,`PG`,`G0`,`tn0`,`k`,`G'`,`tn'`] >>
  qid_spec_tac `tn'` >> qid_spec_tac `G'` >> qid_spec_tac `k` >>
  Induct
  >- (rpt gen_tac >> strip_tac >>
      `0 < LENGTH ws` by metis_tac[scfg_own_ghost_index] >>
      qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
      simp[Once own_visit_ghosts_cases] >> strip_tac >> fs[] >>
      `m 0 < LENGTH us` by metis_tac[] >>
      `us <> []` by (Cases_on `us` >> fs[]) >>
      `own_visit_ghosts call PG G0 tn0 us 0 G0 tn0` by
        metis_tac[cj 1 own_visit_ghosts_rules] >>
      `m 0 = if 0 < cut then 0 else 1` by simp[] >>
      Cases_on `cut` >> gvs[] >>
      metis_tac[SIMP_RULE (srw_ss()) []
        (Q.INST [`cut` |-> `0`] scfg_own_ghost_skip_jump)]) >>
  rpt gen_tac >> strip_tac >>
  `SUC k < LENGTH ws` by metis_tac[scfg_own_ghost_index] >>
  `k < LENGTH ws` by decide_tac >>
  qpat_assum `!j. j < LENGTH ws ==> m j < LENGTH us /\ _` (qspec_then `k` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `m (SUC k) < LENGTH us` by metis_tac[] >>
  `m k = if k < cut then k else SUC k` by simp[] >>
  `m (SUC k) = if SUC k < cut then SUC k else SUC (SUC k)` by simp[] >>
  `SUC (m k) <= m (SUC k)` by decide_tac >>
  `own_visit_ghosts call PG G0 tn0 us (SUC (m k)) G' tn'` by
    (irule scfg_own_ghost_ordinary_pair >>
     conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- decide_tac >>
     qexistsl_tac [`e`,`e'`,`f`,`g`,`i`,`k`,`s`,`t`,`ws`] >>
     fs[]) >>
  Cases_on `SUC k = cut`
  >- (`m k = k /\ m (SUC k) = SUC cut` by simp[] >>
      `cut < LENGTH ws` by decide_tac >>
      metis_tac[scfg_own_ghost_skip_jump]) >>
  `m (SUC k) = SUC (m k)` by decide_tac >>
  metis_tac[]
QED

Triviality scfg_chain_own_visit_pair:
  m = (\j. if j < cut then j else SUC j) /\
  (!j. j < LENGTH ws ==> m j < LENGTH us /\
    ?e e' f g i s t. EL (m j) us = (e,f,i,s) /\ EL j ws = (e',g,i,t) /\
      scfg_data_agree s t /\
      (decode_read_at f i s ==> decode_read_at g i t) /\
      (in_revert_forward f s ==> in_revert_forward g t) /\
      (SUC j < LENGTH ws ==> ~is_terminator i.inst_opcode)) /\
  (cut < LENGTH ws ==> ?e f i s t. EL cut us = (e,f,i,s) /\
     is_terminator i.inst_opcode /\ step_inst_base i s = OK t /\
     !G tn. entry_prov f t G = G /\ entry_taint_vars f t tn = tn) ==>
  scfg_own_sim fn (K F) m us ws
Proof
  strip_tac >>
  irule scfg_own_visit_pair_cut >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!j. j < LENGTH ws ==> _` (drule_then strip_assume_tac) >>
      conj_tac >- simp[] >>
      qexistsl_tac [`e`,`e'`,`f`,`g`,`i`,`i`,`s`,`t`] >>
      simp[scfg_inst_agree_def]) >>
  qexists_tac `cut` >> simp[]
QED

Triviality scfg_trace_block_own_nonlast:
  !j s. SUC j < LENGTH (frame_visits p (trace_block p d fuel C f bb s)) ==>
    case EL j (frame_visits p (trace_block p d fuel C f bb s)) of
      (e,g,i,t) => ~is_terminator i.inst_opcode
Proof
  Induct >> (gen_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- simp[Once dftGasFromListTraceDefsTheory.trace_defs,
          o2DynRootsDefsTheory.frame_visits_def] >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] SUBST1_TAC) >>
  Cases_on `step_inst fuel C x s` >> simp[] >>
  Cases_on `is_terminator x.inst_opcode` >> simp[])
QED

Triviality scfg_chain_fragment_fields:
  scfg_payload s t /\ fuel' <= fuel /\
  (!k. k < n ==> get_instruction bt (t.vs_inst_idx + k) =
                 get_instruction bb (s.vs_inst_idx + k)) /\
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C g bt t) /\
  j < n /\ j < LENGTH ys ==>
  j < LENGTH xs /\
  ?e e' i u v. EL j xs = (e,f,i,u) /\ EL j ys = (e',g,i,v) /\
    scfg_data_agree u v
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`n`,`s`,`t`] (Q.INST
    [`X` |-> `C`,`b` |-> `bb`,`b'` |-> `bt`,`f'` |-> `g`]
    scfg_aligned_trace_fragment)) >>
  impl_tac >- metis_tac[] >>
  qpat_assum `xs = _` (SUBST1_TAC o SYM) >>
  qpat_assum `ys = _` (SUBST1_TAC o SYM) >>
  PURE_REWRITE_TAC[LIST_REL_EL_EQN] >> strip_tac >>
  `j < LENGTH (TAKE n ys) /\ j < LENGTH xs` by
    (qpat_x_assum `xs = _` kall_tac >> qpat_x_assum `ys = _` kall_tac >>
     `LENGTH (TAKE n ys) <= LENGTH xs` by
       metis_tac[LENGTH_TAKE_LE] >>
     Cases_on `n <= LENGTH ys` >> fs[LENGTH_TAKE_EQ] >> decide_tac) >>
  `?i v. EL j ys = ((p,d',i.inst_id),g,i,v)` by
    metis_tac[scfg_frame_trace_block_coordinate] >>
  `?i u. EL j xs = ((p,d,i.inst_id),f,i,u)` by
    metis_tac[scfg_frame_trace_block_coordinate] >>
  qpat_x_assum `!n'. n' < LENGTH (TAKE n ys) ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  asm_simp_tac (srw_ss()) [EL_TAKE] >>
  strip_tac >> metis_tac[scfg_data_agree_payload]
QED

Triviality scfg_chain_visit_segment:
  scfg_chain_segment a b s t /\
  (s.vs_current_bb = a.bb_label ==>
    s.vs_inst_idx + j < LENGTH (FRONT a.bb_instructions)) /\
  scfg_data_agree u v /\
  j < LENGTH (frame_visits p (trace_block p d fuel C f bb s)) /\
  j < LENGTH (frame_visits p (trace_block p d' fuel' C g bt t)) /\
  EL j (frame_visits p (trace_block p d fuel C f bb s)) = (e,f,i,u) /\
  EL j (frame_visits p (trace_block p d' fuel' C g bt t)) = (e',g,i,v) ==>
  scfg_chain_segment a b u v
Proof
  strip_tac >>
  qpat_assum `j < LENGTH (frame_visits p (trace_block p d fuel C f bb s))`
    (strip_assume_tac o MATCH_MP scfg_frame_trace_block_coordinate) >>
  qpat_assum `j < LENGTH (frame_visits p (trace_block p d' fuel' C g bt t))`
    (strip_assume_tac o MATCH_MP scfg_frame_trace_block_coordinate) >>
  gvs[simplifyCfgMergeSegmentTheory.scfg_chain_segment_def,scfg_data_agree_payload] >>
  decide_tac
QED

Triviality scfg_chain_block_own_pair:
  scfg_visit_normal f /\ can_merge_blocks f a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (scfg_chain f a b).fn_blocks = SOME bt /\
  bt = scfg_chain_block a b bb /\ s.vs_current_bb <> b.bb_label /\
  s.vs_current_bb = t.vs_current_bb /\ scfg_payload s t /\ ~s.vs_halted /\
  s.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  t.vs_inst_idx = s.vs_inst_idx /\ fuel' <= fuel /\ fuel' <= fuel2 /\
  xs = frame_visits p (trace_block p d fuel C f bb s) /\
  ys = frame_visits p (trace_block p d' fuel' C (scfg_chain f a b) bt t) /\
  zs = (if s.vs_current_bb = a.bb_label then
      case exec_block fuel C bb s of
        OK w => xs ++ frame_visits p (trace_block p (SUC d) fuel2 C f b w)
      | _ => xs else xs) /\
  cut = (if s.vs_current_bb = a.bb_label then LENGTH (FRONT a.bb_instructions)
         else LENGTH bb.bb_instructions) - s.vs_inst_idx ==>
  scfg_own_sim f (K F) (\j. if j < cut then j else SUC j) zs ys
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f` by fs[simplifyCfgReachusesTheory.scfg_reachuses_inv_def] >>
  `(LAST a.bb_instructions).inst_opcode = JMP` by
    (match_mp_tac (Q.INST [`f` |-> `f`,`bb` |-> `a`,`d` |-> `a.bb_label`,`l` |-> `b.bb_label`]
       (cj 1 o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2)) >>
     fs[can_merge_blocks_def]) >>
  `!i u v. scfg_chain_segment a b u v ==>
      (decode_read_at f i u ==> decode_read_at (scfg_chain f a b) i v) /\
      (in_revert_forward f u ==> in_revert_forward (scfg_chain f a b) v)` by
    (rpt gen_tac >> strip_tac >> conj_tac >> strip_tac
     >- (match_mp_tac (Q.INST [`s` |-> `u`]
           simplifyCfgReadWindowTheory.scfg_chain_segment_decode_read_core) >> simp[])
     >- (match_mp_tac (Q.INST [`s` |-> `u`]
           simplifyCfgFrameRfTheory.scfg_chain_segment_revert_forward_core) >> simp[])) >>
  `bb.bb_label = s.vs_current_bb /\ bb_well_formed bb` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `!j. j < cut ==> get_instruction bt (t.vs_inst_idx + j) =
                    get_instruction bb (s.vs_inst_idx + j)` by
    (rpt strip_tac >> qpat_assum `bt = _` SUBST1_TAC >>
     qpat_assum `t.vs_inst_idx = _` SUBST1_TAC >>
     irule scfg_chain_nonphi_fetch >> simp[] >>
     strip_tac >> `bb = a` by metis_tac[optionTheory.SOME_11] >>
     gvs[] >> decide_tac) >>
  `?rest. zs = xs ++ rest` by
    (qpat_assum `zs = _` SUBST1_TAC >> Cases_on `s.vs_current_bb = a.bb_label` >>
     simp[] >> Cases_on `exec_block fuel C bb s` >> simp[] >>
     metis_tac[APPEND_NIL]) >>
  `!j. j < cut /\ j < LENGTH ys ==> j < LENGTH zs /\
     ?e e' i u v. EL j zs = (e,f,i,u) /\
       EL j ys = (e',scfg_chain f a b,i,v) /\ scfg_data_agree u v /\
       scfg_chain_segment a b u v` by
    (gen_tac >> strip_tac >> drule_all (Q.INST [`n` |-> `cut`,`j` |-> `j`,
       `g` |-> `scfg_chain f a b`] scfg_chain_fragment_fields) >>
     strip_tac >> qpat_assum `zs = xs ++ rest` SUBST1_TAC >>
     conj_tac >- (simp_tac (srw_ss()) [] >> decide_tac) >>
     qexistsl_tac [`e`,`e'`,`i`,`u`,`v`] >>
     asm_simp_tac bool_ss [EL_APPEND_EQN] >>
     `scfg_chain_segment a b s t /\
       (s.vs_current_bb = a.bb_label ==>
         s.vs_inst_idx + j < LENGTH (FRONT a.bb_instructions))` by
       (Cases_on `s.vs_current_bb = a.bb_label` >>
        qpat_x_assum `j < cut` mp_tac >>
        qpat_x_assum `s.vs_current_bb = t.vs_current_bb` (fn th =>
          PURE_REWRITE_TAC [simplifyCfgMergeSegmentTheory.scfg_chain_segment_def, SYM th]) >>
        asm_simp_tac bool_ss [] >>
        decide_tac) >>
     match_mp_tac (Q.INST [`g` |-> `scfg_chain f a b`] scfg_chain_visit_segment) >>
     map_every (fn q => qpat_assum q (fn th => PURE_REWRITE_TAC [SYM th]))
       [`xs = frame_visits _ _`,`ys = frame_visits _ _`] >> simp[]) >>
  `!j e g i v. SUC j < LENGTH ys /\ EL j ys = (e,g,i,v) ==>
      ~is_terminator i.inst_opcode` by
    (rpt strip_tac >> mp_tac (Q.SPECL [`j`,`t`]
        (Q.INST [`bb` |-> `bt`,`f` |-> `scfg_chain f a b`,
                 `fuel` |-> `fuel'`,`d` |-> `d'`] scfg_trace_block_own_nonlast)) >>
     qpat_assum `ys = _` (SUBST1_TAC o SYM) >> simp[]) >>
  mp_tac (Q.INST [`m` |-> `\j. if j < cut then j else SUC j`,
     `us` |-> `zs`,`ws` |-> `ys`,`fn` |-> `f`] scfg_chain_own_visit_pair) >>
  (impl_tac >- (simp_tac (srw_ss()) [] >>
  Cases_on `LENGTH ys <= cut`
  >- (conj_tac
      >- (gen_tac >> strip_tac >> `j < cut` by decide_tac >>
          qpat_assum `!j. j < cut /\ _ ==> _` (qspec_then `j` mp_tac) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          strip_tac >> simp_tac bool_ss [ASSUME ``j < cut``] >>
          conj_tac >- first_assum ACCEPT_TAC >>
          qexistsl_tac [`e`,`e'`,`f`,`scfg_chain f a b`,`i`,`u`,`v`] >>
          simp_tac bool_ss [ASSUME ``EL j zs = (e,f,i,u)``,
                           ASSUME ``EL j ys = (e',scfg_chain f a b,i,v)``,
                           ASSUME ``scfg_data_agree u v``] >>
          qpat_assum `!i u v. scfg_chain_segment a b u v ==> _`
            (qspecl_then [`i`,`u`,`v`] mp_tac) >> simp[] >> metis_tac[]) >>
      strip_tac >> `F` by decide_tac >> fs[]) >>
  `s.vs_current_bb = a.bb_label` by
    (CCONTR_TAC >>
     `wf_function (scfg_chain f a b)` by
       (mp_tac (BETA_RULE scfg_visit_chain_normal) >>
        impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
          qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
        simp[simplifyCfgReachusesTheory.scfg_reachuses_inv_def]) >>
     `bb_well_formed bt` by
       metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
     qpat_assum `s.vs_current_bb = t.vs_current_bb` (SUBST_ALL_TAC o SYM) >>
     mp_tac (Q.SPECL [`cut`,`t`] (Q.INST
       [`bb` |-> `bt`,`f` |-> `scfg_chain f a b`,`fuel` |-> `fuel'`,`d` |-> `d'`]
       scfg_trace_block_length)) >>
     impl_tac >- fs[simplifyCfgMergePathsTheory.scfg_chain_block_def] >>
     qpat_assum `ys = _` (SUBST1_TAC o SYM) >> strip_tac >> metis_tac[]) >>
  `bb = a` by metis_tac[optionTheory.SOME_11] >>
  `no_phis b /\ bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  qpat_x_assum `bb = a` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`fuel'` |-> `fuel'`,`cut` |-> `cut`] scfg_chain_cross_cut) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
      >- metis_tac[]
      >- (qpat_assum `cut = _` SUBST1_TAC >>
          simp_tac bool_ss [ASSUME ``s.vs_current_bb = a.bb_label``]) >>
      qpat_assum `bt = _` (SUBST1_TAC o SYM) >>
      qpat_assum `ys = _` (SUBST1_TAC o SYM) >> decide_tac) >>
  qpat_assum `xs = _` (SUBST1_TAC o SYM) >>
  qpat_assum `ys = _` (SUBST1_TAC o SYM) >>
  strip_tac >>
  qabbrev_tac `rs = frame_visits p (trace_block p (SUC d) fuel2 C f b (jump_to b.bb_label u))` >>
  `zs = xs ++ rs` by
    (qpat_assum `zs = if _ then _ else _` SUBST1_TAC >>
     qpat_assum `run_block_non_phis fuel C a s = OK _` SUBST1_TAC >>
     simp_tac (srw_ss()) [Abbr `rs`,ASSUME ``s.vs_current_bb = a.bb_label``]) >>
  `EL cut zs = ((p,d,(LAST a.bb_instructions).inst_id),f,LAST a.bb_instructions,u)` by
    (`cut < LENGTH xs` by decide_tac >>
     qpat_assum `zs = xs ++ rs` SUBST1_TAC >>
     qpat_assum `DROP cut xs = _` (mp_tac o Q.AP_TERM `HD`) >>
     qpat_assum `cut < LENGTH xs` (fn th =>
       REWRITE_TAC [EL_APPEND_EQN,th,MATCH_MP HD_DROP th,HD])) >>
  conj_tac
  >- (gen_tac >> strip_tac >> Cases_on `j < cut`
      >- (qpat_assum `!j. j < cut /\ _ ==> _` (qspec_then `j` mp_tac) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (CONJUNCTS_THEN2 ASSUME_TAC
            (qx_choosel_then [`e`,`e'`,`i`,`w`,`z`] strip_assume_tac)) >>
          simp_tac bool_ss [ASSUME ``j < cut``] >>
          conj_tac >- first_assum ACCEPT_TAC >>
          qexistsl_tac [`e`,`e'`,`f`,`scfg_chain f a b`,`i`,`w`,`z`] >>
          qpat_assum `!i u v. scfg_chain_segment a b u v ==> _`
            (qspecl_then [`i`,`w`,`z`] mp_tac) >> simp[] >> metis_tac[]) >>
      simp_tac bool_ss [ASSUME ``~(j < cut)``] >>
      qabbrev_tac `l = j - cut` >>
      `l < LENGTH (DROP cut ys) /\ j = cut + l` by
        (simp_tac bool_ss [Abbr `l`,LENGTH_DROP] >> decide_tac) >>
      `?e e' i w z. l < LENGTH rs /\ EL l rs = (e,f,i,w) /\
          EL l (DROP cut ys) = (e',scfg_chain f a b,i,z) /\ scfg_data_agree w z` by
        (mp_tac (Q.INST [`n` |-> `LENGTH (DROP cut ys)`,`j` |-> `l`,
           `xs` |-> `rs`,`ys` |-> `DROP cut ys`,`t` |-> `v`,
           `s` |-> `jump_to b.bb_label u`,`bb` |-> `b`,`d` |-> `SUC d`,
           `fuel` |-> `fuel2`,`g` |-> `scfg_chain f a b`] scfg_chain_fragment_fields) >>
         impl_tac
         >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
             >- metis_tac[simplifyCfgMergeSegmentTheory.scfg_chain_segment_payload]
             >- (rpt strip_tac >>
                 qpat_assum `scfg_chain_splice a u v` mp_tac >>
                 qpat_assum `bt = _` SUBST1_TAC >>
                 simp_tac (srw_ss()) [simplifyCfgMergeSegmentTheory.scfg_chain_splice_def,
                   venomStateTheory.jump_to_def,MATCH_MP scfg_chain_right_fetch
                     (ASSUME ``no_phis b``)])
             >- qpat_assum `Abbrev (rs = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
             qpat_assum `ys = _` SUBST1_TAC >>
             qpat_assum `bt = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
         metis_tac[]) >>
      `SUC j < LENGTH zs /\ SUC j - LENGTH xs = l /\
       ~(SUC j < LENGTH xs) /\ l + cut = j` by
        (qpat_assum `zs = xs ++ rs` SUBST1_TAC >> REWRITE_TAC[LENGTH_APPEND] >> decide_tac) >>
      `EL (SUC j) zs = EL l rs /\ EL l (DROP cut ys) = EL j ys` by
        (qpat_assum `zs = xs ++ rs` SUBST1_TAC >>
         qpat_assum `~(SUC j < LENGTH xs)` (fn th => REWRITE_TAC [EL_APPEND_EQN,th]) >>
         qpat_assum `SUC j - LENGTH xs = l` SUBST1_TAC >>
         `l + cut < LENGTH ys` by decide_tac >>
         qpat_assum `l + cut < LENGTH ys` (fn th => REWRITE_TAC [MATCH_MP EL_DROP th]) >>
         qpat_assum `l + cut = j` SUBST1_TAC >> REWRITE_TAC[]) >>
      `scfg_chain_segment a b w z` by
        (match_mp_tac (Q.INST [`bb` |-> `b`,`d` |-> `SUC d`,`fuel` |-> `fuel2`,
            `g` |-> `scfg_chain f a b`,`j` |-> `l`,`s` |-> `jump_to b.bb_label u`,
            `t` |-> `v`,`u` |-> `w`,`v` |-> `z`] scfg_chain_visit_segment) >>
         qpat_assum `bt = _` SUBST1_TAC >>
         qpat_assum `DROP cut (frame_visits _ _) = _` (fn th => PURE_REWRITE_TAC [SYM th]) >>
         qpat_assum `bt = _` (SUBST1_TAC o SYM) >>
         qpat_assum `ys = _` (SUBST1_TAC o SYM) >>
         qpat_assum `Abbrev (rs = _)` (fn th =>
           PURE_REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         rpt conj_tac
         >- first_assum ACCEPT_TAC
         >- fs[venomStateTheory.jump_to_def,can_merge_blocks_def]
         >- first_assum ACCEPT_TAC
         >- (rewrite_tac[LENGTH_DROP] >> first_assum ACCEPT_TAC)
         >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`e`,`e'`,`f`,`scfg_chain f a b`,`i`,`w`,`z`] >>
      qpat_assum `!i u v. scfg_chain_segment a b u v ==> _`
        (fn th => mp_tac (MATCH_MP (Q.SPECL [`i`,`w`,`z`] th)
          (ASSUME ``scfg_chain_segment a b w z``))) >>
      `EL j ys = (e',scfg_chain f a b,i,z)` by
        (qpat_assum `EL l (DROP cut ys) = EL j ys` (SUBST1_TAC o SYM) >>
         first_assum ACCEPT_TAC) >>
      simp_tac bool_ss [ASSUME ``EL (SUC j) (zs:list_visit list) = EL l rs``,
                        ASSUME ``EL l (rs:list_visit list) = (e,f,i,w)``,
                        ASSUME ``EL j (ys:list_visit list) = (e',scfg_chain f a b,i,z)``,
                        ASSUME ``scfg_data_agree w z``] >>
      strip_tac >> qpat_assum `!j e g i v. SUC j < LENGTH ys /\ _ ==> _`
        (qspecl_then [`j`,`e'`,`scfg_chain f a b`,`i`,`z`] mp_tac) >>
      qpat_assum `EL j ys = (e',scfg_chain f a b,i,z)` (fn th =>
        simp_tac bool_ss [th])) >>
  strip_tac >>
  mp_tac (Q.INST [`bb` |-> `a`,`d` |-> `a.bb_label`,`l` |-> `b.bb_label`,
      `s` |-> `u`,`k` |-> `fuel`]
    o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2) >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl_tac [`(p,d,(LAST a.bb_instructions).inst_id)`,`f`,
      `LAST a.bb_instructions`,`u`,`jump_to b.bb_label u`] >>
  simp[is_terminator_def] >>
  conj_tac
  >- (qpat_assum `step_inst fuel C _ u = _` mp_tac >>
      simp_tac (srw_ss()) [step_inst_non_invoke,
        ASSUME ``(LAST a.bb_instructions).inst_opcode = JMP``]) >>
  qpat_assum `no_phis b` (fn th =>
    simp_tac (srw_ss()) [ptrDisciplineTheory.entry_prov_def,
       ptrDisciplineTheory.entry_taint_vars_def,venomStateTheory.jump_to_def,
       ASSUME ``lookup_block b.bb_label f.fn_blocks = SOME b``,
       REWRITE_RULE [no_phis_def] th,scfg_phis_prov_no_phi,scfg_phis_taint_no_phi]))) >>
  disch_then ACCEPT_TAC
QED

Triviality scfg_own_sim_ghost_at:
  scfg_own_sim f St m us ws /\ ~St k /\
  (!i s t. scfg_data_agree s t ==> call i s = call i t) /\
  own_visit_ghosts call PG G0 tn0 ws k G tn ==>
  own_visit_ghosts call PG G0 tn0 us (m k) G tn
Proof
  simp_tac bool_ss [scfg_own_sim_def,LET_THM] >> strip_tac >>
  qpat_x_assum `!call PG G0 tn0 k G tn. _`
    (qspecl_then [`call`,`PG`,`G0`,`tn0`,`k`,`G`,`tn`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> metis_tac[]
QED

Triviality scfg_own_sim_extend_source:
  scfg_own_sim f St m us xs /\ (!j. j < LENGTH xs ==> m j < LENGTH us) ==>
  scfg_own_sim f St m (us ++ vs) xs
Proof
  simp[scfg_own_sim_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> `m k < LENGTH us` by metis_tac[] >>
      fs[EL_APPEND_EQN] >> metis_tac[]) >>
  rpt strip_tac >> `k < LENGTH xs` by metis_tac[scfg_own_ghost_index] >>
  `m k < LENGTH us` by metis_tac[] >>
  qpat_assum `m k < LENGTH us` (fn th => simp_tac bool_ss
    [MATCH_MP (Q.SPECL [`m k`,`G`,`tn`] scfg_own_ghost_append_prefix) th]) >>
  first_x_assum irule >> simp[]
QED

Triviality scfg_own_sim_append:
  scfg_own_sim f St m us xs /\ scfg_own_sim f St2 m2 vs ys /\
  (!j. j < LENGTH xs ==> m j < LENGTH us) /\
  (!call PG G0 tn0 G tn.
    (!i s t. scfg_data_agree s t ==> call i s = call i t) /\
    own_visit_ghosts call PG G0 tn0 (xs ++ ys) (LENGTH xs) G tn ==>
    own_visit_ghosts call PG G0 tn0 (us ++ vs) (LENGTH us) G tn) ==>
  scfg_own_sim f
    (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
    (\j. if j < LENGTH xs then m j else LENGTH us + m2 (j - LENGTH xs))
    (us ++ vs) (xs ++ ys)
Proof
  strip_tac >> PURE_REWRITE_TAC[scfg_own_sim_def,LET_THM] >> BETA_TAC >> conj_tac
  >- (rpt gen_tac >> Cases_on `k < LENGTH xs`
      >- (`m k < LENGTH us` by metis_tac[] >>
          asm_simp_tac bool_ss [EL_APPEND_EQN] >> strip_tac >>
          qpat_assum `scfg_own_sim _ _ _ us xs`
            (mp_tac o SIMP_RULE bool_ss [scfg_own_sim_def,LET_THM]) >>
          strip_tac >> qpat_assum `!k e' g' i' s' e g i s. _`
            (qspecl_then [`k`,`e'`,`g'`,`i'`,`s'`,`e`,`g`,`i`,`s`] mp_tac) >> simp[]) >>
      `LENGTH us + m2 (k - LENGTH xs) - LENGTH us = m2 (k - LENGTH xs) /\
       ~(LENGTH us + m2 (k - LENGTH xs) < LENGTH us)` by decide_tac >>
      asm_simp_tac bool_ss [EL_APPEND_EQN,LENGTH_APPEND] >> strip_tac >>
      qpat_assum `scfg_own_sim f St2 m2 vs ys`
        (qspecl_then [`k - LENGTH xs`,`e'`,`g'`,`i'`,`s'`,`e`,`g`,`i`,`s`] mp_tac o
         CONJUNCT1 o SIMP_RULE bool_ss [scfg_own_sim_def,LET_THM]) >> simp[] >> decide_tac) >>
  rpt gen_tac >> strip_tac >> Cases_on `k < LENGTH xs`
  >- (`m k < LENGTH us` by metis_tac[] >>
      fs[scfg_own_ghost_append_prefix] >>
      qpat_assum `scfg_own_sim f St m us xs`
        (irule o CONJUNCT2 o SIMP_RULE bool_ss [scfg_own_sim_def,LET_THM]) >> simp[]) >>
  `ys <> []` by (strip_tac >> fs[] >> metis_tac[scfg_own_ghost_index]) >>
  qabbrev_tac `j = k - LENGTH xs` >>
  `k = LENGTH xs + j` by simp[Abbr `j`] >>
  qpat_assum `k = LENGTH xs + j` (fn eq =>
    qpat_assum `own_visit_ghosts _ _ _ _ (xs ++ ys) k _ _` (mp_tac o REWRITE_RULE [eq])) >>
  qpat_assum `ys <> []` (fn th => PURE_REWRITE_TAC
    [MATCH_MP scfg_own_ghost_append_suffix th]) >>
  disch_then (qx_choosel_then [`Ga`,`ta`] strip_assume_tac) >>
  `own_visit_ghosts call PG G0 tn0 (us ++ vs) (LENGTH us) Ga ta` by metis_tac[] >>
  `vs <> []` by (strip_tac >> fs[] >> metis_tac[scfg_own_ghost_index,prim_recTheory.LESS_REFL]) >>
  qpat_assum `scfg_own_sim f St2 m2 vs ys`
    (qspecl_then [`call`,`PG`,`Ga`,`ta`,`j`,`G'`,`tn'`] mp_tac o
       CONJUNCT2 o SIMP_RULE bool_ss [scfg_own_sim_def,LET_THM]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_assum `~(k < LENGTH xs)` (fn neg => qpat_assum `Abbrev (j = _)` (fn th =>
    simp_tac bool_ss [neg,GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  qpat_assum `vs <> []` (fn th => PURE_REWRITE_TAC
    [MATCH_MP scfg_own_ghost_append_suffix th]) >>
  qexistsl_tac [`G`,`tn`] >> metis_tac[]
QED

Triviality scfg_phi_block_last_step:
  !n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    exec_block fuel C bb s = OK t ==>
    ?i z. frame_visits p (trace_block p d fuel C f bb s) <> [] /\
      LAST (frame_visits p (trace_block p d fuel C f bb s)) = ((p,d,i.inst_id),f,i,z) /\
      is_terminator i.inst_opcode /\ step_inst_base i z = OK t
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  qpat_x_assum `exec_block _ _ _ _ = _` mp_tac >>
  simp[Once exec_block_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] SUBST1_TAC) >>
  Cases_on `step_inst fuel C i s` >> simp[] >>
  rename1 `step_inst fuel C i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (strip_tac >> gvs[] >> `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
      fs[AllCaseEqs(),step_inst_non_invoke]) >>
  strip_tac >>
  qpat_x_assum `!m. m < n ==> _`
    (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (`s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def,AllCaseEqs()] >>
    qpat_x_assum `s.vs_inst_idx < LENGTH bb.bb_instructions` mp_tac >> simp[]) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> strip_tac >> qexistsl_tac [`i'`,`z`] >>
  Cases_on `frame_visits p (trace_block p d fuel C f bb (u with vs_inst_idx := SUC s.vs_inst_idx))` >> gvs[]
QED

Triviality scfg_chain_entry_ghosts:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ fn_phi_labels_preds f /\
  can_merge_blocks f a b /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ a.bb_label <> b.bb_label /\
  b.bb_instructions <> [] /\ fn_entry_state f s0 /\ scfg_bprefix C f s0 u /\
  u.vs_prev_bb <> NONE /\ scfg_chain_exit a b u v ==>
  entry_prov f u G = entry_prov (scfg_chain f a b) v G /\
  entry_taint_vars f u tn = entry_taint_vars (scfg_chain f a b) v tn
Proof
  strip_tac >> fs[simplifyCfgMergeSegmentTheory.scfg_chain_exit_def] >>
  `lookup_block v.vs_current_bb (scfg_chain f a b).fn_blocks =
     OPTION_MAP (scfg_chain_block a b) (lookup_block u.vs_current_bb f.fn_blocks)` by
    (qpat_assum `u.vs_current_bb = v.vs_current_bb` (SUBST1_TAC o SYM) >>
     simp[o2ScfgDjumpMergeEntryTheory.scfg_djmp_chain_lookup]) >>
  Cases_on `lookup_block u.vs_current_bb f.fn_blocks`
  >- simp[entry_prov_def,entry_taint_vars_def] >>
  rename1 `lookup_block u.vs_current_bb f.fn_blocks = SOME bb` >>
  drule_all simplifyCfgAvailabilityTheory.scfg_bprefix_incoming >> strip_tac >- fs[fn_entry_state_def] >>
  `!i l. MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
     MEM (Label l) i.inst_operands ==> fn_cfg_edge f l bb.bb_label` by
    (fs[o2ScfgDjumpPhiFixupsTheory.fn_phi_labels_preds_def] >> metis_tac[lookup_block_member_label]) >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
    metis_tac[lookup_block_member_label] >>
  `fn_cfg_edge f pb.bb_label u.vs_current_bb` by metis_tac[] >>
  drule_all (Q.INST [`s` |-> `u`,`p` |-> `pb.bb_label`] scfg_chain_selected_phi_ghosts) >>
  simp[entry_prov_def,entry_taint_vars_def]
QED

Triviality scfg_own_sim_matched_end:
  us <> [] /\ xs <> [] /\ vs <> [] /\ scfg_own_sim f (K F) m us xs /\
  m (LENGTH xs - 1) = LENGTH us - 1 /\ LAST us = (e,f,i,s) /\ LAST xs = (e',g,j,t) /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK u /\
  is_terminator j.inst_opcode /\ step_inst_base j t = OK v /\
  (!G tn. entry_prov f u G = entry_prov g v G /\
          entry_taint_vars f u tn = entry_taint_vars g v tn) /\
  (!i s t. scfg_data_agree s t ==> call i s = call i t) /\
  own_visit_ghosts call PG G0 tn0 (xs ++ ys) (LENGTH xs) Ga ta ==>
  own_visit_ghosts call PG G0 tn0 (us ++ vs) (LENGTH us) Ga ta
Proof
  strip_tac >>
  `ys <> [] /\ LENGTH xs = SUC (LENGTH xs - 1) /\ LENGTH us = SUC (LENGTH us - 1)` by
    (rpt conj_tac >- (strip_tac >> fs[] >> metis_tac[scfg_own_ghost_index,prim_recTheory.LESS_REFL]) >>
     Cases_on `xs` >> Cases_on `us` >> gvs[]) >>
  `LENGTH us - 1 < LENGTH us /\ LENGTH xs - 1 < LENGTH xs` by decide_tac >>
  mp_tac (Q.INST [`k` |-> `LENGTH (xs:list_visit list) - 1`,`l` |-> `LENGTH (us:list_visit list) - 1`,`ws` |-> `xs ++ ys`,
    `us` |-> `us ++ vs`,`u` |-> `t`,`j` |-> `j`,`v` |-> `v`,
    `t` |-> `u`,`G'` |-> `Ga`,`tn'` |-> `ta`] scfg_own_retained_phi_entry) >>
  qpat_assum `LENGTH xs = SUC _` (fn xeq => qpat_assum `LENGTH us = SUC _` (fn ueq =>
    REWRITE_TAC [GSYM xeq,GSYM ueq])) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
    >- simp[LENGTH_NON_NIL]
    >- (simp_tac bool_ss [EL_APPEND_EQN] >>
        qpat_assum `LENGTH xs - 1 < LENGTH xs` (fn th => REWRITE_TAC[th]) >>
        qpat_assum `xs <> []` (fn th => REWRITE_TAC [GSYM arithmeticTheory.PRE_SUB1,GSYM (MATCH_MP LAST_EL th)]) >>
        first_assum ACCEPT_TAC)
    >- (simp_tac bool_ss [EL_APPEND_EQN] >>
        qpat_assum `LENGTH us - 1 < LENGTH us` (fn th => REWRITE_TAC[th]) >>
        qpat_assum `us <> []` (fn th => REWRITE_TAC [GSYM arithmeticTheory.PRE_SUB1,GSYM (MATCH_MP LAST_EL th)]) >>
        first_assum ACCEPT_TAC) >>
    rpt gen_tac >> strip_tac >>
    qpat_assum `LENGTH us - 1 < LENGTH us` (fn th => simp_tac bool_ss
      [MATCH_MP (Q.SPECL [`LENGTH (us:list_visit list) - 1`,`G`,`tn`] scfg_own_ghost_append_prefix) th]) >>
    qpat_assum `m (LENGTH xs - 1) = _` (SUBST1_TAC o SYM) >>
    qpat_assum `scfg_own_sim _ _ _ us xs`
      (qspecl_then [`call`,`PG`,`G0`,`tn0`,`LENGTH (xs:list_visit list) - 1`,`G`,`tn`] mp_tac o
       CONJUNCT2 o SIMP_RULE bool_ss [scfg_own_sim_def,LET_THM]) >>
    impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `LENGTH xs - 1 < LENGTH xs` (fn th =>
        qpat_assum `own_visit_ghosts _ _ _ _ (xs ++ ys) (LENGTH xs - 1) _ _`
          (ACCEPT_TAC o REWRITE_RULE
            [MATCH_MP (Q.SPECL [`LENGTH (xs:list_visit list) - 1`,`G`,`tn`]
                        scfg_own_ghost_append_prefix) th]))) >>
    simp[]) >>
  disch_then ACCEPT_TAC
QED

(* scfg_chain_visit_step with scfg_own_sim: over the whole runs where the
   merged run ends, else from the rest of the two runs. *)
Theorem scfg_chain_visit_step_pair:
  scfg_visit_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ fn_entry_state f s0 /\
  scfg_bprefix C f s0 s /\ ~s.vs_halted /\ scfg_chain_exit a b s t /\
  2 * SUC n <= k ==>
  ?us xs vs St m.
    frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
    scfg_visit_map us xs St m /\
    ((frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) = xs /\
      scfg_own_sim f St m (us ++ vs) xs) \/
     ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
       scfg_chain_exit a b u v /\ vs = frame_visits p (trace_blocks p ds k' C f u) /\
       frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) =
         xs ++ frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v) /\
       xs <> [] /\ ~St (LENGTH xs - 1) /\
       EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
         (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
         (DROP (SUC (m (LENGTH xs - 1))) us) /\
       !ys St2 m2.
         ys = frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v) /\
         scfg_visit_map vs ys St2 m2 /\ scfg_own_sim f St2 m2 vs ys ==>
         scfg_own_sim f
           (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
           (\j. if j < LENGTH xs then m j
                else LENGTH us + m2 (j - LENGTH xs))
           (us ++ vs) (xs ++ ys))
Proof
  strip_tac >> mp_tac (BETA_RULE scfg_chain_visit_step_geometry) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`us`,`xs`,`vs`,`m`] (map_every assume_tac o CONJUNCTS)) >>
  `!j. j < LENGTH xs ==> m j < LENGTH us` by
    (qpat_assum `dyn_visit_sim _ _ _ us xs` (mp_tac o REWRITE_RULE [dyn_visit_sim_def]) >>
     simp[combinTheory.K_THM]) >>
  `scfg_own_sim f (K F) m us xs` by
    (qpat_assum `xs = [] \/ _` (DISJ_CASES_THEN2 SUBST1_TAC strip_assume_tac)
     >- simp[scfg_own_sim_def,Once own_visit_ghosts_cases] >>
     mp_tac (BETA_RULE (Q.INST
       [`zs` |-> `us`,`ys` |-> `xs`,`xs` |-> `frame_visits p (trace_block p (SUC d) fuel C f bb u0)`,
        `s` |-> `u0`,`t` |-> `v0`,`d` |-> `SUC d`,`d'` |-> `SUC d'`,`fuel'` |-> `n`,
        `cut` |-> `(if u0.vs_current_bb = a.bb_label then LENGTH (FRONT a.bb_instructions)
                   else LENGTH bb.bb_instructions) - u0.vs_inst_idx`] scfg_chain_block_own_pair)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
       >- (qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
       REFL_TAC) >>
     qpat_assum `m = _` SUBST1_TAC >> disch_then ACCEPT_TAC) >>
  qexistsl_tac [`us`,`xs`,`vs`,`K F`,`m`] >>
  BETA_TAC >> simp_tac bool_ss [combinTheory.K_THM] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [combinTheory.K_THM]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C (scfg_chain f a b) t) = xs \/ _`
    (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (disj1_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      irule scfg_own_sim_extend_source >> conj_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> qexistsl_tac [`k'`,`ds`,`u`,`v`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!G tn. entry_prov f u G = entry_prov (scfg_chain f a b) v G /\
          entry_taint_vars f u tn = entry_taint_vars (scfg_chain f a b) v tn` by
    (rpt gen_tac >> irule scfg_chain_entry_ghosts >>
     `wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f` by
       fs[simplifyCfgReachusesTheory.scfg_reachuses_inv_def,simplifyCfgPhiRepairTheory.simplify_cfg_fn_ok_phi_safe] >>
     `a.bb_label <> b.bb_label /\ b.bb_instructions <> []` by
       metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed,
         bb_well_formed_def,can_merge_blocks_def] >>
     `u.vs_prev_bb <> NONE` by metis_tac[venomExecPropsTheory.exec_block_ok_sets_prev_bb] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qexistsl_tac [`C`,`s0`] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `?is zs. us <> [] /\ LAST us = ((p,ds0,is.inst_id),f,is,zs) /\
     is_terminator is.inst_opcode /\ step_inst_base is zs = OK u` by
    (mp_tac (Q.SPECL [`LENGTH bs.bb_instructions - st.vs_inst_idx`,`st`]
      (Q.INST [`bb` |-> `bs`,`fuel` |-> `fuel`,`d` |-> `ds0`,`t` |-> `u`] scfg_phi_block_last_step)) >>
     impl_tac >- simp[] >> strip_tac >> qexistsl_tac [`i`,`z`] >>
     qpat_assum `us = _` SUBST1_TAC >> asm_simp_tac (srw_ss()) [rich_listTheory.LAST_APPEND_NOT_NIL]) >>
  `?it zt. xs <> [] /\ LAST xs = ((p,SUC d',it.inst_id),scfg_chain f a b,it,zt) /\
     is_terminator it.inst_opcode /\ step_inst_base it zt = OK v` by
    (mp_tac (Q.SPECL [`LENGTH bt.bb_instructions - v0.vs_inst_idx`,`v0`]
      (Q.INST [`bb` |-> `bt`,`fuel` |-> `n`,`d` |-> `SUC d'`,
               `f` |-> `scfg_chain f a b`,`t` |-> `v`] scfg_phi_block_last_step)) >>
     impl_tac >- simp[] >> qpat_assum `xs = frame_visits _ _` (SUBST1_TAC o SYM) >>
     disch_then ACCEPT_TAC) >>
  match_mp_tac (SIMP_RULE bool_ss [combinTheory.K_THM]
    (Q.INST [`St` |-> `K F`] scfg_own_sim_append)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `tail = frame_visits p (trace_blocks p (SUC d') n C (scfg_chain f a b) v)` >>
  `vs <> []` by
    (`0 < LENGTH tail` by
      (qpat_assum `own_visit_ghosts _ _ _ _ (xs ++ tail) (LENGTH xs) _ _`
         (mp_tac o MATCH_MP scfg_own_ghost_index) >> simp[LENGTH_APPEND]) >>
     qpat_assum `dyn_visit_sim _ _ _ vs tail`
       (qspec_then `0` mp_tac o CONJUNCT1 o REWRITE_RULE [dyn_visit_sim_def]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> strip_tac >> qpat_assum `vs = []` SUBST_ALL_TAC >>
     qpat_assum `m2 0 < LENGTH []` (CONTR_TAC o SIMP_RULE (srw_ss()) [])) >>
  drule_all (Q.INST [`ys` |-> `tail`,`g` |-> `scfg_chain f a b`,`i` |-> `is`,`j` |-> `it`,
    `e` |-> `(p,ds0,is.inst_id)`,`e'` |-> `(p,SUC d',it.inst_id)`,
    `s` |-> `zs`,`t` |-> `zt`] scfg_own_sim_matched_end) >> disch_then ACCEPT_TAC
QED

Triviality scfg_bypass_own_sim_append:
  scfg_own_sim f (K F) I xs ys /\ scfg_own_sim f St2 m2 vs tail /\
  dyn_visit_sim $= St2 m2 vs tail /\
  xs <> [] /\ LENGTH ys = LENGTH xs /\
  LAST xs = (e,f,i,x) /\ LAST ys = (e',g,j,y) /\
  is_terminator i.inst_opcode /\ step_inst_base i x = OK w /\
  is_terminator j.inst_opcode /\ step_inst_base j y = OK v /\
  (gap = [] /\ u = w \/
   ?eg. gap = [(eg,f,LAST b.bb_instructions,w)] /\
     (LAST b.bb_instructions).inst_opcode = JMP /\
     step_inst_base (LAST b.bb_instructions) w = OK u /\
     (!G tn. entry_prov f w G = G /\ entry_taint_vars f w tn = tn)) /\
  (!G tn. entry_prov f u G = entry_prov g v G /\
          entry_taint_vars f u tn = entry_taint_vars g v tn) ==>
  scfg_own_sim f (\k. if k < LENGTH ys then F else St2 (k - LENGTH ys))
    (\k. if k < LENGTH ys then k else LENGTH (xs ++ gap) + m2 (k - LENGTH ys))
    ((xs ++ gap) ++ vs) (ys ++ tail)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`f` |-> `f`, `St` |-> `K F`, `m` |-> `I`,
    `us` |-> `xs ++ gap`, `xs` |-> `ys`, `vs` |-> `vs`, `ys` |-> `tail`,
    `St2` |-> `St2`, `m2` |-> `m2`] scfg_own_sim_append) >>
  impl_tac >| [ALL_TAC,
    `(\k. if k < LENGTH ys then K F k else St2 (k - LENGTH ys)) =
      (\k. if k < LENGTH ys then F else St2 (k - LENGTH ys)) /\
     (\k. if k < LENGTH ys then I k else LENGTH (xs ++ gap) + m2 (k - LENGTH ys)) =
      (\k. if k < LENGTH ys then k else LENGTH (xs ++ gap) + m2 (k - LENGTH ys))` by
      simp_tac bool_ss [FUN_EQ_THM,combinTheory.K_THM,combinTheory.I_THM] >>
    qpat_assum `(\k. if _ then K F k else _) = _` (fn flags_eq =>
      qpat_assum `(\k. if _ then I k else _) = _` (fn map_eq =>
        disch_then (ACCEPT_TAC o REWRITE_RULE [flags_eq,map_eq])))] >>
  conj_tac
  >- (mp_tac (Q.INST [`f` |-> `f`, `St` |-> `K F`, `m` |-> `I`,
        `us` |-> `xs`, `xs` |-> `ys`, `vs` |-> `gap`]
        scfg_own_sim_extend_source) >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  `0 < LENGTH tail` by
    (drule scfg_own_ghost_index >> simp[LENGTH_APPEND]) >>
  `vs <> []` by
    (qpat_assum `dyn_visit_sim _ _ _ vs tail`
      (qspec_then `0` mp_tac o CONJUNCT1 o REWRITE_RULE [dyn_visit_sim_def]) >>
     Cases_on `vs` >> simp[]) >>
  `ys <> []` by metis_tac[LENGTH_NIL] >>
  qpat_x_assum `gap = [] /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac)
  >- (qpat_assum `u = w` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`us` |-> `xs`, `xs` |-> `ys`, `vs` |-> `vs`,
        `ys` |-> `tail`, `m` |-> `I`, `u` |-> `w`, `s` |-> `x`, `t` |-> `y`,
        `Ga` |-> `G`, `ta` |-> `tn`] scfg_own_sim_matched_end) >>
      simp[]) >>
  qabbrev_tac `cut = LENGTH xs - 1` >>
  `0 < LENGTH xs` by simp[LENGTH_NON_NIL] >>
  `SUC cut = LENGTH xs /\ SUC cut = LENGTH ys /\ cut < LENGTH xs /\ cut < LENGTH ys` by
    (simp[Abbr `cut`] >> decide_tac) >>
  `EL cut ys = (e',g,j,y)` by
    (simp_tac bool_ss [Abbr `cut`] >>
     qpat_assum `ys <> []` (fn nonempty =>
       qpat_assum `LENGTH ys = LENGTH xs` (fn lengths =>
         qpat_assum `LAST ys = _` (ACCEPT_TAC o PURE_REWRITE_RULE
           [MATCH_MP LAST_EL nonempty, arithmeticTheory.PRE_SUB1, lengths])))) >>
  `EL cut (ys ++ tail) = (e',g,j,y)` by simp[EL_APPEND_EQN] >>
  `?Ga ta. own_visit_ghosts call PG G0 tn0 (ys ++ tail) cut Ga ta /\
     G = entry_prov g v Ga /\ tn = entry_taint_vars g v ta` by
    (qpat_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `SUC cut = LENGTH ys` (REWRITE_TAC o single o SYM) >>
     strip_tac >> drule_all scfg_own_ghost_block_last >> disch_then ACCEPT_TAC) >>
  `own_visit_ghosts call PG G0 tn0 ((xs ++ gap) ++ vs) cut Ga ta` by
    (`own_visit_ghosts call PG G0 tn0 ys cut Ga ta` by
       (qpat_assum `cut < LENGTH ys` (fn bound =>
         qpat_assum `own_visit_ghosts _ _ _ _ (ys ++ tail) cut Ga ta`
           (ACCEPT_TAC o PURE_REWRITE_RULE [MATCH_MP (Q.SPECL [`cut`,`Ga`,`ta`]
             (Q.INST [`xs` |-> `ys`, `ys` |-> `tail`] scfg_own_ghost_append_prefix)) bound]))) >>
     PURE_ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
     qpat_assum `cut < LENGTH xs` (fn bound => PURE_REWRITE_TAC
       [MATCH_MP (Q.SPECL [`cut`,`Ga`,`ta`]
         (Q.INST [`ys` |-> `gap ++ vs`] scfg_own_ghost_append_prefix)) bound]) >>
     mp_tac (Q.INST [`St` |-> `K F`, `m` |-> `I`, `us` |-> `xs`,
       `ws` |-> `ys`, `k` |-> `cut`, `G` |-> `Ga`, `tn` |-> `ta`]
       scfg_own_sim_ghost_at) >>
     simp[]) >>
  `EL cut ((xs ++ gap) ++ vs) = (e,f,i,x)` by
    (simp[GSYM APPEND_ASSOC,EL_APPEND_EQN] >>
     simp_tac bool_ss [Abbr `cut`] >>
     qpat_assum `xs <> []` (fn nonempty =>
       qpat_assum `LAST xs = _` (ACCEPT_TAC o PURE_REWRITE_RULE
         [MATCH_MP LAST_EL nonempty, arithmeticTheory.PRE_SUB1]))) >>
  `own_visit_ghosts call PG G0 tn0 ((xs ++ gap) ++ vs) (LENGTH xs) Ga ta` by
    (qpat_assum `!G tn. entry_prov f w G = _ /\ _`
       (qspecl_then [`Ga`,`ta`] (PURE_ONCE_REWRITE_TAC o map SYM o CONJUNCTS)) >>
     qpat_assum `SUC cut = LENGTH xs` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     match_mp_tac (Q.INST [`e` |-> `e`, `i` |-> `i`, `s` |-> `x`]
       (SPEC_ALL (cj 3 own_visit_ghosts_rules))) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, gvs[]]) >>
  `EL (LENGTH xs) ((xs ++ gap) ++ vs) = (eg,f,LAST b.bb_instructions,w)` by
    simp[EL_APPEND_EQN] >>
  `SUC (LENGTH xs) = LENGTH (xs ++ gap)` by simp[] >>
  `G = entry_prov f u Ga /\ tn = entry_taint_vars f u ta` by metis_tac[] >>
  qpat_assum `SUC (LENGTH xs) = LENGTH (xs ++ gap)` (ONCE_REWRITE_TAC o single o SYM) >>
  simp_tac bool_ss [ASSUME ``G = entry_prov f u Ga``, ASSUME ``tn = entry_taint_vars f u ta``] >>
  match_mp_tac (Q.INST [`e` |-> `eg`, `i` |-> `LAST b.bb_instructions`, `s` |-> `w`]
    (SPEC_ALL (cj 3 own_visit_ghosts_rules))) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, gvs[is_terminator_def]] >>
  `0 < LENGTH vs` by simp[LENGTH_NON_NIL] >> decide_tac
QED

Triviality scfg_bypass_matched_terminator:
  fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block bb.bb_label f.fn_blocks = SOME bb /\
  bb.bb_label = a.bb_label /\ bb_well_formed bb /\ can_bypass_jump f a b /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\
  get_instruction bb n = SOME i /\ is_terminator i.inst_opcode ==>
  bb = a /\ i = LAST a.bb_instructions /\ i.inst_opcode = JNZ
Proof
  strip_tac >>
  `bb = a` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bb = a` SUBST_ALL_TAC >>
  `n < LENGTH a.bb_instructions /\ i = EL n a.bb_instructions` by
    (qpat_x_assum `get_instruction a n = SOME i` mp_tac >>
     simp[get_instruction_def,AllCaseEqs(),EQ_SYM_EQ]) >>
  `n = PRE (LENGTH a.bb_instructions) /\ a.bb_instructions <> []` by
    fs[bb_well_formed_def] >>
  `i = LAST a.bb_instructions` by metis_tac[LAST_EL] >>
  simp[] >>
  `MEM a f.fn_blocks /\ MEM i a.bb_instructions` by
    metis_tac[lookup_block_member_label,EL_MEM] >>
  `inst_wf i /\ o2_label_positions_ok i` by
    metis_tac[fn_inst_wf_def,EVERY_MEM,unitLabelMapIdentityTheory.fn_insts_MEM] >>
  `LENGTH (nub (get_successors i)) = 2` by
    (fs[can_bypass_jump_def,cfgTransformTheory.num_succs_def] >>
     Cases_on `a.bb_instructions` >> gvs[bb_succs_def]) >>
  metis_tac[o2ScfgDjumpTransferTheory.o2_two_successors_jnz]
QED

(* The callback of the PHI repair's fold: one block extends the pair, and the
   prefix fact holds again where the block hands over. *)
Triviality scfg_fix_phi_tail_eq:
  !n s. n = LENGTH bb.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ bb.bb_instructions = ps ++ tail /\
    EVERY (\i. i.inst_opcode <> PHI) tail /\ LENGTH ps <= s.vs_inst_idx ==>
    LIST_REL (\(e',g',i',t') (e,g,i,t).
      g' = fix_all_phis f /\ g = f /\ i' = i /\ t' = t)
      (frame_visits p (trace_block p d fuel C (fix_all_phis f)
        (fix_phis_in_block (pred_labels f bb.bb_label) bb) s))
      (frame_visits p (trace_block p d fuel C f bb s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  `get_instruction (fix_phis_in_block (pred_labels f bb.bb_label) bb)
       s.vs_inst_idx = get_instruction bb s.vs_inst_idx` by
    metis_tac[simplifyCfgFixupPrefixesTheory.scfg_fix_phis_tail_lookup] >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[o2DynRootsDefsTheory.frame_visits_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  qpat_assum `get_instruction bb s.vs_inst_idx = SOME i`
    (SUBST1_TAC o Q.INST [`fn` |-> `f`, `ctx` |-> `C`] o
      MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
  qpat_assum `get_instruction (fix_phis_in_block _ bb) s.vs_inst_idx = SOME i`
    (SUBST1_TAC o Q.INST [`fn` |-> `fix_all_phis f`, `ctx` |-> `C`] o
      MATCH_MP o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block) >>
  Cases_on `step_inst fuel C i s` >> simp[] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  rename1 `step_inst fuel C i s = OK u` >>
  first_x_assum
    (qspec_then `LENGTH bb.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac
  >- (qpat_x_assum `get_instruction bb s.vs_inst_idx = SOME i` mp_tac >>
      simp[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
      decide_tac) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> metis_tac[arithmeticTheory.LESS_EQ_SUC_REFL,
                      arithmeticTheory.LESS_EQ_TRANS]
QED

(* ===== scfg_own_sim along the composition of the pass's steps ===== *)

(* Two steps, at the witnesses dyn_visit_sim_eq_compose gives for the landed
   part, so the two hold together.  The bound on n is a conjunct of
   dyn_visit_sim. *)
Theorem scfg_own_sim_trans:
  scfg_own_sim f St1 m us vs /\ scfg_own_sim g St2 n vs ws /\
  (!j. j < LENGTH ws ==> n j < LENGTH vs) /\
  (!p. MEM p (fn_insts g) /\ p.inst_opcode = PHI ==>
       ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\
           q.inst_outputs = p.inst_outputs) /\
  (!p. MEM p (fn_insts h) /\ p.inst_opcode = PHI ==>
       ?q. MEM q (fn_insts g) /\ q.inst_opcode = PHI /\
           q.inst_outputs = p.inst_outputs) ==>
  scfg_own_sim f (\j. St2 j \/ St1 (n j)) (\j. m (n j)) us ws /\
  (!p. MEM p (fn_insts h) /\ p.inst_opcode = PHI ==>
       ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\
           q.inst_outputs = p.inst_outputs)
Proof
  pure_rewrite_tac[scfg_own_sim_def,LET_THM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  `!v. (~?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs) ==>
        ~?p. MEM p (fn_insts g) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs`
    by metis_tac[] >>
  (conj_tac THENL [conj_tac,metis_tac[]])
  >- (map_every qx_gen_tac [`k`,`e1`,`b1`,`i1`,`s1`,`e2`,`b2`,`i2`,`s2`] >> strip_tac >>
      `n k < LENGTH vs` by metis_tac[] >>
      `?a b c d. EL (n k) vs = (a,b,c,d)` by metis_tac[pairTheory.PAIR] >>
      first_x_assum (qspecl_then [`k`,`e1`,`b1`,`i1`,`s1`,`a`,`b`,`c`,`d`] mp_tac) >>
      first_x_assum (qspecl_then [`n k`,`a`,`b`,`c`,`d`,`e2`,`b2`,`i2`,`s2`] mp_tac) >>
      Cases_on `St2 k` >> Cases_on `St1 (n k)` >>
      asm_rewrite_tac[scfg_data_agree_def] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
      strip_tac >> strip_tac >> asm_rewrite_tac[] >>
      RULE_ASSUM_TAC (REWRITE_RULE [scfg_inst_agree_def,MEM]) >>
      rewrite_tac[scfg_inst_agree_def,MEM] >> TRY (qpat_x_assum `i1 = c \/ _` strip_assume_tac >>
        fs[]) >> rpt gen_tac >> TRY disch_tac >> TRY (qpat_assum `!v. _ ==> ~?p. _` drule >>
        strip_tac) >> TRY res_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `k < LENGTH ws` by (qpat_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
    pure_rewrite_tac[Once own_visit_ghosts_cases] >> rpt strip_tac >> fs[] >> Cases_on `ws` >>
      fs[]) >>
  first_x_assum (qspecl_then [`call`,`PG`,`G0`,`tn0`,`k`,`G'`,`tn'`] mp_tac) >>
  simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`call`,`PG`,`G0`,`tn0`,`n k`,`G`,`tn`] mp_tac) >>
  simp[] >> strip_tac >> Cases_on `St2 k` >> Cases_on `St1 (n k)` >>
  gvs[] >> qpat_assum `own_visit_ghosts _ _ _ _ us _ _ _` (irule_at Any) >> simp[] >>
  qpat_x_assum `!k e b i s e1 b1 i1 s1. _` (K all_tac) >>
  qpat_x_assum `!k e b i s e1 b1 i1 s1. _` (K all_tac) >>
  TRY conj_tac >> TRY (rewrite_tac[taint_component_equality] >> fs[taint_component_equality]) >>
  TRY gen_tac >> TRY disch_tac >> TRY res_tac >> asm_rewrite_tac[]
QED

(* One function against itself, at dyn_visit_sim_no_stutter's witnesses. *)
Theorem scfg_own_sim_refl:
  scfg_own_sim f (K F) I us us
Proof
  simp[scfg_own_sim_def,LET_THM,scfg_inst_agree_def,scfg_data_agree_def] >> rpt strip_tac >> gvs[]
QED

(* Across the removal of unreachable blocks, at the witnesses of
   scfg_restriction_dyn_visit_sim. *)
Theorem scfg_restriction_own_sim:
  wf_function f /\ fn_inst_wf f ==>
  scfg_own_sim f (K F) I (frame_visits [] (trace_function fuel X f s))
    (frame_visits [] (trace_function fuel X (remove_unreachable_blocks f) s))
Proof
  strip_tac >>
  `!fuel b d n s.
    n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ fn_reachable f s.vs_current_bb /\
    lookup_block s.vs_current_bb f.fn_blocks = SOME b ==>
    LIST_REL (\w v. FST w = FST v /\ SND (SND w) = SND (SND v) /\
      (!i z. SND (SND w) = (i,z) ==>
        (decode_read_at (FST (SND v)) i z ==> decode_read_at (FST (SND w)) i z) /\
        (in_revert_forward (FST (SND v)) z ==> in_revert_forward (FST (SND w)) z)) /\
      !i s u. SND (SND w) = (i,s) /\ is_terminator i.inst_opcode /\
        step_inst_base i s = OK u ==>
        lookup_block u.vs_current_bb (FST (SND w)).fn_blocks =
        lookup_block u.vs_current_bb (FST (SND v)).fn_blocks)
      (frame_visits [] (trace_block [] d fuel X (remove_unreachable_blocks f) b s))
      (frame_visits [] (trace_block [] d fuel X f b s))` by
  (  map_every qx_gen_tac [`fuel`,`b`,`d`] >> completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
    simp[o2DynRootsDefsTheory.frame_visits_def]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`[]`,`fuel`,`remove_unreachable_blocks f`,`d`,`X`] SUBST1_TAC) >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`[]`,`fuel`,`f`,`d`,`X`] SUBST1_TAC) >> simp[] >>

  `lookup_block s.vs_current_bb (remove_unreachable_blocks f).fn_blocks = SOME b` by
    metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable,wf_function_def] >>
  `(decode_read_at f i s ==> decode_read_at (remove_unreachable_blocks f) i s) /\
    (in_revert_forward f s ==> in_revert_forward (remove_unreachable_blocks f) s)` by
    (conj_tac
     >- metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_decode_read,wf_function_def] >>
     `active_inst (remove_unreachable_blocks f) i s` by
       (simp[active_inst_def] >> qexists_tac `b` >>
        fs[get_instruction_def,AllCaseEqs()] >> metis_tac[lookup_block_member_label]) >>
     metis_tac[scfg_restrict_pos_def,scfg_restrict_pos_observations]) >>
  qpat_assum `decode_read_at f i s ==> _` (fn dth =>
    qpat_assum `in_revert_forward f s ==> _` (fn rth =>
      simp_tac bool_ss [EQT_INTRO dth,EQT_INTRO rth])) >>
  conj_tac >- (
    rpt strip_tac >> irule simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable >>
    conj_tac >- metis_tac[wf_function_def] >>
    irule simplifyCfgRestrictionTheory.scfg_reachable_step >>
    qexists_tac `s.vs_current_bb` >> simp[fn_cfg_edge_def] >>
    qexists_tac `b` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- metis_tac[venomExecProofsTheory.lookup_block_MEM]
    >- metis_tac[venomExecProofsTheory.lookup_block_MEM,venomExecProofsTheory.lookup_block_label] >>
    `bb_well_formed b` by metis_tac[wf_function_def,venomExecProofsTheory.lookup_block_MEM] >>
    `s.vs_inst_idx = PRE (LENGTH b.bb_instructions)` by
      (gvs[bb_well_formed_def,get_instruction_def,AllCaseEqs()] >> first_x_assum irule >> simp[]) >>
    `MEM u.vs_current_bb (get_successors i)` by (
      drule_all venomExecProofsTheory.step_inst_base_ok_terminator_jump >> strip_tac >>
      `!x. eval_operand x (s with vs_halted := F) = eval_operand x s` by
        (Cases >> simp[eval_operand_def,lookup_var_def]) >>
      mp_tac (Q.SPECL [`i`,`s with vs_halted := F`,`u with vs_halted := F`]
        venomExecProofsTheory.step_inst_base_term_succs) >>
      qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
      pure_once_rewrite_tac[step_inst_base_def] >>
      qpat_assum `i.inst_opcode = _` (fn th => pure_rewrite_tac[th]) >> simp[] >>
      rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >> simp[jump_to_def,is_terminator_def] >> strip_tac >>
        gvs[]) >>
    fs[get_instruction_def,AllCaseEqs()] >>
    Cases_on `b.bb_instructions` >> gvs[bb_succs_def,MEM_nub,MEM_REVERSE,LAST_EL]) >>
  Cases_on `step_inst fuel X i s` >> simp[] >>
  rename1 `step_inst fuel X i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `u.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH b.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- fs[venomInstTheory.get_instruction_def,AllCaseEqs()] >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]
  ) >>

  `!fuel s d.
    wf_function f /\ fn_inst_wf f /\ fn_reachable f s.vs_current_bb ==>
    LIST_REL (\w v. FST w = FST v /\ SND (SND w) = SND (SND v) /\
      (!i z. SND (SND w) = (i,z) ==>
        (decode_read_at (FST (SND v)) i z ==> decode_read_at (FST (SND w)) i z) /\
        (in_revert_forward (FST (SND v)) z ==> in_revert_forward (FST (SND w)) z)) /\
      !i s u. SND (SND w) = (i,s) /\ is_terminator i.inst_opcode /\
        step_inst_base i s = OK u ==>
        lookup_block u.vs_current_bb (FST (SND w)).fn_blocks =
        lookup_block u.vs_current_bb (FST (SND v)).fn_blocks)
      (frame_visits [] (trace_blocks [] d fuel X (remove_unreachable_blocks f) s))
      (frame_visits [] (trace_blocks [] d fuel X f s))` by
  (  Induct >- simp[o2DynRootsDefsTheory.frame_visits_def] >> rpt strip_tac >>
  `lookup_block s.vs_current_bb (remove_unreachable_blocks f).fn_blocks =
   lookup_block s.vs_current_bb f.fn_blocks` by
    metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable,wf_function_def] >>
  `!p. frame_visits [] [] = []` by simp[o2DynRootsDefsTheory.frame_visits_def] >>
  pure_once_rewrite_tac[dftGasFromListTraceDefsTheory.trace_defs] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  Cases_on `eval_phis s b.bb_instructions` >> simp[] >>
  rename1 `eval_phis s b.bb_instructions = OK sp` >>
  `sp.vs_current_bb = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  simp[o2FmpHandoffDynTraceTheory.fmp_dyn_frame_visits_append] >>
  irule LIST_REL_APPEND_suff >>
  conj_tac
  >- (first_x_assum irule >> simp[]) >>
  Cases_on `run_block_non_phis fuel X b
    (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >> simp[] >>
  rename1 `run_block_non_phis fuel X b _ = OK u` >>
  Cases_on `u.vs_halted` >> simp[] >>
  first_x_assum irule >> simp[] >>
  irule simplifyCfgRestrictionSemanticsTheory.scfg_exec_block_reachable >> metis_tac[]
  ) >>

  `!us ws. LIST_REL (\w v. FST w = FST v /\ SND (SND w) = SND (SND v) /\
      (!i z. SND (SND w) = (i,z) ==>
        (decode_read_at (FST (SND v)) i z ==> decode_read_at (FST (SND w)) i z) /\
        (in_revert_forward (FST (SND v)) z ==> in_revert_forward (FST (SND w)) z)) /\
      !i s u. SND (SND w) = (i,s) /\ is_terminator i.inst_opcode /\
        step_inst_base i s = OK u ==>
        lookup_block u.vs_current_bb (FST (SND w)).fn_blocks =
        lookup_block u.vs_current_bb (FST (SND v)).fn_blocks) ws us ==>
      scfg_own_sim f (K F) I us ws` by
    (simp[LIST_REL_EL_EQN,scfg_own_sim_def,LET_THM] >> rpt gen_tac >> strip_tac >> conj_tac
     >- (rpt gen_tac >> strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
         simp[scfg_inst_agree_def] >> strip_tac >> gvs[] >> metis_tac[]) >>
     map_every qx_gen_tac [`call`,`PG`,`G0`,`tn0`] >> Induct_on `k`
     >- (simp[Once own_visit_ghosts_cases] >> rpt strip_tac >> gvs[] >>
         irule (cj 1 own_visit_ghosts_rules) >> Cases_on `us` >> Cases_on `ws` >> gvs[]) >>
     rpt gen_tac >> strip_tac >> simp[] >>
     qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
     pure_once_rewrite_tac[own_visit_ghosts_cases] >> simp[] >>
     rpt strip_tac >> `k < LENGTH us` by decide_tac >>
     `SND (SND (EL k us)) = (i,s)` by (
       `k < LENGTH ws` by decide_tac >> qpat_assum `!n. n < LENGTH ws ==> _` drule >>
         asm_rewrite_tac[] >> metis_tac[]) >>
     Cases_on `EL k us` >> Cases_on `r` >> gvs[] >> first_x_assum (qspecl_then [`G`,`tn`] mp_tac) >>
       simp[] >> strip_tac >>
     qpat_x_assum `!n. n < LENGTH us ==> _` (qspec_then `k` mp_tac) >>
     simp[entry_prov_def,entry_taint_vars_def] >> strip_tac >>
     TRY (disj1_tac >> qexistsl_tac [`G`,`tn`] >> simp[] >> NO_TAC) >>
     metis_tac[]) >>
  first_x_assum irule >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def,simplifyCfgStructTheory.remove_unreachable_blocks_entry] >>
  Cases_on `fn_entry_label f` >> simp[o2DynRootsDefsTheory.frame_visits_def] >>
  rewrite_tac[GSYM o2DynRootsDefsTheory.frame_visits_def] >> first_x_assum irule >>
  fs[fn_reachable_def] >> metis_tac[relationTheory.RTC_REFL]
QED

(* Every PHI of the result has the outputs of a PHI of the input: the PHI
   clause of scfg_visit_relation_pair, for the pass's three steps that keep
   PHIs. *)
Theorem scfg_chain_phi_outputs:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b ==>
  !p. MEM p (fn_insts (scfg_chain f a b)) /\ p.inst_opcode = PHI ==>
       ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\
           q.inst_outputs = p.inst_outputs
Proof
  strip_tac >>
  qabbrev_tac `P = \i. i.inst_opcode = PHI ==>
    ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = i.inst_outputs` >>
  `EVERY (\b. EVERY P b.bb_instructions) f.fn_blocks` by
    (simp[EVERY_MEM,Abbr`P`,fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  `EVERY (\b. EVERY P b.bb_instructions) (scfg_chain f a b).fn_blocks` suffices_by
    (simp[EVERY_MEM,Abbr`P`,fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  simp[simplifyCfgMergePathsTheory.scfg_chain_def] >>
  irule simplifyCfgStructTheory.update_succ_phi_labels_every_inst >>
  conj_tac >- simp[Abbr`P`,subst_label_inst_def] >> (
    irule simplifyCfgStructTheory.EVERY_replace_block >>
    simp[remove_block_def,simplifyCfgDefsTheory.merge_blocks_def,
         MEM_FILTER,EVERY_MEM] >>
    Cases_on `a.bb_instructions` >> fs[EVERY_MEM] >>
    metis_tac[venomExecProofsTheory.lookup_block_MEM,MEM_FRONT])
QED

Theorem scfg_bypass_phi_outputs:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  !p. MEM p (fn_insts g) /\ p.inst_opcode = PHI ==>
       ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\
           q.inst_outputs = p.inst_outputs
Proof
  simp[do_merge_jump_def,AllCaseEqs(),LET_THM] >> rpt strip_tac >> gvs[] >>
  qabbrev_tac `P = \i. i.inst_opcode = PHI ==>
    ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = i.inst_outputs` >>
  `!b. MEM b f.fn_blocks ==> EVERY P b.bb_instructions` by
    (simp[EVERY_MEM,Abbr`P`,fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  `!i x y. P i ==> P (update_phi_bypass x y i)` by
    simp[Abbr`P`,simplifyCfgShapeTheory.update_phi_bypass_opcode,
         simplifyCfgShapeTheory.update_phi_bypass_outputs] >>
  `!i x y. P i ==> P (canon_jnz_inst (subst_label_inst x y i))` by
    (rpt gen_tac >> simp[Abbr`P`,canon_jnz_inst_def,subst_label_inst_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  `P p` suffices_by simp[Abbr`P`] >>
  qpat_x_assum `MEM p _` mp_tac >>
  simp[fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
       replace_block_def,remove_block_def,MEM_MAP,MEM_FILTER] >>
  rpt strip_tac >> gvs[] >>
  rpt (qpat_x_assum `MEM p _` mp_tac >> BasicProvers.TOP_CASE_TAC >> simp[MEM_MAP] >> strip_tac >>
    gvs[]) >>
  fs[EVERY_MEM] >> metis_tac[venomExecProofsTheory.lookup_block_MEM]
QED

Theorem scfg_restriction_phi_outputs:
  !p. MEM p (fn_insts (remove_unreachable_blocks f)) /\ p.inst_opcode = PHI ==>
       ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\
           q.inst_outputs = p.inst_outputs
Proof
  Cases_on `fn_entry_label f` >>
  simp[remove_unreachable_blocks_def,fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
       MEM_FILTER] >> metis_tac[]
QED

(* A frame without visits has no ghosts. *)
Theorem own_visit_ghosts_nil:
  ~own_visit_ghosts call PG G0 tn0 [] k G tn
Proof
  simp[Once own_visit_ghosts_cases]
QED

(* scfg_dyn_visit_sim with scfg_own_sim beside it, under its own antecedent;
   it is this text's first conjunct.  Its proof is the landed one: the
   relation above through collapse_property_joint, no further induction.
   A converted PHI is a run of ASSIGNs in the target; that none reads the
   output of another PHI of its block is the landed
   scfg_covered_conversion_source_separate, from ssa_weak through
   scfg_fn_ok_weak_ssa. *)
Theorem scfg_own_ghost_index_fold:
  (LENGTH ws <> 0 ==> LENGTH us <> 0 /\ m 0 = 0 /\ ~St 0) ==>
  (!k. 0 < k /\ k < LENGTH ws ==>
    ?h. h < k /\ ~St h /\
      !call PG G0 tn0 G' tn'.
        (!i s t. scfg_data_agree s t ==> call i s = call i t) /\
        (!G tn. own_visit_ghosts call PG G0 tn0 ws h G tn ==>
          own_visit_ghosts call PG G0 tn0 us (m h) G tn) /\
        own_visit_ghosts call PG G0 tn0 ws k G' tn' ==>
        ?G tn. own_visit_ghosts call PG G0 tn0 us (m k) G tn /\
          if St k then
            tn' with t_var := tn.t_var = tn /\
            !v. ~(?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs) ==>
              FLOOKUP G' v = FLOOKUP G v /\
              FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v
          else G' = G /\ tn' = tn) ==>
  !k call PG G0 tn0 G' tn'.
    (!i s t. scfg_data_agree s t ==> call i s = call i t) /\
    own_visit_ghosts call PG G0 tn0 ws k G' tn' ==>
    ?G tn. own_visit_ghosts call PG G0 tn0 us (m k) G tn /\
      if St k then
        tn' with t_var := tn.t_var = tn /\
        !v. ~(?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs) ==>
          FLOOKUP G' v = FLOOKUP G v /\
          FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v
      else G' = G /\ tn' = tn
Proof
  rpt (disch_tac) >> completeInduct_on `k` >> rpt gen_tac >> strip_tac >>
  `k < LENGTH ws` by metis_tac[scfg_own_ghost_index] >>
  `LENGTH us <> 0 /\ m 0 = 0 /\ ~St 0` by (`LENGTH ws <> 0` by decide_tac >> metis_tac[]) >>
  Cases_on `k = 0`
  >- (gvs[] >> qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
      simp[Once own_visit_ghosts_cases] >> strip_tac >> gvs[] >>
      once_rewrite_tac[own_visit_ghosts_cases] >> Cases_on `us` >> fs[]) >>
  qpat_x_assum `!k. 0 < k /\ _ ==> _` (qspec_then `k` mp_tac) >>
  impl_tac >- decide_tac >> strip_tac >>
  qpat_x_assum `!call PG G0 tn0 G' tn'. _ ==> _`
    (qspecl_then [`call`,`PG`,`G0`,`tn0`,`G'`,`tn'`] mp_tac) >>
  simp[] >> disch_then irule >>
  qpat_x_assum `!m'. m' < k ==> _` (qspec_then `h` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem scfg_own_ghost_step_cut:
  k = SUC h /\ m k = SUC (m h) /\ ~St k /\ m k < LENGTH us /\
  EL h ws = (e',g,i,s) /\ EL (m h) us = (e,f,i,s) /\
  (!t G tn. is_terminator i.inst_opcode /\ step_inst_base i s = OK t ==>
     entry_prov g t G = entry_prov f t G /\
     entry_taint_vars g t tn = entry_taint_vars f t tn) ==>
  !call PG G0 tn0 G' tn'.
    (!G tn. own_visit_ghosts call PG G0 tn0 ws h G tn ==>
      own_visit_ghosts call PG G0 tn0 us (m h) G tn) /\
    own_visit_ghosts call PG G0 tn0 ws k G' tn' ==>
    own_visit_ghosts call PG G0 tn0 us (m k) G' tn'
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `h`,`l` |-> `(m:num -> num) h`] scfg_own_ghost_same_step) >>
  gvs[]
QED

Triviality scfg_own_ghost_same_index:
  !k G' tn'. own_visit_ghosts call PG G0 tn0 ws k G' tn' /\
  LENGTH us = LENGTH ws /\
  (!j. j < LENGTH ws ==> ?e e' f g i s.
    EL j us = (e,f,i,s) /\ EL j ws = (e',g,i,s) /\
    !t G tn. is_terminator i.inst_opcode /\ step_inst_base i s = OK t ==>
       entry_prov g t G = entry_prov f t G /\
       entry_taint_vars g t tn = entry_taint_vars f t tn) ==>
  own_visit_ghosts call PG G0 tn0 us k G' tn'
Proof
  Induct >- (rpt strip_tac >>
    qpat_x_assum `own_visit_ghosts _ _ _ _ _ _ _ _` mp_tac >>
    simp[Once own_visit_ghosts_cases] >> strip_tac >> gvs[] >>
    once_rewrite_tac[own_visit_ghosts_cases] >> simp[] >> Cases_on `us` >> Cases_on `ws` >> fs[]) >>
  rpt strip_tac >>
  `SUC k < LENGTH ws` by metis_tac[scfg_own_ghost_index] >>
  `k < LENGTH ws` by decide_tac >>
  qpat_assum `!j. j < LENGTH ws ==> _` (qspec_then `k` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  irule scfg_own_ghost_same_step >>
  simp[] >> qexistsl_tac [`e'`,`g`,`k`,`ws`] >> simp[] >> metis_tac[]
QED

Theorem scfg_own_sim_same_index:
  LENGTH us = LENGTH ws /\
  (!j. j < LENGTH ws ==> ?e e' f g i s.
    EL j us = (e,f,i,s) /\ EL j ws = (e',g,i,s) /\
    (decode_read_at f i s ==> decode_read_at g i s) /\
    (in_revert_forward f s ==> in_revert_forward g s) /\
    !t G tn. is_terminator i.inst_opcode /\ step_inst_base i s = OK t ==>
       entry_prov g t G = entry_prov f t G /\
       entry_taint_vars g t tn = entry_taint_vars f t tn) ==>
  scfg_own_sim h (K F) I us ws
Proof
  simp[scfg_own_sim_def] >> strip_tac >> conj_tac
  >- (qx_genl_tac [`k`,`e'`,`g'`,`i'`,`s'`,`e`,`g`,`i`,`s`] >> strip_tac >>
      qpat_assum `!j. j < LENGTH ws ==> _`
        (qspec_then `k` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> gvs[scfg_inst_agree_def]) >>
  rpt strip_tac >>
  irule scfg_own_ghost_same_index >> qexists_tac `ws` >> simp[] >>
  gen_tac >> strip_tac >>
  qpat_assum `!j. j < LENGTH ws ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qexistsl_tac [`e`,`e'`,`f`,`g`,`i`,`s`] >> asm_rewrite_tac[]
QED

Theorem scfg_restrict_phi_inventory:
  MEM p (fn_insts (remove_unreachable_blocks f)) /\ p.inst_opcode = PHI ==>
  ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = p.inst_outputs
Proof
  strip_tac >> qexists_tac `p` >> simp[] >>
  metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_insts_subset]
QED

Theorem scfg_fix_phi_inventory:
  MEM p (fn_insts (fix_all_phis f)) /\ p.inst_opcode = PHI ==>
  ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = p.inst_outputs
Proof
  strip_tac >> drule simplifyCfgFixupShapeTheory.scfg_fix_all_phis_inst_mem >>
  strip_tac >> qexists_tac `inst` >> simp[] >> gvs[] >>
  conj_tac
  >- (Cases_on `inst.inst_opcode = PHI` >> fs[fix_phi_inst_def]) >>
  irule EQ_SYM >> irule simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phi_outputs >> simp[]
QED

Theorem scfg_chain_phi_inventory:
  scfg_chain_hyp f a b /\ MEM p (fn_insts (scfg_chain f a b)) /\
  p.inst_opcode = PHI ==>
  ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = p.inst_outputs
Proof
  simp[fn_insts_def,simplifyCfgLabelPropsTheory.fn_insts_blocks_mem] >> rpt strip_tac >>
  drule_all (iffLR simplifyCfgMergePathsTheory.scfg_chain_mem) >>
  strip_tac >> gvs[simplifyCfgMergePathsTheory.scfg_chain_block_def,MEM_MAP] >>
  rename1 `MEM old (if bb0.bb_label = a.bb_label then _ else _)` >>
  qexists_tac `old` >> simp[] >>
  `MEM a f.fn_blocks /\ a.bb_instructions <> [] /\ no_phis b` by
    metis_tac[simplifyCfgMergePathsTheory.scfg_chain_hyp_def,
      simplifyCfgMergePathsTheory.scfg_chain_blocks_nonempty,
      simplifyCfgMergePathsTheory.scfg_chain_no_phis,lookup_block_member_label] >>
  Cases_on `bb0.bb_label = a.bb_label` >> gvs[MEM_APPEND] >>
  fs[no_phis_def,EVERY_MEM] >>
  metis_tac[MEM_FRONT_NOT_NIL]
QED

Theorem scfg_bypass_phi_inventory:
  scfg_bypass_hyp f a b g /\ MEM p (fn_insts g) /\ p.inst_opcode = PHI ==>
  ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = p.inst_outputs
Proof
  simp[fn_insts_def,simplifyCfgLabelPropsTheory.fn_insts_blocks_mem] >> rpt strip_tac >>
  drule_all simplifyCfgBypassPhiClosureTheory.scfg_bypass_phi_origin >>
  strip_tac >> qexists_tac `old` >>
  simp[simplifyCfgBypassClosureTheory.scfg_bypass_image_fields] >> metis_tac[]
QED

Theorem scfg_restriction_entry_ghosts:
  wf_function f /\ fn_reachable f t.vs_current_bb ==>
  entry_prov (remove_unreachable_blocks f) t G = entry_prov f t G /\
  entry_taint_vars (remove_unreachable_blocks f) t tn = entry_taint_vars f t tn
Proof
  strip_tac >>
  `lookup_block t.vs_current_bb (remove_unreachable_blocks f).fn_blocks =
   lookup_block t.vs_current_bb f.fn_blocks` by
    metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable,wf_function_def] >>
  simp[entry_prov_def,entry_taint_vars_def]
QED

Triviality scfg_restriction_terminator_entry:
  wf_function f /\ MEM b f.fn_blocks /\ fn_reachable f b.bb_label /\
  get_instruction b s.vs_inst_idx = SOME i /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK t ==>
  entry_prov (remove_unreachable_blocks f) t G = entry_prov f t G /\
  entry_taint_vars (remove_unreachable_blocks f) t tn = entry_taint_vars f t tn
Proof
  strip_tac >>
  `i.inst_opcode IN {JMP; JNZ; DJMP}` by
    (drule_all venomExecProofsTheory.step_inst_base_ok_terminator_jump >> simp[]) >>
  `i.inst_opcode <> INVOKE` by metis_tac[venomExecProofsTheory.is_terminator_not_invoke] >>
  `step_inst 0 ARB i s = OK t` by simp[step_inst_non_invoke] >>
  `LAST b.bb_instructions = i` by metis_tac[deadStoreElimJumpStepsTheory.dse_jump_final_position] >>
  `MEM t.vs_current_bb (bb_succs b)` by
    (drule_all deadStoreElimJumpStepsTheory.dse_jump_step_successor >>
     Cases_on `b.bb_instructions` >> gvs[bb_succs_def,get_instruction_def,MEM_nub,MEM_REVERSE]) >>
  `fn_cfg_edge f b.bb_label t.vs_current_bb` by
    (simp[fn_cfg_edge_def] >> metis_tac[]) >>
  drule_all venomExecProofsTheory.fn_reachable_step >>
  metis_tac[scfg_restriction_entry_ghosts]
QED

Triviality scfg_restrict_block_fields:
  !n s. n = LENGTH b.bb_instructions - s.vs_inst_idx /\
    wf_function f /\ MEM b f.fn_blocks /\ fn_reachable f b.bb_label ==>
    LIST_REL (\(e,g,i,u) (e',g',i',u').
      g = remove_unreachable_blocks f /\ g' = f /\ i = i' /\ u = u' /\
      !t G tn. is_terminator i.inst_opcode /\ step_inst_base i u = OK t ==>
        entry_prov g t G = entry_prov f t G /\
        entry_taint_vars g t tn = entry_taint_vars f t tn)
      (frame_visits p (trace_block p d fuel X (remove_unreachable_blocks f) b s))
      (frame_visits p (trace_block p d fuel X f b s))
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp[o2DynRootsDefsTheory.frame_visits_def]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`remove_unreachable_blocks f`,`d`,`X`] SUBST1_TAC) >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`X`] SUBST1_TAC) >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all scfg_restriction_terminator_entry >> simp[]) >>
  Cases_on `step_inst fuel X i s` >> simp[] >>
  rename1 `step_inst fuel X i s = OK u` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `LENGTH b.bb_instructions - SUC s.vs_inst_idx` mp_tac) >>
  impl_tac >- (`s.vs_inst_idx < LENGTH b.bb_instructions` by fs[get_instruction_def,AllCaseEqs()] >>
    qpat_x_assum `s.vs_inst_idx < LENGTH b.bb_instructions` mp_tac >> simp[]) >>
  disch_then (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >> simp[]
QED

Theorem scfg_restrict_blocks_fields:
  !fuel s d. wf_function f /\ fn_inst_wf f /\ fn_reachable f s.vs_current_bb ==>
    LIST_REL (\(e,g,i,u) (e',g',i',u').
      g = remove_unreachable_blocks f /\ g' = f /\ i = i' /\ u = u' /\
      !t G tn. is_terminator i.inst_opcode /\ step_inst_base i u = OK t ==>
        entry_prov g t G = entry_prov f t G /\
        entry_taint_vars g t tn = entry_taint_vars f t tn)
      (frame_visits p (trace_blocks p d fuel X (remove_unreachable_blocks f) s))
      (frame_visits p (trace_blocks p d fuel X f s))
Proof
  Induct >- simp[o2DynRootsDefsTheory.frame_visits_def] >> rpt strip_tac >>
  `lookup_block s.vs_current_bb (remove_unreachable_blocks f).fn_blocks =
   lookup_block s.vs_current_bb f.fn_blocks` by
    metis_tac[simplifyCfgRestrictionTheory.scfg_restriction_lookup_reachable,wf_function_def] >>
  `!p. frame_visits p [] = []` by simp[o2DynRootsDefsTheory.frame_visits_def] >>
  pure_once_rewrite_tac[dftGasFromListTraceDefsTheory.trace_defs] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME b` >>
  Cases_on `eval_phis s b.bb_instructions` >> simp[] >>
  rename1 `eval_phis s b.bb_instructions = OK sp` >>
  simp[o2FmpHandoffDynTraceTheory.fmp_dyn_frame_visits_append] >>
  irule LIST_REL_APPEND_suff >> conj_tac
  >- (irule scfg_restrict_block_fields >> simp[] >>
      metis_tac[lookup_block_member_label]) >>
  Cases_on `run_block_non_phis fuel X b (sp with vs_inst_idx := phi_prefix_length b.bb_instructions)` >> simp[] >>
  rename1 `run_block_non_phis fuel X b _ = OK u` >>
  Cases_on `u.vs_halted` >> simp[] >>
  first_x_assum irule >> simp[] >>
  irule simplifyCfgRestrictionSemanticsTheory.scfg_exec_block_reachable >>
  simp[] >> qexistsl_tac [`X`,`b`,`fuel`,`s.vs_current_bb`,`sp`] >> simp[]
QED

Triviality scfg_trace_assign_prefix_fields:
  !n s.
    n < LENGTH (frame_visits path (trace_block path d fuel C f bb s)) /\
    (!j. j < n ==> ?e g i u.
      EL j (frame_visits path (trace_block path d fuel C f bb s)) = (e,g,i,u) /\
      i.inst_opcode = ASSIGN /\ (!v. MEM v i.inst_outputs ==> v IN U)) ==>
    ?e g i t.
      EL n (frame_visits path (trace_block path d fuel C f bb s)) = (e,g,i,t) /\
      execution_frame t = execution_frame s /\
      !v. v NOTIN U ==> FLOOKUP t.vs_vars v = FLOOKUP s.vs_vars v
Proof
  Induct_on `n` >> rpt strip_tac
  >- (Cases_on `get_instruction bb s.vs_inst_idx`
      >- (qpat_x_assum `_ < LENGTH _` mp_tac >>
          simp[Once dftGasFromListTraceDefsTheory.trace_defs,o2DynRootsDefsTheory.frame_visits_def]) >>
      drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
      disch_then (qspecl_then [`path`,`fuel`,`f`,`d`,`C`] SUBST_ALL_TAC) >> simp[]) >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- (qpat_x_assum `_ < LENGTH _` mp_tac >>
      simp[Once dftGasFromListTraceDefsTheory.trace_defs,o2DynRootsDefsTheory.frame_visits_def]) >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME i` >>
  drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
  disch_then (qspecl_then [`path`,`fuel`,`f`,`d`,`C`] SUBST_ALL_TAC) >>
  `i.inst_opcode = ASSIGN /\ !v. MEM v i.inst_outputs ==> v IN U` by
    (qpat_assum `!j. j < SUC n ==> _` (qspec_then `0` mp_tac) >> simp_tac (srw_ss()) []) >>
  Cases_on `step_inst fuel C i s` >> fs[is_terminator_def] >>
  rename1 `step_inst fuel C i s = OK u` >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      qpat_x_assum `!j. j < SUC n ==> _` (qspec_then `SUC j` mp_tac) >> simp[]) >>
  strip_tac >> simp[] >>
  `?w x op0. i.inst_outputs = [x] /\ u = update_var x w s` by
    (qpat_x_assum `step_inst fuel C i s = _` mp_tac >>
     simp[lowerDloadPtrOrdinaryTheory.assign_step_success] >> metis_tac[]) >>
  gvs[update_var_def,FLOOKUP_UPDATE] >>
  rpt strip_tac >>
  `v <> x` by metis_tac[] >> simp[]
QED

Triviality scfg_phi_assign_stutter_fields:
  MEM bb f.fn_blocks /\ bb.bb_instructions = ps ++ rest /\
  EVERY (\i. i.inst_opcode = PHI /\
      (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
  eval_phis s bb.bb_instructions = OK u /\
  frame_visits path (trace_block path d fuel C g fb
    (s with vs_inst_idx := 0)) = ws ++ ys /\
  MAP (\(e,g,i,t). i) ws = MAP (fix_phi_inst actual_preds) ps /\
  j < LENGTH ws ==>
  ?e h i t. EL j ws = (e,h,i,t) /\ i.inst_opcode = ASSIGN /\
    execution_frame t = execution_frame u /\
    !v. ~(?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs) ==>
      FLOOKUP t.vs_vars v = FLOOKUP u.vs_vars v
Proof
  strip_tac >>
  `LENGTH ws = LENGTH ps` by metis_tac[LENGTH_MAP] >>
  qabbrev_tac `U = {v | ?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs}` >>
  `!k. k < LENGTH ws ==> ?e h i t. EL k ws = (e,h,i,t) /\
       i.inst_opcode = ASSIGN /\ (!v. MEM v i.inst_outputs ==> v IN U)` by
    (rpt strip_tac >> qabbrev_tac `w = EL k ws` >> PairCases_on `w` >>
     qpat_assum `MAP _ ws = _` (mp_tac o Q.AP_TERM `EL k : instruction list -> instruction`) >>
     simp[EL_MAP] >> strip_tac >> fs[EVERY_EL] >>
     rw[Abbr `U`] >>
     mp_tac (Q.INST [`inst` |-> `EL k ps`]
       simplifyCfgStructTheory.fix_phi_inst_outputs) >>
     simp[] >> strip_tac >> gvs[] >>
     qexists_tac `EL k ps` >>
     simp[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     qexists_tac `bb` >> simp[EL_MEM]) >>
  mp_tac (Q.SPECL [`j`,`s with vs_inst_idx := 0`]
    (Q.INST [`f` |-> `g`,`bb` |-> `fb`] scfg_trace_assign_prefix_fields)) >>
  impl_tac >- (simp[EL_APPEND] >> metis_tac[]) >>
  simp[EL_APPEND] >> strip_tac >>
  `u = s with vs_vars := u.vs_vars` by
    metis_tac[venomExecProofsTheory.eval_phis_only_updates_vs_vars] >>
  `execution_frame u = execution_frame s` by
    (qpat_assum `u = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
  `execution_frame t = execution_frame s` by simp[] >>
  `i.inst_opcode = ASSIGN` by
    (qpat_x_assum `!k. k < LENGTH ws ==> _` (qspec_then `j` mp_tac) >> simp[]) >>
  qexistsl_tac [`e`,`g'`,`i`,`t`] >>
  asm_simp_tac bool_ss [] >>
  `execution_frame t = execution_frame u` by metis_tac[] >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- (qpat_assum `execution_frame u = execution_frame s` mp_tac >>
    simp_tac (srw_ss()) [execution_frame_def,venomStateTheory.venom_state_component_equality] >>
    metis_tac[]) >>
  gen_tac >> disch_tac >>
  `v NOTIN U` by (simp[Abbr `U`] >> metis_tac[]) >>
  `FLOOKUP u.vs_vars v = FLOOKUP s.vs_vars v` by
    (irule venomExecProofsTheory.eval_phis_flookup_not_phi_output >>
     qexists_tac `bb.bb_instructions` >> simp[] >>
     rpt strip_tac >>
     `MEM inst (fn_insts f)` by
       (simp[unitLabelMapIdentityTheory.fn_insts_MEM] >> qexists_tac `bb` >> simp[]) >>
     qpat_assum `v NOTIN U` mp_tac >> simp[Abbr `U`] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem scfg_phi_block_fields:
  wf_function f /\ MEM bb f.fn_blocks /\ bb.bb_instructions = ps ++ tail /\
  eval_phis s bb.bb_instructions = OK u /\
  z = u with vs_inst_idx := phi_prefix_length bb.bb_instructions /\
  vs = frame_visits p (trace_block p d fuel C f bb z) /\ vs <> [] /\
  LIST_REL (\(e,g,i,t) (e',g',i',t').
    g = fix_all_phis f /\ g' = f /\ i = i' /\ t = t') ys vs /\
  (pre <> [] ==>
    frame_visits p (trace_block p d fuel C (fix_all_phis f) fb (s with vs_inst_idx := 0)) = pre ++ ys /\
    EVERY (\i. i.inst_opcode = PHI /\ (fix_phi_inst aps i).inst_opcode = ASSIGN) ps /\
    MAP (\(e,g,i,t). i) pre = MAP (fix_phi_inst aps) ps) ==>
  !k e' g' i' s' e g i t.
    k < LENGTH (pre ++ ys) /\ EL k (pre ++ ys) = (e',g',i',s') /\
    EL (k - LENGTH pre) vs = (e,g,i,t) ==>
    if k < LENGTH pre then i'.inst_opcode = ASSIGN /\ execution_frame s' = execution_frame t /\
      !x. ~(?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM x p.inst_outputs) ==>
        FLOOKUP s'.vs_vars x = FLOOKUP t.vs_vars x
    else scfg_inst_agree i i' /\ scfg_data_agree t s' /\
      (decode_read_at g i t ==> decode_read_at g' i' s') /\
      (in_revert_forward g t ==> in_revert_forward g' s')
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `k < LENGTH pre` >> fs[EL_APPEND_EQN]
  >- (`pre <> []` by (Cases_on `pre` >> fs[]) >>
      qpat_assum `pre <> [] ==> _` mp_tac >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      `k - LENGTH pre = 0` by decide_tac >>
      mp_tac (Q.INST [`ws` |-> `pre:list_visit list`,`g` |-> `fix_all_phis f`,
        `rest` |-> `tail`,`actual_preds` |-> `aps`,`path` |-> `p`,`j` |-> `k`]
        scfg_phi_assign_stutter_fields) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      `?j. get_instruction bb z.vs_inst_idx = SOME j` by
        (Cases_on `get_instruction bb z.vs_inst_idx` >> simp[] >>
         qpat_x_assum `vs <> []` mp_tac >>
         qpat_assum `vs = _` (fn th => REWRITE_TAC[th]) >>
         pure_once_rewrite_tac[cj 2 dftGasFromListTraceDefsTheory.trace_defs] >>
         simp[o2DynRootsDefsTheory.frame_visits_def]) >>
      drule o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block >>
      disch_then (qspecl_then [`p`,`fuel`,`f`,`d`,`C`] assume_tac) >>
      gvs[]) >>
  `k - LENGTH pre < LENGTH ys` by decide_tac >>
  qpat_assum `LIST_REL _ ys vs` (mp_tac o CONJUNCT2 o REWRITE_RULE[LIST_REL_EL_EQN]) >>
  disch_then (qspec_then `k - LENGTH pre` mp_tac) >>
  simp[scfg_inst_agree_def,
    simplifyCfgReadWindowTheory.scfg_fix_all_phis_decode_read,
    simplifyCfgFrameRfTheory.scfg_fix_all_phis_revert_forward]
QED

Triviality scfg_phi_ghost_off:
  !ps. ~MEM x (FLAT (MAP (\i. i.inst_outputs) ps)) ==>
    FLOOKUP (phis_prov prev G ps) x = FLOOKUP G x /\
    FLOOKUP (phis_taint prev tn ps) x = FLOOKUP tn.t_var x
Proof
  Induct >> simp[phis_prov_def,phis_taint_def] >>
  Cases_on `h.inst_opcode = PHI` >>
  simp[phis_prov_def,phis_taint_def,o1FrameLockstepTheory.FLOOKUP_set_prov,
    o2Keep2StepTheory.FLOOKUP_set_var_taint]
QED

Triviality scfg_own_phi_assign_partial:
  n <= LENGTH ps /\ own_visit_ghosts call PG G0 tn0 L (k+n) G' tn' /\
  EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
    (?op0. resolve_phi p i.inst_operands = SOME op0) /\
    (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
  MEM p actual_preds /\ ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
  (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
    resolve_phi p j.inst_operands <> SOME (Var x)) /\
  (!j. j < n ==> ?e g s.
    EL (k+j) L = (e,g,fix_phi_inst actual_preds (EL j ps),s)) ==>
  ?G tn. own_visit_ghosts call PG G0 tn0 L k G tn /\
    if n = LENGTH ps then
      G' = phis_prov (SOME p) G ps /\
      tn' = tn with t_var := phis_taint (SOME p) tn ps
    else
      tn' with t_var := phis_taint (SOME p) tn ps =
        tn with t_var := phis_taint (SOME p) tn ps /\
      !v. ~MEM v (FLAT (MAP (\i. i.inst_outputs) ps)) ==>
        FLOOKUP G' v = FLOOKUP (phis_prov (SOME p) G ps) v /\
        FLOOKUP tn'.t_var v = FLOOKUP (phis_taint (SOME p) tn ps) v
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (TAKE n ps)))` by
    (`FLAT (MAP (\i. i.inst_outputs) ps) =
       FLAT (MAP (\i. i.inst_outputs) (TAKE n ps)) ++
       FLAT (MAP (\i. i.inst_outputs) (DROP n ps))` by
        (`TAKE n ps ++ DROP n ps = ps` by simp[] >>
         pop_assum (mp_tac o AP_TERM ``\xs:instruction list. FLAT (MAP (\i. i.inst_outputs) xs)``) >>
         simp[MAP_APPEND,FLAT_APPEND] >> metis_tac[]) >>
     qpat_x_assum `ALL_DISTINCT _` mp_tac >>
     pop_assum (fn th => pure_once_rewrite_tac[th]) >>
     simp[ALL_DISTINCT_APPEND]) >>
  `!i. MEM i (TAKE n ps) ==> MEM i ps` by metis_tac[MEM_TAKE] >>
  mp_tac (Q.INST [`ps` |-> `TAKE n ps`] scfg_own_phi_assign_prefix) >>
  impl_tac
  >- (simp[LENGTH_TAKE,EL_TAKE,EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  strip_tac >>
  qexistsl_tac [`G`,`tn`] >>
  Cases_on `n = LENGTH ps` >> gvs[] >>
  rpt strip_tac >>
  `~MEM v (FLAT (MAP (\i. i.inst_outputs) (TAKE n ps)))` by
    (fs[MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
  metis_tac[scfg_phi_ghost_off]
QED

Triviality scfg_own_phi_assign_enter_pair:
  own_visit_ghosts call PG G0 tn0 ws (SUC k+n) G' tn' /\
  n <= LENGTH ps /\ SUC l < LENGTH us /\
  EL k ws = (e',g,i,s) /\ EL l us = (e,f,i,s) /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK t /\
  (!G tn. own_visit_ghosts call PG G0 tn0 ws k G tn ==>
      own_visit_ghosts call PG G0 tn0 us l G tn) /\
  lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME fb /\
  t.vs_prev_bb = SOME p /\ ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> PHI) fb.bb_instructions /\
  EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
    (?op0. resolve_phi p i.inst_operands = SOME op0) /\
    (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
  MEM p actual_preds /\ ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
  (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
    resolve_phi p j.inst_operands <> SOME (Var x)) /\
  (!j. j < n ==> ?e g s.
    EL (SUC k+j) ws = (e,g,fix_phi_inst actual_preds (EL j ps),s)) ==>
  ?G tn. own_visit_ghosts call PG G0 tn0 us (SUC l) G tn /\
    if n = LENGTH ps then G' = G /\ tn' = tn
    else tn' with t_var := tn.t_var = tn /\
      !v. ~MEM v (FLAT (MAP (\i. i.inst_outputs) ps)) ==>
          FLOOKUP G' v = FLOOKUP G v /\
          FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v
Proof
  strip_tac >>
  mp_tac (Q.INST [`k` |-> `SUC k`,`L` |-> `ws`] scfg_own_phi_assign_partial) >>
  impl_tac >- (gvs[] >> metis_tac[]) >> strip_tac >>
  drule_all scfg_own_ghost_block_last >> strip_tac >>
  `entry_prov g t G'' = G'' /\ entry_taint_vars g t tn'' = tn''` by
    simp[entry_prov_def,entry_taint_vars_def,scfg_phis_prov_no_phi,scfg_phis_taint_no_phi] >>
  `own_visit_ghosts call PG G0 tn0 us l G'' tn''` by metis_tac[] >>
  `own_visit_ghosts call PG G0 tn0 us (SUC l)
    (entry_prov f t G'') (entry_taint_vars f t tn'')` by
    (irule (cj 3 own_visit_ghosts_rules) >> simp[] >> metis_tac[]) >>
  `entry_prov f t G'' = phis_prov (SOME p) G'' ps` by
    (simp[entry_prov_def] >>
     CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [ptrPhiUpdateTheory.phis_prov_prefix])) >> simp[]) >>
  `entry_taint_vars f t tn'' = tn'' with t_var := phis_taint (SOME p) tn'' ps` by
    (simp[entry_taint_vars_def] >>
     qpat_assum `ps = _` (fn th => simp_tac bool_ss [th]) >>
     CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [ptrPhiUpdateTheory.phis_taint_prefix])) >> simp[]) >>
  qexistsl_tac [`entry_prov f t G''`,`entry_taint_vars f t tn''`] >>
  Cases_on `n = LENGTH ps` >> gvs[]
QED

Theorem scfg_phi_assign_index_cut:
  n <= LENGTH ps /\ k = SUC h+n /\ m k = SUC (m h) /\
  (St k <=> n < LENGTH ps) /\ m k < LENGTH us /\
  EL h ws = (e',g,i,s) /\ EL (m h) us = (e,f,i,s) /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK t /\
  lookup_block t.vs_current_bb f.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb g.fn_blocks = SOME fb /\
  t.vs_prev_bb = SOME p /\ ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
  EVERY (\i. i.inst_opcode <> PHI) fb.bb_instructions /\
  EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
    (?op0. resolve_phi p i.inst_operands = SOME op0) /\
    (fix_phi_inst actual_preds i).inst_opcode = ASSIGN) ps /\
  MEM p actual_preds /\ ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
  (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
    resolve_phi p j.inst_operands <> SOME (Var x)) /\
  (!j. j < n ==> ?e g s.
    EL (SUC h+j) ws = (e,g,fix_phi_inst actual_preds (EL j ps),s)) ==>
  !call PG G0 tn0 G' tn'.
    (!G tn. own_visit_ghosts call PG G0 tn0 ws h G tn ==>
      own_visit_ghosts call PG G0 tn0 us (m h) G tn) /\
    own_visit_ghosts call PG G0 tn0 ws k G' tn' ==>
    ?G tn. own_visit_ghosts call PG G0 tn0 us (m k) G tn /\
      if St k then
        tn' with t_var := tn.t_var = tn /\
        !v. ~(?p. MEM p (fn_insts f) /\ p.inst_opcode = PHI /\ MEM v p.inst_outputs) ==>
          FLOOKUP G' v = FLOOKUP G v /\
          FLOOKUP tn'.t_var v = FLOOKUP tn.t_var v
      else G' = G /\ tn' = tn
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `h`,`l` |-> `(m:num -> num) h`] scfg_own_phi_assign_enter_pair) >>
  impl_tac >- (gvs[] >> metis_tac[]) >> strip_tac >>
  qexistsl_tac [`G`,`tn`] >> Cases_on `n = LENGTH ps` >> gvs[] >>
  rpt strip_tac >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `!j. MEM j (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) ==> MEM j (fn_insts f)` by
    (rpt strip_tac >> simp[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     qexists_tac `bb` >> simp[] >> metis_tac[MEM_TAKE]) >>
  fs[MEM_FLAT,MEM_MAP,EVERY_MEM] >> metis_tac[]
QED

Triviality scfg_fix_phi_extended_own_sim:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) /\
  fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\
  lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
  scfg_phi_fold_prefix f s0 s us ws St m ==>
  let fb = fix_phis_in_block (pred_labels f bb.bb_label) bb;
      vs = frame_visits p (trace_block p d fuel C f bb
        (u with vs_inst_idx := phi_prefix_length bb.bb_instructions));
      ts = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb
        (v with vs_inst_idx := phi_prefix_length fb.bb_instructions));
      ys = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb
        (u with vs_inst_idx := phi_prefix_length bb.bb_instructions))
  in
    eval_phis s bb.bb_instructions = OK u /\
    eval_phis s fb.bb_instructions = OK v /\
    ts = pre ++ ys /\
    MAP (\(e,g,i,t). i) pre =
      MAP (fix_phi_inst (pred_labels f bb.bb_label))
        (FILTER (\i. (fix_phi_inst (pred_labels f bb.bb_label) i).inst_opcode <> PHI)
          (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) /\
    LIST_REL (\(e',g',i',t') (e,g,i,t).
      g' = fix_all_phis f /\ g = f /\ i' = i /\ t' = t) ys vs /\
    scfg_visit_map (us ++ vs) (ws ++ ts) St' m' /\
    (!k. k < LENGTH (ws ++ ts) ==>
      St' k = (if k < LENGTH ws then St k else k - LENGTH ws < LENGTH pre) /\
      m' k = (if k < LENGTH ws then m k
              else LENGTH us + (k - LENGTH ws - LENGTH pre))) /\
    (ws ++ ts <> [] ==> m' 0 = 0 /\ ~St' 0) ==>
    scfg_own_sim f St' m' (us ++ vs) (ws ++ ts)
Proof
  disch_then (assume_tac o BETA_RULE) >> simp_tac bool_ss [LET_THM] >>
  disch_then (assume_tac o BETA_RULE) >>
  rpt (qpat_x_assum `_ /\ _` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qabbrev_tac `aps = pred_labels f bb.bb_label` >>
  qabbrev_tac `fb = fix_phis_in_block aps bb` >>
  qabbrev_tac `ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  qabbrev_tac `tail = DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  qabbrev_tac `z = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `vs = frame_visits p (trace_block p d fuel C f bb z)` >>
  qabbrev_tac `ys = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb z)` >>
  qabbrev_tac `ts = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb
    (v with vs_inst_idx := phi_prefix_length fb.bb_instructions))` >>
  `MEM bb f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `bb.bb_instructions = ps ++ tail` by simp[Abbr `ps`,Abbr `tail`,TAKE_DROP] >>
  `EVERY (\i. i.inst_opcode <> PHI) tail` by
    metis_tac[simplifyCfgFixupStaticTheory.scfg_fn_fix_phis_parts,cfgWfTheory.all_reachable_def] >>
  `!i. MEM i ps ==> ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))` by
    (rpt strip_tac >>
     `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
       (conj_tac >- metis_tac[MEM_APPEND] >>
        `EVERY (\j. j.inst_opcode = PHI) ps` by
          simp[Abbr `ps`,analysisSimProofsBaseTheory.phi_prefix_all_phi] >> fs[EVERY_MEM]) >>
     metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM]) >>
  `s <> s0 ==> ?prev. s.vs_prev_bb = SOME prev /\ MEM prev aps` by
    (strip_tac >> drule_all simplifyCfgAvailabilityTheory.scfg_bprefix_incoming_nonentry >>
     strip_tac >> qexists_tac `pb.bb_label` >> simp[Abbr `aps`,simplifyCfgPhiRepairTheory.pred_labels_edge]) >>
  `s = s0 ==> pre = []` by
    (strip_tac >> `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
       metis_tac[simplifyCfgFixupSemanticsTheory.scfg_entry_block_no_phi] >>
     `ps = []` by simp[Abbr `ps`,venomExecProofsTheory.no_phis_phi_prefix_length_zero] >>
     Cases_on `pre` >> fs[]) >>
  `pre <> [] ==> ?prev. s.vs_prev_bb = SOME prev /\ MEM prev aps /\
     ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) ps)) /\
     EVERY (\i. i.inst_opcode = PHI /\ phi_well_formed i.inst_operands /\
       (?op0. resolve_phi prev i.inst_operands = SOME op0) /\
       (fix_phi_inst aps i).inst_opcode = ASSIGN) ps /\
     (!i j x. MEM i ps /\ MEM j ps /\ MEM x i.inst_outputs ==>
       resolve_phi prev j.inst_operands <> SOME (Var x)) /\
     EVERY (\i. i.inst_opcode <> PHI) fb.bb_instructions /\
     MAP (\(e,g,i,t). i) pre = MAP (fix_phi_inst aps) ps` by
    (strip_tac >> `s <> s0` by metis_tac[] >>
     qpat_assum `s <> s0 ==> _` (drule_then strip_assume_tac) >>
     mp_tac (Q.INST [`p` |-> `prev`,`actual_preds` |-> `aps`] scfg_phi_repair_mode) >>
     impl_tac >- simp[Abbr `ps`,Abbr `aps`] >> strip_tac
     >- (qexists_tac `prev` >> simp[] >>
         `FILTER (\i. (fix_phi_inst aps i).inst_opcode = PHI) ps = [] /\
          FILTER (\i. (fix_phi_inst aps i).inst_opcode <> PHI) ps = ps` by
           (simp[FILTER_EQ_NIL,FILTER_EQ_ID] >> fs[EVERY_MEM] >> metis_tac[]) >>
         `fb.bb_instructions = MAP (fix_phi_inst aps) ps ++ tail` by
           (qunabbrev_tac `fb` >>
            mp_tac (Q.INST [`rs` |-> `[]`,`cs` |-> `ps`,`actual_preds` |-> `aps`]
              simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phis_partition_instructions) >> simp[]) >>
         fs[EVERY_MAP,EVERY_MEM,MEM_MAP] >> conj_tac >- first_assum ACCEPT_TAC >>
         rpt strip_tac >> gvs[] >> res_tac >> simp[]) >>
     `FILTER (\i. (fix_phi_inst aps i).inst_opcode <> PHI) ps = []` by
       (simp[FILTER_EQ_NIL] >> fs[EVERY_MEM]) >> Cases_on `pre` >> fs[]) >>
  `LENGTH ys = LENGTH vs` by metis_tac[LIST_REL_EL_EQN] >>
  qpat_assum `dyn_visit_sim _ St' m' _ _`
    (assume_tac o cj 1 o REWRITE_RULE [dyn_visit_sim_def]) >>
  pure_rewrite_tac[scfg_own_sim_def,LET_THM] >> BETA_TAC >> conj_tac
  >- (qx_genl_tac [`k`,`e'`,`g'`,`i'`,`s'`,`e`,`g`,`i`,`st`] >> strip_tac >>
      `k < LENGTH (ws ++ ts)` by
        (qpat_assum `ts = pre ++ ys` (fn th => pure_rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
      qpat_assum `!k. k < LENGTH (ws ++ ts) ==> (St' k = _) /\ _` (qspec_then `k` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      Cases_on `k < LENGTH ws`
      >- (`m k < LENGTH us` by fs[dyn_visit_sim_def] >>
          fs[EL_APPEND_EQN] >>
          qpat_assum `scfg_own_sim f St m us ws`
            (mp_tac o cj 1 o BETA_RULE o PURE_REWRITE_RULE [scfg_own_sim_def,LET_THM]) >>
          disch_then (qspecl_then [`k`,`e'`,`g'`,`i'`,`s'`,`e`,`g`,`i`,`st`] mp_tac) >> simp[]) >>
      `k - LENGTH ws < LENGTH (pre ++ ys) /\ vs <> []` by
        (Cases_on `ts = []` >- (fs[] >> decide_tac) >> conj_tac
         >- (qpat_assum `k < LENGTH (ws ++ (pre ++ ys))` mp_tac >>
             simp_tac (srw_ss()) [LENGTH_APPEND] >> decide_tac) >>
         `m' k < LENGTH (us ++ vs)` by
           (qpat_assum `!k. k < LENGTH (ws ++ ts) ==> m' k < _`
              (match_mp_tac o Q.SPEC `k`) >> first_assum ACCEPT_TAC) >>
         Cases_on `vs = []` >- (fs[] >> decide_tac) >> first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`k` |-> `k - LENGTH ws`,`z` |-> `z`,`aps` |-> `aps`,
        `ps` |-> `ps`,`tail` |-> `tail`,`vs` |-> `vs`,`ys` |-> `ys`,
        `pre` |-> `pre`,`fb` |-> `fb`,`p` |-> `p`,`f` |-> `f`,`bb` |-> `bb`,
        `s` |-> `s`,`u` |-> `u`,`d` |-> `d`,`fuel` |-> `fuel`,`C` |-> `C`] scfg_phi_block_fields) >>
      impl_tac >- (simp[Abbr `vs`,Abbr `z`] >> strip_tac >>
        qpat_assum `pre <> [] ==> _` (drule_then strip_assume_tac) >>
        `v = s /\ phi_prefix_length fb.bb_instructions = 0` by
          fs[venomExecProofsTheory.eval_phis_no_phis,venomExecProofsTheory.no_phis_phi_prefix_length_zero] >>
        fs[Abbr `ys`,Abbr `ts`,EVERY_MEM] >> rpt strip_tac >> res_tac >> simp[]) >>
      disch_then (qspecl_then [`k - LENGTH ws`,`e'`,`g'`,`i'`,`s'`,`e`,`g`,`i`,`st`] mp_tac) >>
      Cases_on `k - LENGTH ws < LENGTH pre` >> gvs[EL_APPEND_EQN] >> decide_tac) >>
  qpat_assum `ts = pre ++ ys` (SUBST1_TAC o SYM) >>
  mp_tac (Q.INST [`ws` |-> `ws ++ ts`,`us` |-> `us ++ vs`,`m` |-> `m'`,
    `St` |-> `St'`,`f` |-> `f`] scfg_own_ghost_index_fold) >>
  impl_tac >- (strip_tac >> `0 < LENGTH (ws ++ ts)` by decide_tac >>
    qpat_assum `!j. j < LENGTH (ws ++ ts) ==> m' j < _` (qspec_then `0` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> conj_tac >- decide_tac >>
    qpat_assum `ws ++ ts <> [] ==> _` match_mp_tac >>
    pure_rewrite_tac[GSYM LENGTH_NIL] >> first_assum ACCEPT_TAC) >>
  impl_tac
  >- (qx_gen_tac `k` >> strip_tac >>
      Cases_on `k < LENGTH ws`
      >- (qexists_tac `0` >> `0 < LENGTH (ws ++ ts)` by
            (pure_rewrite_tac[LENGTH_APPEND] >> decide_tac) >>
          `~St' 0` by
            (qpat_assum `ws ++ ts <> [] ==> _` mp_tac >>
             pure_rewrite_tac[GSYM LENGTH_NIL] >> decide_tac) >>
          `St' k = St k /\ m' k = m k /\ m k < LENGTH us` by
            (qpat_assum `!j. j < LENGTH (ws ++ ts) ==> (St' j = _) /\ _` (qspec_then `k` mp_tac) >>
             impl_tac >- first_assum ACCEPT_TAC >>
             simp_tac (srw_ss()) [ASSUME ``k < LENGTH (ws:list_visit list)``] >>
             qpat_assum `dyn_visit_sim _ St m us ws`
               (mp_tac o Q.SPEC `k` o cj 1 o REWRITE_RULE [dyn_visit_sim_def]) >>
             simp_tac (srw_ss()) [ASSUME ``k < LENGTH (ws:list_visit list)``]) >>
          conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
          qpat_assum `scfg_own_sim f St m us ws`
            (mp_tac o cj 2 o BETA_RULE o PURE_REWRITE_RULE [scfg_own_sim_def,LET_THM]) >>
          map_every (fn q => qpat_assum q (fn th => pure_rewrite_tac[th]))
            [`m' k = m k`,`St' k = St k`] >>
          qpat_assum `k < LENGTH ws` (fn bound =>
            pure_rewrite_tac[SIMP_RULE bool_ss [bound] (Q.SPEC `k`
              (Q.INST [`xs` |-> `ws`,`ys` |-> `ts`] scfg_own_ghost_append_prefix))]) >>
          qpat_assum `m k < LENGTH us` (fn bound =>
            pure_rewrite_tac[SIMP_RULE bool_ss [bound] (Q.SPEC `(m:num -> num) k`
              (Q.INST [`xs` |-> `us`,`ys` |-> `vs`] scfg_own_ghost_append_prefix))]) >>
          CONV_TAC (DEPTH_CONV BETA_CONV) >>
          disch_then (fn old =>
            qx_genl_tac [`call`,`PG`,`G0`,`tn0`,`G'`,`tn'`] >> strip_tac >>
            qspecl_then [`call`,`PG`,`G0`,`tn0`,`k`,`G'`,`tn'`] mp_tac old) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
      `!j. j < LENGTH (ws ++ ts) /\ LENGTH ws <= j ==>
          (St' j <=> j - LENGTH ws < LENGTH pre) /\
          m' j = LENGTH us + (j - LENGTH ws - LENGTH pre)` by simp[] >>
      Cases_on `LENGTH ws + LENGTH pre < k`
      >- (qabbrev_tac `h = k - 1` >>
          `h < k /\ k = SUC h /\ ~St' h /\ ~St' k /\ m' k = SUC (m' h)` by
            (qpat_assum `!j. j < LENGTH (ws ++ ts) /\ LENGTH ws <= j ==> _`
               (fn th => mp_tac (Q.SPEC `h` th) >> mp_tac (Q.SPEC `k` th)) >>
             qunabbrev_tac `h` >>
             impl_tac >- decide_tac >> strip_tac >> impl_tac >- decide_tac >> strip_tac >>
             rpt conj_tac >> TRY decide_tac >> CCONTR_TAC >> fs[] >> decide_tac) >>
          qpat_assum `!j. j < LENGTH (ws ++ ts) ==> m' j < _`
            (assume_tac o C MATCH_MP (ASSUME ``k < LENGTH (ws ++ ts:list_visit list)``) o Q.SPEC `k`) >>
          qexists_tac `h` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
          qabbrev_tac `j = h - LENGTH ws - LENGTH pre` >>
          `SUC j < LENGTH ys` by
            (qunabbrev_tac `j` >> qpat_assum `k < LENGTH (ws ++ ts)` mp_tac >>
             qpat_assum `ts = pre ++ ys` (fn th => pure_rewrite_tac[th,LENGTH_APPEND]) >> decide_tac) >>
          `m' h = LENGTH us + j` by
            (qpat_assum `!l. l < LENGTH (ws ++ ts) /\ LENGTH ws <= l ==> _`
               (qspec_then `h` mp_tac) >> impl_tac >- decide_tac >> simp[Abbr `j`]) >>
          `?e i t. EL j vs = (e,f,i,t) /\ ~is_terminator i.inst_opcode` by
            (qspecl_then [`j`,`z`] mp_tac
               (Q.INST [`X` |-> `C`,`b` |-> `bb`] scfg_frame_trace_block_coordinate) >>
             qspecl_then [`j`,`z`] mp_tac scfg_trace_block_own_nonlast >>
             qpat_assum `Abbrev (vs = _)` (fn th =>
               pure_rewrite_tac[SYM (PURE_REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
             impl_tac >- decide_tac >> strip_tac >> impl_tac >- decide_tac >>
             disch_then (qx_choosel_then [`inst`,`state`] strip_assume_tac) >>
             qexistsl_tac [`(p,d,inst.inst_id)`,`inst`,`state`] >> fs[]) >>
          `?e'. EL j ys = (e',fix_all_phis f,i,t)` by
            (qpat_assum `LIST_REL _ ys vs` (mp_tac o Q.SPEC `j` o cj 2 o
               REWRITE_RULE [LIST_REL_EL_EQN]) >>
             impl_tac >- decide_tac >> Cases_on `EL j ys` >>
             rename1 `EL j ys = visit` >> PairCases_on `visit` >> fs[]) >>
          `EL h (ws ++ ts) = (e',fix_all_phis f,i,t) /\ EL (m' h) (us ++ vs) = (e,f,i,t)` by
            (simp[EL_APPEND_EQN] >> qpat_assum `ts = pre ++ ys` SUBST1_TAC >>
             simp[EL_APPEND_EQN,Abbr `j`,GSYM arithmeticTheory.NOT_LE] >> rpt IF_CASES_TAC >> fs[] >> decide_tac) >>
          rpt gen_tac >> strip_tac >>
          qpat_assum `~St' k` (fn th => pure_rewrite_tac[th,COND_CLAUSES]) >>
          qexistsl_tac [`G'`,`tn'`] >> conj_tac >| [ALL_TAC, REWRITE_TAC []] >>
          mp_tac (Q.INST [`ws` |-> `ws ++ ts`,`us` |-> `us ++ vs`,`m` |-> `m'`,
            `St` |-> `St'`,`g` |-> `fix_all_phis f`,`s` |-> `t`] scfg_own_ghost_step_cut) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> res_tac) >>
          disch_then (qspecl_then [`call`,`PG`,`G0`,`tn0`,`G'`,`tn'`] mp_tac) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then ACCEPT_TAC) >>
      `ws <> []` by
        (strip_tac >> `s = s0` by metis_tac[] >>
         `pre = []` by metis_tac[] >>
         qpat_assum `~(LENGTH ws + LENGTH pre < k)` mp_tac >>
         map_every (fn q => qpat_assum q (fn th => pure_rewrite_tac [th]))
           [`ws = []`,`pre = []`] >> pure_rewrite_tac[LENGTH,arithmeticTheory.ADD] >>
         decide_tac) >>
      qpat_x_assum `(us = [] /\ ws = [] /\ _) \/ _`
        (DISJ_CASES_THEN2 (fn empty => qpat_assum `ws <> []` (fn nonempty =>
           CONTR_TAC (MATCH_MP nonempty (cj 2 empty)))) strip_assume_tac) >>
      rename1 `LAST us = (e,f,i,t)` >> rename1 `LAST ws = (e',fix_all_phis f,i,t)` >>
      qabbrev_tac `h = LENGTH ws - 1` >>
      `0 < LENGTH ws /\ 0 < LENGTH us` by
        metis_tac[LENGTH_NIL,arithmeticTheory.NOT_ZERO_LT_ZERO] >>
      `h < LENGTH ws /\ h < k /\ h < LENGTH (ws ++ ts)` by
        (qunabbrev_tac `h` >> simp[LENGTH_APPEND] >> decide_tac) >>
      qpat_assum `!j. j < LENGTH (ws ++ ts) ==> (St' j = _) /\ _`
        (qspec_then `h` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (fn maps => qpat_assum `h < LENGTH ws`
        (fn th => strip_assume_tac (PURE_REWRITE_RULE [th,COND_CLAUSES] maps))) >>
      qpat_assum `!j. j < LENGTH (ws ++ ts) /\ LENGTH ws <= j ==> _`
        (qspec_then `k` mp_tac) >> impl_tac >- decide_tac >> strip_tac >>
      `~St' h /\ m' h = LENGTH us - 1 /\ m' k = SUC (m' h)` by
        (qunabbrev_tac `h` >> rpt conj_tac >- metis_tac[] >- metis_tac[] >> decide_tac) >>
      qpat_assum `!j. j < LENGTH (ws ++ ts) ==> m' j < _`
        (assume_tac o C MATCH_MP (ASSUME ``k < LENGTH (ws ++ ts:list_visit list)``) o Q.SPEC `k`) >>
      qexists_tac `h` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      `EL h (ws ++ ts) = (e',fix_all_phis f,i,t) /\ EL (m' h) (us ++ vs) = (e,f,i,t)` by
        (`m' h < LENGTH us` by decide_tac >>
         asm_simp_tac bool_ss [EL_APPEND_EQN] >> conj_tac
         >- (qunabbrev_tac `h` >> qpat_assum `ws <> []` (fn th =>
               pure_rewrite_tac[GSYM arithmeticTheory.PRE_SUB1, GSYM (MATCH_MP LAST_EL th)]) >>
             first_assum ACCEPT_TAC) >>
         qpat_assum `m' h = LENGTH us - 1` SUBST1_TAC >>
         qpat_assum `us <> []` (fn th =>
           pure_rewrite_tac[GSYM arithmeticTheory.PRE_SUB1, GSYM (MATCH_MP LAST_EL th)]) >>
         first_assum ACCEPT_TAC) >>
      `s <> s0` by
        (`s.vs_prev_bb = SOME t.vs_current_bb` by
           (match_mp_tac venomExecProofsTheory.step_inst_base_term_prev_bb >>
            qexists_tac `i` >> conj_tac >> first_assum ACCEPT_TAC) >>
         qpat_assum `fn_entry_state f s0` (assume_tac o cj 3 o REWRITE_RULE [fn_entry_state_def]) >>
         disch_then SUBST_ALL_TAC >> qpat_x_assum `s0.vs_prev_bb = SOME _` mp_tac >> simp[]) >>
      `lookup_block s.vs_current_bb (fix_all_phis f).fn_blocks = SOME fb` by
        simp[Abbr `aps`,Abbr `fb`,simplifyCfgFixupSemanticsTheory.scfg_fix_all_phis_lookup] >>
      `k = SUC h + (k - LENGTH ws) /\
       (St' k <=> k - LENGTH ws < LENGTH pre) /\ k - LENGTH ws <= LENGTH pre` by
        (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[Abbr `h`] >> decide_tac) >>
      Cases_on `pre = []`
      >- (qpat_assum `s <> s0 ==> _` (drule_then strip_assume_tac) >>
          qabbrev_tac `cs = FILTER (\i. (fix_phi_inst aps i).inst_opcode <> PHI) ps` >>
          `cs = []` by
            (qpat_x_assum `MAP _ pre = _` mp_tac >>
             qpat_assum `Abbrev (cs = _)` (fn th =>
               pure_rewrite_tac[SYM (PURE_REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
             Cases_on `cs` >> simp[]) >>
          `k = SUC h + LENGTH cs /\ ~St' k` by fs[] >>
          `SUC (m' h) < LENGTH (us ++ vs)` by
            (qpat_assum `m' k = SUC (m' h)` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
          rpt gen_tac >> strip_tac >> qpat_assum `~St' k` (fn th => pure_rewrite_tac[th,COND_CLAUSES]) >>
          qexistsl_tac [`G'`,`tn'`] >> conj_tac >| [ALL_TAC, REWRITE_TAC []] >>
          qpat_assum `m' k = SUC (m' h)` SUBST1_TAC >>
          mp_tac (Q.INST [`ws` |-> `ws ++ ts`,`us` |-> `us ++ vs`,`k` |-> `h`,
            `l` |-> `(m':num -> num) h`,`g` |-> `fix_all_phis f`,`s` |-> `t`,`t` |-> `s`,
            `actual_preds` |-> `aps`,`p` |-> `prev`] scfg_own_phi_repair_entry) >>
          impl_tac >-
            (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
             >- (qpat_assum `k = SUC h + LENGTH cs` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC)
             >- simp[Abbr `fb`] >- simp[Abbr `aps`] >- simp[Abbr `ps`]
             >- simp[Abbr `cs`] >> qpat_assum `cs = []` (fn th => simp[th])) >>
          disch_then ACCEPT_TAC) >>
      qpat_assum `pre <> [] ==> _` (drule_then strip_assume_tac) >>
      qpat_assum `MAP _ pre = MAP _ ps`
        (assume_tac o REWRITE_RULE [LENGTH_MAP] o Q.AP_TERM `LENGTH : instruction list -> num`) >>
      `!j. j < k - LENGTH ws ==> ?e g u.
        EL (SUC h+j) (ws ++ ts) = (e,g,fix_phi_inst aps (EL j ps),u)` by
        (rpt strip_tac >> `j < LENGTH pre /\ SUC h + j = LENGTH ws + j` by
           (fs[Abbr `h`] >> decide_tac) >>
         qpat_assum `MAP _ pre = MAP _ ps`
           (mp_tac o Q.AP_TERM `EL j : instruction list -> instruction`) >>
         Cases_on `EL j pre` >> rename1 `EL j pre = visit` >> PairCases_on `visit` >>
         simp[EL_MAP, EL_APPEND_EQN, ASSUME ``ts = pre ++ ys:list_visit list``] >>
         strip_tac >> metis_tac[]) >>
      mp_tac (Q.INST [`ws` |-> `ws ++ ts`,`us` |-> `us ++ vs`,`m` |-> `m'`,
        `St` |-> `St'`,`g` |-> `fix_all_phis f`,`s` |-> `t`,`t` |-> `s`,
        `p` |-> `prev`,`n` |-> `k - LENGTH ws`,`actual_preds` |-> `aps`] scfg_phi_assign_index_cut) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        fs[Abbr `ps`] >> decide_tac) >>
      disch_then (fn cut =>
        qx_genl_tac [`call`,`PG`,`G0`,`tn0`,`G'`,`tn'`] >> strip_tac >>
        qspecl_then [`call`,`PG`,`G0`,`tn0`,`G'`,`tn'`] mp_tac cut) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  disch_then (fn fold =>
    qx_genl_tac [`call`,`PG`,`G0`,`tn0`,`k`,`G'`,`tn'`] >> strip_tac >>
    qspecl_then [`k`,`call`,`PG`,`G0`,`tn0`,`G'`,`tn'`] mp_tac fold) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => CONV_TAC (DEPTH_CONV BETA_CONV) >> ACCEPT_TAC th)
QED

Theorem scfg_fix_phi_block_extension:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) /\
  fn_entry_state f s0 ==>
  (!s bb fuel d us ws St m.
     scfg_bprefix C f s0 s /\ lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
     scfg_phi_fold_prefix f s0 s us ws St m ==>
    ?u v St' m'.
      eval_phis s bb.bb_instructions = OK u /\
      eval_phis s (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions = OK v /\
      run_block fuel C (fix_phis_in_block (pred_labels f bb.bb_label) bb) s = run_block fuel C bb s /\
      scfg_pair_map f
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) St' m' /\
      (!z. run_block fuel C bb s = OK z ==> scfg_phi_fold_prefix f s0 z
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) St' m'))
Proof
  strip_tac >> qx_genl_tac [`s`,`bb`,`fuel`,`d`,`us`,`ws`,`St`,`m`] >>
  disch_then (map_every assume_tac o CONJUNCTS o CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  qabbrev_tac `fb = fix_phis_in_block (pred_labels f bb.bb_label) bb` >>
  mp_tac (Q.INST [`fb` |-> `fb`] scfg_rooted_fix_phi_trace) >>
  impl_tac >- simp[Abbr `fb`] >> disch_then (qx_choosel_then [`u`,`v`,`pre`] strip_assume_tac) >>
  mp_tac scfg_fix_phi_block_visit_map >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`u0`,`v0`,`cnt`] strip_assume_tac) >>
  `u0 = u /\ v0 = v` by fs[Abbr `fb`] >> pop_assum (map_every SUBST_ALL_TAC o CONJUNCTS) >>
  qabbrev_tac `x = u with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `vs = frame_visits p (trace_block p d fuel C f bb x)` >>
  qabbrev_tac `ys = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb x)` >>
  qabbrev_tac `ts = frame_visits p (trace_block p d fuel C (fix_all_phis f) fb
    (v with vs_inst_idx := phi_prefix_length fb.bb_instructions))` >>
  qabbrev_tac `ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  qabbrev_tac `tail = DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  `bb.bb_instructions = ps ++ tail /\ EVERY (\i. i.inst_opcode <> PHI) tail` by
    (simp[Abbr `ps`,Abbr `tail`,TAKE_DROP] >>
     metis_tac[simplifyCfgFixupStaticTheory.scfg_fn_fix_phis_parts,cfgWfTheory.all_reachable_def,lookup_block_member_label]) >>
  `LIST_REL (\(e',g',i',t') (e,g,i,t). g' = fix_all_phis f /\ g = f /\ i' = i /\ t' = t) ys vs` by
    (qspecl_then [`LENGTH bb.bb_instructions - x.vs_inst_idx`,`x`] mp_tac scfg_fix_phi_tail_eq >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
       simp_tac (srw_ss()) [Abbr `ps`,Abbr `x`,venomExecProofsTheory.phi_prefix_length_le]) >>
     simp[Abbr `ys`,Abbr `vs`,Abbr `fb`]) >>
  `ts = pre ++ ys /\ LENGTH ys = LENGTH vs /\ LENGTH ts = cnt + LENGTH vs /\ vs <> [] /\
   scfg_visit_map vs ts (\j. j < cnt) (\j. j - cnt)` by
    (simp[Abbr `ts`,Abbr `ys`,Abbr `vs`,Abbr `x`,Abbr `fb`] >>
     metis_tac[LIST_REL_LENGTH]) >>
  `LENGTH pre = cnt` by (qpat_x_assum `LENGTH ts = _` mp_tac >> asm_rewrite_tac[LENGTH_APPEND] >> decide_tac) >>
  qabbrev_tac `St' = \j. if j < LENGTH ws then St j else j - LENGTH ws < cnt` >>
  qabbrev_tac `m' = \j. if j < LENGTH ws then m j else LENGTH us + (j - LENGTH ws - cnt)` >>
  `scfg_visit_map (us ++ vs) (ws ++ ts) St' m'` by
    (qpat_assum `(us = [] /\ ws = [] /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac)
     >- (simp_tac bool_ss [Abbr `St'`,Abbr `m'`,APPEND,LENGTH,prim_recTheory.NOT_LESS_0,
           arithmeticTheory.ADD_CLAUSES,arithmeticTheory.SUB_0,ASSUME ``us:list_visit list = []``,
           ASSUME ``ws:list_visit list = []``] >> rpt conj_tac >> first_assum (ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV))) >>
     `SUC (m (LENGTH ws - 1)) = LENGTH us` by (`LENGTH us <> 0` by metis_tac[LENGTH_NIL] >> decide_tac) >>
     mp_tac (BETA_RULE (Q.INST [`xs` |-> `ws`,`ys` |-> `ts`,`St1` |-> `St`,
       `St2` |-> `\j. j < cnt`,`n` |-> `\j. j - cnt`] scfg_visit_map_append)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV)) >> NO_TAC) >>
       qpat_assum `SUC (m (LENGTH ws - 1)) = LENGTH us` (fn th => REWRITE_TAC[th,DROP_LENGTH_NIL,EVERY_DEF])) >>
     disch_then (fn th => map_every qunabbrev_tac [`St'`,`m'`] >>
       CONV_TAC (DEPTH_CONV BETA_CONV) >> ACCEPT_TAC (CONV_RULE (DEPTH_CONV BETA_CONV) th))) >>
  `ws ++ ts <> [] ==> m' 0 = 0 /\ ~St' 0` by
    (Cases_on `ws = []`
     >- (`s = s0 /\ us = []` by metis_tac[] >>
         `phi_prefix_length bb.bb_instructions = 0` by
           metis_tac[simplifyCfgFixupSemanticsTheory.scfg_entry_block_no_phi,venomExecProofsTheory.no_phis_phi_prefix_length_zero] >>
         `pre = []` by (qunabbrev_tac `ps` >> qpat_x_assum `MAP _ pre = _` mp_tac >>
           qpat_assum `phi_prefix_length bb.bb_instructions = 0` (fn th => REWRITE_TAC[th]) >> Cases_on `pre` >> simp[]) >>
         fs[Abbr `St'`,Abbr `m'`]) >>
     `0 < LENGTH ws` by metis_tac[LENGTH_NIL,arithmeticTheory.NOT_ZERO_LT_ZERO] >> fs[Abbr `St'`,Abbr `m'`]) >>
  `scfg_own_sim f St' m' (us ++ vs) (ws ++ ts)` by
    (map_every qunabbrev_tac [`ts`,`ys`,`vs`,`x`,`ps`,`fb`] >>
     mp_tac (BETA_RULE (PURE_REWRITE_RULE [LET_THM] scfg_fix_phi_extended_own_sim)) >>
     impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE) >> NO_TAC) >>
       qpat_assum `LENGTH pre = cnt` (fn th => simp_tac bool_ss [th,Abbr `St'`,Abbr `m'`])) >> disch_then ACCEPT_TAC) >>
  `!z. run_block fuel C bb s = OK z ==>
      scfg_phi_fold_prefix f s0 z (us ++ vs) (ws ++ ts) St' m'` by
    (qx_gen_tac `z` >> strip_tac >>
     `exec_block fuel C bb x = OK z` by
       (qpat_x_assum `run_block fuel C bb s = OK z` mp_tac >>
        qpat_assum `eval_phis s bb.bb_instructions = OK u` (fn th =>
          simp[run_block_def,th,Abbr `x`])) >>
     mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - x.vs_inst_idx`,`x`]
       (Q.INST [`t` |-> `z`] scfg_phi_block_last_step)) >>
     impl_tac >- simp[] >>
     qpat_assum `Abbrev (vs = _)` (fn th =>
       rewrite_tac [GSYM (PURE_REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     disch_then (qx_choosel_then [`i`,`t`] strip_assume_tac) >>
     `?e'. LAST ys = (e',fix_all_phis f,i,t)` by
       (qpat_x_assum `LIST_REL _ ys vs` mp_tac >>
        qpat_assum `vs <> []` (fn th => once_rewrite_tac [GSYM (MATCH_MP SNOC_LAST_FRONT th)]) >>
        qpat_assum `LAST vs = _` (fn th => simp[LIST_REL_SNOC,th]) >>
        rpt strip_tac >> rename1 `ys = SNOC h rest` >> PairCases_on `h` >> fs[] >>
        metis_tac[]) >>
     `ys <> [] /\ ts <> []` by
       (strip_tac >> fs[] >> metis_tac[LENGTH_NIL]) >>
     `~St' (LENGTH (ws ++ ts) - 1) /\ m' (LENGTH (ws ++ ts) - 1) = LENGTH (us ++ vs) - 1` by
       (qpat_assum `LENGTH ts = _` (fn th =>
          simp_tac bool_ss [Abbr `St'`,Abbr `m'`,LENGTH_APPEND,th]) >>
        `0 < LENGTH vs` by metis_tac[NOT_NIL_EQ_LENGTH_NOT_0] >> decide_tac) >>
     BETA_TAC >> rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE) >> NO_TAC) >>
     DISJ2_TAC >> qpat_assum `vs <> []` (fn hs => qpat_assum `ts <> []` (fn ht =>
       simp_tac bool_ss [APPEND_eq_NIL,hs,ht,rich_listTheory.LAST_APPEND_NOT_NIL])) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qexistsl_tac [`(p,d,i.inst_id)`,`e'`,`i`,`t`] >>
     qpat_assum `ts = pre ++ ys` (fn th => qpat_assum `ys <> []` (fn hy =>
       simp_tac bool_ss [th,hy,rich_listTheory.LAST_APPEND_NOT_NIL])) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`u`,`v`,`St'`,`m'`] >> map_every qunabbrev_tac [`vs`,`ts`,`x`,`fb`] >>
  BETA_TAC >> rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE) >> NO_TAC)
QED

(* ===== Pair forms of the texts the three steps feed ===== *)

(* Widens the landed scfg_fix_phi_visit_relation by scfg_own_sim and the PHI
   clause, under the landed text's own antecedent, which is also that of
   scfg_fix_phi_block_extension. *)
Theorem scfg_fix_phi_visit_relation_pair:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  all_reachable f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) ==>
  scfg_visit_relation_pair f (fix_all_phis f)
Proof
  strip_tac >> simp[scfg_visit_relation_pair_def,simplifyCfgStructTheory.fix_all_phis_entry] >>
  conj_tac >- (
    rpt strip_tac >> drule simplifyCfgFixupShapeTheory.scfg_fix_all_phis_inst_mem >>
    strip_tac >> gvs[] >> first_assum (irule_at Any) >>
    `PHI <> NOP` by simp[] >> metis_tac[simplifyCfgFixupClosureTheory.scfg_fix_phi_retained_opcode,
              simplifyCfgPhiBlockSemanticsTheory.scfg_fix_phi_outputs]) >>
  rpt strip_tac >> qexists_tac `n` >>
  mp_tac (BETA_RULE (Q.INST [`p` |-> `[]`,`s0` |-> `s`,`C` |-> `C`,
    `Q` |-> `scfg_own_sim f`, `E` |-> `\z St m us ws. scfg_phi_fold_prefix f s z us ws St m`]
    scfg_fix_phi_visit_fold_pair)) >>
  impl_tac >- (
    simp[] >> map_every qx_gen_tac [`z`,`bb`,`fuel`,`d`,`us`,`ws`,`St`,`m`] >> disch_tac >>
    mp_tac (Q.INST [`p` |-> `[]`,`s0` |-> `s`,`C` |-> `C`] scfg_fix_phi_block_extension) >>
    impl_tac >- simp[] >>
    disch_then (qspecl_then [`z`,`bb`,`fuel`,`d`,`us`,`ws`,`St`,`m`] mp_tac) >>
    impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
    simp[GSYM CONJ_ASSOC] >> strip_tac >> qexistsl_tac [`u`,`v`,`St'`,`m'`] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt gen_tac >> disch_tac >> res_tac >> fs[]) >>
  disch_then (qspecl_then [`n`,`0`,`s`,`[]`,`[]`,`K F`,`I`] mp_tac) >>
  impl_tac >- simp[simplifyCfgFragmentsTheory.scfg_bprefix_rules,dyn_visit_sim_def,
                   scfg_own_sim_def,Once own_visit_ghosts_cases] >>
  fs[dftGasFromListTraceDefsTheory.trace_function_def,fn_entry_state_def,
     simplifyCfgStructTheory.fix_all_phis_entry] >>
  `s with <|vs_current_bb := s.vs_current_bb; vs_inst_idx := 0 |> = s` by
    fs[venomStateTheory.venom_state_component_equality] >>
  simp[CONJ_ASSOC]
QED

Theorem scfg_visit_relation_pair_trans:
  scfg_visit_relation_pair f g /\ scfg_visit_relation_pair g h ==>
  scfg_visit_relation_pair f h
Proof
  simp[scfg_visit_relation_pair_def] >> strip_tac >>
  conj_tac >- metis_tac[] >>
  qx_genl_tac [`C`,`s`,`fuel`] >> strip_tac >>
  `fn_entry_state g s` by fs[fn_entry_state_def] >>
  qpat_x_assum `!C s n. fn_entry_state g s ==> _`
    (qspecl_then [`C`,`s`,`fuel`] mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!C s n. fn_entry_state f s ==> _`
    (qspecl_then [`C`,`s`,`k`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `dyn_visit_sim $= St1 m1 (frame_visits [] (trace_function k1 C f s))
    (frame_visits [] (trace_function k C g s))` >>
  drule_all dyn_visit_sim_eq_compose >> strip_tac >>
  qexistsl_tac [`k1`,`\j. St j \/ St1 (m j)`,`\j. m1 (m j)`] >>
  fs[] >> conj_tac
  >- metis_tac[] >>
  mp_tac (Q.INST [`us` |-> `frame_visits [] (trace_function k1 C f s)`,
    `vs` |-> `frame_visits [] (trace_function k C g s)`,
    `ws` |-> `frame_visits [] (trace_function fuel C h s)`,
    `St1` |-> `St1`,`St2` |-> `St`,`m` |-> `m1`,`n` |-> `m`]
    scfg_own_sim_trans) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    qpat_assum `dyn_visit_sim _ St m _ _`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [dyn_visit_sim_def])) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem scfg_visit_relation_pair_refl:
  scfg_visit_relation_pair f f
Proof
  simp[scfg_visit_relation_pair_def] >> conj_tac
  >- metis_tac[] >>
  rpt strip_tac >> qexistsl_tac [`n`,`K F`,`I`] >>
  mp_tac (Q.INST [`vs` |-> `frame_visits [] (trace_function n C f s)`]
    scfg_visit_map_refl) >>
  simp[scfg_own_sim_refl]
QED

Theorem scfg_restriction_visit_relation_pair:
  wf_function f /\ fn_inst_wf f ==>
  scfg_visit_relation_pair f (remove_unreachable_blocks f)
Proof
  strip_tac >> simp[scfg_visit_relation_pair_def,
    simplifyCfgStructTheory.remove_unreachable_blocks_entry] >>
  conj_tac >- metis_tac[scfg_restrict_phi_inventory] >>
  rpt strip_tac >> qexistsl_tac [`n`,`K F`,`I`] >>
  simp[scfg_restriction_dyn_visit_sim,scfg_restriction_own_sim] >>
  simp[dftGasFromListTraceDefsTheory.trace_function_def,
    simplifyCfgStructTheory.remove_unreachable_blocks_entry] >>
  Cases_on `fn_entry_label f` >> simp[o2DynRootsDefsTheory.frame_visits_def] >>
  rewrite_tac[GSYM o2DynRootsDefsTheory.frame_visits_def] >>
  rename1 `fn_entry_label f = SOME label` >>
  qabbrev_tac `t = s with <|vs_current_bb := label; vs_inst_idx := 0|>` >>
  `fn_reachable f t.vs_current_bb` by
    (simp[Abbr `t`,fn_reachable_def] >> metis_tac[relationTheory.RTC_REFL]) >>
  mp_tac (Q.INST [`p` |-> `[]`,`X` |-> `C`] scfg_restriction_visits_full) >>
  disch_then (qspecl_then [`n`,`t`,`0`] mp_tac) >>
  simp[LIST_REL_EL_EQN] >> metis_tac[]
QED

Theorem scfg_bypass_image_inst_agree:
  i.inst_opcode <> PHI /\
  (l = A /\ is_terminator i.inst_opcode ==> MEM i.inst_opcode [JMP; JNZ; DJMP]) ==>
  scfg_inst_agree i (scfg_bypass_image A B target l i)
Proof
  strip_tac >> simp[scfg_inst_agree_def,simplifyCfgBypassClosureTheory.scfg_bypass_image_fields] >>
  Cases_on `l = A /\ is_terminator i.inst_opcode`
  >- (fs[] >>
      metis_tac[simplifyCfgBypassShapeTheory.scfg_bypass_image_opcode,
        simplifyCfgBypassShapeTheory.scfg_bypass_image_var, MEM]) >>
  gvs[simplifyCfgBypassClosureTheory.scfg_bypass_image_def,
    simplifyCfgBypassClosureTheory.scfg_bypass_term_def,update_phi_bypass_def]
QED

(* scfg_bypass_visit_step with scfg_own_sim, in the same two arms. *)
Theorem scfg_bypass_visit_step_pair:
  scfg_visit_normal f /\ wf_function g /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (LAST a.bb_instructions).inst_opcode <> DJMP /\ (LAST b.bb_instructions).inst_opcode <> DJMP /\
  lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
  phi_values_agree a.bb_label b.bb_label dest.bb_instructions /\
  fn_entry_state f s0 /\ scfg_bprefix C f s0 s /\ ~s.vs_halted /\ s.vs_inst_idx = 0 /\
  scfg_bypass_aligned a b s t /\ 2 * SUC n <= k ==>
  ?us xs vs St m.
    frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
    scfg_visit_map us xs St m /\
    ((frame_visits p (trace_blocks p d' (SUC n) C g t) = xs /\
      scfg_own_sim f St m (us ++ vs) xs) \/
     ?k' ds u v. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
       u.vs_inst_idx = 0 /\ scfg_bypass_aligned a b u v /\
       vs = frame_visits p (trace_blocks p ds k' C f u) /\
       frame_visits p (trace_blocks p d' (SUC n) C g t) =
         xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
       xs <> [] /\ ~St (LENGTH xs - 1) /\
       EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
         (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
         (DROP (SUC (m (LENGTH xs - 1))) us) /\
       !ys St2 m2.
         ys = frame_visits p (trace_blocks p (SUC d') n C g v) /\
         scfg_visit_map vs ys St2 m2 /\ scfg_own_sim f St2 m2 vs ys ==>
         scfg_own_sim f
           (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
           (\j. if j < LENGTH xs then m j
                else LENGTH us + m2 (j - LENGTH xs))
           (us ++ vs) (xs ++ ys))
Proof
  strip_tac >> Cases_on `k` >> fs[] >> Cases_on `n'` >> fs[] >>
  rename1 `2 * SUC n <= SUC (SUC q)` >>
  `n <= SUC q /\ 2*n <= q` by decide_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[simplifyCfgReachusesTheory.scfg_reachuses_inv_def,
       simplifyCfgPhiRepairTheory.simplify_cfg_fn_ok_phi_safe] >>
  `a.bb_label <> b.bb_label /\ LENGTH (bb_succs b) = 1` by
    metis_tac[simplifyCfgDataflowTheory.can_bypass_jump_labels_distinct,
      can_bypass_jump_def,cfgTransformTheory.num_succs_def] >>
  `bb_succs b = [HD (bb_succs b)] /\ b.bb_instructions = [LAST b.bb_instructions]` by
    (fs[can_bypass_jump_def] >> Cases_on `bb_succs b` >>
     Cases_on `b.bb_instructions` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `no_phis b /\ (LAST b.bb_instructions).inst_opcode = JMP /\
    !w. step_inst_base (LAST b.bb_instructions) w = OK (jump_to (HD (bb_succs b)) w)` by
    (mp_tac (Q.INST [`bb` |-> `b`,`l` |-> `HD (bb_succs b)`,`d` |-> `b.bb_label`]
      o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     conj_tac >- (qpat_assum `b.bb_instructions = [_]` (fn th =>
       PURE_REWRITE_TAC [no_phis_def] >> PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
     simp[] >> gen_tac >>
     mp_tac (Q.INST [`bb` |-> `b`,`l` |-> `HD (bb_succs b)`,`d` |-> `b.bb_label`,
         `s` |-> `w`] o2ScfgDjumpTransferTheory.scfg_single_successor_transfer_o2) >>
     simp[step_inst_non_invoke]) >>
  `!w G tn. w.vs_current_bb = b.bb_label ==>
     entry_prov f w G = G /\ entry_taint_vars f w tn = tn` by
    (rpt strip_tac >> gvs[entry_prov_def,entry_taint_vars_def,no_phis_def,
      scfg_phis_prov_no_phi,scfg_phis_taint_no_phi]) >>
  `!u v G tn. scfg_bprefix C f s0 u /\ scfg_bypass_aligned a b u v ==>
     entry_prov f u G = entry_prov g v G /\ entry_taint_vars f u tn = entry_taint_vars g v tn` by
    (rpt gen_tac >> strip_tac >> fs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,simplifyCfgControlTheory.scfg_ctrl_def] >>
     `lookup_block u.vs_current_bb g.fn_blocks =
      OPTION_MAP (scfg_bypass_block a b) (lookup_block u.vs_current_bb f.fn_blocks)` by
       (mp_tac (Q.INST [`l` |-> `u.vs_current_bb`]
          o2ScfgDjumpBypassEntryTheory.scfg_djmp_bypass_lookup) >> simp[]) >>
     Cases_on `lookup_block u.vs_current_bb f.fn_blocks` >>
     simp[entry_prov_def,entry_taint_vars_def] >>
     rename1 `lookup_block u.vs_current_bb f.fn_blocks = SOME bu` >>
     `MEM bu f.fn_blocks /\ bu.bb_label = u.vs_current_bb` by
       metis_tac[lookup_block_member_label] >>
     qabbrev_tac `prev = OPTION_MAP (\l. if l = b.bb_label then a.bb_label else l) u.vs_prev_bb` >>
     `phis_prov u.vs_prev_bb G bu.bb_instructions =
        phis_prov prev G (scfg_bypass_block a b bu).bb_instructions /\
      phis_taint u.vs_prev_bb tn bu.bb_instructions =
        phis_taint prev tn (scfg_bypass_block a b bu).bb_instructions` suffices_by
       simp[entry_prov_def,entry_taint_vars_def,Abbr `prev`] >>
     pure_once_rewrite_tac[ptrPhiUpdateTheory.phis_prov_prefix,ptrPhiUpdateTheory.phis_taint_prefix] >>
     simp[simplifyCfgBypassEntryTheory.scfg_bypass_phi_prefix_length,
          simplifyCfgBypassClosureTheory.scfg_bypass_block_def,GSYM MAP_TAKE] >>
     irule scfg_selected_phi_ghosts >>
     simp[LIST_REL_EL_EQN,EL_MAP,optionTheory.OPTION_BIND_def] >>
     gen_tac >> disch_tac >> rename1 `j < LENGTH (TAKE _ bu.bb_instructions)` >>
     `j < phi_prefix_length bu.bb_instructions /\ j < LENGTH bu.bb_instructions` by
       fs[LENGTH_TAKE_EQ,AllCaseEqs()] >>
     simp[EL_TAKE] >> qabbrev_tac `i = EL j bu.bb_instructions` >>
     `MEM i bu.bb_instructions /\ i.inst_opcode = PHI` by
       simp[Abbr `i`,EL_MEM,venomExecProofsTheory.phi_prefix_length_el_phi] >>
     simp[simplifyCfgBypassPhiClosureTheory.scfg_bypass_image_phi,
          simplifyCfgStructTheory.update_phi_bypass_shape,Abbr `prev`] >>
     drule_all (Q.INST [`s` |-> `u`] simplifyCfgAvailabilityTheory.scfg_bprefix_incoming) >>
     disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac)
     >- fs[fn_entry_state_def] >>
     simp[] >> Cases_on `bu.bb_label = HD (bb_succs b)`
     >- (`bu = dest /\ bb_well_formed bu /\ inst_wf i` by
           metis_tac[optionTheory.SOME_11,venomExecProofsTheory.wf_function_bb_well_formed,
             fn_inst_wf_def] >>
         rename1 `fn_cfg_edge f pred bu.bb_label` >>
         `?op0. resolve_phi pred i.inst_operands = SOME op0` by
           (fs[simplify_cfg_fn_ok_def,fn_cfg_edge_def,cfgWfTheory.all_reachable_def] >>
            metis_tac[]) >>
         `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
         metis_tac[simplifyCfgBypassPhiTheory.scfg_update_phi_bypass_selected]) >>
     `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
     `pb.bb_label <> b.bb_label` by
       (strip_tac >>
        mp_tac (Q.INST [`fn` |-> `f`,`target` |-> `HD (bb_succs b)`,`y` |-> `bu.bb_label`]
          simplifyCfgBypassPathsTheory.scfg_bypass_outgoing) >> fs[]) >>
     `u.vs_current_bb <> HD (bb_succs b)` by metis_tac[] >> simp[]) >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_current_bb <> b.bb_label` by
    fs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,simplifyCfgControlTheory.scfg_ctrl_def] >>
  `lookup_block t.vs_current_bb g.fn_blocks =
    OPTION_MAP (scfg_bypass_block a b) (lookup_block s.vs_current_bb f.fn_blocks)` by
    (mp_tac (Q.INST [`l` |-> `t.vs_current_bb`] o2ScfgDjumpBypassEntryTheory.scfg_djmp_bypass_lookup) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[] >> metis_tac[]) >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks`
  >- (qexistsl_tac [`[]`,`[]`,`[]`,`K F`,`I`] >>
      simp[Once dftGasFromListTraceDefsTheory.trace_defs,o2DynRootsDefsTheory.frame_visits_def,dyn_visit_sim_def,scfg_own_sim_refl] >> simp[Once dftGasFromListTraceDefsTheory.trace_defs,o2DynRootsDefsTheory.frame_visits_def]) >>
  rename1 `lookup_block s.vs_current_bb f.fn_blocks = SOME bb` >>
  qabbrev_tac `bt = scfg_bypass_block a b bb` >>
  `lookup_block t.vs_current_bb g.fn_blocks = SOME bt` by fs[Abbr `bt`] >>
  `bb_well_formed bb /\ bb_well_formed bt` by
    metis_tac[lookup_block_member_label,venomExecProofsTheory.wf_function_bb_well_formed] >>
  `case s.vs_prev_bb of NONE => fn_entry_label f = SOME s.vs_current_bb
    | SOME l => fn_cfg_edge f l s.vs_current_bb` by
    (drule_all simplifyCfgAvailabilityTheory.scfg_bprefix_incoming >> strip_tac >- gvs[fn_entry_state_def] >> simp[] >> `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >> fs[] >> metis_tac[]) >>
  `t = scfg_ctrl s.vs_current_bb (OPTION_MAP (\l. if l = b.bb_label then a.bb_label else l) s.vs_prev_bb) 0 s` by
    gvs[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def] >>
  `phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions /\
    LENGTH bt.bb_instructions = LENGTH bb.bb_instructions` by
    simp[Abbr `bt`,simplifyCfgBypassEntryTheory.scfg_bypass_phi_prefix_length] >>
  drule_all o2ScfgDjumpBypassEntryTheory.scfg_djmp_bypass_eval_phis >> disch_then (qspec_then `0` mp_tac) >>
  qpat_assum `t = scfg_ctrl _ _ 0 s` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `Abbrev (bt = _)` (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >> qpat_x_assum `bb_succs b = [HD (bb_succs b)]` (K ALL_TAC) >> qspecl_then [`s`,`bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >~ [`eval_phis s bb.bb_instructions = Error e`]
  >- (`eval_phis t bt.bb_instructions = Error e` by
        (qpat_assum `eval_phis t _ = _` SUBST1_TAC >> simp_tac (srw_ss()) [instIdxIndepTheory.exec_result_map_def,ASSUME ``eval_phis s bb.bb_instructions = Error e``]) >>
      qexistsl_tac [`[]`,`[]`,`[]`,`K F`,`I`] >>
      simp_tac (srw_ss()) [dyn_visit_sim_def,scfg_own_sim_refl] >> conj_tac >>
      pure_once_rewrite_tac[cj 3 dftGasFromListTraceDefsTheory.trace_defs] >>
      simp_tac (srw_ss()) [o2DynRootsDefsTheory.frame_visits_def,ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``,
        ASSUME ``lookup_block t.vs_current_bb g.fn_blocks = SOME bt``,
        ASSUME ``eval_phis s bb.bb_instructions = Error e``,ASSUME ``eval_phis t bt.bb_instructions = Error e``]) >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  qabbrev_tac `tp = scfg_ctrl s.vs_current_bb
    (OPTION_MAP (\l. if l = b.bb_label then a.bb_label else l) s.vs_prev_bb) 0 sp` >>
  `eval_phis t bt.bb_instructions = OK tp` by
    (qpat_assum `eval_phis t _ = _` SUBST1_TAC >> simp_tac (srw_ss()) [Abbr `tp`,instIdxIndepTheory.exec_result_map_def,ASSUME ``eval_phis s bb.bb_instructions = OK sp``]) >>
  qabbrev_tac `u0 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `v0 = tp with vs_inst_idx := phi_prefix_length bt.bb_instructions` >>
  `scfg_bypass_aligned a b u0 v0 /\ ~u0.vs_halted /\ u0.vs_current_bb = s.vs_current_bb /\
    v0.vs_current_bb = t.vs_current_bb /\ u0.vs_prev_bb = s.vs_prev_bb /\
    u0.vs_inst_idx = phi_prefix_length bb.bb_instructions /\ v0.vs_inst_idx = u0.vs_inst_idx` by
    (qpat_assum `t = scfg_ctrl _ _ 0 s` SUBST1_TAC >>
     simp_tac (srw_ss()) [Abbr `u0`,Abbr `v0`,Abbr `tp`,
       simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def,simplifyCfgControlTheory.scfg_ctrl_def] >>
     qpat_assum `eval_phis s bb.bb_instructions = OK sp` (mp_tac o MATCH_MP (SPEC_ALL venomExecProofsTheory.eval_phis_only_updates_vs_vars)) >>
     disch_then SUBST1_TAC >> simp_tac (srw_ss()) [venomStateTheory.venom_state_component_equality,
       ASSUME ``s.vs_current_bb <> b.bb_label``,ASSUME ``~s.vs_halted``,
       ASSUME ``phi_prefix_length bt.bb_instructions = phi_prefix_length bb.bb_instructions``]) >>
  qabbrev_tac `xs = frame_visits p (trace_block p (SUC d) (SUC q) C f bb u0)` >>
  qabbrev_tac `ys = frame_visits p (trace_block p (SUC d') n C g bt v0)` >>
  `!j. j < LENGTH ys ==> j < LENGTH xs /\
     ?e e' i k u v. EL j xs = (e,f,i,u) /\ EL j ys = (e',g,k,v) /\
       scfg_inst_agree i k /\ scfg_data_agree u v /\
       (decode_read_at f i u ==> decode_read_at g k v) /\
       (in_revert_forward f u ==> in_revert_forward g v) /\
       (SUC j < LENGTH ys ==> k = i /\ ~is_terminator i.inst_opcode)` by
    (gen_tac >> strip_tac >>
     `LENGTH ys <= LENGTH bb.bb_instructions - u0.vs_inst_idx` by
       (mp_tac (Q.SPECL [`LENGTH bt.bb_instructions - v0.vs_inst_idx`,`v0`]
          (Q.INST [`bb` |-> `bt`,`f` |-> `g`,`fuel` |-> `n`,`d` |-> `SUC d'`]
            scfg_trace_block_length)) >> simp[Abbr `ys`]) >>
     `EVERY (\i. i.inst_opcode <> PHI) (DROP u0.vs_inst_idx bb.bb_instructions)` by
       (qpat_assum `u0.vs_inst_idx = _` SUBST1_TAC >>
        irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >>
        qpat_assum `bb_well_formed bb` (ACCEPT_TAC o cj 4 o REWRITE_RULE [bb_well_formed_def])) >>
     `!h i. get_instruction bb (u0.vs_inst_idx+h) = SOME i ==> i.inst_opcode <> PHI` by
       (rpt gen_tac >> simp[get_instruction_def,AllCaseEqs()] >> strip_tac >>
        qpat_assum `EVERY _ (DROP _ _)` (qspec_then `h` mp_tac o REWRITE_RULE [EVERY_EL]) >>
        simp[EL_DROP,LENGTH_DROP]) >>
     `!h i. get_instruction bb (u0.vs_inst_idx+h) = SOME i /\ SUC h < LENGTH ys ==>
             ~is_terminator i.inst_opcode` by
       (rpt gen_tac >> simp[get_instruction_def,AllCaseEqs()] >> strip_tac >>
        qpat_assum `bb_well_formed bb`
          (qspec_then `u0.vs_inst_idx+h` mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
            REWRITE_RULE [bb_well_formed_def]) >> simp[] >> decide_tac) >>
     `!k. k < j ==> get_instruction bt (v0.vs_inst_idx+k) =
                     get_instruction bb (u0.vs_inst_idx+k)` by
       (rpt strip_tac >> `u0.vs_inst_idx+k < LENGTH bb.bb_instructions` by decide_tac >>
        `?i. get_instruction bb (u0.vs_inst_idx+k) = SOME i` by simp[get_instruction_def] >>
        qpat_assum `Abbrev (bt = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        `SUC k < LENGTH ys` by decide_tac >>
        metis_tac[simplifyCfgBypassExecTheory.scfg_bypass_instruction_ordinary]) >>
     mp_tac (Q.SPECL [`j`,`u0`,`v0`] (Q.INST [`bs` |-> `bb`,`h` |-> `g`,
       `fuel` |-> `SUC q`,`fuel'` |-> `n`,`d` |-> `SUC d`,`d'` |-> `SUC d'`]
         scfg_aligned_trace_cut)) >>
     impl_tac >- (simp[Abbr `ys`] >>
       qpat_assum `scfg_bypass_aligned a b u0 v0`
         (mp_tac o REWRITE_RULE [simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def]) >>
       metis_tac[simplifyCfgControlTheory.scfg_payload_ctrl]) >>
     disch_then (qx_choosel_then [`u`,`v`] strip_assume_tac) >>
     `?i. get_instruction bb u.vs_inst_idx = SOME i` by
       (`u.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >> simp[get_instruction_def]) >>
     qabbrev_tac `i' = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb.bb_label i` >>
     `get_instruction bt v.vs_inst_idx = SOME i'` by
       (`v.vs_inst_idx = u.vs_inst_idx` by decide_tac >>
        qpat_assum `v.vs_inst_idx = u.vs_inst_idx` SUBST1_TAC >>
        simp[Abbr `bt`,Abbr `i'`,simplifyCfgBypassExecTheory.scfg_bypass_instruction]) >>
     `?us vs. DROP j xs = ((p,SUC d,i.inst_id),f,i,u)::us /\
              DROP j ys = ((p,SUC d',i'.inst_id),g,i',v)::vs` by
       (MAP_EVERY qunabbrev_tac [`xs`,`ys`] >> simp[] >>
        metis_tac[o2FmpHandoffDynTraceTheory.fmp_dyn_trace_block]) >>
     `j < LENGTH xs` by
       (qpat_assum `DROP j xs = _` (mp_tac o AP_TERM ``LENGTH : list_visit list -> num``) >>
        simp[LENGTH_DROP] >> decide_tac) >>
     `scfg_bypass_aligned a b u v` by
       (qpat_assum `scfg_bypass_aligned a b u0 v0` mp_tac >>
        pure_rewrite_tac[simplifyCfgBypassEntryTheory.scfg_bypass_aligned_def] >>
        strip_tac >> conj_tac
        >- (pure_rewrite_tac[ASSUME ``u.vs_current_bb = u0.vs_current_bb``] >>
            first_assum ACCEPT_TAC) >>
        qpat_assum `scfg_payload u v`
          (mp_tac o REWRITE_RULE [simplifyCfgControlTheory.scfg_payload_def]) >>
        qpat_assum `v0 = scfg_ctrl _ _ _ u0` (fn th =>
          let
            val field_eq = SIMP_RULE (srw_ss()) [simplifyCfgControlTheory.scfg_ctrl_def]
          in
          simp_tac (srw_ss()) [
            field_eq (AP_TERM ``\w:venom_state. w.vs_current_bb`` th),
            field_eq (AP_TERM ``\w:venom_state. w.vs_prev_bb`` th),
            ASSUME ``u.vs_current_bb = u0.vs_current_bb``,
            ASSUME ``v.vs_current_bb = v0.vs_current_bb``,
            ASSUME ``u.vs_prev_bb = u0.vs_prev_bb``,
            ASSUME ``v.vs_prev_bb = v0.vs_prev_bb``,
            ASSUME ``u.vs_inst_idx = u0.vs_inst_idx + j``,
            ASSUME ``v.vs_inst_idx = v0.vs_inst_idx + j``,
            ASSUME ``v0.vs_inst_idx = u0.vs_inst_idx``]
          end)) >>
     simp[] >> qexistsl_tac [`(p,SUC d,i.inst_id)`,`(p,SUC d',i'.inst_id)`,`i`,`i'`,`u`,`v`] >>
     rpt conj_tac
     >- (qpat_assum `j < LENGTH xs` (fn th => simp[GSYM (MATCH_MP HD_DROP th)]))
     >- (qpat_assum `j < LENGTH ys` (fn th => simp[GSYM (MATCH_MP HD_DROP th)]))
     >- (qunabbrev_tac `i'` >> irule scfg_bypass_image_inst_agree >>
         conj_tac
         >- metis_tac[] >>
         rpt strip_tac >>
         `lookup_block bb.bb_label f.fn_blocks = SOME bb` by
           metis_tac[lookup_block_member_label] >>
         mp_tac (Q.INST [`n` |-> `u.vs_inst_idx`] scfg_bypass_matched_terminator) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[])
     >- simp[scfg_data_agree_payload]
     >- (qunabbrev_tac `i'` >>
         `bb.bb_label = u.vs_current_bb` by
           (pure_rewrite_tac[ASSUME ``u.vs_current_bb = u0.vs_current_bb``,
              ASSUME ``u0.vs_current_bb = s.vs_current_bb``] >>
            ACCEPT_TAC (CONJUNCT2 (MATCH_MP lookup_block_member_label
              (ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``)))) >>
         pure_rewrite_tac[ASSUME ``bb.bb_label = u.vs_current_bb``] >>
         strip_tac >>
         match_mp_tac (Q.INST [`fn` |-> `f`,`a` |-> `a`,`b` |-> `b`,
           `lm` |-> `lm`,`lm'` |-> `lm'`,`s` |-> `u`]
           simplifyCfgReadWindowTheory.scfg_bypass_aligned_decode_read_core) >>
         rpt conj_tac >> first_assum ACCEPT_TAC)
     >- (strip_tac >>
         match_mp_tac (Q.INST [`fn` |-> `f`,`a` |-> `a`,`b` |-> `b`,
           `lm` |-> `lm`,`lm'` |-> `lm'`,`s` |-> `u`]
           simplifyCfgFrameRfTheory.scfg_bypass_aligned_revert_forward_core) >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
         rpt strip_tac >>
         irule simplifyCfgShapeCoreTheory.label_positions_ok_scfg_label_positions >>
         qpat_assum `EVERY o2_label_positions_ok (fn_insts f)`
           (mp_tac o Q.SPEC `x` o REWRITE_RULE [EVERY_MEM]) >>
         simp[o2UnitShapeDefsTheory.o2_label_positions_ok_def]) >>
     strip_tac >>
     `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by metis_tac[] >>
     simp[Abbr `i'`,simplifyCfgBypassShapeTheory.scfg_bypass_image_ordinary]) >>
  `scfg_own_sim f (K F) I xs ys` by
    (mp_tac (Q.INST [`fn` |-> `f`, `m` |-> `I`, `cut` |-> `LENGTH (ys : list_visit list)`,
      `us` |-> `xs`, `ws` |-> `ys`] scfg_own_visit_pair_cut) >>
     impl_tac >-
       (simp[] >> gen_tac >> strip_tac >>
        qpat_assum `!j. j < LENGTH ys ==> j < LENGTH xs /\ _`
          (qspec_then `j` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
        qexistsl_tac [`e`,`e'`,`f`,`g`,`i`,`k`,`u`,`v`] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `scfg_visit_map xs ys (K F) I` by
    (match_mp_tac (Q.INST [`s` |-> `u0`,`t` |-> `v0`,`fuel` |-> `SUC q`,`fuel'` |-> `n`,
      `d` |-> `SUC d`,`d'` |-> `SUC d'`] scfg_bypass_block_visit_map) >>
     BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >- (qexists_tac `P` >> conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [Abbr `xs`,Abbr `ys`,
       ASSUME ``u0.vs_current_bb = s.vs_current_bb``,ASSUME ``v0.vs_current_bb = t.vs_current_bb``,
       ASSUME ``u0.vs_prev_bb = s.vs_prev_bb``,ASSUME ``lookup_block s.vs_current_bb f.fn_blocks = SOME bb``,
       ASSUME ``lookup_block t.vs_current_bb g.fn_blocks = SOME bt``,ASSUME ``n <= SUC q``] >>
     TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp_tac (srw_ss()) [Abbr `bt`]) >>
  `frame_visits p (trace_blocks p d (SUC (SUC q)) C f s) =
    xs ++ (case exec_block (SUC q) C bb u0 of OK w => if w.vs_halted then [] else
      frame_visits p (trace_blocks p (SUC d) (SUC q) C f w) | _ => [])` by
    (mp_tac (Q.INST [`t` |-> `u0`,`u` |-> `sp`,`n` |-> `SUC q`,`ctx` |-> `C`,`fn` |-> `f`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered) >>
     simp[Abbr `u0`,Abbr `xs`]) >>
  `frame_visits p (trace_blocks p d' (SUC n) C g t) =
    ys ++ (case exec_block n C bt v0 of OK v => if v.vs_halted then [] else
      frame_visits p (trace_blocks p (SUC d') n C g v) | _ => [])` by
    (mp_tac (Q.INST [`s` |-> `t`,`bb` |-> `bt`,`u` |-> `tp`,`t` |-> `v0`,
      `fn` |-> `g`,`d` |-> `d'`,`ctx` |-> `C`] o2FmpHandoffDynTraceTheory.fmp_dyn_trace_blocks_entered) >>
     simp_tac (srw_ss()) [Abbr `v0`,Abbr `ys`,
      ASSUME ``lookup_block t.vs_current_bb g.fn_blocks = SOME bt``,ASSUME ``eval_phis t bt.bb_instructions = OK tp``]) >>
  Cases_on `exec_block n C bt v0` >>
  TRY (qexistsl_tac [`xs`,`ys`,`case exec_block (SUC q) C bb u0 of OK w =>
    if w.vs_halted then [] else frame_visits p (trace_blocks p (SUC d) (SUC q) C f w) | _ => []`,`K F`,`I`] >>
    BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
    >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disj1_tac >>
    qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` SUBST1_TAC >>
    simp_tac (srw_ss()) [] >> irule scfg_own_sim_extend_source >> simp[] >>
    metis_tac[] >> NO_TAC) >>
  rename1 `exec_block n C bt v0 = OK v` >>
  `~v.vs_halted` by metis_tac[venomExecProofsTheory.exec_block_OK_not_halted] >>
  `run_block n C bt t = OK v` by
    (simp_tac (srw_ss()) [run_block_def,ASSUME ``eval_phis t bt.bb_instructions = OK tp``] >>
     qpat_assum `Abbrev (v0 = _)` (fn th => pure_rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`k` |-> `n`,`r` |-> `run_block n C bb s`] o2ScfgDjumpBypassRunTheory.bypass_block_match)) >>
  impl_tac >- (rpt conj_tac >> simp_tac (srw_ss()) [] >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
    >- (qexists_tac `dest` >> simp_tac (srw_ss()) [] >> conj_tac >> first_assum ACCEPT_TAC) >>
    qexistsl_tac [`lm`,`lm'`] >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `?w. run_block n C bb s = OK w /\ scfg_bypass_aligned a b
    (if w.vs_current_bb = b.bb_label then jump_to (HD (bb_succs b)) w else w) v` by
    (qpat_assum `Abbrev (bt = _)` (fn th =>
      qpat_assum `run_block n C (scfg_bypass_block a b bb) t = _`
        (mp_tac o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
     simp_tac (srw_ss()) [ASSUME ``run_block n C bt t = OK v``] >> disch_then (SUBST_ALL_TAC o SYM) >>
     qpat_assum `scfg_result _ _` mp_tac >> Cases_on `run_block n C bb s` >>
     simp_tac (srw_ss()) [simplifyCfgControlExecTheory.scfg_result_def] >> strip_tac >> rename1 `run_block n C bb s = OK w` >> qpat_assum `!u v. _ ==> scfg_bypass_aligned _ _ _ _` (qspecl_then [`w`,`v`] mp_tac) >> simp_tac (srw_ss()) []) >>
  `run_block (SUC q) C bb s = OK w` by
    (irule venomExecPropsTheory.run_block_fuel_mono_OK >> qexists_tac `n` >> simp[]) >>
  `exec_block (SUC q) C bb u0 = OK w` by
    (qpat_assum `run_block (SUC q) C bb s = OK w` mp_tac >>
     simp_tac (srw_ss()) [run_block_def,ASSUME ``eval_phis s bb.bb_instructions = OK sp``,Abbr `u0`]) >>
  `~w.vs_halted /\ w.vs_inst_idx = 0` by
    metis_tac[venomExecPropsTheory.run_block_OK_not_halted,venomExecPropsTheory.run_block_OK_inst_idx_0] >>
  `scfg_bprefix C f s0 w` by metis_tac[simplifyCfgFragmentsTheory.scfg_bprefix_single,simplifyCfgFragmentsTheory.scfg_bprefix_trans] >>
  `LENGTH xs = LENGTH bb.bb_instructions - u0.vs_inst_idx /\
    LENGTH ys = LENGTH bt.bb_instructions - v0.vs_inst_idx` by
    (conj_tac
     >- (mp_tac (Q.SPECL [`LENGTH bb.bb_instructions-u0.vs_inst_idx`,`u0`]
          (Q.INST [`fuel` |-> `SUC q`,`d` |-> `SUC d`] scfg_trace_block_length)) >>
         simp[Abbr `xs`] >> metis_tac[]) >>
     mp_tac (Q.SPECL [`LENGTH bt.bb_instructions-v0.vs_inst_idx`,`v0`]
        (Q.INST [`bb` |-> `bt`,`f` |-> `g`,`fuel` |-> `n`,`d` |-> `SUC d'`] scfg_trace_block_length)) >>
     simp[Abbr `ys`] >> metis_tac[]) >>
  `LENGTH ys = LENGTH xs /\ 0 < LENGTH ys` by
    (imp_res_tac venomExecProofsTheory.phi_prefix_length_lt_wf >> decide_tac) >>
  `xs <> [] /\ ys <> []` by (PURE_ONCE_REWRITE_TAC[GSYM LENGTH_NON_NIL] >> decide_tac) >>
  `SUC (LENGTH ys - 1) = LENGTH xs` by simp[] >>
  `?gap vs k' ds u. 2 * n <= k' /\ scfg_bprefix C f s0 u /\ ~u.vs_halted /\
     u.vs_inst_idx = 0 /\ scfg_bypass_aligned a b u v /\
     vs = frame_visits p (trace_blocks p ds k' C f u) /\
     frame_visits p (trace_blocks p d (SUC (SUC q)) C f s) = (xs ++ gap) ++ vs /\
     EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
       (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE)) gap /\
     (gap = [] /\ u = w \/
      ?e. gap = [(e,f,LAST b.bb_instructions,w)] /\
        w.vs_current_bb = b.bb_label /\ u = jump_to (HD (bb_succs b)) w)` by
    (Cases_on `w.vs_current_bb = b.bb_label`
     >- (mp_tac (Q.INST [`k` |-> `q`,`d` |-> `SUC d`] scfg_bypass_singleton_visits) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
         qabbrev_tac `z = jump_to (HD (bb_succs b)) w` >>
         `scfg_bprefix C f w z` by
           (match_mp_tac (Q.INST [`bb` |-> `b`,`k` |-> `q`]
              simplifyCfgFragmentsTheory.scfg_bprefix_single) >>
            simp[Abbr `z`,venomStateTheory.jump_to_def]) >>
         `scfg_bprefix C f s0 z /\ scfg_bypass_aligned a b z v` by
           (conj_tac >- metis_tac[simplifyCfgFragmentsTheory.scfg_bprefix_trans] >>
            qpat_assum `scfg_bypass_aligned a b (if _ then _ else _) v` mp_tac >>
            simp_tac (srw_ss()) [Abbr `z`,ASSUME ``w.vs_current_bb = b.bb_label``]) >>
         qexistsl_tac [`[((p,SUC (SUC d),(LAST b.bb_instructions).inst_id),f,LAST b.bb_instructions,w)]`,
           `frame_visits p (trace_blocks p (SUC (SUC d)) q C f z)`,`q`,`SUC (SUC d)`,`z`] >>
         simp[Abbr `z`] >> simp[venomStateTheory.jump_to_def]) >>
     qexistsl_tac [`[]`,`frame_visits p (trace_blocks p (SUC d) (SUC q) C f w)`,
       `SUC q`,`SUC d`,`w`] >> simp[] >>
     qpat_assum `scfg_bypass_aligned a b (if _ then _ else _) v` mp_tac >>
     simp_tac (srw_ss()) [ASSUME ``w.vs_current_bb <> b.bb_label``] >> decide_tac) >>
  (qexistsl_tac [`xs ++ gap`,`ys`,`vs`,`K F`,`I`] >>
   BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
   >- (match_mp_tac (BETA_RULE scfg_visit_map_source_append) >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
   disj2_tac >> qexistsl_tac [`k'`,`ds`,`u`,`v`] >>
   REWRITE_TAC[combinTheory.I_THM] >>
   qpat_assum `SUC (LENGTH ys - 1) = LENGTH xs` SUBST1_TAC >>
   simp_tac (srw_ss()) [DROP_APPEND,DROP_LENGTH_TOO_LONG] >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
   >- (qpat_assum `frame_visits p (trace_blocks p d' (SUC n) C g t) = _` mp_tac >>
       simp_tac (srw_ss()) [ASSUME ``~v.vs_halted``]) >>
   qabbrev_tac `ys' = frame_visits p (trace_blocks p (SUC d') n C g v)` >>
   qx_genl_tac [`St2`,`m2`] >> strip_tac >>
   `?i x. LAST xs = ((p,SUC d,i.inst_id),f,i,x) /\
      is_terminator i.inst_opcode /\ step_inst_base i x = OK w` by
     (mp_tac (Q.SPECL [`LENGTH bb.bb_instructions - u0.vs_inst_idx`,`u0`]
       (Q.INST [`fuel` |-> `SUC q`,`d` |-> `SUC d`,`t` |-> `w`] scfg_phi_block_last_step)) >>
      simp[Abbr `xs`]) >>
   `?j y. LAST ys = ((p,SUC d',j.inst_id),g,j,y) /\
      is_terminator j.inst_opcode /\ step_inst_base j y = OK v` by
     (mp_tac (Q.SPECL [`LENGTH bt.bb_instructions - v0.vs_inst_idx`,`v0`]
       (Q.INST [`bb` |-> `bt`,`fuel` |-> `n`,`d` |-> `SUC d'`,`f` |-> `g`,`t` |-> `v`]
         scfg_phi_block_last_step)) >> simp[Abbr `ys`]) >>
   mp_tac (Q.INST [`tail` |-> `ys'`, `e` |-> `(p,SUC d,i.inst_id)`,
     `e'` |-> `(p,SUC d',j.inst_id)`] scfg_bypass_own_sim_append) >>
   impl_tac >-
     (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
      >- (qpat_assum `gap = _` SUBST1_TAC >> simp[] >> metis_tac[])
      >> rpt gen_tac >> metis_tac[]) >>
   simp_tac (srw_ss()) [arithmeticTheory.ADD_COMM])
QED

Triviality scfg_pass_visit_relation_pair:
  ^(fst (dest_imp (concl (SPEC_ALL scfg_dyn_visit_sim)))) ==>
  scfg_visit_relation_pair f f'
Proof
  strip_tac >>
    match_mp_tac (BETA_RULE (Q.INST [`V` |-> `scfg_visit_relation_pair`] scfg_visit_pass_step_rel)) >>
    rpt (FIRST (map (MATCH_ACCEPT_TAC o GEN_ALL)
      [scfg_visit_relation_pair_trans,scfg_restriction_visit_relation_pair,
       scfg_fix_phi_visit_relation_pair,scfg_visit_relation_pair_refl])
      ORELSE first_assum ACCEPT_TAC ORELSE conj_tac) >>
    (fn goal =>
      let
        fun norm th = th |> PURE_REWRITE_RULE [LET_THM] |> BETA_RULE |> PURE_REWRITE_RULE [GSYM CONJ_ASSOC]
        fun clause th = th |> Q.INST
          [`P` |-> `\f g. !p. MEM p (fn_insts g) /\ p.inst_opcode = PHI ==>
             ?q. MEM q (fn_insts f) /\ q.inst_opcode = PHI /\ q.inst_outputs = p.inst_outputs`,
           `Q` |-> `scfg_own_sim`] |> norm
        fun use th = MATCH_ACCEPT_TAC (norm (GEN_ALL th))
      in
        (pure_rewrite_tac [scfg_visit_relation_pair_def,LET_THM] >> BETA_TAC >>
         pure_rewrite_tac [GSYM CONJ_ASSOC] >>
         rpt gen_tac >> FIRST (map (MATCH_MP_TAC o GEN_ALL o clause)
          [scfg_visit_chain_clause_rel,scfg_visit_bypass_clause_rel]) >>
         rpt (FIRST (map use [REWRITE_RULE [scfg_visit_relation_pair_def] scfg_visit_relation_pair_trans,
           scfg_chain_phi_outputs,scfg_bypass_phi_outputs,scfg_chain_visit_step_pair,scfg_bypass_visit_step_pair])
           ORELSE conj_tac) >> simp[scfg_own_sim_def,own_visit_ghosts_nil]) goal
      end)
QED

Theorem scfg_dyn_visit_sim_pair_entry_label:
  ^(fst (dest_imp (concl (SPEC_ALL scfg_dyn_visit_sim)))) ==>
  fn_entry_label f' = fn_entry_label f
Proof
  strip_tac >> drule_all scfg_pass_visit_relation_pair >> simp[scfg_visit_relation_pair_def]
QED

Theorem scfg_dyn_visit_sim_pair:
  ^(fst (dest_imp (concl (SPEC_ALL scfg_dyn_visit_sim)))) ==>
  !fuel'. ?fuel St m.
    let us = frame_visits [] (trace_function fuel X f s);
        ws = frame_visits [] (trace_function fuel' X' f' s) in
      dyn_visit_sim $= St m us ws /\ scfg_own_sim f St m us ws
Proof
  strip_tac >>
  drule_all scfg_pass_visit_relation_pair >> strip_tac >>
  gen_tac >>
  `frame_visits [] (trace_function fuel' X' f' s) =
   frame_visits [] (trace_function fuel' X f' s)` by
    metis_tac[scfg_frame_trace_ctx_agree] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `scfg_visit_relation_pair f f'`
    (mp_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [scfg_visit_relation_pair_def]) >>
  disch_then (qspecl_then [`X`,`s`,`fuel'`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem scfg_stage_fuel_and_revert:
  ^(fst (dest_imp (o2RunStageTermsLib.scfg_run_stage_term))) ==>
  ctx_sim_fuel I D C C' vs vs /\
  !fuel u. run_context fuel C vs = Abort Revert_abort u ==>
    ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata
Proof
  strip_tac >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
     simp[LIST_REL_MAP2, LIST_REL_EL_EQN, EL_MAP] >> rpt strip_tac >>
     rename1 `n < LENGTH C.ctx_functions` >>
     qabbrev_tac `f = EL n C.ctx_functions` >>
     `MEM f C.ctx_functions` by simp[Abbr `f`, EL_MEM] >>
     `o1_fn_shape_at ShapeO2 C f /\ o2_fn_row_djmp_inv j f` by
       fs[o2PassContractTheory.o1_ctx_shape_at_def, EVERY_MEM] >>
     `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f /\
      EVERY o2_label_positions_ok (fn_insts f)` by
       fs[o2PassContractTheory.o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def,
          o2UnitShapeDefsTheory.inst_shape_ok_at_def, EVERY_MEM] >>
     `o2_fn_row j f /\ scfg_djmp_inv (j <= 16) f` by
       fs[o2FnRowCheckTheory.o2_fn_row_djmp_inv_def] >>
     `simplify_cfg_fn_ok f` by
       (Cases_on `j = 0`
        >- (irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi >>
            fs[o2FnRowCheckTheory.o2_fn_row_def]) >>
        irule o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa >>
        fs[o2FnRowCheckTheory.o2_fn_row_def]) >>
     mp_tac (Q.INST [`f` |-> `f`, `local` |-> `j <= 16`]
       o2ScfgDjumpStickyShapeTheory.simplify_cfg_djmp_bisim_o2) >> simp[]) >>
  `C'.ctx_entry = C.ctx_entry` by fs[o1PassContractTheory.ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    metis_tac[o1CtxShapePropsTheory.o1_ctx_shape_no_intret_at] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o1PassContractTheory.o1_run_state_ok_def, o1_initial_state_ok_def] >>
  conj_tac
  >- (simp[o1PassContractTheory.ctx_sim_fuel_def] >> gen_tac >>
      mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context) >>
      simp[o1PassContractTheory.lift_fuel_I]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`fm` |-> `I`] fn_bisim_fuel_run_context_frame) >>
  simp[o1PassContractTheory.lift_fuel_I, passSimulationDefsTheory.terminates_def,
       frame_result_rel_revert_payload]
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
  strip_tac >>
  irule loadElimFrameVisitsTheory.ctx_bisim_frame_visits_prefix >>
  irule fn_bisim_ctx_bisim >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_stage_functions >> strip_tac >>
  simp[LIST_REL_MAP2,LIST_REL_EL_EQN,EL_MAP] >> rpt strip_tac >>
  rename1 `n < LENGTH C.ctx_functions` >>
  qabbrev_tac `f = EL n C.ctx_functions` >>
  `MEM f C.ctx_functions` by simp[Abbr `f`, EL_MEM] >>
  `o1_fn_shape_at ShapeO2 C f /\ o2_fn_row_djmp_inv j f` by
    fs[o2PassContractTheory.o1_ctx_shape_at_def,EVERY_MEM] >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f /\
   EVERY o2_label_positions_ok (fn_insts f)` by
    fs[o2PassContractTheory.o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,
       o2UnitShapeDefsTheory.inst_shape_ok_at_def,EVERY_MEM] >>
  `o2_fn_row j f /\ scfg_djmp_inv (j <= 16) f` by
    fs[o2FnRowCheckTheory.o2_fn_row_djmp_inv_def] >>
  `simplify_cfg_fn_ok f` by
    (Cases_on `j = 0`
     >- (irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi >>
         fs[o2FnRowCheckTheory.o2_fn_row_def]) >>
     irule o2ScfgDjumpSccpShapeTheory.scfg_fn_ok_weak_ssa >>
     fs[o2FnRowCheckTheory.o2_fn_row_def]) >>
  mp_tac (Q.INST [`f` |-> `f`,`local` |-> `j <= 16`]
    o2ScfgDjumpStickyShapeTheory.simplify_cfg_djmp_bisim_o2) >> simp[]
QED

(* The own-frame relation of f's run to its output's, both in C, read as the
   two frame-history relations between C and C': the stutter visits partnered,
   the others paired.  The target run in C' is a prefix of the one in C. *)
Theorem scfg_own_sim_frame_lift:
  ^scfg_in /\
  lookup_function nm C.ctx_functions = SOME f /\
  lookup_function nm C'.ctx_functions = SOME f' /\ fn_entry_state f s /\
  dyn_visit_sim $= St m
    (frame_visits [] (trace_function fuel C f s))
    (frame_visits [] (trace_function fuel1 C f' s)) /\
  scfg_own_sim f St m
    (frame_visits [] (trace_function fuel C f s))
    (frame_visits [] (trace_function fuel1 C f' s)) /\
  frame_visits [] (trace_function fuel' C' f' s) <<=
  frame_visits [] (trace_function fuel1 C f' s) ==>
  scfg_run_visit_sim vs C C' St m
    (frame_visits [] (trace_function fuel C f s))
    (frame_visits [] (trace_function fuel' C' f' s))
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
