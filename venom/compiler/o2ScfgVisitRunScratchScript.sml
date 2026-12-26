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
   scfg_table_protection f /\ wf_ssa f) /\
  scfg_phi_preds f /\ fn_phi_labels_preds f /\ all_reachable f`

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
  cheat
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
  cheat
QED

(* The callback of the PHI repair's fold: one block extends the pair, and the
   prefix fact holds again where the block hands over. *)
Theorem scfg_fix_phi_block_extension:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  all_reachable f /\ ssa_form f /\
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
  cheat
QED

(* ===== Pair forms of the texts the three steps feed ===== *)

(* Widens the landed scfg_visit_run_fold by a relation Q on the two runs.
   Q = scfg_own_sim f takes scfg_chain_visit_step_pair and
   scfg_bypass_visit_step_pair; Q = \St m us ws. T is the landed text. *)
Theorem scfg_visit_run_fold_pair:
  (!us St m. Q St m us []) /\
  (!n k d d' s t. 2 * SUC n <= k /\ A s t ==>
    ?us xs vs St m.
      frame_visits p (trace_blocks p d k C f s) = us ++ vs /\
      scfg_visit_map us xs St m /\
      ((frame_visits p (trace_blocks p d' (SUC n) C g t) = xs /\
        Q St m (us ++ vs) xs) \/
       ?k' ds u v.
         2 * n <= k' /\ A u v /\
         vs = frame_visits p (trace_blocks p ds k' C f u) /\
         frame_visits p (trace_blocks p d' (SUC n) C g t) =
           xs ++ frame_visits p (trace_blocks p (SUC d') n C g v) /\
         xs <> [] /\ ~St (LENGTH xs - 1) /\
         EVERY (\w. (!R. (visit_step R w).re_vars = R.re_vars) /\
           (case w of (e,fn,i,z) => dyn_alloc_site i z = NONE))
           (DROP (SUC (m (LENGTH xs - 1))) us) /\
         !ys St2 m2.
           ys = frame_visits p (trace_blocks p (SUC d') n C g v) /\
           scfg_visit_map vs ys St2 m2 /\ Q St2 m2 vs ys ==>
           Q (\j. if j < LENGTH xs then St j else St2 (j - LENGTH xs))
             (\j. if j < LENGTH xs then m j
                  else LENGTH us + m2 (j - LENGTH xs))
             (us ++ vs) (xs ++ ys))) ==>
  !n k d d' s t. 2 * n <= k /\ A s t ==>
    ?St m.
      scfg_visit_map (frame_visits p (trace_blocks p d k C f s))
        (frame_visits p (trace_blocks p d' n C g t)) St m /\
      Q St m (frame_visits p (trace_blocks p d k C f s))
        (frame_visits p (trace_blocks p d' n C g t))
Proof
  cheat
QED

(* Widens the landed scfg_fix_phi_visit_fold: the visits so far, us and ws,
   are extended block by block, with a relation Q on the two runs and one, E,
   on how they end at the state s reached.
   Q = scfg_own_sim f and E the end clause of scfg_phi_fold_prefix f s0 take
   scfg_fix_phi_block_extension.  The landed text is Q = \St m us ws. T, E
   that both runs are empty or end in a matched visit, from empty runs; its
   hypothesis on one block joins the runs by scfg_visit_map_append. *)
Theorem scfg_fix_phi_visit_fold_pair:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\ all_reachable f /\
  fn_entry_state f s0 /\
  (!s bb fuel d us ws St m.
     scfg_bprefix C f s0 s /\ lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
     scfg_visit_map us ws St m /\ Q St m us ws /\ E s St m us ws ==>
    ?u v St' m'.
      eval_phis s bb.bb_instructions = OK u /\
      eval_phis s (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions = OK v /\
      run_block fuel C (fix_phis_in_block (pred_labels f bb.bb_label) bb) s = run_block fuel C bb s /\
      scfg_visit_map
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) St' m' /\
      Q St' m'
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))) /\
      (!z. run_block fuel C bb s = OK z ==> E z St' m'
        (us ++ frame_visits p (trace_block p d fuel C f bb
          (u with vs_inst_idx := phi_prefix_length bb.bb_instructions)))
        (ws ++ frame_visits p (trace_block p d fuel C (fix_all_phis f)
          (fix_phis_in_block (pred_labels f bb.bb_label) bb)
          (v with vs_inst_idx := phi_prefix_length
            (fix_phis_in_block (pred_labels f bb.bb_label) bb).bb_instructions))))) ==>
  !fuel d s us ws St m.
    scfg_bprefix C f s0 s /\
    scfg_visit_map us ws St m /\ Q St m us ws /\ E s St m us ws ==>
    ?St' m'.
      scfg_visit_map (us ++ frame_visits p (trace_blocks p d fuel C f s))
        (ws ++ frame_visits p (trace_blocks p d fuel C (fix_all_phis f) s)) St' m' /\
      Q St' m' (us ++ frame_visits p (trace_blocks p d fuel C f s))
        (ws ++ frame_visits p (trace_blocks p d fuel C (fix_all_phis f) s))
Proof
  cheat
QED

(* Widens the landed scfg_fix_phi_visit_relation by scfg_own_sim and the PHI
   clause, under the landed text's own antecedent, which is also that of
   scfg_fix_phi_block_extension. *)
Theorem scfg_fix_phi_visit_relation_pair:
  wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f /\
  all_reachable f /\ ssa_form f /\
  (!i. MEM i (fn_insts f) /\ i.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs i.inst_operands))) ==>
  scfg_visit_relation_pair f (fix_all_phis f)
Proof
  cheat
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
      !i s u. SND (SND w) = (i,s) /\ is_terminator i.inst_opcode /\
        step_inst_base i s = OK u ==>
        lookup_block u.vs_current_bb (FST (SND w)).fn_blocks =
        lookup_block u.vs_current_bb (FST (SND v)).fn_blocks) ws us ==>
      scfg_own_sim f (K F) I us ws` by
    (simp[LIST_REL_EL_EQN,scfg_own_sim_def,LET_THM] >> rpt gen_tac >> strip_tac >> conj_tac
     >- (rpt gen_tac >> strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
         simp[scfg_inst_agree_def] >> strip_tac >> gvs[]) >>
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
Theorem scfg_dyn_visit_sim_pair:
  ^(fst (dest_imp (concl (SPEC_ALL scfg_dyn_visit_sim)))) ==>
  !fuel'. ?fuel St m.
    let us = frame_visits [] (trace_function fuel X f s);
        ws = frame_visits [] (trace_function fuel' X' f' s) in
      dyn_visit_sim $= St m us ws /\ scfg_own_sim f St m us ws
Proof
  cheat
QED

Theorem scfg_stage_fuel_and_revert:
  ^(fst (dest_imp (concl (SPEC_ALL scfg_run_stage)))) ==>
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
