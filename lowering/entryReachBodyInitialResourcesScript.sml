Theory entryReachBodyInitialResources
Ancestors dispatchEntryCheckResources dispatchFrameDefs
  loweringStateRelDefs vyperLoweringCorrect actualEntryAllocationFrame abiAllocationHistory venomMemProps allocaFrontierBound moduleLoweringProps
  entryChecksProps fragExec fcgCorrectnessProof fcgPostorder fcgDefs allocaBudgetProps venomInstProofs1
  venomWf contextCodegenRel relation pred_set venomInst venomExecProofs vyperCompiler
  arithmetic

(* vars_pc_only is equality after replacing precisely four PC/variable
   fields.  In particular the allocation frontier is not replaced. *)
Theorem entry_vars_pc_only_frontier:
  vars_pc_only s t ==> t.vs_alloca_next = s.vs_alloca_next
Proof
  rw[vars_pc_only_def] >> pop_assum (SUBST1_TAC o SYM) >> simp[]
QED

Theorem entry_initial_allocation_resources:
  initial_venom_state_rel tops am tx s ==>
  s.vs_allocas = FEMPTY /\ s.vs_alloca_next = 0 /\
  alloca_inv s /\ abi_alloca_history code s
Proof
  strip_tac >>
  `s.vs_allocas = FEMPTY /\ s.vs_alloca_next = 0` by
    fs[initial_venom_state_rel_def] >>
  simp[] >> metis_tac[alloca_inv_empty, abi_alloca_history_empty]
QED

(* Initial allocation resources persist across the dispatch prefix. *)
Theorem entry_checks_start_allocation_resources:
  initial_venom_state_rel tops am tx s /\ vars_pc_only s t ==>
  t.vs_allocas = FEMPTY /\ t.vs_alloca_next = 0 /\
  alloca_inv t /\ abi_alloca_history code t
Proof
  strip_tac >>
  drule entry_initial_allocation_resources >>
  disch_then (qspec_then `code` strip_assume_tac) >>
  `dispatch_entry_frame 0 s s` by
    fs[dispatch_entry_frame_zero, vars_pc_only_refl, initial_venom_state_rel_def] >>
  drule_all_then strip_assume_tac entry_checks_start_allocation_resources_at >>
  metis_tac[vars_pc_only_allocas]
QED

Theorem entry_checks_pass_allocation_resources:
  compile_entry_checks min_cds pay st = ((),st') /\
  initial_venom_state_rel tops am tx initial /\ vars_pc_only initial s /\
  fresh_vars_wrt st s /\
  (pay \/ s.vs_call_ctx.cc_callvalue = 0w) /\
  min_cds <= LENGTH s.vs_call_ctx.cc_calldata /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) ==>
  frag_exec ctx st st' (\u. u = s)
    (\t. vars_pc_only s t /\ fresh_vars_wrt st' t /\
      (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s) /\
      t.vs_allocas = FEMPTY /\ t.vs_alloca_next = 0 /\
      alloca_inv t /\ abi_alloca_history code t)
    (\r. F)
Proof
  strip_tac >> drule compile_entry_checks_pass >> simp[] >>
  disch_then (qspecl_then [`ctx`, `s`] mp_tac) >> simp[] >>
  disch_tac >>
  irule frag_exec_conseq >> goal_assum $ drule_at Any >> simp[] >>
  rpt strip_tac >>
  drule_all vars_pc_only_trans >> disch_tac >>
  drule_all entry_checks_start_allocation_resources >> simp[]
QED

Theorem entry_root_zero_frontier:
  ctx_wf ctx /\ wf_invoke_targets ctx /\ reachable_call_graph_acyclic ctx /\
  ctx.ctx_entry = SOME name /\
  venomInst$lookup_function name ctx.ctx_functions = SOME fn /\
  s.vs_alloca_next = 0 ==> alloca_frontier_inv ctx fn inst s
Proof
  strip_tac >>
  `MEM fn ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  mp_tac (SPEC_ALL entry_root_frontier_at) >>
  fs[remaining_alloca_budget_frame, exprLoweringPropsTheory.unit_alloca_frame_def,
     allocaFrontierRoomTheory.deploy_ctor_alloca_size_eq]
QED

Theorem entry_checks_root_frontier:
  ctx_wf ctx /\ wf_invoke_targets ctx /\ reachable_call_graph_acyclic ctx /\
  ctx.ctx_entry = SOME name /\
  venomInst$lookup_function name ctx.ctx_functions = SOME fn /\
  initial_venom_state_rel tops am tx initial /\ vars_pc_only initial t ==>
  alloca_frontier_inv ctx fn inst t
Proof
  strip_tac >> irule entry_root_zero_frontier >>
  goal_assum $ drule_at Any >> simp[] >>
  drule entry_vars_pc_only_frontier >>
  fs[initial_venom_state_rel_def]
QED
