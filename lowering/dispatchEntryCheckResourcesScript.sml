Theory dispatchEntryCheckResources
Ancestors
  dispatchFrameDefs
  entryChecksProps fragExec loweringStateRelDefs
  moduleLoweringProps venomState venomMemProps abiAllocationHistory
  vyperLoweringCorrect ptrDiscipline venomMemDefs actualEntryAllocationFrame
  allocaFrontierBound allocaFrontierRoom exprLoweringProps fcgCorrectnessProof fcgDefs fcgPostorder venomInst
  contextCodegenRel venomWf arithmetic vyperCompiler list

Theorem dispatch_entry_frame_vars_pc_suffix:
  dispatch_entry_frame lo initial s /\ vars_pc_only s t ==>
  dispatch_entry_frame lo initial t
Proof
  simp[dispatch_entry_frame_def, vars_pc_only_def, venom_state_component_equality] >>
  rpt strip_tac >> fs[allocas_from_def, alloca_inv_def,
    allocas_non_overlapping_def, alloca_next_valid_def] >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem dispatch_entry_scalar_suffix_frame:
  dispatch_entry_frame lo initial s /\ vars_pc_only s t ==>
  dispatch_entry_frame lo initial t /\ t.vs_memory = s.vs_memory
Proof
  strip_tac >> drule_all dispatch_entry_frame_vars_pc_suffix >>
  simp[vars_pc_only_memory]
QED

Theorem registration_start_resources_at:
  dispatch_entry_frame lo initial s ==>
  s.vs_alloca_next = lo /\ alloca_inv s /\ allocas_from 0 s /\
  s.vs_call_ctx = initial.vs_call_ctx
Proof
  simp[dispatch_entry_frame_def, venom_state_component_equality]
QED

Theorem entry_checks_start_allocation_resources_at:
  dispatch_entry_frame lo initial s /\ abi_alloca_history code s /\ vars_pc_only s t ==>
  dispatch_entry_frame lo initial t /\ t.vs_alloca_next = lo /\
  alloca_inv t /\ abi_alloca_history code t
Proof
  strip_tac >> drule_all dispatch_entry_frame_vars_pc_suffix >>
  disch_then (fn frame =>
    assume_tac frame >> strip_assume_tac (MATCH_MP registration_start_resources_at frame)) >>
  metis_tac[abi_alloca_history_frame, vars_pc_only_allocas]
QED

Theorem entry_checks_pass_allocation_resources_at:
  compile_entry_checks min_cds pay st = ((),st') /\
  dispatch_entry_frame lo initial s /\ abi_alloca_history code s /\
  fresh_vars_wrt st s /\
  (pay \/ s.vs_call_ctx.cc_callvalue = 0w) /\
  min_cds <= LENGTH s.vs_call_ctx.cc_calldata /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) ==>
  frag_exec ctx st st' (\u. u = s)
    (\t. vars_pc_only s t /\ fresh_vars_wrt st' t /\
      (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s) /\
      dispatch_entry_frame lo initial t /\
      t.vs_alloca_next = lo /\ alloca_inv t /\ abi_alloca_history code t)
    (\r. F)
Proof
  strip_tac >> drule compile_entry_checks_pass >> simp[] >>
  disch_then (qspecl_then [`ctx`, `s`] mp_tac) >> simp[] >>
  disch_tac >>
  irule frag_exec_conseq >> goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac entry_checks_start_allocation_resources_at >> simp[]
QED

Theorem entry_root_frontier_at:
  ctx_wf ctx /\ wf_invoke_targets ctx /\ reachable_call_graph_acyclic ctx /\
  ctx.ctx_entry = SOME name /\
  venomInst$lookup_function name ctx.ctx_functions = SOME fn /\
  s.vs_alloca_next + remaining_alloca_budget (fn_insts fn) s <= unit_alloca_frame ctx ==>
  alloca_frontier_inv ctx fn inst s
Proof
  strip_tac >>
  `fn.fn_name = name` by metis_tac[lookup_function_result_name] >>
  `MEM fn ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fcg_is_reachable (fcg_analyze ctx) name` by
    (irule fcg_analyze_reachable_complete_proof >>
     simp[fcg_path_def, ctx_fn_names_def] >>
     metis_tac[lookup_function_mem]) >>
  simp[alloca_frontier_inv_def] >> conj_tac
  >- (rpt strip_tac >>
      `fcg_is_reachable (fcg_analyze ctx) g` by
        metis_tac[reachable_fcg_acyclic_tc_rank,
                  reachable_call_graph_acyclic_def] >>
      metis_tac[reachable_fcg_acyclic_no_reachable_cycle,
                reachable_call_graph_acyclic_def]) >>
  mp_tac (Q.INST [`a` |-> `name`] call_targets_card) >>
  simp_tac bool_ss [unit_alloca_budget_def, LET_THM] >> strip_tac >>
  qmatch_goalsub_abbrev_tac `s.vs_alloca_next + (b * frame + r) <= (1 + n) * frame` >>
  `b * frame <= n * frame` by (irule LESS_MONO_MULT >> simp[Abbr `b`, Abbr `n`]) >>
  `s.vs_alloca_next + r <= frame` by
    fs[Abbr `r`, Abbr `frame`, unit_alloca_frame_def, deploy_ctor_alloca_size_eq] >>
  simp_tac bool_ss [RIGHT_ADD_DISTRIB, MULT_LEFT_1] >> decide_tac
QED
