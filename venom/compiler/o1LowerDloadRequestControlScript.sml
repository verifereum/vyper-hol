(* Control clauses transport the abort-sensitive terminal observation unchanged. *)
Theory o1LowerDloadRequestControl
Ancestors
  o1LowerDloadRunner o1LowerDloadRequestRunner o1ContractLowerDloadSim reachableFnSim
  o1LowerDloadEndpointConsumer o1LowerDloadJointRelation
  o1LowerDloadOccurrence o1LowerDloadRunnerBoundary o1PassLift
  venomExecProofs venomExecSemantics venomWf venomInst contextCodegenRel
  venomState list arithmetic passSimulationDefs o1PassContract ptrDiscipline o1SafeUpto
Libs o1LowerDloadRunnerLib

val requestClauses = strip_conj (fst (dest_imp
  (concl ld_request_runner_induction)));
val requestPacket = fst (strip_comb (fst (dest_imp
  (concl ld_request_runner_packet_terminates))));
fun ld_whole th = SIMP_RULE bool_ss [gas_cut_whole]
  (Q.INST [`ncut` |-> `SUC (LENGTH vs.vs_gas_readings)`] th);

Theorem ld_request_runner_run_clause:
  ^(List.nth(requestClauses,2))
Proof
  qabbrev_tac `RR = ^requestPacket` >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[] >>
  ld_run_source_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn i s1` by
    (drule occ_frame_reachable_projection >> strip_tac >>
     metis_tac[o1LowerDloadRunnerBoundaryTheory.ld_runner_enters_before_decode]) >>
  ld_run_entry_tac >>
  ld_run_cases_tac
QED

Resume ld_request_runner_run_clause[halt]:
  ld_run_halt_tac
QED
Resume ld_request_runner_run_clause[abort]:
  ld_run_abort_tac
QED
Resume ld_request_runner_run_clause[return]:
  ld_run_return_tac
QED
Resume ld_request_runner_run_clause[branch]:
  ld_run_branch_entry_tac ld_run_enters >> ld_run_branch_consume_tac
QED
Finalise ld_request_runner_run_clause

Theorem ld_request_runner_step_clause:
  ^(List.nth(requestClauses,0))
Proof
  qabbrev_tac `RR = ^requestPacket` >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[] >>
  `ptr_discipline_upto F lo (SUC (LENGTH vs.vs_gas_readings)) C vs` by
    fs[o1_safe_upto_def, o1_ptr_safe_upto_def] >>
  drule_at (Pat `terminates _`) ld_terminating_invoke_inversion >>
  disch_then (qspecl_then [`s`, `fuel`, `inst`, `C`] mp_tac) >>
  simp[] >> strip_tac >>
  `?sn. enters_block fn' cs sn` by metis_tac[ld_run_enters] >>
  drule_all (ld_whole lower_dload_stage_invoke_entry) >> strip_tac >>
  qpat_x_assum `enters_block fn' cs sn` kall_tac >>
  first_x_assum (drule_all_then strip_assume_tac o
    SIMP_RULE bool_ss [PULL_EXISTS]) >>
  gvs[] >>
  qpat_x_assum `RR _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `RR`] >> strip_tac
  >- suspend "return"
  >- suspend "halt"
  >> suspend "abort"
QED

Resume ld_request_runner_step_clause[return]:
  `wf_function fn` by
    (drule ld_joint_source >>
     disch_then (strip_assume_tac o MATCH_MP occ_frame_reachable_annotation) >>
     fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  `cs.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address` by
    metis_tac[ld_setup_callee_call_ctx] >>
  drule_at (Pat `ld_joint_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
    (SIMP_RULE bool_ss [PULL_EXISTS] (ld_whole ld_return_endpoint_consume)) >>
  simp[] >> disch_then (drule_all_then strip_assume_tac) >>
  `s1.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address` by
    (qpat_x_assum `bind_outputs _ jr.iret_values _ = _` kall_tac >>
     qspec_then `\u. u.vs_call_ctx.cc_address` mp_tac
       venomInstProofs1Theory.bind_outputs_preserves >>
     simp[update_var_def] >> disch_then drule >>
     simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `step_inst fuel C' inst t = OK t1'` by simp[Once step_inst_def] >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[]
QED
Resume ld_request_runner_step_clause[halt]:
  simp[Once step_inst_def] >> simp[Once step_inst_def] >> gvs[]
QED
Resume ld_request_runner_step_clause[abort]:
  simp[Once step_inst_def] >> simp[Once step_inst_def] >> gvs[]
QED
Finalise ld_request_runner_step_clause
