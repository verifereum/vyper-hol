Theory createHaltWindowInduction
Ancestors
  jointRequestCut frameJointTrace extCallOracle list rich_list

Theorem create_window_outcome_left:
  !vs0 C q0 evs qs stk PG G tn fn' inst' t oms om hs h fuel' t' k
   j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel' C inst' t = OK t' /\ k < LENGTH t'.vs_requests /\
    joint_trace vs0 C q0 evs qs (JointConfig stk PG G tn fn' inst' t oms om hs h) /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 ==>
    k - LENGTH s0.vs_requests < LENGTH s0.vs_outcomes
Proof
  rpt gen_tac >> strip_tac >>
  `t.vs_outcomes <> []` by
    metis_tac[SIMP_RULE (srw_ss()) [record_request_def]
      recording_step_has_outcome] >>
  fs[joint_trace_def] >>
  drule_all joint_chain_split >> strip_tac >>
  `EL j0 (q0::qs) = u` by
    (qpat_assum `joint_chain C q0 (TAKE j0 evs) _ u`
       (mp_tac o MATCH_MP joint_chain_endpoint) >>
     simp[] >> Cases_on `j0` >> gvs[EL_TAKE]) >>
  `u = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0` by
    metis_tac[] >>
  qpat_assum `joint_chain C u (DROP j0 evs) _ _`
    (mp_tac o MATCH_MP (SIMP_RULE (srw_ss()) [record_request_def]
      joint_chain_recorded_oracle_drop)) >>
  simp[] >> strip_tac >> fs[DROP_EQ_NIL]
QED
