Theory e2eCallTraceBound
Ancestors
  arithmetic list option pair sum relation callTrace
  vfmExecution vfmExecutionProp vfmDecreasesGas vfmAccountFrame
  vfmTransactionFrame[ignore_grammar]

Theorem step_unused_gas[local]:
  s.contexts <> [] /\ step s = (r, s') ==>
  s'.contexts <> [] /\
  unused_gas (MAP FST s'.contexts) <= unused_gas (MAP FST s.contexts) /\
  (ISL r /\ LENGTH s.contexts <= LENGTH s'.contexts ==>
   unused_gas (MAP FST s'.contexts) < unused_gas (MAP FST s.contexts))
Proof
  strip_tac >>
  mp_tac (Q.SPEC `s` (REWRITE_RULE [decreases_gas_cred_def]
    decreases_gas_cred_step)) >>
  Cases_on `r` >> simp[contexts_weight_def, LEX_DEF] >> decide_tac
QED

(* A new entry or pending request costs at least one gas. Returning to a
   pending request converts it to an entry and uses the same credit. *)
Theorem observe_trace_budget[local]:
  s.contexts <> [] /\ step s = (r, s') ==>
  LENGTH (observe d s (r,s') obs).entries +
  (if IS_SOME (observe d s (r,s') obs).pending then 1 else 0) +
  unused_gas (MAP FST s'.contexts) <=
  LENGTH obs.entries + (if IS_SOME obs.pending then 1 else 0) +
  unused_gas (MAP FST s.contexts)
Proof
  strip_tac >> drule_all step_unused_gas >> strip_tac >>
  simp[observe_def] >> BasicProvers.every_case_tac >>
  gvs[LENGTH_APPEND] >> decide_tac
QED

Theorem frame_obs_tr_trace_budget[local]:
  !d obs s r s'. s.contexts <> [] /\ step s = (r,s') ==>
    LENGTH (frame_obs_tr d obs s (r,s')).entries <=
    LENGTH obs.entries + (if IS_SOME obs.pending then 1 else 0) +
    unused_gas (MAP FST s.contexts)
Proof
  recInduct frame_obs_tr_ind >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  drule_all observe_trace_budget >>
  disch_then (qspecl_then [`obs`, `d`] assume_tac) >>
  simp[Once frame_obs_tr_def] >> IF_CASES_TAC >-
    (irule LESS_EQ_TRANS >>
     qexists_tac `LENGTH (observe d s (r,s') obs).entries +
       (if IS_SOME (observe d s (r,s') obs).pending then 1 else 0) +
       unused_gas (MAP FST s'.contexts)` >>
     fs[]) >>
  `s'.contexts <> []` by (drule_all step_unused_gas >> simp[]) >>
  first_x_assum (qspec_then `observe d s (r,s') obs` mp_tac) >>
  Cases_on `step s'` >> fs[] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem call_trace_length_le_unused_gas[local]:
  s.contexts <> [] ==>
  LENGTH (call_trace s) <= unused_gas (MAP FST s.contexts)
Proof
  strip_tac >> simp[call_trace_def, frame_obs_def] >>
  Cases_on `step s` >>
  drule_all (Q.SPECL [`LENGTH s.contexts`,
    `<| entries := []; readings := []; pending := NONE |>`]
    frame_obs_tr_trace_budget) >>
  simp[]
QED

Theorem run_call_reaches_call_trace_length:
  s.contexts <> [] /\ run_call_reaches s e ==>
  LENGTH (call_trace e) <= unused_gas (MAP FST s.contexts)
Proof
  strip_tac >>
  `e.contexts <> [] /\
   unused_gas (MAP FST e.contexts) <= unused_gas (MAP FST s.contexts)` by
    (irule (BETA_RULE (Q.INST
       [`Q` |-> `\st. st.contexts <> [] /\
         unused_gas (MAP FST st.contexts) <= unused_gas (MAP FST s.contexts)`,
        `es` |-> `s`, `s` |-> `e`] run_call_reaches_inv)) >>
     simp[] >> rpt gen_tac >> strip_tac >>
     drule_all step_unused_gas >> strip_tac >> simp[] >>
     metis_tac[LESS_EQ_TRANS]) >>
  drule call_trace_length_le_unused_gas >> metis_tac[LESS_EQ_TRANS]
QED

Theorem run_create_call_trace_bound:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) /\
  run_call_reaches s e ==>
  LENGTH (call_trace e) < 2 ** 64
Proof
  strip_tac >> drule run_create_gas_budget >> strip_tac >>
  `s.contexts <> []` by (Cases_on `s.contexts` >> fs[]) >>
  drule_all run_call_reaches_call_trace_length >>
  metis_tac[LESS_EQ_LESS_TRANS]
QED
