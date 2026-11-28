(* Boundary facts for the one-outcome CREATE request-cut trial. *)
Theory createRulesRequestCutTrial
Ancestors
  e2eRequestCutDefs venomExecSemantics venomCallOracleDefs venomInst venomState
  vyperCreate vyperValue vyperCallOutcome vyperRuntimeAccounts
  vyperStorageFootprint vyperState extCallOracle vfmExecution words list arithmetic

(* A failed CREATE records an outcome and adopts the request's snapshot. *)
Theorem failed_create_padding_trace:
  accounts_runtime_well_typed st.accounts ==>
  let rq = create_outcome_request CreateCall value code st in
  let padded = st with outcomes := SOME [failed_outcome rq] in
  let (result, after) = create_oracle_result NONE value code F padded in
  result = INL (Value (AddressV 0w)) /\
  after.gas_obs = st.gas_obs /\
  after.storage_trace =
    st.storage_trace ++
    [StorageOutcome rq (failed_outcome rq);
     StorageBackend st.accounts st.tStorage]
Proof
  simp[create_oracle_result_def, take_create_outcome_def, take_outcome_def,
       create_outcome_request_def, computed_precompile_def, failed_outcome_def,
       adopt_call_outcome_equation, APPEND_ASSOC]
QED

Theorem failed_create_padding_horizon:
  (valid_horizon cx st0 H
     (obs ++ [StorageOutcome rq (failed_outcome rq);
              StorageBackend st.accounts st.tStorage]) <=>
   valid_horizon cx st0 H obs /\ storage_well_formed_on cx st (FST H))
Proof
  `storage_well_formed_on cx
     (empty_state with <|accounts := st.accounts; tStorage := st.tStorage|>)
     (FST H) <=> storage_well_formed_on cx st (FST H)` by
    (irule storage_well_formed_on_backends >> simp[]) >>
  simp[valid_horizon_def, storage_observations_ok_def,
       storage_trace_regions_def, storage_trace_locks_def, storage_roots_fit_def,
       storage_trace_backends_well_formed_def, MAP_APPEND, FLAT_APPEND,
       EVERY_APPEND, AC CONJ_ASSOC CONJ_COMM]
QED

Theorem failed_create_padding_empty_horizon:
  valid_horizon cx st0 ([], []) obs ==>
  valid_horizon cx st0 ([], [])
    (obs ++ [StorageOutcome rq (failed_outcome rq);
             StorageBackend (st:evaluation_state).accounts st.tStorage])
Proof
  simp[failed_create_padding_horizon, storage_well_formed_on_def]
QED

(* The prefix arm of S1 needs a further outcome at the larger cut. *)
Theorem last_failed_create_has_no_next_cut:
  pre ++ [StorageOutcome rq (failed_outcome rq);
          StorageBackend st.accounts st.tStorage] =
    next ++ StorageOutcome next_rq outcome :: rest ==>
  recorded_outcomes_count next < SUC (recorded_outcomes_count pre)
Proof
  disch_then (mp_tac o AP_TERM ``recorded_outcomes_count``) >>
  simp[recorded_outcomes_count_def, FILTER_APPEND_DISTRIB] >> decide_tac
QED

Theorem clipped_create_request_count:
  inst.inst_outputs = [out] /\ s.vs_outcomes = [] ==>
  ?t. exec_create inst s value offset sz salt = Abort ExHalt_abort t /\
      t.vs_requests = s.vs_requests
Proof
  strip_tac >>
  qexists_tac `halt_state (set_returndata [] s)` >>
  simp[exec_create_abort_iff, halt_state_def, set_returndata_def]
QED

(* The request is built before the outcome is consumed. *)
Theorem padded_create_request_step:
  inst.inst_outputs = [out] /\ w2n sz <= 2 * max_code_size /\
  rq = venom_create_request s value offset sz salt ==>
  ?t. exec_create inst (s with vs_outcomes := [failed_outcome rq])
        value offset sz salt = OK t /\
      t.vs_requests = s.vs_requests ++ [rq] /\
      t.vs_memory = s.vs_memory /\
      t.vs_gas_readings = s.vs_gas_readings
Proof
  strip_tac >> gvs[] >>
  simp[exec_create_def, venom_create_request_def, venomStateTheory.read_memory_def,
       take_outcome_def, computed_precompile_def, record_request_def,
       update_var_def] >>
  Cases_on `salt` >> simp[venomStateTheory.read_memory_def]
QED
