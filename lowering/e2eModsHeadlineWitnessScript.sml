(* Apply the live module-list headlines to the linked fixture's lifecycle. *)
Theory e2eModsHeadlineWitness
Ancestors
  e2eModsWitness e2eModsDeployed e2eModsTopsDraft[qualified,ignore_grammar]
  e2eDeployHandoff

val [accepted, compiled, deploy_typed, _, deploy_bound] =
  CONJUNCTS linked_witness_deploy_premises
val [horizon_ok, deploy_within, call_within] =
  CONJUNCTS linked_witness_lifecycle_horizon
val [deploy_run, deploy_trace, survives, source_load, target_eq, call_machine] =
  CONJUNCTS linked_witness_deploy_handoff_facts

val horizon = rand (concl horizon_ok)
val deploy_hypotheses =
  [accepted, compiled, deploy_typed, linked_witness_deploy_entry]
val deploy_correct_hypotheses =
  deploy_hypotheses @ [deploy_bound, horizon_ok, deploy_within]
val _ = MATCH_MP (SPEC_ALL e2e_deploy_correctness_deployed_mods)
  (LIST_CONJ deploy_correct_hypotheses)
val deploy_handoff = MATCH_MP (SPEC_ALL e2e_deploy_handoff_mods)
  (LIST_CONJ (deploy_correct_hypotheses @ [deploy_run, survives]))

(* The handoff supplies a source gas filling. The constructor gives the
   same source machine and requests for every filling. *)
Theorem linked_witness_deployed_for_call:
  deployed_mods ^horizon linked_witness_mods linked_witness_exports
    linked_witness_runtime_bc linked_witness_am_call linked_witness_call_tx.target
Proof
  mp_tac deploy_handoff >>
  simp[deploy_trace, source_load, pairTheory.PAIR_EQ, target_eq, call_machine] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

val [_, _, source_typed, call_state, call_bound, call_storage, _] =
  CONJUNCTS linked_witness_call_premises
val call_entry = CONJUNCTS (CONJUNCT2
  (REWRITE_RULE [call_premises_deployed_mods]
    (LIST_CONJ [source_typed, call_state, call_storage])))
val call_hypotheses =
  [accepted, compiled, linked_witness_deployed_for_call] @ call_entry

val _ = MATCH_MP (SPEC_ALL vyper_call_correct_deployed_mods)
  (LIST_CONJ (call_hypotheses @ [call_bound, call_within]))

(* These checks discharge the gas theorems' hypotheses. Their conclusions
   still condition the OutOfGas claims on guards of the raised-gas runs. *)
val _ = MATCH_MP (SPEC_ALL e2eModsTopsDraftTheory.e2e_deploy_gas_sufficient_mods)
  (LIST_CONJ (deploy_hypotheses @ [horizon_ok]))
val _ = MATCH_MP (SPEC_ALL vyper_call_gas_sufficient_deployed_mods)
  (LIST_CONJ call_hypotheses)
