(* Apply the live module-list headlines to the linked fixture's lifecycle. *)
Theory e2eModsHeadlineWitness
Ancestors
  e2eModsSourceBoundary
  e2eModsWitness e2eModsDeployed e2eModsTopsDraft[qualified,ignore_grammar]
  e2eDeployHandoff e2eWitnessTrace e2eModsDefs e2eDeployModsDefs
  e2eDefs e2eDeployed callTrace frameGas immSectionDead vfmConstants
Libs
  computeLib cv_transLib finite_mapLib

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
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
    linked_witness_runtime_bc linked_witness_am_call
    linked_witness_call_tx.target linked_witness_call_tx.target
Proof
  mp_tac deploy_handoff >>
  simp[deploy_trace, source_load, pairTheory.PAIR_EQ, target_eq, call_machine] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

val [_, _, source_typed, call_state, call_bound, _, _] =
  CONJUNCTS linked_witness_call_premises
val provider_code = prove
  (``(lookup_account linked_witness_call_tx.target linked_witness_es_call.rollback.accounts).code =
     (FST (HD linked_witness_es_call.contexts)).msgParams.code``,
   simp[linked_witness_es_call_def, e2eWitnessComputeTheory.p23_es_call_of_def,
        LET_THM, e2eWitnessComputeTheory.p23_frame_def, linked_witness_call_tx_def,
        e2eWitnessComputeTheory.p23_call_tx_def, vyperContextTheory.empty_call_txn_def])

Triviality linked_witness_call_entry:
  call_tx_well_typed linked_witness_call_tx /\
  call_entry_rel linked_witness_call_tx.target linked_witness_am_call
    linked_witness_call_tx linked_witness_es_call
Proof
  mp_tac (LIST_CONJ [source_typed, call_state, provider_code]) >>
  simp[call_state_rel_mods_def, call_entry_rel_def, source_typing_ok_mods_def] >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`ctxt`, `rb`, `rest`] >> fs[] >>
  qpat_assum `(ctxt,rb)::rest = linked_witness_es_call.contexts`
    (fn th => simp[NoAsms, GSYM th]) >>
  qexists_tac `d` >> first_assum ACCEPT_TAC
QED

val call_hypotheses =
  [accepted, compiled, linked_witness_deployed_for_call] @ CONJUNCTS linked_witness_call_entry

val _ = MATCH_MP (SPEC_ALL vyper_call_correct_deployed_mods)
  (LIST_CONJ (call_hypotheses @ [call_bound, call_within]))

Triviality linked_witness_frames_well_formed:
  wf_state linked_witness_es_deploy /\ wf_state linked_witness_es_call
Proof
  conj_tac
  >- (mp_tac linked_witness_deploy_entry >>
      rw[deploy_entry_rel_mods_def, evm_state_ok_def]) >>
  mp_tac call_state >> rw[call_state_rel_mods_def, evm_state_ok_def]
QED

(* Check the actual initcode and installed runtime, including their data. *)
fun witness_traces well_formed code_at_entry =
  let
    val code = rhs (concl code_at_entry)
    val concrete_code = cv_eval code
    val parsed = cv_eval ``parse_code 0 FEMPTY ^code``
    val code_length = (REWRITE_CONV [concrete_code] THENC EVAL) ``LENGTH ^code``
    val no_calls = EQT_ELIM ((REWRITE_CONV
      [parsed, code_length, rich_listTheory.COUNT_LIST_GENLIST] THENC EVAL) ``
      EVERY (\pc. ~MEM (FLOOKUP (parse_code 0 FEMPTY ^code) pc)
        [SOME Call; SOME StaticCall; SOME DelegateCall; SOME Create; SOME Create2])
        (COUNT_LIST (LENGTH ^code))``)
  in
    MATCH_MP (SPEC_ALL call_trace_empty_without_call_opcodes)
      (LIST_CONJ [well_formed, code_at_entry, no_calls])
  end

val [deploy_wf, call_wf] = CONJUNCTS linked_witness_frames_well_formed
val [deploy_code, call_code] = CONJUNCTS linked_witness_entry_code
val raised_deploy_trace = CONJUNCT2 (witness_traces deploy_wf deploy_code)
val [call_trace_at_entry, raised_call_trace] = CONJUNCTS
  (witness_traces call_wf call_code)

Theorem linked_witness_call_added_gas_guards:
  !g'.
    call_within_mods ^horizon linked_witness_mods linked_witness_exports
      linked_witness_am_call linked_witness_call_tx
      (add_frame_gas g' linked_witness_es_call) /\
    (!f vals.
      calldata_dispatch_mods linked_witness_mods linked_witness_exports
        linked_witness_call_tx.calldata = SOME (f, vals) ==>
      (!obs. ~gas_source_exempt_mods linked_witness_mods
        (linked_witness_call_tx with <| function_name := f; args := vals |>)
        (call_external
          (SOME (MAP SND (call_trace (add_frame_gas g' linked_witness_es_call))))
          obs linked_witness_am_call
          (linked_witness_call_tx with <| function_name := f; args := vals |>))) /\
      LENGTH (call_trace (add_frame_gas g' linked_witness_es_call)) < 2 ** 64)
Proof
  gen_tac >> conj_tac
  >- (mp_tac call_within >>
      simp[call_within_mods_def, call_trace_at_entry, raised_call_trace]) >>
  simp[linked_witness_getter_source, raised_call_trace,
       gas_source_exempt_mods_def, source_exempt_mods_def]
QED

Theorem linked_witness_deploy_added_gas_guards:
  !g'.
    deploy_within_mods ^horizon linked_witness_mods linked_witness_exports
      linked_witness_initial_machine linked_witness_deploy_tx
      (add_frame_gas g' linked_witness_es_deploy) /\
    (!obs. ~deploy_gas_source_exempt_mods linked_witness_mods
      (load_contract
        (SOME (MAP SND (call_trace (add_frame_gas g' linked_witness_es_deploy))))
        obs linked_witness_initial_machine linked_witness_deploy_tx
        linked_witness_mods linked_witness_exports)) /\
    LENGTH (call_trace (add_frame_gas g' linked_witness_es_deploy)) < 2 ** 64
Proof
  gen_tac >> conj_tac
  >- (mp_tac deploy_within >>
      simp[deploy_within_mods_def, deploy_trace, raised_deploy_trace]) >>
  simp[raised_deploy_trace, source_load, deploy_gas_source_exempt_mods_def,
       deploy_source_exempt_mods_def]
QED

val deploy_code_fits = EQT_ELIM ((REWRITE_CONV [imm_len_mods_def] THENC EVAL) ``
  ~(max_code_size < LENGTH linked_witness_runtime_bc + imm_len_mods linked_witness_mods)``)

val deploy_single = EQT_ELIM (SIMP_CONV (srw_ss()) [linked_witness_es_deploy_def]
  ``LENGTH linked_witness_es_deploy.contexts = 1``)
val deploy_gas = MATCH_MP
  (SPEC_ALL e2eModsTopsDraftTheory.e2e_deploy_gas_sufficient_mods_single_frame)
  (LIST_CONJ (deploy_hypotheses @ [deploy_single, horizon_ok]))
val call_gas = MATCH_MP (SPEC_ALL vyper_call_gas_sufficient_deployed_mods)
  (LIST_CONJ call_hypotheses)

Theorem linked_witness_call_no_out_of_gas:
  ?g. !g'. g <= g' ==>
    ~frame_raises (add_frame_gas g' linked_witness_es_call) OutOfGas
Proof
  mp_tac call_gas >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> gen_tac >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  first_x_assum (fn conditional => ACCEPT_TAC
    (MATCH_MP conditional (Q.SPEC `g'` linked_witness_call_added_gas_guards)))
QED

Theorem linked_witness_deploy_no_out_of_gas:
  ?g. !g'. g <= g' ==>
    ?r es'. run_call (add_frame_gas g' linked_witness_es_deploy) = SOME (r, es') /\
      r <> INR (SOME OutOfGas)
Proof
  mp_tac deploy_gas >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> gen_tac >> strip_tac >>
  first_x_assum (drule_then
    (qx_choosel_then [`r`, `es'`] strip_assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >>
  qspec_then `g'` strip_assume_tac linked_witness_deploy_added_gas_guards >>
  metis_tac[deploy_code_fits]
QED
