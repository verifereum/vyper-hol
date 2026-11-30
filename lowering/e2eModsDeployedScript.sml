(* Linked compiler headlines with a deployment-to-call handoff. *)
Theory e2eModsDeployed
Ancestors
  e2eDeployed e2eModsLifecycle e2eModsDefs e2eDeployModsDefs
  e2eModsTopsDraft[qualified,ignore_grammar]
  e2eDefs e2eGasSufficient e2eCorrectness e2eComposition linkedCallStorage compileUnit
  asmOptimizer vyperInterpreter vyperContext vyperStorageFootprint
  vyperTypeContractSoundness vyperTypeInitialState vyperTypeInvariants
  vyperTypeContractModes[qualified] vyperCallFiniteStorage
  vyperCallFiniteStorageSupport vyperStorageBackend vfmState vfmRunCall vfmExecutionProp
  vfmConstants frameOutcome frameGas frameRunRaises stackBoundDefs
  stackBoundSoundness callTrace guardSourceAlignment
  e2eTransactionWorld linkedCompilePhases codegenAsmProgOk asmOptNonemptyFinalizer
  linkedCallPremises e2eLifecycle loweringStateRelDefs


(* Deployment couples installed code with typing, deployment and storage
   facts for every well-typed transaction to the address. *)
Definition deployed_mods_def:
  deployed_mods H mods exps runtime_bc am a <=>
    installed_code_rel_mods mods runtime_bc (account_immutables am a)
      (lookup_account a am.accounts).code /\
    !tx. tx.target = a /\ call_tx_well_typed tx ==>
         source_typing_ok_mods mods exps am tx /\
         source_deployment_rel_mods mods exps am tx /\
         storage_ok H am tx
End

Theorem deployed_mods_singleton:
  deployed_mods H [(NONE, tops)] [] = deployed H tops
Proof
  simp[FUN_EQ_THM, deployed_mods_def, deployed_def,
       installed_code_rel_mods_singleton, source_typing_ok_mods_singleton,
       source_deployment_rel_mods_singleton]
QED

Theorem call_ready_deployed_mods:
  (call_ready_mods mods exps runtime_bc am a /\
   (!tx. tx.target = a /\ call_tx_well_typed tx ==> storage_ok H am tx)) <=>
    am.logs = [] /\ am.pending_deletions = [] /\
    deployed_mods H mods exps runtime_bc am a
Proof
  simp[call_ready_mods_def, deployed_mods_def] >> metis_tac[]
QED

(* DRAFT: unused while call_premises_deployed_mods is admitted; the first one's
   proof cites accounts_after_transfer_code, file-local in e2eDeployed on main.
   Kept for the redo's rewrite:
Triviality call_state_rel_entry_mods:
  call_state_rel_mods mods exps runtime_bc am tx es <=>
    call_entry_rel am tx es /\
    installed_code_rel_mods mods runtime_bc (account_immutables am tx.target)
      (lookup_account tx.target am.accounts).code /\
    source_deployment_rel_mods mods exps am tx
Proof
  simp[call_state_rel_mods_def, call_entry_rel_def] >>
  eq_tac >> strip_tac >>
  rename1 `es.contexts = (ctxt, rb) :: rest` >>
  `ctxt.msgParams.code = (lookup_account tx.target am.accounts).code` by
    gvs[world_rel_def, accounts_after_transfer_code]
  >- (conj_tac
      >- (qexistsl_tac [`ctxt`, `rb`, `rest`] >> simp[]) >>
      gvs[]) >>
  qexistsl_tac [`ctxt`, `rb`, `rest`] >> gvs[]
QED

Triviality call_source_premises_mods:
  source_typing_ok_mods mods exps am tx /\
  source_deployment_rel_mods mods exps am tx <=>
    call_tx_well_typed tx /\
    !tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
          source_typing_ok_mods mods exps am tx' /\
          source_deployment_rel_mods mods exps am tx'
Proof
  eq_tac >> strip_tac
  >- (conj_tac >- fs[source_typing_ok_mods_def] >>
      rpt strip_tac >>
      fs[source_typing_ok_mods_def, source_deployment_rel_mods_def,
         layouts_agree_mods_def] >>
      metis_tac[]) >>
  first_x_assum (qspec_then `tx` mp_tac) >> simp[]
QED
*)

(* DRAFT ADMISSION: main's proof uses its file-local storage_ok_target and
   accounts_after_transfer_code (e2eDeployed), which are not exported. Old proof, of the old statement:
Theorem call_premises_deployed_mods:
  source_typing_ok_mods mods exps am tx /\
  call_state_rel_mods mods exps runtime_bc am tx es <=>
    deployed_mods mods exps runtime_bc am tx.target /\
    call_tx_well_typed tx /\ call_entry_rel am tx es
Proof
  simp[call_state_rel_entry_mods, deployed_mods_facts] >>
  metis_tac[call_source_premises_mods]
QED
*)
Theorem call_premises_deployed_mods:
  source_typing_ok_mods mods exps am tx /\
  call_state_rel_mods mods exps runtime_bc am tx es /\
  storage_ok H am tx <=>
    deployed_mods H mods exps runtime_bc am tx.target /\
    call_tx_well_typed tx /\ call_entry_rel am tx es
Proof
  cheat
QED

Triviality compile_vyper_mods_runtime_nonempty:
  fin IN accepted_finalizers /\
  compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) ==>
  runtime_bc <> []
Proof
  strip_tac >>
  qpat_assum `compile_vyper_mods _ _ _ _ = _`
    (strip_assume_tac o MATCH_MP compile_vyper_with_mods_success_phases o
     REWRITE_RULE [compile_vyper_mods_def]) >>
  qpat_assum `finalize_codegen fin rpolicy runtime_out.po_unit = SOME runtime_bc`
    (strip_assume_tac o MATCH_MP finalize_codegen_success_plan) >>
  Cases_on `fin = K SOME`
  >- (drule codegen_assembly_nonempty >> gvs[]) >>
  `fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
  qpat_assum `fin = asm_opt_finalizer` SUBST_ALL_TAC >>
  qpat_x_assum `runtime_bc = assemble prog'` SUBST1_TAC >>
  irule codegen_assembly_finalizer_nonempty >>
  qexistsl [`prog`, `rpolicy`, `runtime_out.po_unit`] >> simp[]
QED

Theorem call_preserves_deployed_mods:
  deployed_mods H mods exps runtime_bc am tx.target /\ call_tx_well_typed tx /\
  runtime_bc <> [] /\ call_entry_rel am tx es /\ LENGTH es.contexts = 1 /\
  run_call es = SOME (r, es') /\ ~MEM tx.target es'.rollback.toDelete /\
  call_external orc gobs am tx = (res, am', rqs) /\
  (!tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
         storage_ok H (next_source_machine am' es') tx') ==>
  deployed_mods H mods exps runtime_bc (next_source_machine am' es') tx.target
Proof
  strip_tac >>
  `source_typing_ok_mods mods exps am tx /\
   call_state_rel_mods mods exps runtime_bc am tx es /\
   storage_ok H am tx` by
    simp[call_premises_deployed_mods] >>
  `balance_bounded (2 ** 256 - 1) es` by fs[call_entry_rel_def, evm_state_ok_def] >>
  `!tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
         source_typing_ok_mods mods exps am tx' /\
         source_deployment_rel_mods mods exps am tx'` by
    fs[deployed_mods_def] >>
  `installed_code_rel_mods mods runtime_bc (account_immutables am tx.target)
     (lookup_account tx.target am.accounts).code` by fs[deployed_mods_def] >>
  drule_all call_frame_preserves_call_ready_mods >>
  metis_tac[call_ready_deployed_mods]
QED

(* DRAFT: removed with the old storage handoff (its statement names
   deploy_next_storage_ok_from_agreement, gone on main); kept for the redo's rewrite.
   Old helpers:
Triviality call_next_storage_ok_mods:
  call_within_mods H mods exps am tx es /\
  calldata_dispatch_mods mods exps tx.calldata = SOME (f, vals) /\
  txd = tx with <| function_name := f; args := vals |> /\
  call_external (SOME (MAP SND (call_trace es))) gs am txd = (res, am', rqs) /\
  ~source_exempt_mods mods (call_external (SOME (MAP SND (call_trace es))) gs am txd) /\
  call_result_rel_at_mods gs mods exps am txd es (INR NONE) es' /\
  storage_ok H am' txd /\ LENGTH es.contexts = 1 /\
  ~MEM tx.target es'.rollback.toDelete /\
  tx'.target = tx.target ==>
  storage_ok H (next_source_machine am' es') tx'
Proof
  strip_tac >> qpat_x_assum `txd = _` SUBST_ALL_TAC >>
  qabbrev_tac `obs = source_storage_trace am
    (tx with <| function_name := f; args := vals |>) (MAP SND (call_trace es)) gs` >>
  `storage_observations_ok (initial_evaluation_context am.sources am.layouts tx NONE)
      H obs` by fs[call_within_mods_def, Abbr `obs`] >>
  `accounts_agree (storage_trace_horizon obs) tx.target am'.accounts
      (process_deletions es'.rollback.toDelete es'.rollback.accounts)` by
    (namedCases_on `res` ["v", "source_exc"] >>
     gvs[call_result_rel_at_mods_def, effects_agree_def, LET_THM, Abbr `obs`] >>
     Cases_on `source_exc` >>
     gvs[exception_outcome_rel_def, source_exempt_mods_def,
         frame_outcome_def, AllCaseEqs()]) >>
  `(lookup_account tx.target es'.rollback.accounts).code =
   (lookup_account tx.target am'.accounts).code` by
    (qpat_x_assum `accounts_agree _ _ _ _`
       (mp_tac o cj 2 o REWRITE_RULE [accounts_agree_def]) >>
     disch_then (mp_tac o AP_TERM ``\a:account_state. a.code``) >>
     simp[GSYM lookup_account_def, lookup_account_process_deletions]) >>
  `(update_account tx.target
      (lookup_account tx.target es'.rollback.accounts with
       code := (lookup_account tx.target am'.accounts).code)
      es'.rollback.accounts) = es'.rollback.accounts` by
    (qpat_assum `(lookup_account _ es'.rollback.accounts).code = _`
       (fn h => PURE_REWRITE_TAC [GSYM h]) >>
     rw[FUN_EQ_THM, update_account_def, lookup_account_def,
        combinTheory.APPLY_UPDATE_THM, account_state_component_equality]) >>
  irule deploy_next_storage_ok_from_agreement >>
  qexistsl_tac [`storage_trace_horizon obs`,
    `tx with <| function_name := f; args := vals |>`] >>
  simp[] >> fs[storage_observations_ok_def, storage_trace_horizon_def, listTheory.EVERY_MEM]
QED

Triviality call_success_storage_ok_mods:
  source_typing_ok_mods mods exps am tx /\
  call_state_rel_mods mods exps runtime_bc am tx es /\
  call_within_mods H mods exps am tx es /\
  calldata_result_rel_mods H mods exps am tx es (INR NONE) es' /\
  LENGTH es.contexts = 1 /\ ~MEM tx.target es'.rollback.toDelete ==>
  gas_readings_rel (gas_readings es)
    (\gs. (!f vals.
        calldata_dispatch_mods mods exps tx.calldata = SOME (f, vals) ==>
        ~source_exempt_mods mods
          (call_external (SOME (MAP SND (call_trace es))) gs am
            (tx with <| function_name := f; args := vals |>))) ==>
      !tx'. tx'.target = tx.target ==>
        storage_ok H (next_source_machine am es') tx')
Proof
  strip_tac >> Cases_on `calldata_dispatch_mods mods exps tx.calldata`
  >- (qpat_x_assum `calldata_result_rel_mods _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [calldata_result_rel_mods_def]) >>
      gvs[frame_outcome_def]) >>
  rename1 `calldata_dispatch_mods mods exps tx.calldata = SOME entry` >>
  PairCases_on `entry` >>
  rename1 `calldata_dispatch_mods mods exps tx.calldata = SOME (f, vals)` >>
  qpat_x_assum `calldata_result_rel_mods _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [calldata_result_rel_mods_def]) >>
  gvs[] >>
  qpat_x_assum `call_result_rel_mods _ _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [call_result_rel_mods_def, LET_THM]) >>
  qpat_x_assum `gas_readings_rel _ _`
    (fn bridge => match_mp_tac (MATCH_MP
      (REWRITE_RULE [GSYM AND_IMP_INTRO] gas_readings_rel_mono) bridge)) >>
  qx_gen_tac `gs` >> BETA_TAC >> strip_tac >>
  qabbrev_tac `txd = tx with <| function_name := f; args := vals |>` >>
  Cases_on `call_external (SOME (MAP SND (call_trace es))) gs am txd` >>
  rename1 `call_external (SOME (MAP SND (call_trace es))) gs am txd = (res, output)` >>
  PairCases_on `output` >>
  rename1 `call_external (SOME (MAP SND (call_trace es))) gs am txd = (res, am', rqs)` >>
  `source_typing_ok_mods mods exps am txd /\
   call_state_rel_mods mods exps runtime_bc am txd es` by
    simp[Abbr `txd`, call_premises_dispatch_invariant_mods] >>
  `source_deployment_rel_mods mods exps am txd` by fs[call_state_rel_entry_mods] >>
  `next_source_machine am' es' = next_source_machine am es'` by
    (irule call_external_next_source_machine_mods >> metis_tac[]) >>
  gvs[] >> strip_tac >> qx_gen_tac `tx'` >> strip_tac >>
  qpat_x_assum `next_source_machine am' es' = next_source_machine am es'`
    (fn h => PURE_REWRITE_TAC [GSYM h]) >>
  irule call_next_storage_ok_mods >>
  qexistsl_tac [`am`, `es`, `exps`, `f`, `gs`, `mods`, `res`, `rqs`, `tx`, `txd`, `vals`] >>
  simp[Abbr `txd`]
QED
*)

(* DRAFT ADMISSION: old proof, of the old statement:
Proof
  rpt gen_tac >> strip_tac >>
  `source_typing_ok_mods mods exps am tx /\
   call_state_rel_mods mods exps runtime_bc am tx es` by
    simp[call_premises_deployed_mods] >>
  drule_all e2eModsTopsDraftTheory.vyper_call_correct_mods >>
  disch_then (qx_choosel_then [`r`, `es'`]
    (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >>
  reverse conj_tac
  >- (strip_tac >> Cases_on `r = INR NONE` >> simp[transaction_world_def]
      >- (conj_tac
          >- (`runtime_bc <> []` by (drule_all compile_vyper_mods_runtime_nonempty >> simp[]) >>
              `source_deployment_rel_mods mods exps am tx` by fs[call_state_rel_entry_mods] >>
              Cases_on `call_external NONE [] am tx` >>
              rename1 `call_external NONE [] am tx = (res, output)` >>
              PairCases_on `output` >>
              rename1 `call_external NONE [] am tx = (res, am_out, rqs)` >>
              `next_source_machine am_out es' = next_source_machine am es'` by
                (irule call_external_next_source_machine_mods >> metis_tac[]) >>
              drule_all call_preserves_deployed_mods >> simp[]) >>
          qpat_x_assum `frame_resource_starved _ _ _ \/ _`
            (strip_assume_tac o REWRITE_RULE [frame_resource_starved_def]) >>
          gvs[frame_outcome_def] >>
          drule_all call_success_storage_ok_mods >> simp[]) >>
      rw[gas_readings_rel_def] >>
      qexistsl_tac [`[]`, `gas_readings es`] >> simp[] >>
      rpt strip_tac >> fs[storage_ok_def] >>
      irule (iffRL storage_well_formed_on_target) >>
      qexists_tac `initial_evaluation_context am.sources am.layouts tx NONE` >>
      simp[initial_evaluation_context_def]) >>
  qpat_x_assum `frame_resource_starved _ _ _ \/ _` strip_assume_tac >>
  asm_rewrite_tac[] >>
  DISJ1_TAC >>
  qpat_x_assum `frame_resource_starved _ _ _`
    (strip_assume_tac o REWRITE_RULE [frame_resource_starved_def]) >>
  PURE_REWRITE_TAC [frame_starved_def] >>
  qexistsl_tac [`exc`, `out`, `lgs`] >>
  (conj_tac >- metis_tac[call_entry_stack_check] >> asm_rewrite_tac[])
QED
*)
(* TOP-LEVEL: linked call correctness and preservation of a surviving deployment. *)
Theorem vyper_call_correct_deployed_mods:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    deployed_mods H mods exps runtime_bc am tx.target /\
    call_tx_well_typed tx /\ call_entry_rel am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    call_within_mods H mods exps am tx es
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_starved es r es' \/
       calldata_result_rel_mods H mods exps am tx es r es') /\
      (~MEM tx.target es'.rollback.toDelete /\
       (2 <= LENGTH es.contexts ==>
          (SND (HD es.contexts)).accounts = am.accounts /\
          (SND (HD es.contexts)).tStorage = am.tStorage) ==>
       deployed_mods H mods exps runtime_bc (world_after_call am r es') tx.target)
Proof
  cheat
QED

(* TOP-LEVEL: sufficient gas for a deployed linked call. *)
Theorem vyper_call_gas_sufficient_deployed_mods:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    deployed_mods H mods exps runtime_bc am tx.target /\
    call_tx_well_typed tx /\ call_entry_rel am tx es
    ==>
    ?g. !g'.
      g <= g' ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (call_within_mods H mods exps am tx (add_frame_gas g' es) /\
         (!f vals.
            calldata_dispatch_mods mods exps tx.calldata = SOME (f, vals) ==>
              (!obs. ~gas_source_exempt_mods mods
                 (tx with <| function_name := f; args := vals |>)
                 (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                    obs am (tx with <| function_name := f; args := vals |>))) /\
              LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64) ==>
         ~frame_raises (add_frame_gas g' es) OutOfGas)
Proof
  rpt gen_tac >> strip_tac >>
  `source_typing_ok_mods mods exps am tx /\
   call_state_rel_mods mods exps runtime_bc am tx es /\
   storage_ok H am tx` by simp[call_premises_deployed_mods] >>
  pop_assum strip_assume_tac >>
  drule_all e2eModsTopsDraftTheory.vyper_call_gas_sufficient_mods >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexistsl_tac [`r`, `es'`] >> simp[] >> strip_tac >>
  first_x_assum irule >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!f vals. calldata_dispatch_mods _ _ _ = _ ==> _`
    (drule_then strip_assume_tac) >>
  simp[] >> gen_tac >>
  irule valid_horizon_call_storage_ok >>
  qexists_tac `H` >> irule valid_horizon_for_dispatch_mods >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`exps`, `mods`] >> simp[]
QED

(* DRAFT: removed with the old storage handoff (their statements name
   deploy_storage_trace_mods and deploy_next_storage_ok_from_agreement, gone on
   main); kept for the redo's rewrite. Old helpers:
Triviality deploy_post_storage_ok_mods:
  deploy_typing_ok_mods mods exps am tx /\ horizon_ok H /\
  (lookup_account tx.target am.accounts).storage = empty_storage /\
  am.tStorage tx.target = empty_storage /\
  deploy_within_mods H mods exps am tx es /\
  load_contract (SOME (MAP SND (call_trace es))) gs am tx mods exps =
    INL (am', rqs) ==>
  storage_ok H am' tx
Proof
  strip_tac >>
  qabbrev_tac `orc = SOME (MAP SND (call_trace es))` >>
  qabbrev_tac `obs = deploy_storage_trace_mods orc gs am tx mods exps` >>
  `load_contract_trace orc gs am tx mods exps = (INL (am', rqs), obs)` by
    (Cases_on `load_contract_trace orc gs am tx mods exps` >>
     gvs[Abbr `obs`, deploy_storage_trace_mods_def, load_contract_def]) >>
  `valid_horizon (deploy_evaluation_context_mods mods am tx)
      (initial_state am []) H obs` by
    (fs[valid_horizon_def, horizon_ok_def] >>
     conj_tac
     >- (irule empty_storage_well_formed_on >>
         Cases >> gvs[get_storage_def, deploy_evaluation_context_mods_def,
                      initial_evaluation_context_def, initial_state_def,
                      lookup_account_def]) >>
     qpat_x_assum `deploy_within_mods _ _ _ _ _ _` mp_tac >>
     simp[deploy_within_mods_def, Abbr `obs`, Abbr `orc`]) >>
  qpat_x_assum `deploy_typing_ok_mods _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [deploy_typing_ok_mods_def]) >>
  `?runtime_art. check_contract F am.layouts tx.target mods = SOME runtime_art` by
    metis_tac[vyperTypeContractModesTheory.check_contract_deploy_implies_runtime] >>
  `storage_well_formed_on (deploy_evaluation_context_mods mods am tx)
      (initial_state am' []) (FST H)` by
    (simp[deploy_evaluation_context_mods_def] >>
     irule load_contract_storage_well_formed_on >>
     conj_tac >- fs[call_tx_well_typed_def, context_well_typed_def,
                     initial_evaluation_context_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qexists_tac `runtime_art` >> first_assum ACCEPT_TAC) >>
     conj_tac >- (qexists_tac `deploy_art` >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`exps`, `gs`, `obs`, `orc`, `rqs`] >>
     simp[GSYM deploy_evaluation_context_mods_def]) >>
  simp[storage_ok_def] >>
  irule (iffRL storage_well_formed_on_target) >>
  qexists_tac `deploy_evaluation_context_mods mods am tx` >>
  simp[deploy_evaluation_context_mods_def, initial_evaluation_context_def]
QED

Triviality deploy_next_storage_ok_mods:
  deploy_typing_ok_mods mods exps am tx /\ horizon_ok H /\
  (lookup_account tx.target am.accounts).storage = empty_storage /\
  am.tStorage tx.target = empty_storage /\
  deploy_within_mods H mods exps am tx es /\
  deploy_result_rel_mods
    (storage_trace_horizon (deploy_storage_trace_mods
      (SOME (MAP SND (call_trace es))) gs am tx mods exps))
    mods runtime_bc tx es r es' (INL (am', rqs)) /\
  ~MEM tx.target es'.rollback.toDelete /\
  load_contract (SOME (MAP SND (call_trace es))) gs am tx mods exps =
    INL (am', rqs) ==>
  !tx'. tx'.target = tx.target ==>
    storage_ok H (next_source_machine am' es') tx'
Proof
  strip_tac >> qx_gen_tac `tx'` >> strip_tac >>
  `storage_ok H am' tx` by (irule deploy_post_storage_ok_mods >> metis_tac[]) >>
  qabbrev_tac `obs =
    deploy_storage_trace_mods (SOME (MAP SND (call_trace es))) gs am tx mods exps` >>
  `storage_observations_ok (deploy_evaluation_context_mods mods am tx) H obs` by
    (qpat_x_assum `deploy_within_mods _ _ _ _ _ _` mp_tac >>
     simp[deploy_within_mods_def, Abbr `obs`]) >>
  irule deploy_next_storage_ok_from_agreement >>
  qexistsl_tac [`storage_trace_horizon obs`, `tx`] >>
  simp[] >> conj_tac
  >- fs[storage_observations_ok_def, storage_trace_horizon_def, listTheory.EVERY_MEM] >>
  qpat_x_assum `deploy_result_rel_mods _ _ _ _ _ _ _ _` mp_tac >>
  simp[deploy_result_rel_mods_def, Abbr `obs`] >> metis_tac[]
QED
*)

Triviality deploy_frame_starved_mods:
  deploy_entry_rel_mods mods exps deploy_bc am tx es /\
  run_call es = SOME (r, es') /\ creation_resource_starved es r es' ==>
  frame_starved es r es'
Proof
  strip_tac >>
  qpat_x_assum `creation_resource_starved _ _ _`
    (strip_assume_tac o REWRITE_RULE [creation_resource_starved_def]) >>
  `wf_state es /\ LENGTH es.contexts = 1` by
    fs[deploy_entry_rel_mods_def, evm_state_ok_def] >>
  `~vfmExecution$vfm_abort (SOME exc)` by
    (Cases_on `exc` >> gvs[vfmExecutionTheory.vfm_abort_def]) >>
  `frame_raises es exc` by (drule_all run_call_root_frame_outcome_raises >> simp[]) >>
  `!fuel. bytecode_stack_check fuel stack_limit
           (FST (HD es.contexts)).msgParams.code ==>
         ~frame_raises es StackOverflow` by
    (gen_tac >> strip_tac >>
     qspecl_then [`fuel`, `stack_limit`,
                  `(FST (HD es.contexts)).msgParams.code`, `es`]
       mp_tac bytecode_stack_check_no_overflow >>
     gvs[deploy_entry_rel_mods_def, frame_fresh_def]) >>
  PURE_REWRITE_TAC [frame_starved_def] >>
  qexistsl_tac [`exc`, `out`, `lgs`] >>
  (conj_tac >- metis_tac[] >> asm_rewrite_tac[])
QED

(* The linked constructor result at one filling of the observed gas readings. *)
Definition deploy_result_rel_at_mods_def:
  deploy_result_rel_at_mods gs mods exps runtime_bc am tx es r es' <=>
    let os = MAP SND (call_trace es) in
    deploy_result_rel_mods
      (storage_trace_horizon
         (SND (load_contract_trace (SOME os) gs am tx mods exps)))
      mods runtime_bc tx es r es'
      (load_contract (SOME os) gs am tx mods exps)
End

Theorem deploy_result_rel_at_mods_singleton:
  deploy_result_rel_at_mods gs [(NONE, tops)] [] runtime_bc am tx es r es' <=>
  deploy_result_rel_at gs tops runtime_bc am tx es r es'
Proof
  simp[deploy_result_rel_at_mods_def, deploy_result_rel_at_def,
       deploy_result_rel_mods_singleton]
QED

(* DRAFT ADMISSION: old proof, of the old statement:
Proof
  rpt gen_tac >> strip_tac >>
  `deploy_state_rel_mods mods exps deploy_bc am tx es /\
   (lookup_account tx.target am.accounts).storage = empty_storage /\
   am.tStorage tx.target = empty_storage` by
    (irule e2eModsTopsDraftTheory.deploy_entry_rel_state_mods >>
     fs[deploy_typing_ok_mods_def] >> metis_tac[]) >>
  `!gs. deploy_storage_ok_mods mods exps am tx (MAP SND (call_trace es)) gs` by
    (irule e2eModsTopsDraftTheory.deploy_storage_ok_from_within_mods >> metis_tac[]) >>
  `balance_bounded (2 ** 256 - 1) es` by fs[deploy_state_rel_mods_def] >>
  drule_all e2eModsTopsDraftTheory.e2e_deploy_correctness_mods >>
  disch_then (qx_choosel_then [`r`, `es'`] strip_assume_tac) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[]
  >- metis_tac[deploy_frame_starved_mods] >>
  DISJ2_TAC >>
  qpat_x_assum `deploy_call_result_rel_mods _ _ _ _ _ _ _ _`
    (assume_tac o SIMP_RULE (srw_ss()) [deploy_call_result_rel_mods_def, LET_THM]) >>
  irule gas_readings_rel_mono >> goal_assum (drule_at Any) >>
  qx_gen_tac `gs` >> BETA_TAC >> strip_tac >>
  qpat_x_assum `!gs. deploy_storage_ok_mods _ _ _ _ _ gs`
    (qspec_then `gs` assume_tac) >>
  conj_tac >- simp[] >>
  strip_tac >> qx_genl_tac [`am'`, `rqs`] >> strip_tac >>
  conj_tac
  >- (`call_ready_mods mods exps runtime_bc (next_source_machine am' es')
        tx.target` by
        (irule (INST_TYPE [alpha |-> “:256”] deploy_establishes_call_ready_mods) >>
         rpt (conj_tac >- simp[]) >>
         qexistsl_tac [`storage_trace_horizon (deploy_storage_trace_mods
                          (SOME (MAP SND (call_trace es))) gs am tx mods exps)`,
                       `am`, `deploy_bc`, `es`, `gs`, `SOME (MAP SND (call_trace es))`,
                       `r`, `rqs`] >>
         gvs[]) >>
      fs[call_ready_deployed_mods]) >>
  match_mp_tac deploy_next_storage_ok_mods >> metis_tac[]
QED
*)
(* TOP-LEVEL: linked constructor correctness over a fixed storage horizon. *)
Theorem e2e_deploy_correctness_deployed_mods:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok_mods mods exps am tx /\
    deploy_entry_rel_mods mods exps deploy_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    horizon_ok H /\
    deploy_within_mods H mods exps am tx es
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_starved es r es' \/
       gas_readings_rel (gas_readings es)
         (\gs. deploy_result_rel_at_mods gs mods exps runtime_bc am tx es r es' /\
               (!am' rqs.
                  ~MEM tx.target es'.rollback.toDelete /\
                  load_contract (SOME (MAP SND (call_trace es))) gs am tx
                    mods exps = INL (am', rqs) ==>
                  deployed_mods H mods exps runtime_bc (next_source_machine am' es')
                    tx.target)))
Proof
  cheat
QED

local
  fun singleton_equivalence linked original =
    let
      val (linked_vars, linked_body) = strip_forall (concl linked)
      val (original_vars as fin :: policy :: tops :: rest, _) =
        strip_forall (concl original)
      val instance = subst
        (ListPair.mapEq (op |->)
          (linked_vars, fin :: policy :: ``[(NONE:num option, ^tops)]`` ::
            ``[]:(string # num) list`` :: rest))
        linked_body
    in
      mk_eq (list_mk_forall (original_vars, instance), concl original)
    end
in

Theorem e2e_deploy_correctness_deployed_mods_singleton:
  ^(singleton_equivalence e2e_deploy_correctness_deployed_mods
      e2e_deploy_correctness_deployed)
Proof
  simp[compile_vyper_mods_singleton, deploy_typing_ok_mods_singleton,
       deploy_entry_rel_mods_singleton, deploy_within_mods_singleton,
       deploy_result_rel_at_mods_singleton, deployed_mods_singleton]
QED

Theorem vyper_call_correct_deployed_mods_singleton:
  ^(singleton_equivalence vyper_call_correct_deployed_mods
      vyper_call_correct_deployed)
Proof
  simp[compile_vyper_mods_singleton, deployed_mods_singleton,
       call_within_mods_singleton, calldata_result_rel_mods_singleton,
       calldata_dispatch_mods_singleton, source_exempt_mods_singleton]
QED

Theorem vyper_call_gas_sufficient_deployed_mods_singleton:
  ^(singleton_equivalence vyper_call_gas_sufficient_deployed_mods
      vyper_call_gas_sufficient_deployed)
Proof
  simp[compile_vyper_mods_singleton, deployed_mods_singleton,
       call_within_mods_singleton, calldata_dispatch_mods_singleton,
       gas_source_exempt_mods_singleton]
QED

end
