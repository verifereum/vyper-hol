(* Single-module compiler headlines with a deployment-to-call handoff. *)
Theory e2eDeployed
Ancestors
  e2eDefs e2eDeployDefs e2eDeployEntry e2eLifecycle e2eComposition
  e2eCorrectness e2eDeployCorrectness[qualified,ignore_grammar]
  e2eGasSufficientTop[qualified,ignore_grammar]
  compileVyper asmOptimizer vyperTypeContractSoundness
  immutableSectionRel vfmState vfmRunCall callTrace frameOutcome frameGas
  vyperInterpreter vyperStorageFootprint stackBoundSoundness stackBoundDefs
  vfmConstants vfmExecutionProp frameRunRaises guardSourceAlignment
  e2eTransactionWorld e2eProducers asmOptNonemptyFinalizer
  totalBalanceOverflowCore guardTerminalBackend e2eCodeFrame
  callPremiseDispatch vyperBalanceOverflow vyperCallFiniteStorageSupport
  vyperTypeInitialState vfmContextLength
  vyperStorageBackend[qualified] vyperLookupStorage[qualified] vyperStorage[qualified]

(* Deployment couples installed code with typing, deployment and storage
   facts for every well-typed transaction to the address. *)
Definition deployed_def:
  deployed H tops runtime_bc am p a <=>
    (p <> a ==> (lookup_account a am.accounts).code <> []) /\
    installed_code_rel tops runtime_bc (account_immutables am a)
      (lookup_account p am.accounts).code /\
    !tx. tx.target = a /\ call_tx_well_typed tx ==>
         source_typing_ok tops am tx /\ source_deployment_rel tops am tx /\
         storage_ok H am tx
End

(* The fresh EVM frame for this transaction and its entry value transfer. *)
Definition call_entry_rel_def:
  call_entry_rel p am tx es <=>
    ?ctxt rb rest.
      es.contexts = (ctxt, rb) :: rest /\
      evm_state_ok es /\ (?d. es.msdomain = Collect d) /\
      frame_fresh ctxt /\ (?mr. ctxt.msgParams.outputTo = Memory mr) /\
      frame_tx_rel tx es ctxt /\ world_rel am tx es /\
      (lookup_account tx.target es.rollback.accounts).code <> [] /\
      (lookup_account p es.rollback.accounts).code = ctxt.msgParams.code
End

Theorem call_ready_deployed:
  (call_ready tops runtime_bc am a /\
   (!tx. tx.target = a /\ call_tx_well_typed tx ==> storage_ok H am tx)) <=>
    am.logs = [] /\ am.pending_deletions = [] /\
    deployed H tops runtime_bc am a a
Proof
  simp[call_ready_def, deployed_def] >> metis_tac[]
QED

(* Code in the rollback world before any end-of-transaction deletions. *)
Theorem call_entry_preserves_installed_code:
  call_entry_rel p am tx es /\
  (lookup_account a am.accounts).code <> [] /\
  (2 <= LENGTH es.contexts ==>
     (SND (HD es.contexts)).accounts = am.accounts) /\
  run_call es = SOME (r, es') ==>
  (lookup_account a es'.rollback.accounts).code =
  (lookup_account a am.accounts).code
Proof
  strip_tac >>
  `wf_state es /\ (?mr. (FST (HD es.contexts)).msgParams.outputTo = Memory mr) /\
   es.rollback.accounts = accounts_after_transfer tx am.accounts` by
    fs[call_entry_rel_def, evm_state_ok_def, world_rel_def] >>
  `(lookup_account a es.rollback.accounts).code =
   (lookup_account a am.accounts).code` by simp[accounts_after_transfer_code] >>
  `(lookup_account a es'.rollback.accounts).code =
   (lookup_account a es.rollback.accounts).code` by
    (irule run_call_preserves_installed_code_at_depth >>
     goal_assum (drule_at Any) >> simp[]) >>
  simp[]
QED

Theorem call_entry_rollback_typed_code:
  call_entry_rel p am tx es /\ run_call es = SOME (r, es') /\
  (2 <= LENGTH es.contexts ==>
     (SND (HD es.contexts)).accounts = am.accounts) ==>
  accounts_well_typed es'.rollback.accounts /\
   !a. (lookup_account a am.accounts).code <> [] ==>
       (lookup_account a es'.rollback.accounts).code = (lookup_account a am.accounts).code
Proof
  strip_tac >> conj_tac
  >- (`wf_state es /\ balance_bounded (2 ** 256 - 1) es` by
       fs[call_entry_rel_def, evm_state_ok_def] >>
      drule_all run_call_accounts_well_typed >> simp[]) >>
  rpt strip_tac >> irule call_entry_preserves_installed_code >>
  qpat_assum `call_entry_rel _ _ _ _` (irule_at Any) >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem call_entry_rel_target_code_nonempty:
  call_entry_rel p am tx es ==> (lookup_account tx.target am.accounts).code <> []
Proof
  rw[call_entry_rel_def, world_rel_def] >>
  gvs[accounts_after_transfer_code]
QED

Theorem call_entry_rel_frame_iff:
  ((?ctxt rb rest.
      es.contexts = (ctxt, rb) :: rest /\
      evm_state_ok es /\ (?d. es.msdomain = Collect d) /\
      frame_fresh ctxt /\ (?mr. ctxt.msgParams.outputTo = Memory mr) /\
      frame_tx_rel tx es ctxt /\ world_rel am tx es /\
      P ctxt.msgParams.code /\
      (lookup_account tx.target es.rollback.accounts).code <> [] /\
      LENGTH ctxt.msgParams.code <= 24576 /\ Q) /\
   (lookup_account p am.accounts).code = tx.code) <=>
  call_entry_rel p am tx es /\ P (lookup_account p am.accounts).code /\ Q
Proof
  simp[call_entry_rel_def] >>
  eq_tac >> strip_tac >>
  rename1 `es.contexts = (ctxt, rb) :: rest` >>
  `(lookup_account p es.rollback.accounts).code =
   (lookup_account p am.accounts).code` by
    (qpat_assum `world_rel _ _ _`
       (strip_assume_tac o REWRITE_RULE [world_rel_def]) >>
     qpat_assum `es.rollback.accounts = _`
       (fn h => PURE_REWRITE_TAC [h, accounts_after_transfer_code]) >>
     REFL_TAC) >>
  `ctxt.msgParams.code = tx.code` by
    (qpat_assum `frame_tx_rel _ _ _`
       (strip_assume_tac o REWRITE_RULE [frame_tx_rel_def]) >>
     first_assum ACCEPT_TAC)
  >- (conj_tac
      >- (qexistsl_tac [`ctxt`, `rb`, `rest`] >> simp[]) >>
      fs[]) >>
  `wf_accounts es.rollback.accounts` by
    fs[evm_state_ok_def, wf_state_def, all_accounts_def] >>
  `LENGTH (lookup_account p es.rollback.accounts).code <= 24576` by
    (qpat_x_assum `wf_accounts _`
       (qspec_then `p` mp_tac o REWRITE_RULE [wf_accounts_def]) >>
     simp_tac (srw_ss()) [wf_account_state_def, lookup_account_def]) >>
  conj_tac
  >- (qexistsl_tac [`ctxt`, `rb`, `rest`] >> gvs[]) >>
  gvs[]
QED

Triviality call_state_rel_entry:
  call_state_rel tops runtime_bc am tx es /\
  (lookup_account p am.accounts).code = tx.code <=>
    call_entry_rel p am tx es /\
    installed_code_rel tops runtime_bc (account_immutables am tx.target)
      (lookup_account p am.accounts).code /\
    source_deployment_rel tops am tx
Proof
  PURE_REWRITE_TAC [call_state_rel_def] >> MATCH_ACCEPT_TAC call_entry_rel_frame_iff
QED

Theorem call_state_rel_to_entry:
  source_typing_ok tops am tx /\ call_state_rel tops runtime_bc am tx es /\
  (lookup_account p es.rollback.accounts).code = (FST (HD es.contexts)).msgParams.code ==>
  call_tx_well_typed tx /\ call_entry_rel p am tx es
Proof
  simp[call_state_rel_def, call_entry_rel_def, source_typing_ok_def] >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`ctxt`, `rb`, `rest`] >> fs[]
QED

Triviality call_source_premises:
  source_typing_ok tops am tx /\ source_deployment_rel tops am tx <=>
    call_tx_well_typed tx /\
    !tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
          source_typing_ok tops am tx' /\ source_deployment_rel tops am tx'
Proof
  eq_tac >> strip_tac
  >- (conj_tac >- fs[source_typing_ok_def] >>
      rpt strip_tac >>
      fs[source_typing_ok_def, source_deployment_rel_def, layouts_agree_def] >>
      metis_tac[]) >>
  first_x_assum (qspec_then `tx` mp_tac) >> simp[]
QED

Theorem storage_ok_target:
  storage_ok H am tx /\ tx'.target = tx.target ==>
  storage_ok H am tx'
Proof
  simp[storage_ok_def, horizon_ok_def] >>
  strip_tac >>
  `storage_well_formed_on
      (initial_evaluation_context am.sources am.layouts tx' NONE)
      (initial_state am []) (FST H) <=>
   storage_well_formed_on
      (initial_evaluation_context am.sources am.layouts tx NONE)
      (initial_state am []) (FST H)` by
    (irule vyperCallFiniteStorageSupportTheory.storage_well_formed_on_target >>
     simp[initial_evaluation_context_def]) >>
  fs[]
QED

Theorem call_premises_deployed:
  source_typing_ok tops am tx /\ call_state_rel tops runtime_bc am tx es /\
  storage_ok H am tx /\ (lookup_account p am.accounts).code = tx.code <=>
    deployed H tops runtime_bc am p tx.target /\
    call_tx_well_typed tx /\ call_entry_rel p am tx es
Proof
  eq_tac >> strip_tac
  >- (drule_all (iffLR call_state_rel_entry) >> strip_tac >>
      `call_tx_well_typed tx /\
       !tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
             source_typing_ok tops am tx' /\ source_deployment_rel tops am tx'` by
        (irule (iffLR call_source_premises) >> simp[]) >>
      simp[deployed_def] >> conj_tac
      >- (drule call_entry_rel_target_code_nonempty >> simp[]) >>
      rpt strip_tac >> metis_tac[storage_ok_target]) >>
  fs[deployed_def] >>
  first_x_assum (qspec_then `tx` mp_tac) >> simp[] >> strip_tac >>
  drule_all (iffRL call_state_rel_entry) >> simp[]
QED

(* The constructor result at one filling of the observed gas readings. *)
Definition deploy_result_rel_at_def:
  deploy_result_rel_at gs tops runtime_bc am tx es r es' <=>
    let os = MAP SND (call_trace es) in
    deploy_result_rel
      (storage_trace_horizon
         (SND (load_contract_trace (SOME os) gs am tx [(NONE, tops)] [])))
      tops runtime_bc tx es r es'
      (load_contract (SOME os) gs am tx [(NONE, tops)] [])
End

Theorem deploy_call_result_rel_from_fillings:
  gas_readings_rel (gas_readings es)
    (\gs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) gs ==>
          deploy_result_rel_at gs tops runtime_bc am tx es r es' /\ P gs) ==>
  deploy_call_result_rel tops runtime_bc am tx es r es'
Proof
  rw[deploy_call_result_rel_def] >>
  irule gas_readings_rel_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> fs[deploy_result_rel_at_def]
QED

(* A nested call returns to the live world. A root call establishes the
   next transaction's world on success and keeps the entry world on failure. *)
Definition world_after_call_def:
  world_after_call am r es' =
    case r of
      INL () =>
        am with <| accounts := es'.rollback.accounts;
                   tStorage := es'.rollback.tStorage;
                   logs := [];
                   pending_deletions := es'.rollback.toDelete |>
    | INR NONE => next_source_machine am es'
    | INR (SOME _) => am
End

Theorem world_after_call_deploy_fields:
  ~MEM a es'.rollback.toDelete /\ accounts_well_typed es'.rollback.accounts /\
  frame_outcome es r es' NONE out lgs ==>
  (world_after_call am' r es').sources = am'.sources /\
  (world_after_call am' r es').exports = am'.exports /\
  (world_after_call am' r es').layouts = am'.layouts /\
  (world_after_call am' r es').immutables = am'.immutables /\
  lookup_account a (world_after_call am' r es').accounts =
    lookup_account a (next_source_machine am' es').accounts /\
  (machine_well_typed (next_source_machine am' es') ==>
   machine_well_typed (world_after_call am' r es'))
Proof
  strip_tac >>
  `r = INL () \/ r = INR NONE` by
    (fs[frame_outcome_def] >> Cases_on `rest` >> fs[]) >>
  fs[world_after_call_def, lookup_account_process_deletions, machine_well_typed_def]
QED

Theorem deploy_call_ready_live:
  call_ready tops runtime_bc (next_source_machine am' es') a /\
  ~MEM a es'.rollback.toDelete /\ accounts_well_typed es'.rollback.accounts /\
  frame_outcome es r es' NONE out lgs ==>
  installed_code_rel tops runtime_bc
    (account_immutables (world_after_call am' r es') a)
    (lookup_account a (world_after_call am' r es').accounts).code /\
  !tx. tx.target = a /\ call_tx_well_typed tx ==>
    source_typing_ok tops (world_after_call am' r es') tx /\
    source_deployment_rel tops (world_after_call am' r es') tx
Proof
  strip_tac >> drule_all world_after_call_deploy_fields >> strip_tac >>
  fs[call_ready_def, account_immutables_def] >>
  rpt strip_tac >>
  qpat_x_assum `!tx. _ ==> _` (drule_all_then strip_assume_tac) >>
  fs[source_typing_ok_def, source_deployment_rel_def, layouts_agree_def,
     account_immutables_def] >> metis_tac[]
QED

(* TOP-LEVEL: constructor correctness and readiness of a surviving contract. *)
Theorem e2e_deploy_correctness_deployed_guarded:
  !fin policy tops deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (creation_resource_starved es r es' \/
       gas_readings_rel (gas_readings es)
         (\gs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) gs ==>
               deploy_result_rel_at gs tops runtime_bc am tx es r es' /\
               (~MEM tx.target es'.rollback.toDelete ==>
                !am' rqs.
                  load_contract (SOME (MAP SND (call_trace es))) gs am tx
                    [(NONE, tops)] [] = INL (am', rqs) ==>
                  call_ready tops runtime_bc (next_source_machine am' es')
                    tx.target)))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all e2eDeployCorrectnessTheory.e2e_deploy_correctness >>
  disch_then (qx_choose_then `r` (qx_choose_then `es'` strip_assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >> DISJ2_TAC >>
  `balance_bounded (2 ** 256 - 1) es` by fs[deploy_state_rel_def] >>
  qpat_x_assum `deploy_call_result_rel _ _ _ _ _ _ _`
    (assume_tac o SIMP_RULE (srw_ss()) [deploy_call_result_rel_def, LET_THM]) >>
  irule gas_readings_rel_mono >> goal_assum (drule_at Any) >>
  qx_gen_tac `gs` >> BETA_TAC >> strip_tac >> strip_tac >> conj_tac
  >- fs[deploy_result_rel_at_def] >>
  strip_tac >> qx_genl_tac [`am'`, `rqs`] >> strip_tac >>
  irule (INST_TYPE [alpha |-> “:256”] deploy_establishes_call_ready) >>
  rpt (conj_tac >- simp[]) >>
  qexistsl_tac [`storage_trace_horizon
                  (SND (load_contract_trace (SOME (MAP SND (call_trace es))) gs am tx
                         [(NONE, tops)] []))`,
                `am`, `deploy_bc`, `es`, `gs`, `SOME (MAP SND (call_trace es))`,
                `r`, `rqs`] >>
  gvs[]
QED

Theorem e2e_deploy_correctness_deployed_guarded_live:
  !fin policy tops deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (creation_resource_starved es r es' \/
       gas_readings_rel (gas_readings es)
         (\gs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) gs ==>
               deploy_result_rel_at gs tops runtime_bc am tx es r es' /\
               (~MEM tx.target es'.rollback.toDelete ==>
                !am' rqs.
                  load_contract (SOME (MAP SND (call_trace es))) gs am tx
                    [(NONE, tops)] [] = INL (am', rqs) ==>
                  installed_code_rel tops runtime_bc
                    (account_immutables (world_after_call am' r es') tx.target)
                    (lookup_account tx.target (world_after_call am' r es').accounts).code /\
                  !tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
                    source_typing_ok tops (world_after_call am' r es') tx' /\
                    source_deployment_rel tops (world_after_call am' r es') tx')))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all e2e_deploy_correctness_deployed_guarded >>
  disch_then (qx_choosel_then [`r`, `es'`] strip_assume_tac) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >> DISJ2_TAC >>
  `wf_state es /\ balance_bounded (2 ** 256 - 1) es` by fs[deploy_state_rel_def] >>
  `accounts_well_typed es'.rollback.accounts` by
    (irule run_call_accounts_well_typed >> goal_assum (drule_at Any) >> simp[]) >>
  drule gas_readings_rel_mono >> disch_then irule >>
  qx_gen_tac `gs` >> BETA_TAC >> rpt strip_tac >> gvs[] >>
  `?out lgs. frame_outcome es r es' NONE out lgs` by
    (qpat_x_assum `deploy_result_rel_at _ _ _ _ _ _ _ _` mp_tac >>
     simp[deploy_result_rel_at_def, deploy_result_rel_def] >>
     Cases_on `ALOOKUP am'.sources tx.target = NONE` >> simp[] >> metis_tac[]) >>
  drule_all deploy_call_ready_live >> simp[]
QED

Triviality deploy_post_storage_ok:
  deploy_typing_ok tops am tx /\ deploy_state_rel tops deploy_bc am tx es /\
  regions_consistent (FST H) /\
  storage_locks_separated (FST H) (SND H) /\
  (lookup_account tx.target am.accounts).storage = empty_storage /\
  am.tStorage tx.target = empty_storage /\
  deploy_within H tops am tx es /\
  load_contract (SOME (MAP SND (call_trace es))) gs am tx
    [(NONE, tops)] [] = INL (am', rqs) ==>
  storage_ok H am' tx
Proof
  strip_tac >>
  qabbrev_tac `obs = SND (load_contract_trace
    (SOME (MAP SND (call_trace es))) gs am tx [(NONE, tops)] [])` >>
  `?obs'. load_contract_trace (SOME (MAP SND (call_trace es))) gs am tx
      [(NONE, tops)] [] = (INL (am', rqs), obs')` by
    (qexists_tac `SND (load_contract_trace (SOME (MAP SND (call_trace es)))
      gs am tx [(NONE, tops)] [])` >>
    qpat_x_assum `load_contract _ _ _ _ _ _ = _` mp_tac >>
    simp[load_contract_def] >>
    Cases_on `load_contract_trace (SOME (MAP SND (call_trace es))) gs am tx
      [(NONE, tops)] []` >> gvs[]) >>
  `obs' = obs` by simp[Abbr `obs`] >>
  `load_contract_trace (SOME (MAP SND (call_trace es))) gs am tx
      [(NONE, tops)] [] = (INL (am', rqs), obs)` by
    (qpat_x_assum `load_contract_trace _ _ _ _ _ _ = _` mp_tac >>
     qpat_x_assum `obs' = obs` mp_tac >> simp[]) >>
  `valid_horizon (deploy_evaluation_context tops am tx)
      (initial_state am []) H obs` by
    (simp[valid_horizon_def, storage_trace_horizon_def] >> BETA_TAC >>
    conj_tac >- (irule deploy_empty_storage_well_formed_on >> simp[]) >>
    qpat_x_assum `deploy_within _ _ _ _ _` mp_tac >>
    simp[deploy_within_deploy_context, Abbr `obs`]) >>
  `storage_well_formed_on (deploy_evaluation_context tops am tx)
      (initial_state am' []) (FST H)` by
    (simp[deploy_evaluation_context_def] >>
     irule vyperCallFiniteStorageTheory.load_contract_storage_well_formed_on >>
     qpat_x_assum `deploy_typing_ok _ _ _`
       (strip_assume_tac o REWRITE_RULE [deploy_typing_ok_def]) >>
     `?runtime_art. check_contract F am.layouts tx.target
          [(NONE, tops)] = SOME runtime_art` by
       (qpat_x_assum `check_contract T _ _ _ = SOME _` mp_tac >>
        metis_tac[vyperTypeContractModesTheory.check_contract_deploy_implies_runtime]) >>
     conj_tac >- (gvs[call_tx_well_typed_def,
                       vyperTypeInvariantsTheory.context_well_typed_def,
                       initial_evaluation_context_def]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qexists_tac `runtime_art` >> first_assum ACCEPT_TAC) >>
     conj_tac >- (qexists_tac `deploy_art` >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`[]`, `gs`, `obs`,
                   `SOME (MAP SND (call_trace es))`, `rqs`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `valid_horizon _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [valid_horizon_def]) >>
     simp[valid_horizon_def] >>
     conj_tac >-
       (qpat_x_assum `storage_well_formed_on _ _ _` mp_tac >>
        simp[deploy_evaluation_context_def, initial_evaluation_context_def,
             vyperCallFiniteStorageSupportTheory.storage_well_formed_on_target]) >>
     qpat_x_assum `storage_observations_ok _ _ _` mp_tac >>
     simp[deploy_evaluation_context_def, initial_evaluation_context_def,
          vyperCallFiniteStorageSupportTheory.storage_observations_ok_target]) >>
  `storage_well_formed_on
      (initial_evaluation_context am.sources am.layouts tx NONE)
      (initial_state am' []) (FST H)` by
    (qpat_x_assum `storage_well_formed_on _ _ _` mp_tac >>
     strip_tac >>
     irule (iffRL vyperCallFiniteStorageSupportTheory.storage_well_formed_on_target) >>
     qexists_tac `deploy_evaluation_context tops am tx` >>
     conj_tac >- simp[deploy_evaluation_context_def, initial_evaluation_context_def] >>
     first_assum ACCEPT_TAC) >>
  `storage_well_formed_on
      (initial_evaluation_context am'.sources am'.layouts tx NONE)
      (initial_state am' []) (FST H)` by
    (irule (iffRL vyperCallFiniteStorageSupportTheory.storage_well_formed_on_target) >>
     qexists_tac `initial_evaluation_context am.sources am.layouts tx NONE` >>
     conj_tac >- simp[initial_evaluation_context_def] >>
     first_assum ACCEPT_TAC) >>
  simp[storage_ok_def, horizon_ok_def] >> metis_tac[]
QED

Theorem installed_deploy_world_storage_ok:
  storage_ok H am' tx /\ tx'.target = tx.target /\
  EVERY (\region. MEM region (FST H)) (FST h) /\
  ~MEM tx.target es'.rollback.toDelete /\
  accounts_agree h tx.target am'.accounts
    (process_deletions es'.rollback.toDelete
      (update_account tx.target
        (lookup_account tx.target es'.rollback.accounts with
          code := (lookup_account tx.target am'.accounts).code)
        es'.rollback.accounts)) /\
  transient_agree h tx.target am'.tStorage es'.rollback.tStorage /\
  frame_outcome es r es' NONE out lgs ==>
  storage_ok H (world_after_call am' r es') tx'
Proof
  strip_tac >>
  qabbrev_tac `cx = initial_evaluation_context am'.sources am'.layouts tx NONE` >>
  `cx.txn.target = tx.target` by simp[Abbr `cx`, initial_evaluation_context_def] >>
  `horizon_ok H /\ storage_well_formed_on cx (initial_state am' []) (FST H)` by
    fs[storage_ok_def, Abbr `cx`] >>
  `storage_well_formed_on cx
     (empty_state with <|accounts := es'.rollback.accounts;
                         tStorage := es'.rollback.tStorage|>) (FST H)` by
    (irule guard_agree_backend_well_formed >>
     conj_tac >- fs[horizon_ok_def] >>
     qexistsl_tac [`process_deletions es'.rollback.toDelete
       (update_account tx.target
          (lookup_account tx.target es'.rollback.accounts with
             code := (lookup_account tx.target am'.accounts).code)
          es'.rollback.accounts)`, `am'`, `h`] >>
     fs[lookup_account_process_deletions,
        vfmProgTheory.lookup_account_update_account_same]) >>
  `r = INL () \/ r = INR NONE` by
    (fs[frame_outcome_def] >> Cases_on `rest` >> fs[]) >>
  `(process_deletions es'.rollback.toDelete es'.rollback.accounts tx.target).storage =
    (es'.rollback.accounts tx.target).storage` by
    simp[GSYM lookup_account_def, lookup_account_process_deletions] >>
  simp[storage_ok_def] >>
  irule (iffRL storage_well_formed_on_target) >> qexists_tac `cx` >>
  simp[Abbr `cx`, initial_evaluation_context_def] >>
  qpat_x_assum `storage_well_formed_on _
    (empty_state with <|accounts := es'.rollback.accounts;
                        tStorage := es'.rollback.tStorage|>) _` mp_tac >>
  simp[storage_well_formed_on_def] >> rpt strip_tac >>
  first_x_assum drule >> Cases_on `b` >>
  gvs[vyperStorageBackendTheory.get_storage_def, world_after_call_def, initial_state_def] >>
  strip_tac >>
  irule (CONJUNCT1 vyperLookupStorageTheory.slots_in_range_zero_reads) >>
  simp[vfmContextTheory.empty_transient_storage_def, empty_storage_def,
       vyperStorageTheory.read_slot_def, lookup_storage_def]
QED

Triviality deploy_world_storage_ok:
  deploy_typing_ok tops am tx /\ deploy_state_rel tops deploy_bc am tx es /\
  regions_consistent (FST H) /\
  storage_locks_separated (FST H) (SND H) /\
  (lookup_account tx.target am.accounts).storage = empty_storage /\
  am.tStorage tx.target = empty_storage /\
  deploy_within H tops am tx es /\
  deploy_result_rel_at gs tops runtime_bc am tx es r es' /\
  ~MEM tx.target es'.rollback.toDelete /\
  load_contract (SOME (MAP SND (call_trace es))) gs am tx
    [(NONE, tops)] [] = INL (am', rqs) ==>
  !tx'. tx'.target = tx.target ==>
    storage_ok H (world_after_call am' r es') tx'
Proof
  strip_tac >> qx_gen_tac `tx'` >> strip_tac >>
  `storage_ok H am' tx` by (irule deploy_post_storage_ok >> metis_tac[]) >>
  qabbrev_tac `obs = SND (load_contract_trace
    (SOME (MAP SND (call_trace es))) gs am tx [(NONE, tops)] [])` >>
  `EVERY (\region. MEM region (FST H)) (FST (storage_trace_horizon obs))` by
    (fs[deploy_within_def, Abbr `obs`, storage_trace_horizon_def,
        storage_observations_ok_def] >>
     qpat_x_assum `!gs. _` (qspecl_then [`gs`] mp_tac) >> simp[]) >>
  qpat_x_assum `deploy_result_rel_at _ _ _ _ _ _ _ _` mp_tac >>
  Cases_on `ALOOKUP am'.sources tx.target = NONE` >>
  simp[deploy_result_rel_at_def, deploy_result_rel_def] >>
  strip_tac >> irule installed_deploy_world_storage_ok >>
  conj_tac >- (qexistsl_tac [`storage_trace_horizon obs`, `tx`] >> fs[Abbr `obs`]) >>
  qexistsl_tac [`es`, `am'.logs`, `(lookup_account tx.target es'.rollback.accounts).code`] >>
  first_assum ACCEPT_TAC
QED

Triviality deploy_entry_stack_check:
  deploy_state_rel tops deploy_bc am tx es /\
  bytecode_stack_check fuel stack_limit (FST (HD es.contexts)).msgParams.code ==>
  ~frame_raises es StackOverflow
Proof
  rw[deploy_state_rel_def] >>
  rename1 `es.contexts = (ctxt, rb)::rest` >>
  qspecl_then [`fuel`, `stack_limit`, `ctxt.msgParams.code`, `es`]
    mp_tac bytecode_stack_check_no_overflow >>
  gvs[]
QED

Definition frame_starved_def:
  frame_starved es r es' <=>
    ?exc out lgs.
      (exc = OutOfGas \/
       exc = StackOverflow /\
       ~(?fuel. bytecode_stack_check fuel stack_limit
                  (FST (HD es.contexts)).msgParams.code)) /\
      frame_outcome es r es' (SOME exc) out lgs /\ frame_raises es exc
End

(* TOP-LEVEL: constructor correctness over a fixed storage horizon. *)
Theorem e2e_deploy_correctness_deployed:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_entry_rel tops deploy_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    horizon_ok H /\
    deploy_within H tops am tx es
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_starved es r es' \/
       gas_readings_rel (gas_readings es)
         (\gs. deploy_result_rel_at gs tops runtime_bc am tx es r es' /\
               (!am' rqs.
                  ~MEM tx.target es'.rollback.toDelete /\
                  load_contract (SOME (MAP SND (call_trace es))) gs am tx
                    [(NONE, tops)] [] = INL (am', rqs) ==>
                  deployed H tops runtime_bc (world_after_call am' r es')
                    tx.target tx.target)))
Proof
  rpt gen_tac >> strip_tac >>
  `deploy_state_rel tops deploy_bc am tx es /\
   (lookup_account tx.target am.accounts).storage = empty_storage /\
   am.tStorage tx.target = empty_storage` by
    metis_tac[deploy_entry_rel_state] >>
  `!gs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) gs` by
    (irule deploy_storage_ok_from_within >> metis_tac[]) >>
  drule_all e2e_deploy_correctness_deployed_guarded_live >>
  disch_then (qx_choose_then `r` (qx_choose_then `es'` strip_assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[]
  >- (DISJ1_TAC >>
      qpat_x_assum `creation_resource_starved _ _ _`
        (strip_assume_tac o REWRITE_RULE [creation_resource_starved_def]) >>
      `wf_state es` by fs[deploy_state_rel_def] >>
      `~vfmExecution$vfm_abort (SOME exc)` by
        (Cases_on `exc` >> gvs[vfmExecutionTheory.vfm_abort_def]) >>
      `frame_raises es exc` by (drule_all run_call_frame_outcome_raises >> simp[]) >>
      PURE_REWRITE_TAC [frame_starved_def] >>
      qexistsl_tac [`exc`, `out`, `lgs`] >>
      (conj_tac >- metis_tac[deploy_entry_stack_check] >> asm_rewrite_tac[])) >>
  DISJ2_TAC >>
  drule gas_readings_rel_mono >>
  disch_then irule >>
  qx_gen_tac `gs` >> BETA_TAC >> strip_tac >>
  qpat_x_assum `!gs. deploy_storage_ok _ _ _ _ gs`
    (qspecl_then [`gs`] assume_tac) >>
  conj_tac >- simp[] >>
  qx_genl_tac [`am'`, `rqs`] >> strip_tac >>
  `!tx'. tx'.target = tx.target ==>
     storage_ok H (world_after_call am' r es') tx'` by
    (match_mp_tac deploy_world_storage_ok >> fs[horizon_ok_def] >> metis_tac[]) >>
  fs[deployed_def] >> metis_tac[]
QED

Theorem e2e_deploy_correctness_deployed_single_frame:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_entry_rel tops deploy_bc am tx es /\
    LENGTH es.contexts = 1 /\
    LENGTH (call_trace es) < 2 ** 64 /\
    horizon_ok H /\
    deploy_within H tops am tx es
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_starved es r es' \/
       gas_readings_rel (gas_readings es)
         (\gs. deploy_result_rel_at gs tops runtime_bc am tx es r es' /\
               (!am' rqs.
                  ~MEM tx.target es'.rollback.toDelete /\
                  load_contract (SOME (MAP SND (call_trace es))) gs am tx
                    [(NONE, tops)] [] = INL (am', rqs) ==>
                  deployed H tops runtime_bc (next_source_machine am' es')
                    tx.target tx.target)))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all e2e_deploy_correctness_deployed >>
  disch_then (qx_choosel_then [`r`, `es'`] strip_assume_tac) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >> DISJ2_TAC >>
  drule gas_readings_rel_mono >> disch_then irule >>
  qx_gen_tac `gs` >> BETA_TAC >> strip_tac >> conj_tac
  >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`am'`, `rqs`] >> strip_tac >>
  `r = INR NONE` by
    (qpat_x_assum `deploy_result_rel_at _ _ _ _ _ _ _ _`
       mp_tac >>
     simp[deploy_result_rel_at_def, deploy_result_rel_def] >>
     Cases_on `ALOOKUP am'.sources tx.target = NONE` >> simp[] >>
     strip_tac >> drule_all_then ACCEPT_TAC frame_outcome_root_result) >>
  gvs[world_after_call_def]
QED

Triviality call_entry_stack_check:
  call_entry_rel p am tx es /\
  bytecode_stack_check fuel stack_limit (FST (HD es.contexts)).msgParams.code ==>
  ~frame_raises es StackOverflow
Proof
  rw[call_entry_rel_def, evm_state_ok_def, frame_fresh_def] >>
  rename1 `es.contexts = (ctxt, rb) :: rest` >>
  `bytecode_stack_check fuel stack_limit ctxt.msgParams.code` by
    (qpat_x_assum `bytecode_stack_check _ _ _` mp_tac >> simp[]) >>
  qspecl_then [`fuel`, `stack_limit`, `ctxt.msgParams.code`, `es`]
    mp_tac bytecode_stack_check_no_overflow >>
  simp[]
QED

Theorem call_entry_resource_starved:
  call_entry_rel p am tx es /\ frame_resource_starved es r es' ==>
  frame_starved es r es'
Proof
  strip_tac >>
  qpat_x_assum `frame_resource_starved _ _ _`
    (strip_assume_tac o REWRITE_RULE [frame_resource_starved_def]) >>
  PURE_REWRITE_TAC [frame_starved_def] >>
  qexistsl_tac [`exc`, `out`, `lgs`] >>
  (conj_tac >- metis_tac[call_entry_stack_check] >> asm_rewrite_tac[])
QED

Theorem call_preserves_deployed:
  deployed H tops runtime_bc am p tx.target /\ call_tx_well_typed tx /\
  runtime_bc <> [] /\ call_entry_rel p am tx es /\ LENGTH es.contexts = 1 /\
  run_call es = SOME (r, es') /\ ~MEM tx.target es'.rollback.toDelete /\
  ~MEM p es'.rollback.toDelete /\
  call_external orc gobs am tx = (res, am', rqs) /\
  (!tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
         storage_ok H (next_source_machine am' es') tx') ==>
  deployed H tops runtime_bc (next_source_machine am' es') p tx.target
Proof
  strip_tac >>
  qpat_x_assum `deployed _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [deployed_def]) >>
  `source_typing_ok tops am tx /\ source_deployment_rel tops am tx` by
    (qpat_assum `!t. t.target = _ /\ _ ==> _` (qspec_then `tx` mp_tac) >> simp[]) >>
  `next_source_machine am' es' = next_source_machine am es'` by
    (irule call_external_next_source_machine >> metis_tac[]) >>
  drule call_entry_rel_target_code_nonempty >> strip_tac >>
  `(lookup_account p am.accounts).code <> []` by fs[installed_code_rel_def] >>
  `accounts_well_typed es'.rollback.accounts /\
   !a. (lookup_account a am.accounts).code <> [] ==>
       (lookup_account a es'.rollback.accounts).code = (lookup_account a am.accounts).code` by
    (irule call_entry_rollback_typed_code >>
     qpat_assum `call_entry_rel _ _ _ _` (irule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  `machine_well_typed (next_source_machine am es')` by
    (irule next_source_machine_well_typed >>
     fs[source_typing_ok_def, machine_well_typed_def]) >>
  qpat_assum `next_source_machine am' es' = _` SUBST1_TAC >>
  simp[deployed_def, lookup_account_process_deletions] >>
  qx_gen_tac `tx'` >> strip_tac >>
  qpat_x_assum `!t. t.target = _ /\ _ ==> source_typing_ok _ _ _ /\ _`
    (qspec_then `tx'` mp_tac) >> simp[] >> strip_tac >>
  fs[source_typing_ok_def, source_deployment_rel_def, layouts_agree_def]
QED

Triviality call_next_storage_ok:
  storage_ok H am tx /\
  storage_ok H am' txd /\
  call_within H tops am tx es /\
  calldata_dispatch tops tx.calldata = SOME (f, vals) /\
  txd = tx with <| function_name := f; args := vals |> /\
  call_result_rel_at gs tops am txd es (INR NONE) es' /\
  ~source_exempt tops
    (call_external (SOME (MAP SND (call_trace es))) gs am txd) /\
  call_external (SOME (MAP SND (call_trace es))) gs am txd =
    (res, am', rqs) /\
  LENGTH es.contexts = 1 /\ ~MEM txd.target es'.rollback.toDelete ==>
  !tx'. tx'.target = txd.target ==>
    storage_ok H (next_source_machine am' es') tx'
Proof
  strip_tac >> qx_gen_tac `tx'` >> strip_tac >>
  qpat_x_assum `txd = _` SUBST_ALL_TAC >>
  qpat_x_assum `storage_ok H am' _`
    (strip_assume_tac o BETA_RULE o
     REWRITE_RULE [storage_ok_def, horizon_ok_def, LET_THM]) >>
  qabbrev_tac `H0 = storage_trace_horizon
    (source_storage_trace am
      (tx with <| function_name := f; args := vals |>)
      (MAP SND (call_trace es)) gs)` >>
  `valid_horizon
      (initial_evaluation_context am.sources am.layouts
        (tx with <| function_name := f; args := vals |>) NONE)
      (initial_state am []) H
      (source_storage_trace am
        (tx with <| function_name := f; args := vals |>)
        (MAP SND (call_trace es)) gs)` by
    (irule valid_horizon_for_dispatch >> simp[] >>
     qexists_tac `tops` >> simp[]) >>
  `accounts_agree H0 tx.target am'.accounts
      (process_deletions es'.rollback.toDelete es'.rollback.accounts)` by
    (drule_all call_result_rel_at_success_accounts >>
     simp[Abbr `H0`]) >>
  qpat_x_assum `storage_ok H am tx`
    (strip_assume_tac o BETA_RULE o
     REWRITE_RULE [storage_ok_def, horizon_ok_def, LET_THM]) >>
  `!region. MEM region (FST H0) ==> MEM region (FST H)` by
    (rpt strip_tac >>
     qpat_x_assum `valid_horizon _ _ H _`
       (strip_assume_tac o REWRITE_RULE [valid_horizon_def]) >>
     qpat_x_assum `storage_observations_ok _ _ _`
       (strip_assume_tac o BETA_RULE o
        REWRITE_RULE [storage_observations_ok_def, LET_THM]) >>
     qpat_x_assum `EVERY (\region. MEM region (FST H)) _`
       (strip_assume_tac o REWRITE_RULE [listTheory.EVERY_MEM]) >>
     qpat_x_assum `!region. _` (qspecl_then [`region`] mp_tac) >>
     simp[storage_trace_horizon_def, storage_trace_regions_def, Abbr `H0`] >>
     simp[] >> strip_tac >>
     qpat_x_assum `MEM region _ ==> MEM region (FST H)` irule >>
     gvs[storage_trace_horizon_def, storage_trace_regions_def]) >>
  `!j b. storage_dead H0 F
       (lookup_account tx.target am'.accounts).storage j b ==>
       storage_dead H F (lookup_account tx.target am'.accounts).storage j b` by
    (rpt strip_tac >>
     qpat_x_assum `storage_dead H0 F _ _ _` mp_tac >>
     simp[loweringStateRelDefsTheory.storage_dead_def] >>
     strip_tac >> qexistsl_tac [`slot`, `tv`] >>
     qpat_x_assum `regions_consistent (FST H)`
       (strip_assume_tac o REWRITE_RULE [regions_consistent_def]) >>
     conj_tac >-
       (qpat_x_assum `!region. MEM region (FST H0) ==> MEM region (FST H)`
          (qspecl_then [`(F,slot,tv)`] mp_tac) >> simp[] >> metis_tac[]) >>
     conj_tac >- metis_tac[] >>
     rpt gen_tac >> strip_tac >> metis_tac[]) >>
  qabbrev_tac `D = storage_dead H0 F
    (lookup_account tx.target am'.accounts).storage` >>
  `storage_agree D (lookup_account tx.target am'.accounts).storage
      (lookup_account tx.target es'.rollback.accounts).storage` by
    (qpat_x_assum `accounts_agree H0 _ _ _`
       (strip_assume_tac o REWRITE_RULE
        [loweringStateRelDefsTheory.accounts_agree_def]) >>
     rw[GSYM lookup_account_process_deletions] >>
     rw[lookup_account_process_deletions] >> simp[] >>
     `process_deletions es'.rollback.toDelete es'.rollback.accounts tx.target =
        es'.rollback.accounts tx.target` by
       (mp_tac (vfmProgTheory.lookup_account_process_deletions_other |> Q.INST
          [`addr` |-> `tx.target`, `toDelete` |-> `es'.rollback.toDelete`,
           `acc` |-> `es'.rollback.accounts`]) >>
        impl_tac >-
          (qpat_x_assum
             `~MEM (tx with <| function_name := f; args := vals |>).target _`
             (strip_assume_tac o SIMP_RULE (srw_ss())
              [vyperContextTheory.call_txn_component_equality])) >>
        simp[lookup_account_def]) >>
     rw[] >>
     rw[lookup_account_def, Abbr `D`] >> metis_tac[]) >>
  `!j b slot tv. D j b /\ MEM (F,slot,tv) (FST H) /\
      w2n slot <= j /\ j < w2n slot + type_slot_size tv ==>
      dead_bytes (lookup_account tx.target am'.accounts).storage
        (w2n slot) tv j b` by
    (rw[Abbr `D`] >> rpt gen_tac >>
     qpat_x_assum `!j b. _` (qspecl_then [`j`, `b`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     drule accountsRelPropsTheory.observed_storage_region_read_live >>
     simp[loweringStateRelDefsTheory.storage_read_live_def] >> metis_tac[]) >>
  rw[storage_ok_def, horizon_ok_def] >> simp[] >>
  mp_tac (Q.INST
    [`cx` |-> `initial_evaluation_context am'.sources am'.layouts
       (tx with <| function_name := f; args := vals |>) NONE`,
     `R1` |-> `FST (H : (bool # bytes32 # type_value) list # num list)`,
     `R2` |-> `FST (H : (bool # bytes32 # type_value) list # num list)`,
     `cx2` |-> `initial_evaluation_context am'.sources am'.layouts tx' NONE`,
     `D` |-> `D`] storage_well_formed_on_horizon_extension) >>
  impl_tac >- gvs[initial_evaluation_context_def] >>
  metis_tac[]
QED

Triviality list_rel_option_fill:
  !slots. LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots
    (MAP (\slot. case slot of NONE => 0w | SOME w => w) slots)
Proof
  Induct_on `slots`
  >- simp[]
  >- (Cases_on `h` >> simp[] >> first_assum ACCEPT_TAC)
QED

Triviality call_success_storage_ok:
  storage_ok H am tx /\
  source_typing_ok tops am tx /\
  call_state_rel tops runtime_bc am tx es /\
  call_within H tops am tx es /\
  calldata_result_rel H tops am tx es (INR NONE) es' /\
  LENGTH es.contexts = 1 /\ ~MEM tx.target es'.rollback.toDelete ==>
  !tx'. tx'.target = tx.target ==>
    storage_ok H (next_source_machine am es') tx'
Proof
  strip_tac >> Cases_on `calldata_dispatch tops tx.calldata`
  >- (qpat_x_assum `calldata_result_rel H tops am tx es (INR NONE) es'`
        (strip_assume_tac o REWRITE_RULE [calldata_result_rel_def]) >>
    gvs[frame_outcome_def]) >>
  rename1 `calldata_dispatch tops tx.calldata = SOME entry` >>
  PairCases_on `entry` >>
  rename1 `calldata_dispatch tops tx.calldata = SOME (f, vals)` >>
  qpat_x_assum `calldata_result_rel H tops am tx es (INR NONE) es'`
    (strip_assume_tac o REWRITE_RULE [calldata_result_rel_def]) >>
  gvs[] >>
  qpat_x_assum `call_result_rel H tops am (tx with <| function_name := f; args := vals |>) es (INR NONE) es'`
    (strip_assume_tac o BETA_RULE o
     REWRITE_RULE [call_result_rel_def, LET_THM]) >>
  qpat_x_assum `gas_readings_rel _ _`
    (strip_assume_tac o REWRITE_RULE [gas_readings_rel_def]) >>
  qabbrev_tac `gs = MAP (\slot. case slot of NONE => 0w | SOME w => w) slots` >>
  `LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots gs` by (
    simp[Abbr `gs`] >>
    irule list_rel_option_fill
  ) >>
  Cases_on `call_external (SOME (MAP SND (call_trace es))) gs am
      (tx with <| function_name := f; args := vals |>)` >>
  rename1 `call_external (SOME (MAP SND (call_trace es))) gs am
      (tx with <| function_name := f; args := vals |>) = (res, output)` >>
  PairCases_on `output` >>
  rename1 `call_external (SOME (MAP SND (call_trace es))) gs am
      (tx with <| function_name := f; args := vals |>) = (res, am', rqs)` >>
  gvs[] >>
  `source_typing_ok tops am (tx with <| function_name := f; args := vals |>) /\
   call_state_rel tops runtime_bc am
     (tx with <| function_name := f; args := vals |>) es` by
    simp[callPremiseDispatchTheory.call_premises_dispatch_invariant] >>
  `source_deployment_rel tops am
      (tx with <| function_name := f; args := vals |>)` by
    (qpat_x_assum `call_state_rel tops runtime_bc am
         (tx with <| function_name := f; args := vals |>) es`
       (strip_assume_tac o REWRITE_RULE [call_state_rel_def]) >>
     first_assum ACCEPT_TAC) >>
  `next_source_machine am' es' = next_source_machine am es'` by
    (irule call_external_next_source_machine >> metis_tac[]) >>
  gvs[] >>
  `source_result_ok res` by
    metis_tac[call_state_rel_no_recipient_overflow_public] >>
  `~source_exempt tops (res,am',rqs)` by
    (irule source_result_ok_not_exempt >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!gobs tail. _`
    (qspecl_then [`gs`, `[]`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  gvs[] >>
  qpat_x_assum `call_result_rel_at _ _ _ _ _ _ _` assume_tac >>
  qpat_x_assum `storage_ok H _ _` assume_tac >>
  qx_gen_tac `tx'` >> strip_tac >>
  qpat_x_assum `next_source_machine am' es' = next_source_machine am es'`
    (fn h => PURE_REWRITE_TAC [GSYM h]) >>
  irule call_next_storage_ok >>
  qexistsl_tac [`am`, `es`, `f`, `gs`, `res`, `rqs`, `tops`, `tx`,
               `(tx with <| function_name := f; args := vals |>)`, `vals`] >>
  rpt conj_tac
  >- gvs[vyperContextTheory.call_txn_component_equality]
  >- (qpat_x_assum
        `call_external (SOME (MAP SND (call_trace es))) gs am
           (tx with <| function_name := f; args := vals |>) = (res,am',rqs)`
        (fn h => PURE_REWRITE_TAC [h]) >>
      first_assum ACCEPT_TAC)
  >- simp[]
  >- gvs[vyperContextTheory.call_txn_component_equality]
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- simp[]
  >- (simp[] >> first_assum ACCEPT_TAC)
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
QED

Theorem lookup_account_world_after_call_code:
  (lookup_account a es'.rollback.accounts).code = (lookup_account a am.accounts).code /\
  ~MEM a es'.rollback.toDelete ==>
  (lookup_account a (world_after_call am r es').accounts).code = (lookup_account a am.accounts).code
Proof
  Cases_on `r` >- (Cases_on `x` >> simp[world_after_call_def]) >>
  Cases_on `y` >> simp[world_after_call_def, lookup_account_process_deletions]
QED

Theorem call_world_typed_code:
  call_entry_rel p am tx es /\ machine_well_typed am /\
  (lookup_account a am.accounts).code <> [] /\
  run_call es = SOME (r,es') /\ ~MEM a es'.rollback.toDelete /\
  (2 <= LENGTH es.contexts ==>
      (SND (HD es.contexts)).accounts = am.accounts) ==>
  machine_well_typed (world_after_call am r es') /\
  (lookup_account a (world_after_call am r es').accounts).code =
    (lookup_account a am.accounts).code
Proof
  strip_tac >>
  `accounts_well_typed es'.rollback.accounts /\
   !a. (lookup_account a am.accounts).code <> [] ==>
       (lookup_account a es'.rollback.accounts).code = (lookup_account a am.accounts).code` by
    (drule_all call_entry_rollback_typed_code >> simp[]) >>
  conj_tac
  >- (Cases_on `r` >- (Cases_on `x` >> fs[world_after_call_def, machine_well_typed_def]) >>
      Cases_on `y` >> simp[world_after_call_def] >>
      irule next_source_machine_well_typed >> fs[machine_well_typed_def]) >>
  irule lookup_account_world_after_call_code >> simp[]
QED

(* es's frame was entered by a call made in world am: the caller's saved
   snapshot holds am's accounts and transient storage. A root frame has no
   caller, so nothing is asked of it. *)
Definition frame_entered_at_def:
  frame_entered_at am es <=>
    (2 <= LENGTH es.contexts ==>
       (SND (HD es.contexts)).accounts = am.accounts /\
       (SND (HD es.contexts)).tStorage = am.tStorage)
End

Triviality nested_failed_call_deployed:
  deployed H tops runtime_bc am p a /\
  2 <= LENGTH es.contexts /\
  (SND (HD es.contexts)).accounts = am.accounts /\
  (SND (HD es.contexts)).tStorage = am.tStorage /\
  frame_outcome es r es' (SOME exc) out lgs ==>
  deployed H tops runtime_bc (world_after_call am r es') p a
Proof
  strip_tac >> drule_all guard_nested_frame_outcome >> strip_tac >>
  Cases_on `r` >> gvs[world_after_call_def] >>
  gvs[deployed_def, account_immutables_def, source_typing_ok_def,
      source_deployment_rel_def, layouts_agree_def, machine_well_typed_def,
      storage_ok_def, vyperInterpreterTheory.initial_state_def] >>
  rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[] >>
  irule (iffRL storage_well_formed_on_backends) >>
  goal_assum $ drule_at Any >> simp[]
QED

Triviality call_at_has_frame_outcome:
  call_result_rel_at gs tops am tx es r es' /\
  call_external (SOME (MAP SND (call_trace es))) gs am tx = (res,am',rqs) ==>
  ?exc out lgs. frame_outcome es r es' exc out lgs
Proof
  Cases_on `res` >> simp[call_result_rel_at_def] >> strip_tac >> gvs[]
  >- metis_tac[] >>
  Cases_on `y` >>
  gvs[exception_outcome_rel_def] >>
  metis_tac[]
QED

Triviality nested_dispatched_storage_ok:
  source_typing_ok tops am tx /\ call_state_rel tops runtime_bc am tx es /\
  storage_ok H am tx /\ call_within H tops am tx es /\
  calldata_dispatch tops tx.calldata = SOME (f,vals) /\
  call_result_rel H tops am (tx with <|function_name := f; args := vals|>) es r es' /\
  2 <= LENGTH es.contexts /\
  (SND (HD es.contexts)).accounts = am.accounts /\
  (SND (HD es.contexts)).tStorage = am.tStorage /\
  ~MEM tx.target es'.rollback.toDelete ==>
  r = INL () /\
  !tx'. tx'.target = tx.target ==>
    storage_ok H (world_after_call am r es') tx'
Proof
  strip_tac >>
  qabbrev_tac `txd = tx with <|function_name := f; args := vals|>` >>
  `txd.target = tx.target` by simp[Abbr `txd`] >>
  `call_state_rel tops runtime_bc am txd es` by
    fs[Abbr `txd`, call_premises_dispatch_invariant] >>
  qpat_x_assum `call_result_rel _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o
     REWRITE_RULE [call_result_rel_def, LET_THM, gas_readings_rel_def]) >>
  qabbrev_tac `gs = MAP (\slot. case slot of NONE => 0w | SOME w => w) slots` >>
  `LIST_REL (\slot w. slot = NONE \/ slot = SOME w) slots gs` by
    simp[Abbr `gs`, list_rel_option_fill] >>
  `?res am' rqs obs. call_external_trace (SOME (MAP SND (call_trace es)))
     gs am txd = (res,am',rqs,obs)` by metis_tac[pairTheory.ABS_PAIR_THM] >>
  drule call_external_trace_result >> strip_tac >>
  qpat_x_assum `!gobs tail. _` (qspecl_then [`gs`, `[]`] mp_tac) >>
  simp[] >> strip_tac >>
  `source_result_ok res` by
    metis_tac[call_state_rel_no_recipient_overflow_public] >>
  `~source_exempt tops (res,am',rqs)` by
    (irule source_result_ok_not_exempt >> first_assum ACCEPT_TAC) >>
  `?exc out lgs. frame_outcome es r es' exc out lgs` by
    metis_tac[call_at_has_frame_outcome] >>
  `r = INL ()` by
    (drule_all guard_nested_frame_outcome >> Cases_on `r` >> simp[]) >>
  simp[] >>
  qabbrev_tac `cx = initial_evaluation_context am.sources am.layouts tx NONE` >>
  `cx.txn.target = tx.target` by simp[Abbr `cx`, initial_evaluation_context_def] >>
  `storage_observations_ok cx H obs` by
    (fs[call_within_def, Abbr `cx`, Abbr `txd`] >>
     qpat_x_assum `!gobs. storage_observations_ok _ _ _`
       (qspec_then `gs` mp_tac) >> simp[]) >>
  `horizon_ok H /\ storage_well_formed_on cx (initial_state am []) (FST H)` by
    fs[storage_ok_def, Abbr `cx`] >>
  `storage_well_formed_on cx (initial_state am' []) (FST H)` by
    (qpat_x_assum `storage_ok H am' txd` mp_tac >> simp[storage_ok_def] >>
     strip_tac >>
     irule (iffLR storage_well_formed_on_target) >>
     goal_assum $ drule_at Any >>
     simp[Abbr `cx`, initial_evaluation_context_def]) >>
  `storage_well_formed_on cx
     (empty_state with <|accounts := (SND (HD es.contexts)).accounts;
                         tStorage := (SND (HD es.contexts)).tStorage|>) (FST H)` by
    (irule (iffRL storage_well_formed_on_backends) >>
     qexists_tac `initial_state am []` >>
     simp[vyperInterpreterTheory.initial_state_def]) >>
  `storage_well_formed_on cx
     (empty_state with <|accounts := es'.rollback.accounts;
                         tStorage := es'.rollback.tStorage|>) (FST H)` by
    (irule guard_terminal_backend_well_formed >>
     conj_tac >- fs[horizon_ok_def] >>
     qexistsl_tac [`am`, `am'`, `es`, `gs`, `obs`, `r`, `res`, `rqs`, `tops`, `txd`] >>
     fs[horizon_ok_def, storage_observations_ok_def]) >>
  rpt strip_tac >>
  simp[storage_ok_def, world_after_call_def] >>
  irule (iffRL storage_well_formed_on_target) >>
  qexists_tac `cx` >>
  simp[initial_evaluation_context_def] >>
  irule (iffRL storage_well_formed_on_backends) >>
  qexists_tac `empty_state with <|accounts := es'.rollback.accounts;
                                  tStorage := es'.rollback.tStorage|>` >>
  simp[vyperInterpreterTheory.initial_state_def]
QED

Triviality deployed_after_nested_call:
  runtime_bc <> [] /\ deployed H tops runtime_bc am p tx.target /\
  call_entry_rel p am tx es /\ 2 <= LENGTH es.contexts /\
  (SND (HD es.contexts)).accounts = am.accounts /\
  run_call es = SOME (INL (),es') /\
  (!tx'. tx'.target = tx.target ==> storage_ok H (world_after_call am (INL () : unit + vfmExecution$exception option) es') tx') ==>
  deployed H tops runtime_bc (world_after_call am (INL () : unit + vfmExecution$exception option) es') p tx.target
Proof
  strip_tac >>
  qpat_x_assum `deployed _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [deployed_def]) >>
  drule call_entry_rel_target_code_nonempty >> strip_tac >>
  `(lookup_account p am.accounts).code <> []` by fs[installed_code_rel_def] >>
  `accounts_well_typed es'.rollback.accounts /\
   !a. (lookup_account a am.accounts).code <> [] ==>
       (lookup_account a es'.rollback.accounts).code = (lookup_account a am.accounts).code` by
    (irule call_entry_rollback_typed_code >>
     qpat_assum `call_entry_rel _ _ _ _` (irule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  simp[deployed_def, world_after_call_def] >>
  conj_tac >- fs[account_immutables_def] >>
  qx_gen_tac `tx'` >> strip_tac >>
  qpat_x_assum `!t. t.target = _ ==> storage_ok _ _ _`
    (qspec_then `tx'` mp_tac) >> simp[world_after_call_def] >> strip_tac >>
  qpat_x_assum `!t. t.target = _ /\ _ ==> source_typing_ok _ _ _ /\ _`
    (qspec_then `tx'` mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `tx'.target = tx.target` (SUBST_ALL_TAC o GSYM) >>
  fs[source_deployment_rel_def, layouts_agree_def, source_typing_ok_def,
     machine_well_typed_def, account_immutables_def] >>
  qexistsl_tac [`art`, `cenv`] >> simp[]
QED

(* TOP-LEVEL: call correctness and preservation of a surviving deployment. *)
Theorem vyper_call_correct_deployed:
  !fin policy tops deploy_bc runtime_bc am tx es H p.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deployed H tops runtime_bc am p tx.target /\
    call_tx_well_typed tx /\ call_entry_rel p am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    call_within H tops am tx es
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_starved es r es' \/
       calldata_result_rel H tops am tx es r es') /\
      (~MEM tx.target es'.rollback.toDelete /\ ~MEM p es'.rollback.toDelete /\
       frame_entered_at am es ==>
       deployed H tops runtime_bc (world_after_call am r es') p tx.target)
Proof
  rpt gen_tac >> strip_tac >>
  `runtime_bc <> []` by
    (fs[accepted_finalizers_def]
     >- (gvs[] >> metis_tac[compile_vyper_runtime_nonempty]) >>
     gvs[] >> drule compile_vyper_runtime_phases_asm_opt >>
     metis_tac[codegen_assembly_finalizer_nonempty]) >>
  `source_typing_ok tops am tx /\ call_state_rel tops runtime_bc am tx es /\
   storage_ok H am tx` by
    (drule_all (iffRL call_premises_deployed) >> simp[]) >>
  drule_all e2eCorrectnessTheory.vyper_call_correct >>
  disch_then (qx_choosel_then [`r`, `es'`]
    (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >> conj_tac
  >- (qpat_x_assum `frame_resource_starved _ _ _ \/ _` strip_assume_tac >>
      simp[] >> drule_all call_entry_resource_starved >> simp[]) >>
  PURE_REWRITE_TAC [frame_entered_at_def] >> strip_tac >>
  `wf_state es /\ es.contexts <> []` by
    fs[call_entry_rel_def, evm_state_ok_def] >>
  Cases_on `LENGTH es.contexts = 1`
  >- (`~ISL r` by
        (Cases_on `r` >> simp[] >>
         Cases_on `x` >> drule_all run_call_inl_length >> strip_tac >>
         drule_all run_call_preserves_wf_state >>
         Cases_on `es'.contexts` >> fs[wf_state_def]) >>
      Cases_on `r = INR NONE`
      >- (simp[world_after_call_def] >>
          qpat_x_assum `frame_resource_starved es r es' \/
             calldata_result_rel H tops am tx es r es'`
            (strip_assume_tac o REWRITE_RULE [frame_resource_starved_def]) >>
          gvs[frame_outcome_def] >>
          Cases_on `call_external NONE [] am tx` >>
          rename1 `call_external NONE [] am tx = (res, output)` >>
          PairCases_on `output` >>
          rename1 `call_external NONE [] am tx = (res, am_out, rqs)` >>
          `next_source_machine am_out es' = next_source_machine am es'` by
            (irule call_external_next_source_machine >>
             fs[call_state_rel_def] >> metis_tac[]) >>
          `!tx'. tx'.target = tx.target /\ call_tx_well_typed tx' ==>
                 storage_ok H (next_source_machine am_out es') tx'` by
            metis_tac[call_success_storage_ok] >>
          drule_all call_preserves_deployed >> simp[]) >>
      Cases_on `r` >> gvs[world_after_call_def] >>
      Cases_on `y` >> gvs[world_after_call_def]) >>
  `2 <= LENGTH es.contexts` by
    (Cases_on `es.contexts` >> fs[] >> Cases_on `t` >> fs[]) >>
  `(SND (HD es.contexts)).accounts = am.accounts /\
   (SND (HD es.contexts)).tStorage = am.tStorage` by fs[] >>
  qpat_x_assum `frame_resource_starved _ _ _ \/ _` strip_assume_tac
  >- (fs[frame_resource_starved_def] >>
      drule_all nested_failed_call_deployed >> simp[]) >>
  Cases_on `calldata_dispatch tops tx.calldata`
  >- (fs[calldata_result_rel_def] >>
      drule_all nested_failed_call_deployed >> simp[]) >>
  rename1 `calldata_dispatch tops tx.calldata = SOME entry` >>
  PairCases_on `entry` >> fs[calldata_result_rel_def] >>
  drule_all nested_dispatched_storage_ok >> strip_tac >> gvs[] >>
  irule deployed_after_nested_call >> simp[] >>
  qexists_tac `es` >> simp[]
QED

(* TOP-LEVEL: the sufficient-gas companion for a deployed call. *)
Theorem vyper_call_gas_sufficient_deployed:
  !fin policy tops deploy_bc runtime_bc am tx es H p.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deployed H tops runtime_bc am p tx.target /\
    call_tx_well_typed tx /\ call_entry_rel p am tx es
    ==>
    ?g. !g'.
      g <= g' ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (call_within H tops am tx (add_frame_gas g' es) /\
         (!f vals.
            calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
              (!obs. ~e2eGasSufficient$gas_source_exempt tops
                 (tx with <| function_name := f; args := vals |>)
                 (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                    obs am (tx with <| function_name := f; args := vals |>))) /\
              LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64) ==>
         ~frame_raises (add_frame_gas g' es) OutOfGas)
Proof
  rpt gen_tac >> strip_tac >>
  `source_typing_ok tops am tx /\ call_state_rel tops runtime_bc am tx es /\
   storage_ok H am tx` by
    (drule_all (iffRL call_premises_deployed) >> simp[]) >>
  drule_all e2eGasSufficientTopTheory.vyper_call_gas_sufficient >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexistsl_tac [`r`, `es'`] >> simp[] >> strip_tac >>
  first_x_assum irule >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!f vals. calldata_dispatch _ _ = _ ==> _`
    (drule_then strip_assume_tac) >>
  simp[] >> gen_tac >>
  irule valid_horizon_call_storage_ok >>
  qexists_tac `H` >> metis_tac[valid_horizon_for_dispatch]
QED
