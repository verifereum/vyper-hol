(* Transport source constructor storage to the surviving installed account. *)
Theory linkedDeployHorizon
Ancestors
  e2eLifecycle e2eDeployModsDefs e2eCorrectness accountsRelProps
  loweringStateRelDefs vyperStorageFootprint vyperInterpreter vyperContext
  vyperCallFiniteStorage vyperCallFiniteStorageSupport vyperTypeInvariants
  vyperTypeContractSoundness vyperTypeContractModes[qualified] vfmState vfmProg
  words vyperStorageBackend

Triviality persistent_storage_dead_mono:
  regions_consistent (FST H) /\
  (!region. MEM region (FST H0) ==> MEM region (FST H)) /\
  storage_dead H0 F st j b ==>
  storage_dead H F st j b
Proof
  rw[storage_dead_def, regions_consistent_def] >>
  qexistsl_tac [`slot`, `tv`] >> metis_tac[]
QED

Triviality installed_accounts_agree_storage:
  ~MEM a es'.rollback.toDelete /\
  accounts_agree H0 a am'.accounts
    (process_deletions es'.rollback.toDelete
      (update_account a (lookup_account a es'.rollback.accounts with
                           code := (lookup_account a am'.accounts).code)
         es'.rollback.accounts)) ==>
  storage_agree (storage_dead H0 F (lookup_account a am'.accounts).storage)
    (lookup_account a am'.accounts).storage
    (lookup_account a es'.rollback.accounts).storage
Proof
  Cases_on `MEM a es'.rollback.toDelete` >>
  simp[accounts_agree_def, GSYM lookup_account_def,
       lookup_account_process_deletions, lookup_account_update_account_same]
QED

Theorem installed_accounts_storage_ok:
  storage_ok H am' tx /\
  (!region. MEM region (FST H0) ==> MEM region (FST H)) /\
  ~MEM tx.target es'.rollback.toDelete /\
  accounts_agree H0 tx.target am'.accounts
    (process_deletions es'.rollback.toDelete
      (update_account tx.target (lookup_account tx.target es'.rollback.accounts with
                                  code := (lookup_account tx.target am'.accounts).code)
        es'.rollback.accounts)) /\
  tx'.target = tx.target ==>
  storage_ok H (next_source_machine am' es') tx'
Proof
  strip_tac >>
  drule_all installed_accounts_agree_storage >> strip_tac >>
  gvs[storage_ok_def] >>
  irule storage_well_formed_on_horizon_extension >>
  qexistsl_tac [`storage_dead H0 F (lookup_account tx.target am'.accounts).storage`,
                `FST H`, `initial_evaluation_context am'.sources am'.layouts tx NONE`] >>
  fs[initial_evaluation_context_def, horizon_ok_def] >>
  rpt strip_tac >>
  drule_all persistent_storage_dead_mono >> strip_tac >>
  drule observed_storage_region_read_live >>
  rw[storage_read_live_def] >> metis_tac[]
QED

Triviality loaded_contract_storage_ok:
  deploy_typing_ok_mods mods exps am tx /\
  horizon_ok H /\
  (lookup_account tx.target am.accounts).storage = empty_storage /\
  am.tStorage tx.target = empty_storage /\
  storage_observations_ok (initial_evaluation_context am.sources am.layouts tx NONE) H obs /\
  load_contract_trace orc gs am tx mods exps = (INL (am', rqs), obs) ==>
  storage_ok H am' tx
Proof
  strip_tac >>
  `storage_observations_ok (deploy_evaluation_context_mods mods am tx) H obs` by
    (irule (iffRL storage_observations_ok_target) >>
     goal_assum (drule_at Any) >>
     simp[deploy_evaluation_context_mods_def, initial_evaluation_context_def]) >>
  `valid_horizon (deploy_evaluation_context_mods mods am tx)
      (initial_state am []) H obs` by
    (fs[valid_horizon_def, horizon_ok_def] >>
     irule empty_storage_well_formed_on >>
     Cases >> gvs[get_storage_def, deploy_evaluation_context_mods_def,
                  initial_evaluation_context_def, initial_state_def, lookup_account_def]) >>
  fs[deploy_typing_ok_mods_def] >>
  drule vyperTypeContractModesTheory.check_contract_deploy_implies_runtime >>
  strip_tac >>
  `storage_well_formed_on (deploy_evaluation_context_mods mods am tx)
      (initial_state am' []) (FST H)` by
    (fs[deploy_evaluation_context_mods_def] >>
     irule load_contract_storage_well_formed_on >>
     conj_tac >- fs[call_tx_well_typed_def, context_well_typed_def,
                     initial_evaluation_context_def] >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac >- (qexists_tac `runtime_art` >> simp[]) >>
     conj_tac >- (qexists_tac `deploy_art` >> simp[]) >>
     qexistsl_tac [`exps`, `gs`, `obs`, `orc`, `rqs`] >>
     simp[]) >>
  simp[storage_ok_def] >>
  irule (iffRL storage_well_formed_on_target) >>
  goal_assum (drule_at Any) >>
  simp[deploy_evaluation_context_mods_def, initial_evaluation_context_def]
QED

Theorem linked_deploy_installed_storage_ok:
  deploy_typing_ok_mods mods exps am tx /\
  horizon_ok H /\
  (lookup_account tx.target am.accounts).storage = empty_storage /\
  am.tStorage tx.target = empty_storage /\
  deploy_within_mods H mods exps am tx es /\
  ~MEM tx.target es'.rollback.toDelete /\
  load_contract (SOME (MAP SND (call_trace es))) gs am tx mods exps = INL (am', rqs) /\
  deploy_result_rel_mods
    (storage_trace_horizon
      (SND (load_contract_trace (SOME (MAP SND (call_trace es))) gs am tx mods exps)))
    mods runtime_bc tx es r es' (INL (am', rqs)) /\
  tx'.target = tx.target ==>
  storage_ok H (next_source_machine am' es') tx'
Proof
  strip_tac >>
  qabbrev_tac `orc = SOME (MAP SND (call_trace es))` >>
  qabbrev_tac `obs = SND (load_contract_trace orc gs am tx mods exps)` >>
  `storage_observations_ok (initial_evaluation_context am.sources am.layouts tx NONE)
      H obs` by fs[deploy_within_mods_def, Abbr `obs`, Abbr `orc`] >>
  `storage_ok H am' tx` by
    (`load_contract_trace orc gs am tx mods exps = (INL (am',rqs), obs)` by
       (Cases_on `load_contract_trace orc gs am tx mods exps` >>
        gvs[load_contract_def, Abbr `obs`]) >>
     drule_all loaded_contract_storage_ok >> simp[]) >>
  irule installed_accounts_storage_ok >>
  qexistsl_tac [`storage_trace_horizon obs`, `tx`] >>
  simp[] >> conj_tac
  >- fs[storage_trace_horizon_def, storage_observations_ok_def, listTheory.EVERY_MEM] >>
  qpat_x_assum `deploy_result_rel_mods _ _ _ _ _ _ _ _` mp_tac >>
  Cases_on `ALOOKUP am'.sources tx.target = NONE` >>
  simp[deploy_result_rel_mods_def]
QED
