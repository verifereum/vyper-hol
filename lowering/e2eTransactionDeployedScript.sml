(* The linked deployment invariant across Verifereum transaction worlds. *)
Theory e2eTransactionDeployed
Ancestors
  arithmetic list pair words
  e2eDefs[qualified,ignore_grammar] e2eCorrectness[qualified,ignore_grammar]
  e2eComposition e2eDeployed e2eLifecycle e2eModsDeployed e2eModsDefs e2eTransactionHistory
  e2eTransactionBoundary e2eTransactionEntry linkedCallWorldFrame linkedCallWorldStorage
  compileUnit linkedCompilePhases codegenAsmProgOk asmCodePrefix asmOptimizer
  vfmState vfmContext vfmExecution vfmExecutionProp vfmAccountDeletion
  vfmRunCall vfmContextLength vfmTotalBalance vfmTransactionFrame finite_set
  frameOutcome callTrace
  vyperInterpreter vyperContext vyperStorageFootprint vyperStorageBackend
  vyperLookupStorage vyperStorage
  vyperTypeContractSoundness vyperTypeInitialState

(* The source machine between transactions: the deployment's sources,
   layouts, immutables and exports, over the EVM's accounts. *)
Definition source_world_def:
  source_world am accs =
    am with <| accounts := accs; tStorage := empty_transient_storage;
               logs := []; pending_deletions := [] |>
End

(* Code, contract metadata and the two storage backends determine
   deployment readiness once the new account world is well typed. *)
Theorem deployed_mods_move:
  deployed_mods H mods exps runtime_bc am a a /\
  am'.sources = am.sources /\ am'.exports = am.exports /\
  am'.layouts = am.layouts /\ am'.immutables = am.immutables /\
  accounts_well_typed am'.accounts /\
  (lookup_account a am'.accounts).code = (lookup_account a am.accounts).code /\
  (lookup_account a am'.accounts).storage = (lookup_account a am.accounts).storage /\
  (am'.tStorage a = am.tStorage a \/ am'.tStorage a = empty_storage) ==>
  deployed_mods H mods exps runtime_bc am' a a
Proof
  simp[deployed_mods_def, e2eDefsTheory.account_immutables_def] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  simp[] >>
  rpt gen_tac >> strip_tac >>
  `source_deployment_rel_mods mods exps am' tx =
   source_deployment_rel_mods mods exps am tx` by
    (PURE_REWRITE_TAC [source_deployment_rel_mods_def, layouts_agree_mods_def] >>
     asm_rewrite_tac []) >>
  qpat_x_assum `!tx. _ ==> _` (qspec_then `tx` mp_tac) >>
  simp[] >> strip_tac >>
  rpt conj_tac
  >- (fs[source_typing_ok_mods_def, machine_well_typed_def,
         e2eDefsTheory.account_immutables_def] >>
      qexists_tac `art` >> gvs[]) >>
  fs[e2eCorrectnessTheory.storage_ok_def, storage_well_formed_on_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM (b, slot, tv) (FST H)` >>
  qpat_x_assum `!b slot tv. MEM _ _ ==> _`
    (qspecl_then [`b`, `slot`, `tv`] mp_tac) >>
  Cases_on `b` >>
  gvs[initial_evaluation_context_def, vyperInterpreterTheory.initial_state_def,
      get_storage_def, lookup_account_def] >>
  strip_tac >>
  irule (CONJUNCT1 slots_in_range_zero_reads) >>
  simp[read_slot_def, lookup_storage_def, empty_storage_def] >>
  qexistsl_tac [`w2n slot`, `am.tStorage tx.target`] >> first_assum ACCEPT_TAC
QED

Theorem deployed_mods_source_world:
  deployed_mods H mods exps runtime_bc am a a /\
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  (lookup_account a accs).code = (lookup_account a am.accounts).code /\
  (lookup_account a accs).storage = (lookup_account a am.accounts).storage ==>
  deployed_mods H mods exps runtime_bc (source_world am accs) a a
Proof
  strip_tac >>
  mp_tac (Q.INST [`am'` |-> `source_world am accs`] deployed_mods_move) >>
  simp[source_world_def, empty_transient_storage_def, transaction_accounts_well_typed]
QED

Triviality deployed_mods_ordinary_code:
  fin IN accepted_finalizers /\
  compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  deployed_mods H mods exps runtime_bc am a a ==>
  (lookup_account a am.accounts).code <> [] /\
  ~is_delegation (lookup_account a am.accounts).code
Proof
  strip_tac >>
  drule_all compile_vyper_mods_runtime_nonempty >> strip_tac >>
  `~(?t. runtime_bc = 0xEFw :: t)` by
    (qpat_assum `compile_vyper_mods _ _ _ _ = _`
       (strip_assume_tac o MATCH_MP compile_vyper_with_mods_success_phases o
        REWRITE_RULE [compile_vyper_mods_def]) >>
     irule finalize_codegen_not_ef >> metis_tac[]) >>
  fs[deployed_mods_def, installed_code_rel_mods_def] >>
  Cases_on `runtime_bc` >> gvs[is_delegation_def, delegation_prefix_def]
QED

Triviality call_result_frame:
  frame_starved es res after \/
  calldata_result_rel_mods H mods exps am tx es res after ==>
  ?exc out lgs. frame_outcome es res after exc out lgs
Proof
  strip_tac >- (fs[frame_starved_def] >> metis_tac[]) >>
  Cases_on `calldata_dispatch_mods mods exps tx.calldata` >>
  fs[calldata_result_rel_mods_def] >- metis_tac[] >>
  PairCases_on `x` >> gvs[calldata_result_rel_mods_def] >>
  fs[call_result_rel_mods_def] >>
  drule gas_readings_rel_exists >> BETA_TAC >> strip_tac >>
  rename1 `call_result_rel_at_mods observed mods exps am _ es res after` >>
  Cases_on `call_external (SOME (MAP SND (call_trace es))) observed am
      (tx with <|function_name := x0; args := x1|>)` >>
  rename1 `call_external _ _ _ _ = result` >> PairCases_on `result` >>
  drule_all linked_call_at_effects >> metis_tac[]
QED

Triviality run_create_entry_outcome_mods:
  fin IN accepted_finalizers /\
  compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  tx_ok H mods exps am a dom chainId ph blk accs tx /\
  run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) /\
  entry_into a s e /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code /\
  deployed_mods H mods exps runtime_bc (entry_world am e) a a ==>
  ?res after.
    run_call e = SOME (res, after) /\
    (frame_starved e res after \/
     calldata_result_rel_mods H mods exps (entry_world am e) (entry_txn e)
       e res after) /\
    (e = s ==> ?exc. res = INR exc) /\
    (e <> s ==> res = INL ()) /\
    (~MEM a after.rollback.toDelete ==>
     deployed_mods H mods exps runtime_bc
       (world_after_call (entry_world am e) res after) a a)
Proof
  strip_tac >>
  drule_all deployed_mods_ordinary_code >> strip_tac >>
  `~is_delegation (lookup_account a (SND (HD e.contexts)).accounts).code` by
    fs[entry_world_def] >>
  fs[tx_ok_def] >>
  mp_tac (Q.INST [`a` |-> `a`, `accs` |-> `accs`, `acc` |-> `acc`,
    `dom` |-> `dom`, `chainId` |-> `chainId`, `ph` |-> `ph`, `blk` |-> `blk`,
    `tx` |-> `tx`, `s` |-> `s`, `e` |-> `e`, `p` |-> `p`, `am` |-> `am`]
    run_create_call_premises) >> simp[] >> strip_tac >>
  `call_within_mods H mods exps (entry_world am e) (entry_txn e) e` by
    metis_tac[calls_within_def] >>
  qspecl_then [`fin`, `policy`, `mods`, `exps`, `deploy_bc`, `runtime_bc`,
    `entry_world am e`, `entry_txn e`, `e`, `H`, `a`] mp_tac
    vyper_call_correct_deployed_mods >>
  simp[] >> disch_then (qx_choosel_then [`r`, `es'`]
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
  drule call_result_frame >> strip_tac >>
  qexistsl_tac [`r`, `es'`] >> simp[] >>
  drule run_create_entry >> strip_tac >>
  Cases_on `e = s`
  >- gvs[frame_outcome_def] >>
  `2 <= LENGTH e.contexts` by (fs[entry_into_def] >> decide_tac) >>
  fs[frame_outcome_def] >>
  Cases_on `rest` >> gvs[]
QED

Triviality deployed_mods_accounts_typed:
  deployed_mods H mods exps runtime_bc am a a ==> accounts_well_typed am.accounts
Proof
  simp[deployed_mods_def] >> strip_tac >>
  first_x_assum (qspec_then `empty_call_txn with target := a` mp_tac) >>
  simp[call_tx_well_typed_def, empty_call_txn_def] >> strip_tac >>
  fs[source_typing_ok_mods_def, machine_well_typed_def]
QED

Theorem history_deployed_mods:
  fin IN accepted_finalizers /\
  compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  deployed_mods H mods exps runtime_bc (source_world am accs) a a /\
  history H mods exps am a accs accs' ==>
  wf_accounts accs' /\ total_balance accs' < 2 ** 256 /\
  deployed_mods H mods exps runtime_bc (source_world am accs') a a
Proof
  strip_tac >>
  qabbrev_tac `P = \(account, ts).
    ?w. deployed_mods H mods exps runtime_bc w a a /\
        w.sources = am.sources /\ w.exports = am.exports /\
        w.layouts = am.layouts /\ w.immutables = am.immutables /\
        (lookup_account a w.accounts).code = account.code /\
        (lookup_account a w.accounts).storage = account.storage /\
        w.tStorage a = ts` >>
  `P (lookup_account a accs, empty_transient_storage a)` by
    (simp[Abbr `P`] >>
     qexists_tac `source_world am accs` >> simp[source_world_def]) >>
  `!account account' ts.
     P (account,ts) /\ account'.code = account.code /\
     account'.storage = account.storage ==> P (account',ts)` by
    simp[Abbr `P`] >>
  `!account ts. P (account,ts) ==> account.code <> [] /\ ~is_delegation account.code` by
    (simp[Abbr `P`] >> rpt strip_tac >> drule_all deployed_mods_ordinary_code >>
     simp[]) >>
  `!account ts. P (account,ts) ==> P (account,empty_transient_storage a)` by
    (simp[Abbr `P`] >> rpt strip_tac >>
     drule deployed_mods_accounts_typed >> strip_tac >>
     qexists_tac `w with tStorage := empty_transient_storage` >>
     simp[] >> mp_tac (Q.INST [`a` |-> `a`, `H` |-> `H`, `mods` |-> `mods`,
       `exps` |-> `exps`, `runtime_bc` |-> `runtime_bc`, `am` |-> `w`,
       `am'` |-> `w with tStorage := empty_transient_storage`] deployed_mods_move) >>
     simp[empty_transient_storage_def]) >>
  `!accounts ts w.
      P (lookup_account a accounts, ts) /\
      w.sources = am.sources /\ w.exports = am.exports /\
      w.layouts = am.layouts /\ w.immutables = am.immutables /\
      w.accounts = accounts /\ w.tStorage a = ts /\
      wf_accounts accounts /\ total_balance accounts < 2 ** 256 ==>
      deployed_mods H mods exps runtime_bc w a a` by
    (simp[Abbr `P`] >> qx_gen_tac `world` >>
     disch_then (CONJUNCTS_THEN2 (qx_choose_then `witness` strip_assume_tac)
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) >>
     mp_tac (Q.INST [`a` |-> `a`, `H` |-> `H`, `mods` |-> `mods`,
       `exps` |-> `exps`, `runtime_bc` |-> `runtime_bc`, `am` |-> `witness`,
       `am'` |-> `world`] deployed_mods_move) >>
     fs[transaction_accounts_well_typed]) >>
  mp_tac (Q.INST [`P` |-> `P`] history_preserves_account) >>
  impl_tac >- suspend "entry_preservation" >>
  disch_then (qspecl_then [`accs`, `accs'`] mp_tac) >> simp[] >>
  strip_tac >> first_x_assum irule >> simp[source_world_def]
QED

Resume history_deployed_mods[entry_preservation]:
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  rename1 `run_create dom F chainId ph blk before tx = SOME (INR (acc, s, NONE))` >>
  `(lookup_account a before).code <> [] /\
   ~is_delegation (lookup_account a before).code` by
    metis_tac[] >>
  `(?d. dom = Collect d)` by fs[tx_ok_def] >>
  mp_tac (Q.INST [`a` |-> `a`, `accs` |-> `before`, `acc` |-> `acc`,
    `dom` |-> `dom`, `chainId` |-> `chainId`, `ph` |-> `ph`, `blk` |-> `blk`,
    `tx` |-> `tx`, `s` |-> `s`, `e` |-> `e`, `p` |-> `NONE : address option`]
    run_create_entry_into_invariants) >> simp[] >> strip_tac >>
  `deployed_mods H mods exps runtime_bc (entry_world am e) a a` by
    (first_x_assum irule >> simp[entry_world_def]) >>
  drule_all run_create_entry_outcome_mods >> strip_tac >>
  `(lookup_account a e.rollback.accounts).code <> []` by
    metis_tac[] >>
  `~MEM a after.rollback.toDelete` by
    (strip_tac >> fs[e2eDefsTheory.evm_state_ok_def] >>
     mp_tac (Q.INST [`a` |-> `a`, `es` |-> `e`, `es'` |-> `after`, `r` |-> `res`]
       run_call_to_delete) >> simp[NULL_EQ]) >>
  gvs[] >>
  simp[Abbr `P`] >>
  qexists_tac `world_after_call (entry_world am e) res after` >>
  simp[call_world_static_fields, entry_world_def] >>
  (Cases_on `e = s`
   >- (qpat_assum `e = s ==> res = INR NONE` drule >>
       disch_then SUBST1_TAC >>
       simp[world_after_call_def, e2eDefsTheory.next_source_machine_def,
            lookup_account_process_deletions])
   >- (qpat_assum `e <> s ==> res = INL ()` drule >>
       disch_then SUBST1_TAC >>
       simp[world_after_call_def]))
QED

Finalise history_deployed_mods

Theorem run_transaction_deployed_mods:
  fin IN accepted_finalizers /\
  compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  deployed_mods H mods exps runtime_bc (source_world am accs) a a /\
  tx_ok H mods exps am a dom chainId ph blk accs tx /\
  run_transaction dom F chainId ph blk accs tx = SOME (tr, accs') ==>
  wf_accounts accs' /\ total_balance accs' < 2 ** 256 /\
  deployed_mods H mods exps runtime_bc (source_world am accs') a a
Proof
  strip_tac >>
  `history H mods exps am a accs accs'` by metis_tac[history_rules] >>
  metis_tac[history_deployed_mods]
QED

Theorem run_create_call_correct_deployed_mods:
  fin IN accepted_finalizers /\
  compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  deployed_mods H mods exps runtime_bc (source_world am accs) a a /\
  ~fIN a precompile_addresses /\ tx.to = SOME a /\
  tx_ok H mods exps am a dom chainId ph blk accs tx /\
  run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) ==>
  p = NONE /\
  ?exc after.
    run_call s = SOME (INR exc, after) /\
    run_transaction dom F chainId ph blk accs tx =
      SOME (post_transaction_accounting blk tx exc acc after) /\
    (frame_starved s (INR exc) after \/
     calldata_result_rel_mods H mods exps (entry_world am s) (entry_txn s)
       s (INR exc) after)
Proof
  strip_tac >>
  drule_all deployed_mods_ordinary_code >>
  simp[source_world_def] >> strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  `entry_into a s s` by simp[entry_into_def, callee_from_tx_to_def] >>
  `wf_accounts acc` by (drule_all run_create_wf_state >> simp[]) >>
  `total_balance acc < 2 ** 256` by
    (drule_all run_create_entry_bounds >> strip_tac >> decide_tac) >>
  `entry_world am s = source_world am acc` by
    simp[entry_world_def, source_world_def, initial_rollback_def] >>
  `deployed_mods H mods exps runtime_bc (entry_world am s) a a` by
    (mp_tac (Q.INST [`am` |-> `source_world am accs`, `am'` |-> `source_world am acc`]
       deployed_mods_move) >>
     fs[source_world_def, transaction_accounts_well_typed]) >>
  `run s = run_call s` by simp[run_call_eq_run_single_context] >>
  drule_all run_create_entry_outcome_mods >> strip_tac >>
  gvs[callee_from_tx_to_def] >>
  fs[run_transaction_def] >>
  metis_tac[]
QED
