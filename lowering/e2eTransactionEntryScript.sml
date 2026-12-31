(* Source entry relations for Verifereum transaction frames. *)
Theory e2eTransactionEntry
Ancestors
  arithmetic list rich_list pair combin words
  e2eDefs[qualified,ignore_grammar] e2eDeployEntry[qualified,ignore_grammar]
  e2eDeployModsDefs e2eTransactionHistory e2eTransactionBoundary e2eCallTraceBound
  e2eDeployed loweringStateRelDefs callTrace guardReentryCode[qualified]
  vfmState vfmContext vfmBuffer vfmConstants vfmExecution vfmExecutionProp
  vfmTotalBalance vfmCalldataBound vfmAccountFrame vfmRunCall vfmSameFrame
  vfmDeletionQueue vfmBlockRun vfmTransactionFrame
  vyperInterpreter vyperTypeContractSoundness vyperTypeInitialState vyperTypeInvariants

(* The source machine of a creation frame, before the constructor: only a's
   layout, over the world the creation saw. *)
Definition deploy_world_def:
  deploy_world lay es =
    let a = (FST (HD es.contexts)).msgParams.callee in
      initial_machine_state with <|
        layouts := [(a, lay)];
        accounts := increment_nonce a
                      (clear_storage a (SND (HD es.contexts)).accounts) |>
End

Definition deploy_txn_def:
  deploy_txn args es =
    entry_txn es with <| function_name := "__init__"; args := args;
                         is_creation := T |>
End

(* The source-side facts about the deployment: the program type-checks
   under layout lay with exports exps, immutables and constructor arguments
   match, and the constructor's storage accesses stay within H. *)
Definition deploy_ok_def:
  deploy_ok H mods exps lay args args_bytes es <=>
    let a = (FST (HD es.contexts)).msgParams.callee;
        am = deploy_world lay es; tx = deploy_txn args es in
      (?art. check_contract T [(a, lay)] a mods = SOME art) /\
      exports_ok [(a, lay)] a mods exps /\
      layouts_agree_mods mods exps am tx /\
      constructor_args_encode_mods mods tx args_bytes /\
      deploy_within_mods H mods exps am tx es
End

Triviality accounts_after_transfer_eq:
  ~tx.is_delegate ==>
  e2eDefs$accounts_after_transfer tx accs =
  transfer_value tx.sender tx.target tx.value accs
Proof
  rw[e2eDefsTheory.accounts_after_transfer_def, vfmExecutionTheory.transfer_value_def,
     update_account_def, FUN_EQ_THM, APPLY_UPDATE_THM] >>
  rw[] >> gvs[]
QED

Triviality value_transfer_ok_from_balance:
  tx.value <= (lookup_account tx.sender accs).balance /\
  total_balance (transfer_value tx.sender tx.target tx.value accs) < 2 ** 256 ==>
  e2eDefs$value_transfer_ok tx accs
Proof
  simp[e2eDefsTheory.value_transfer_ok_def] >>
  Cases_on `tx.value = 0` >> simp[] >>
  Cases_on `tx.sender = tx.target` >> simp[] >>
  Cases_on `tx.is_delegate` >> simp[] >> strip_tac >>
  `(lookup_account tx.target
      (transfer_value tx.sender tx.target tx.value accs)).balance =
    (lookup_account tx.target accs).balance + tx.value` by
    simp[vfmExecutionTheory.transfer_value_def, lookup_account_def, update_account_def,
         APPLY_UPDATE_THM] >>
  irule LESS_EQ_LESS_TRANS >>
  goal_assum (drule_at Any) >>
  metis_tac[lookup_balance_le_total_balance]
QED

Triviality entry_world_rel:
  e.contexts = (ctxt, rb) :: rest /\
  total_balance rb.accounts < 2 ** 256 /\
  ctxt.msgParams.value <= (lookup_account ctxt.msgParams.caller rb.accounts).balance /\
  e.rollback.accounts =
    transfer_value ctxt.msgParams.caller ctxt.msgParams.callee ctxt.msgParams.value rb.accounts /\
  e.rollback.tStorage = rb.tStorage /\ e.rollback.toDelete = rb.toDelete ==>
  e2eDefs$world_rel (entry_world am e) (entry_txn e) e
Proof
  strip_tac >>
  qabbrev_tac `tx = entry_txn e` >>
  `e2eDefs$value_transfer_ok tx rb.accounts` by
    (irule value_transfer_ok_from_balance >>
     fs[Abbr `tx`, entry_txn_def, total_balance_transfer_value]) >>
  gvs[e2eDefsTheory.world_rel_def, accounts_after_transfer_eq,
      Abbr `tx`, entry_world_def, entry_txn_def]
QED

Theorem transaction_accounts_well_typed:
  wf_accounts accs /\ total_balance accs < 2 ** 256 ==>
  accounts_well_typed accs
Proof
  strip_tac >>
  PURE_REWRITE_TAC[accounts_well_typed_def, account_well_typed_def] >>
  gen_tac >> conj_tac
  >- (irule LESS_EQ_LESS_TRANS >>
      goal_assum (drule_at Any) >>
      REWRITE_TAC[lookup_balance_le_total_balance]) >>
  fs[wf_accounts_def, lookup_account_def, wf_account_state_def]
QED

Triviality entry_txn_frame_tx_rel:
  es.contexts = (ctxt, rb) :: rest /\
  es.txParams = initial_tx_params chainId ph blk tx refund /\
  block_env_ok chainId ph blk ==>
  e2eDefs$frame_tx_rel (entry_txn es) es ctxt
Proof
  rw[entry_txn_def, e2eDefsTheory.frame_tx_rel_def,
     e2eDefsTheory.tx_block_fields_rel_def, tx_env_ok_def,
     initial_tx_params_def, block_env_ok_def, LENGTH_TAKE_EQ] >>
  simp[MIN_DEF] >> decide_tac
QED

Triviality entry_txn_well_typed:
  es.contexts = (ctxt, rb) :: rest /\
  es.txParams = initial_tx_params chainId ph blk tx refund /\
  block_env_ok chainId ph blk /\ calldata_bounded es /\
  es.txParams.gasPrice < 2 ** 256 /\ ctxt.msgParams.value < 2 ** 256 /\
  LENGTH ctxt.msgParams.code < 2 ** 256 ==>
  call_tx_well_typed (entry_txn es)
Proof
  strip_tac >>
  drule calldata_bounded_top >> strip_tac >>
  `w2n blk.prevRandao < 2 ** 256` by
    (mp_tac (Q.ISPEC `blk.prevRandao : bytes32` w2n_lt) >>
     CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >> simp[]) >>
  gvs[entry_txn_def, call_tx_well_typed_def, block_env_ok_def,
      initial_tx_params_def, GSYM buffer_length_def] >>
  decide_tac
QED

Triviality frame_tx_rel_constructor:
  e2eDefs$frame_tx_rel tx s ctxt ==>
  e2eDefs$frame_tx_rel
    (tx with <|function_name := "__init__"; args := args; is_creation := T|>) s ctxt
Proof
  simp[e2eDefsTheory.frame_tx_rel_def, e2eDefsTheory.tx_block_fields_rel_def,
       tx_env_ok_def] >> strip_tac >> gvs[]
QED

Theorem run_create_deploy_premises_mods:
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  (?d. dom = Collect d) /\ block_env_ok chainId ph blk /\
  dtx.to = NONE /\ dtx.data = deploy_bc ++ args_bytes /\
  run_create dom F chainId ph blk accs dtx = SOME (INR (acc, s, NONE)) /\
  deploy_ok H mods exps lay args args_bytes s ==>
  deploy_typing_ok_mods mods exps (deploy_world lay s) (deploy_txn args s) /\
  deploy_entry_rel_mods mods exps deploy_bc (deploy_world lay s) (deploy_txn args s) s /\
  LENGTH (call_trace s) < 2 ** 64 /\
  deploy_within_mods H mods exps (deploy_world lay s) (deploy_txn args s) s /\
  (deploy_txn args s).target = callee_from_tx_to dtx.from dtx.nonce NONE
Proof
  strip_tac >>
  `LENGTH (call_trace s) < 2 ** 64` by
    (drule run_create_call_trace_bound >> simp[run_call_reaches_refl]) >>
  drule_all run_create_evm_state_ok >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_create_entry_bounds >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  gvs[] >>
  qabbrev_tac `a = callee_from_tx_to dtx.from dtx.nonce NONE` >>
  qabbrev_tac `pre = increment_nonce a (clear_storage a acc)` >>
  `total_balance pre < 2 ** 256` by (simp[Abbr `pre`] >> decide_tac) >>
  `wf_accounts pre` by
    (simp[Abbr `pre`] >> irule wf_accounts_increment_nonce >>
     fs[clear_storage_apply, account_already_created_def,
        lookup_account_def]) >>
  `dtx.value <= (lookup_account dtx.from pre).balance` by
    (rw[Abbr `pre`, increment_nonce_def, clear_storage_def, update_account_def,
        lookup_account_def, APPLY_UPDATE_THM] >> fs[lookup_account_def]) >>
  `e2eDefs$frame_tx_rel (entry_txn s) s ctxt` by
    (irule entry_txn_frame_tx_rel >> metis_tac[]) >>
  `LENGTH ctxt.msgParams.code < 2 ** 256` by
    (drule pre_transaction_updates_data_length >> simp[] >> decide_tac) >>
  `call_tx_well_typed (entry_txn s)` by
    (mp_tac (Q.INST [`es` |-> `s`, `ctxt` |-> `ctxt`,
       `rb` |-> `initial_rollback acc accesses`, `rest` |-> `[]`,
       `chainId` |-> `chainId`, `ph` |-> `ph`, `blk` |-> `blk`,
       `tx` |-> `dtx`, `refund` |-> `authRefund`] entry_txn_well_typed) >> gvs[]) >>
  `call_tx_well_typed (deploy_txn args s)` by
    fs[deploy_txn_def, call_tx_well_typed_def] >>
  `(deploy_world lay s).accounts = pre` by simp[deploy_world_def, Abbr `pre`] >>
  `machine_well_typed (deploy_world lay s)` by
    fs[machine_well_typed_def, deploy_world_def, initial_machine_state_def,
       transaction_accounts_well_typed] >>
  `e2eDefs$world_rel (deploy_world lay s) (deploy_txn args s) s` by
    (simp[e2eDefsTheory.world_rel_def, accounts_after_transfer_eq, deploy_txn_def,
          entry_txn_def, deploy_world_def, initial_machine_state_def] >>
     irule value_transfer_ok_from_balance >>
     fs[deploy_txn_def, entry_txn_def, total_balance_transfer_value]) >>
  `e2eDeployEntry$deploy_target_fresh_rel (deploy_world lay s) (deploy_txn args s)` by
    simp[e2eDeployEntryTheory.deploy_target_fresh_rel_def, deploy_world_def,
         initial_machine_state_def, deploy_txn_def, entry_txn_def, Abbr `pre`,
         increment_nonce_def, clear_storage_def, empty_transient_storage_def,
         update_account_def, lookup_account_def, APPLY_UPDATE_THM] >>
  fs[deploy_ok_def] >>
  conj_tac
  >- (pure_rewrite_tac[deploy_typing_ok_mods_def] >>
      qexists_tac `art` >>
      gvs[deploy_world_def, deploy_txn_def, entry_txn_def]) >>
  `e2eDefs$frame_tx_rel (deploy_txn args s) s ctxt` by
    (drule frame_tx_rel_constructor >> simp[deploy_txn_def]) >>
  simp[deploy_entry_rel_mods_def] >>
  simp[deploy_txn_def, entry_txn_def, update_account_def, lookup_account_def,
       APPLY_UPDATE_THM, account_empty_def, empty_account_state_def]
QED

Theorem run_create_call_entry_message:
  wf_state s /\ total_balance accs < 2 ** 256 /\
  run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code /\ entry_into a s e /\
  ~is_delegation (lookup_account a (SND (HD e.contexts)).accounts).code ==>
  ?ctxt rb rest.
    e.contexts = (ctxt, rb) :: rest /\ ctxt.msgParams.callee = a /\
    e2eDefs$frame_fresh ctxt /\ (?mr. ctxt.msgParams.outputTo = Memory mr) /\
    (lookup_account a e.rollback.accounts).code = ctxt.msgParams.code /\
    ctxt.msgParams.value <= (lookup_account ctxt.msgParams.caller rb.accounts).balance /\
    e.rollback.accounts =
      transfer_value ctxt.msgParams.caller a ctxt.msgParams.value rb.accounts /\
    e.rollback.tStorage = rb.tStorage /\ e.rollback.toDelete = rb.toDelete
Proof
  strip_tac >>
  drule_all run_create_entry_bounds >> strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  Cases_on `e = s` >- suspend "root" >>
  suspend "nested"
QED

Resume run_create_call_entry_message[root]:
  gvs[] >>
  `ctxt.msgParams.callee = a` by fs[entry_into_def] >>
  `tx.to = SOME a` by
    (Cases_on `tx.to` >>
     gvs[callee_from_tx_to_def, account_already_created_def, NULL_EQ]) >>
  drule_all run_create_contract_call >> strip_tac >>
  gvs[empty_return_destination_def, callee_from_tx_to_def]
QED

Resume run_create_call_entry_message[nested]:
  `account_already_created (lookup_account a s.rollback.accounts)` by
    simp[account_already_created_def, NULL_EQ] >>
  drule_all entry_into_nested_snapshot >> strip_tac >>
  `wf_state t` by metis_tac[run_call_reaches_wf_state] >>
  `(FST (HD e.contexts)).msgParams.callee = a` by fs[entry_into_def] >>
  `(FST (HD e.contexts)).msgParams.callee <>
   (FST (HD t.contexts)).msgParams.callee` by simp[] >>
  drule_all step_push_saved_queue >> strip_tac >>
  drule_all step_push_new_frame >> strip_tac >>
  qpat_assum `FST (HD e.contexts) = initial_context _ _ _ _ _`
    (fn th => MAP_EVERY (fn proj => assume_tac (AP_TERM proj th))
      [``\c : context. c.msgParams.outputTo``,
       ``\c : context. c.msgParams.code``, ``e2eDefs$frame_fresh``]) >>
  `e.contexts <> []` by (Cases_on `e.contexts` >> fs[]) >>
  Cases_on `e.contexts` >> gvs[] >>
  rename1 `e.contexts = head :: rest` >>
  PairCases_on `head` >>
  gvs[e2eDefsTheory.frame_fresh_def, initial_msg_params_def,
      get_delegate_def, transfer_value_preserves_code]
QED

Finalise run_create_call_entry_message[local]

Theorem run_create_call_premises:
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  (?d. dom = Collect d) /\ block_env_ok chainId ph blk /\
  run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code /\ entry_into a s e /\
  ~is_delegation (lookup_account a (SND (HD e.contexts)).accounts).code ==>
  call_entry_rel a (entry_world am e) (entry_txn e) e /\
  call_tx_well_typed (entry_txn e) /\
  frame_entered_at (entry_world am e) e /\
  (entry_txn e).target = a /\ LENGTH (call_trace e) < 2 ** 64
Proof
  strip_tac >>
  mp_tac (Q.INST [`a` |-> `a`, `accs` |-> `accs`, `acc` |-> `acc`,
    `dom` |-> `dom`, `chainId` |-> `chainId`, `ph` |-> `ph`, `blk` |-> `blk`,
    `tx` |-> `tx`, `s` |-> `s`, `e` |-> `e`, `p` |-> `p`]
    run_create_entry_into_invariants) >> simp[] >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_create_call_entry_message >> strip_tac >>
  `ctxt.msgParams.code <> []` by
    (qpat_assum `(lookup_account a e.rollback.accounts).code = _`
       (SUBST1_TAC o SYM) >>
     irule (SIMP_RULE std_ss [NULL_EQ] guardReentryCodeTheory.guard_reaches_code_nonempty) >>
     qexists_tac `s` >> simp[] >>
     conj_tac >- (drule_all run_create_contract_fields >> strip_tac >> simp[]) >>
     conj_tac >- (drule run_create_gas_budget >> simp[]) >>
     drule entry_into_reaches >> simp[]) >>
  `ctxt.msgParams.value < 2 ** 256` by
    (mp_tac (Q.INST [`a` |-> `(rb:rollback_state).accounts`,
       `x` |-> `ctxt.msgParams.caller`]
       lookup_balance_le_total_balance) >> fs[] >> decide_tac) >>
  `accounts_well_typed (SND (HD e.contexts)).accounts` by
    fs[transaction_accounts_well_typed] >>
  `LENGTH ctxt.msgParams.code < 2 ** 256` by
    (qsuff_tac `LENGTH (lookup_account a rb.accounts).code <= 24576` >-
       (gvs[transfer_value_preserves_code] >> decide_tac) >>
     gvs[accounts_well_typed_def, account_well_typed_def]) >>
  drule_all run_create_entry_bounds >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  `e2eDefs$frame_tx_rel (entry_txn e) e ctxt` by
    (irule entry_txn_frame_tx_rel >> metis_tac[]) >>
  `e2eDefs$world_rel (entry_world am e) (entry_txn e) e` by
    (mp_tac (Q.INST [`e` |-> `e`, `am` |-> `am`, `ctxt` |-> `ctxt`,
       `rb` |-> `(rb:rollback_state)`, `rest` |-> `rest`] entry_world_rel) >> gvs[]) >>
  `call_tx_well_typed (entry_txn e)` by
    (rename1 `s.txParams = initial_tx_params chainId ph blk tx refund` >>
     mp_tac (Q.INST [`es` |-> `e`, `ctxt` |-> `ctxt`, `rb` |-> `(rb:rollback_state)`,
       `rest` |-> `rest`, `chainId` |-> `chainId`, `ph` |-> `ph`, `blk` |-> `blk`,
       `tx` |-> `tx`, `refund` |-> `refund`] entry_txn_well_typed) >>
     gvs[e2eDefsTheory.evm_state_ok_def]) >>
  `(entry_txn e).target = a` by simp[entry_txn_def] >>
  `frame_entered_at (entry_world am e) e` by
    simp[frame_entered_at_def, entry_world_def] >>
  fs[call_entry_rel_def]
QED
