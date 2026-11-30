Theory e2eTransactionHistory
Ancestors
  arithmetic list pair combin words pred_set finite_map
  vfmState vfmContext vfmBuffer vfmConstants vfmExecution vfmRunCall
  vfmExecutionProp vfmTotalBalance vfmAccountFrame vfmWfState vfmDecreasesGas
  vfmCalldataBound vfmReturndataBound vfmTxParams vfmDomainCollection
  vfmAccountDeletion vfmDeletionQueue vfmStoragePredicates vfmSameFrame
  vfmProg[qualified,ignore_grammar]
  vyperInterpreter e2eModsDefs[qualified] e2eTransactionBoundary
  e2eDefs[qualified,ignore_grammar] e2eCallTraceBound guardReentryAccounts

(* The source machine a frame is entered in: the world its caller saved,
   before the call's value transfer. At a transaction's root that is the
   world after the sender's fee debit, nonce bump and authorizations. *)
Definition entry_world_def:
  entry_world am es =
    let rb = SND (HD es.contexts) in
      am with <| accounts := rb.accounts; tStorage := rb.tStorage;
                 logs := []; pending_deletions := rb.toDelete |>
End

(* The source call a frame makes: the message and block fields read off the
   frame. The function and its arguments come from the calldata. *)
Definition entry_txn_def:
  entry_txn es =
    let p = (FST (HD es.contexts)).msgParams; t = es.txParams in
      <| sender := p.caller; target := p.callee;
         function_name := ""; args := [];
         calldata := buffer_to_list p.data; code := p.code; value := p.value;
         time_stamp := t.blockTimeStamp; block_number := t.blockNumber;
         block_hashes := TAKE 256 t.prevHashes; blob_hashes := t.blobHashes;
         blob_base_fee := t.baseFeePerBlobGas; gas_price := t.gasPrice;
         chain_id := t.chainId; is_creation := F; is_static := p.static;
         created_in_tx :=
           account_empty (lookup_account p.callee es.originalAccounts);
         coinbase := t.blockCoinBase; gas_limit := t.blockGasLimit;
         base_fee := t.baseFeePerGas; prev_randao := w2n t.prevRandao;
         origin := t.origin |>
End

(* e is where a's code starts running, writably, in a transaction that
   started at s: s itself if s runs a, else each call into a from another
   account's frame. *)
Definition entry_into_def:
  entry_into a s e <=>
    (FST (HD e.contexts)).msgParams.callee = a /\
    (e = s \/
     ?t u. (FST (HD s.contexts)).msgParams.callee <> a /\
           run_call_reaches s t /\ LENGTH s.contexts <= LENGTH t.contexts /\
           (FST (HD t.contexts)).msgParams.callee <> a /\
           step t = (INL u, e) /\ LENGTH t.contexts < LENGTH e.contexts /\
           ~(FST (HD e.contexts)).msgParams.static)
End

(* Block fields the source semantics needs bounded; verifereum leaves them
   unbounded. *)
Definition block_env_ok_def:
  block_env_ok chainId ph blk <=>
    chainId < 2 ** 256 /\ blk.timeStamp < 2 ** 256 /\
    0 < blk.number /\ blk.number < 2 ** 255 /\ MIN 256 blk.number <= LENGTH ph /\
    blk.gasLimit < 2 ** 256 /\ blk.baseFeePerGas < 2 ** 256 /\
    base_fee_per_blob_gas blk.excessBlobGas < 2 ** 256
End

(* Every call into a during the transaction starting at s keeps its storage
   reads and writes within the horizon H. *)
Definition calls_within_def:
  calls_within H mods exps am a s <=>
    !e. entry_into a s e ==>
        call_within_mods H mods exps (entry_world am e) (entry_txn e) e
End

(* A transaction in real execution (domain collection on), in a well-formed
   block, whose calls into a stay within H. *)
Definition tx_ok_def:
  tx_ok H mods exps am a dom chainId ph blk accs tx <=>
    (?d. dom = Collect d) /\ block_env_ok chainId ph blk /\
    !acc s p. run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) ==>
              calls_within H mods exps am a s
End

(* Any run of transactions, plus any other world change (withdrawals,
   system calls) that leaves a's code and storage alone and keeps the world
   well formed with total balance below 2^256. *)
Inductive history:
[~refl:]
  (!accs. history H mods exps am a accs accs)
[~tx:]
  (!dom chainId ph blk accs tx r accs1 accs2.
     tx_ok H mods exps am a dom chainId ph blk accs tx /\
     run_transaction dom F chainId ph blk accs tx = SOME (r, accs1) /\
     history H mods exps am a accs1 accs2 ==>
     history H mods exps am a accs accs2)
[~other:]
  (!accs accs1 accs2.
     (lookup_account a accs1).code = (lookup_account a accs).code /\
     (lookup_account a accs1).storage = (lookup_account a accs).storage /\
     wf_accounts accs1 /\ total_balance accs1 < 2 ** 256 /\
     history H mods exps am a accs1 accs2 ==>
     history H mods exps am a accs accs2)
End

Triviality run_call_history_entry:
  wf_state s /\ LENGTH s.contexts = 1 /\
  (FST (HD s.contexts)).msgParams.callee <> a /\
  (!account account' ts.
    P (account, ts) /\ foreign_account_change account account' ==>
    P (account', ts)) /\
  P (lookup_account a s.rollback.accounts, s.rollback.tStorage a) /\
  (!e res after.
    entry_into a s e /\ e <> s /\ wf_state e /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts, after.rollback.tStorage a)) /\
  run_call s = SOME (INR NONE, s') ==>
  P (lookup_account a s'.rollback.accounts, s'.rollback.tStorage a)
Proof
  strip_tac >>
  mp_tac (Q.INST [`es` |-> `s`, `es'` |-> `s'`, `a` |-> `a`,
    `P` |-> `P`, `r` |-> `INR NONE`] run_call_account_transient_frame) >>
  simp[] >> disch_then irule >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac
  >- gvs[] >>
  `2 <= LENGTH e.contexts` by decide_tac >>
  `e <> s` by (strip_tac >> gvs[]) >>
  rename1 `run_call e = SOME (res, after)` >>
  rename1 `step parent = (INL (), e)` >>
  qpat_x_assum `!e res after. entry_into _ _ _ /\ _ ==> _`
    (qspecl_then [`e`, `res`, `after`] mp_tac) >>
  simp[entry_into_def] >>
  disch_then irule >> qexists_tac `parent` >> simp[]
QED

Triviality run_call_reaches_entry_context:
  e2eDefs$evm_state_ok s /\ s.msdomain = Collect d /\
  run_call_reaches s t ==>
  e2eDefs$evm_state_ok t /\ (?d. t.msdomain = Collect d) /\
  t.txParams = s.txParams
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST
    [`Q` |-> `\v. e2eDefs$evm_state_ok v /\
       (?d. v.msdomain = Collect d) /\ v.txParams = s.txParams`,
     `es` |-> `s`, `s` |-> `t`] run_call_reaches_inv)) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  fs[e2eDefsTheory.evm_state_ok_def, balance_bounded_def] >>
  rpt conj_tac
  >- metis_tac[step_preserves_wf_state, SND]
  >- metis_tac[step_total_balance_bounded, SND]
  >- metis_tac[step_returndata_bounded, SND]
  >- metis_tac[step_calldata_bounded, SND]
  >- metis_tac[step_preserves_collect] >>
  metis_tac[step_preserves_txParams, SND]
QED

Theorem entry_into_reaches:
  entry_into a s e ==> run_call_reaches s e
Proof
  rw[entry_into_def] >> metis_tac[run_call_reaches_step, run_call_reaches_refl]
QED

Theorem entry_into_nested_snapshot:
  wf_state s /\
  account_already_created (lookup_account a s.rollback.accounts) /\
  ~account_empty (lookup_account a s.originalAccounts) /\
  entry_into a s e /\ e <> s ==>
  ?t u mr.
    run_call_reaches s t /\ LENGTH s.contexts <= LENGTH t.contexts /\
    (FST (HD t.contexts)).msgParams.callee <> a /\
    step t = (INL u, e) /\ LENGTH t.contexts < LENGTH e.contexts /\
    (FST (HD e.contexts)).msgParams.outputTo = Memory mr /\
    (SND (HD e.contexts)).accounts = t.rollback.accounts /\
    (SND (HD e.contexts)).tStorage = t.rollback.tStorage /\
    (SND (HD e.contexts)).toDelete = t.rollback.toDelete /\
    ($< LEX $<) (contexts_weight 0 e.contexts) (contexts_weight 0 s.contexts)
Proof
  strip_tac >>
  qpat_x_assum `entry_into _ _ _` mp_tac >>
  simp[entry_into_def] >> strip_tac >>
  `wf_state t` by metis_tac[run_call_reaches_wf_state] >>
  `t.contexts <> []` by fs[wf_state_def] >>
  drule_all guard_reaches_created_original_nonempty >> strip_tac >>
  drule_all guard_reached_step_weight >> strip_tac >>
  drule_all step_push_transient >> strip_tac >>
  drule_all step_push_saved_queue >> strip_tac >>
  `(FST (HD e.contexts)).msgParams.callee <>
     (FST (HD t.contexts)).msgParams.callee` by simp[] >>
  `?mr. (FST (HD e.contexts)).msgParams.outputTo = Memory mr` by
    (drule_all step_push_new_frame >> simp[] >> strip_tac >>
     fs[initial_context_def, initial_msg_params_def]) >>
  drule_all step_grow_dispatch >> strip_tac
  >- (qexistsl_tac [`t`, `mr`] >> simp[] >>
      metis_tac[step_call_grow_saved_accounts]) >>
  drule_all step_create_push_new_frame >> simp[]
QED

Triviality run_create_history_contract:
  run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc).code = (lookup_account a accs).code /\
  (lookup_account a acc).storage = (lookup_account a accs).storage /\
  (lookup_account a s.rollback.accounts).code = (lookup_account a accs).code /\
  (lookup_account a s.rollback.accounts).storage = (lookup_account a accs).storage /\
  ~account_empty (lookup_account a s.originalAccounts)
Proof
  strip_tac >> drule run_create_entry >> strip_tac >>
  drule vfmProgTheory.pre_transaction_updates_contract >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  `lookup_account a acc = lookup_account a debited` by
    (drule vfmProgTheory.process_authorizations_contract >> simp[NULL_EQ]) >>
  Cases_on `tx.to` >> gvs[]
  >- (
    `a <> ctxt.msgParams.callee` by
      (strip_tac >> gvs[account_already_created_def, NULL_EQ]) >>
    fs[transfer_value_preserves_code, transfer_value_preserves_storage,
       account_empty_def, NULL_EQ] >>
    gvs[lookup_account_def, increment_nonce_def, clear_storage_apply,
        update_account_def, APPLY_UPDATE_THM, account_empty_def]) >>
  gvs[transfer_value_preserves_code, transfer_value_preserves_storage,
      account_empty_def, NULL_EQ]
QED

(* Reuse the full live and saved rollback invariant from verifereum. *)
val root_deletion_inv =
  Q.INST [`s` |-> `root`] deletion_run_inv_initial
  |> concl |> boolSyntax.dest_imp |> #2 |> rator;

Triviality run_call_reaches_no_delete:
  wf_state root /\ LENGTH root.contexts = 1 /\
  account_already_created (lookup_account a root.rollback.accounts) /\
  ~account_empty (lookup_account a root.originalAccounts) /\
  ~MEM a root.rollback.toDelete /\
  run_call_reaches root e ==>
  ~MEM a e.rollback.toDelete /\
  (2 <= LENGTH e.contexts ==> ~MEM a (SND (HD e.contexts)).toDelete)
Proof
  strip_tac >>
  `^root_deletion_inv e` by
    (BETA_TAC >> irule (BETA_RULE (Q.INST
       [`Q` |-> `^root_deletion_inv`,
        `es` |-> `root`, `s` |-> `e`] run_call_reaches_inv)) >>
     fs[account_already_created_def] >>
     rpt gen_tac >> strip_tac >>
     rename1 `step current = (INL (), next)` >>
     `1 <= LENGTH next.contexts` by
       (`wf_state next` by metis_tac[step_preserves_wf_state, SND] >>
        Cases_on `next.contexts` >> fs[wf_state_def]) >>
     mp_tac (Q.INST [`n` |-> `1`, `s` |-> `current`, `t` |-> `next`,
       `original` |-> `lookup_account a root.originalAccounts`]
       step_deletion_continuing_inv) >>
     impl_tac >- (fs[] >> first_assum ACCEPT_TAC) >>
     simp[] >> strip_tac >> first_assum ACCEPT_TAC) >>
  gvs[] >> strip_tac >>
  qpat_x_assum `!i. _ ==> ~MEM a (SND (EL i e.contexts)).toDelete`
    (qspec_then `0` mp_tac) >>
  simp[EL] >> decide_tac
QED

Theorem run_create_entry_into_invariants:
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\ (?d. dom = Collect d) /\
  run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code /\ entry_into a s e ==>
  e2eDefs$evm_state_ok e /\ (?d. e.msdomain = Collect d) /\
  e.txParams = s.txParams /\
  LENGTH (call_trace e) < 2 ** 64 /\
  ~account_empty (lookup_account a e.originalAccounts) /\
  ~MEM a e.rollback.toDelete /\ ~MEM a (SND (HD e.contexts)).toDelete /\
  wf_accounts (SND (HD e.contexts)).accounts /\
  total_balance (SND (HD e.contexts)).accounts < 2 ** 256
Proof
  strip_tac >>
  drule run_create_entry >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_create_evm_state_ok >> strip_tac >>
  drule_all run_create_entry_bounds >> strip_tac >>
  drule_all run_create_history_contract >> strip_tac >>
  `s.msdomain = Collect d` by simp[] >>
  `run_call_reaches s e` by metis_tac[entry_into_reaches] >>
  drule_all run_call_reaches_entry_context >> strip_tac >>
  drule_all run_create_call_trace_bound >> strip_tac >>
  `LENGTH s.contexts = 1` by simp[] >>
  `account_already_created (lookup_account a s.rollback.accounts)` by
    simp[account_already_created_def, NULL_EQ] >>
  `~MEM a s.rollback.toDelete` by simp[] >>
  Cases_on `e = s` >- (gvs[] >> decide_tac) >>
  drule_all entry_into_nested_snapshot >> strip_tac >>
  `LENGTH s.contexts <= LENGTH e.contexts` by decide_tac >>
  `2 <= LENGTH e.contexts` by (fs[] >> decide_tac) >>
  mp_tac (Q.INST [`es` |-> `s`, `s` |-> `e`] guard_reaches_created_original_nonempty) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`root` |-> `s`, `e` |-> `e`] run_call_reaches_no_delete) >>
  simp[] >> strip_tac >>
  `e2eDefs$evm_state_ok t` by metis_tac[run_call_reaches_entry_context] >>
  `total_balance t.rollback.accounts <= 2 ** 256 - 1` by
    (irule balance_bounded_rollback >> fs[e2eDefsTheory.evm_state_ok_def]) >>
  `wf_accounts t.rollback.accounts` by
    fs[e2eDefsTheory.evm_state_ok_def, wf_state_def, all_accounts_def] >>
  `total_balance t.rollback.accounts < 2 ** 256` by (fs[] >> decide_tac) >>
  gvs[]
QED

Triviality run_transaction_success_preserves_account:
  wf_state s /\ LENGTH s.contexts = 1 /\
  post_transaction_accounting blk tx NONE acc s' = (tr, accs') /\
  run_call s = SOME (INR NONE, s') /\
  ~MEM a s'.rollback.toDelete /\
  (!account account' ts.
    P (account, ts) /\ account'.code = account.code /\
    account'.storage = account.storage ==> P (account', ts)) /\
  (!account ts. P (account, ts) ==> account.code <> []) /\
  (!account ts. P (account, ts) ==> P (account, empty_transient_storage a)) /\
  P (lookup_account a s.rollback.accounts, s.rollback.tStorage a) /\
  P (lookup_account a (SND (HD s.contexts)).accounts,
     (SND (HD s.contexts)).tStorage a) /\
  (!e res after.
    entry_into a s e /\ wf_state e /\
    (e = s ==> res = INR NONE) /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts,
       if e = s then empty_transient_storage a else after.rollback.tStorage a)) ==>
  P (lookup_account a accs', empty_transient_storage a)
Proof
  strip_tac >>
  `!account account' ts.
    P (account, ts) /\ foreign_account_change account account' ==>
    P (account', ts)` by
    (rw[foreign_account_change_def] >>
     metis_tac[account_already_created_def, NULL_EQ]) >>
  `P (lookup_account a s'.rollback.accounts, empty_transient_storage a)` by
    (Cases_on `(FST (HD s.contexts)).msgParams.callee = a`
     >- (qpat_x_assum `!e res after. entry_into _ _ _ /\ _ ==> _`
           (qspecl_then [`s`, `INR NONE`, `s'`] mp_tac) >>
         simp[entry_into_def]) >>
     `!e res after.
       entry_into a s e /\ e <> s /\ wf_state e /\
       P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
       P (lookup_account a (SND (HD e.contexts)).accounts,
          (SND (HD e.contexts)).tStorage a) /\ run_call e = SOME (res, after) ==>
       P (lookup_account a after.rollback.accounts, after.rollback.tStorage a)` by
       (rpt strip_tac >>
        qpat_x_assum `!e res after. entry_into _ _ _ /\ _ ==> P (_,if _ then _ else _)`
          (qspecl_then [`e`, `res`, `after`] mp_tac) >> simp[]) >>
     drule_all run_call_history_entry >> metis_tac[]) >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  qpat_x_assum `!account account' ts. _ ==> P (account', ts)` irule >>
  qexists_tac `lookup_account a s'.rollback.accounts` >>
  simp[foreign_account_change_def]
QED

(* Transaction settlement can change the protected account's balance and
   admission can change its nonce. Transient storage starts empty each time. *)
Theorem run_transaction_preserves_account:
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  P (lookup_account a accs, empty_transient_storage a) /\
  (!account account' ts.
    P (account, ts) /\ account'.code = account.code /\
    account'.storage = account.storage ==> P (account', ts)) /\
  (!account ts. P (account, ts) ==> account.code <> [] /\ ~is_delegation account.code) /\
  (!account ts. P (account, ts) ==> P (account, empty_transient_storage a)) /\
  (!acc s e res after.
    run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, NONE)) /\
    entry_into a s e /\ (e = s ==> res = INR NONE) /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts,
       if e = s then empty_transient_storage a else after.rollback.tStorage a)) /\
  run_transaction dom F chainId ph blk accs tx = SOME (tr, accs') ==>
  wf_accounts accs' /\ total_balance accs' < 2 ** 256 /\
  P (lookup_account a accs', empty_transient_storage a)
Proof
  strip_tac >>
  drule_all run_transaction_wf_accounts >> strip_tac >>
  drule run_transaction_total_balance >> strip_tac >>
  `total_balance accs' < 2 ** 256` by metis_tac[LESS_EQ_LESS_TRANS] >>
  `(lookup_account a accs).code <> [] /\ ~is_delegation (lookup_account a accs).code` by
    metis_tac[] >>
  simp[] >>
  Cases_on `run_create dom F chainId ph blk accs tx`
  >- fs[run_transaction_def] >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME created` >>
  Cases_on `created`
  >- (rename1 `run_create _ _ _ _ _ _ _ = SOME (INL collision)` >>
      PairCases_on `collision` >> gvs[run_transaction_def] >>
      drule_all run_create_collision_contract >> metis_tac[]) >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME (INR entry)` >>
  PairCases_on `entry` >>
  rename1 `run_create _ _ _ _ _ _ _ = SOME (INR (acc,s,p))` >>
  Cases_on `p`
  >- suspend "evm_frame" >>
  drule_all run_transaction_precompile_contract >> metis_tac[]
QED

Resume run_transaction_preserves_account[evm_frame]:
  fs[] >>
  drule run_create_entry >> strip_tac >>
  drule_all run_create_history_contract >> strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  `LENGTH s.contexts = 1` by simp[] >>
  `P (lookup_account a acc, empty_transient_storage a)` by
    (qpat_assum `!account account' ts. P (account,ts) /\ _ ==> P (account',ts)`
       (qspecl_then [`lookup_account a accs`, `lookup_account a acc`,
                     `empty_transient_storage a`] mp_tac) >> simp[]) >>
  `?exc after. run_call s = SOME (INR exc, after) /\
     post_transaction_accounting blk tx exc acc after = (tr, accs')` by
    (qpat_x_assum `run_transaction _ _ _ _ _ _ _ = _` mp_tac >>
     `run s = run_call s` by metis_tac[run_call_eq_run_single_context] >>
     Cases_on `run_call s` >- simp[run_transaction_def] >>
     simp[run_transaction_def] >>
     PairCases_on `x` >> Cases_on `x0` >> simp[]) >>
  Cases_on `exc`
  >- suspend "evm_success" >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >> fs[] >>
  qpat_x_assum `!account account' ts. P (account,ts) /\ _ ==> P (account',ts)` irule >>
  qexists_tac `lookup_account a acc` >> simp[]
QED

Resume run_transaction_preserves_account[evm_success]:
  fs[] >>
  `~MEM a after.rollback.toDelete` by
    (strip_tac >> drule_all run_call_to_delete >>
     fs[NULL_EQ]) >>
  `P (lookup_account a s.rollback.accounts, empty_transient_storage a)` by
    (qpat_assum `!account account' ts. P (account,ts) /\ _ ==> P (account',ts)`
       (qspecl_then [`lookup_account a accs`, `lookup_account a s.rollback.accounts`,
                     `empty_transient_storage a`] mp_tac) >> simp[]) >>
  mp_tac (Q.INST [`s` |-> `s`, `s'` |-> `after`, `blk` |-> `blk`,
    `tx` |-> `tx`, `a` |-> `a`, `acc` |-> `acc`, `tr` |-> `tr`,
    `accs'` |-> `accs'`, `P` |-> `P`] run_transaction_success_preserves_account) >>
  simp[] >>
  metis_tac[]
QED

Finalise run_transaction_preserves_account

Theorem history_preserves_account:
  (!account account' ts.
    P (account, ts) /\ account'.code = account.code /\
    account'.storage = account.storage ==> P (account', ts)) /\
  (!account ts. P (account, ts) ==> account.code <> [] /\ ~is_delegation account.code) /\
  (!account ts. P (account, ts) ==> P (account, empty_transient_storage a)) /\
  (!dom chainId ph blk accs tx acc s e res after.
    wf_accounts accs /\ total_balance accs < 2 ** 256 /\
    P (lookup_account a accs, empty_transient_storage a) /\
    tx_ok H mods exps am a dom chainId ph blk accs tx /\
    run_create dom F chainId ph blk accs tx = SOME (INR (acc, s, NONE)) /\
    entry_into a s e /\ (e = s ==> res = INR NONE) /\
    P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
    P (lookup_account a (SND (HD e.contexts)).accounts,
       (SND (HD e.contexts)).tStorage a) /\
    run_call e = SOME (res, after) ==>
    P (lookup_account a after.rollback.accounts,
       if e = s then empty_transient_storage a else after.rollback.tStorage a)) ==>
  !accs accs'.
    history H mods exps am a accs accs' ==>
    wf_accounts accs /\ total_balance accs < 2 ** 256 /\
    P (lookup_account a accs, empty_transient_storage a) ==>
    wf_accounts accs' /\ total_balance accs' < 2 ** 256 /\
    P (lookup_account a accs', empty_transient_storage a)
Proof
  strip_tac >> ho_match_mp_tac history_ind >> simp[] >>
  conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qpat_x_assum `wf_accounts accs' /\ _ ==> wf_accounts accs'' /\ _` irule
  >- (mp_tac (Q.INST [`dom` |-> `dom`, `chainId` |-> `chainId`, `ph` |-> `ph`,
        `blk` |-> `blk`, `tx` |-> `tx`, `a` |-> `a`, `accs` |-> `accs`,
        `accs'` |-> `accs'`, `tr` |-> `r`, `P` |-> `P`] run_transaction_preserves_account) >>
      simp[] >> impl_tac >-
        (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         rpt gen_tac >> strip_tac >>
         qpat_x_assum `!dom chainId ph blk accs tx acc s e res after. _ ==> P _`
           (qspecl_then [`dom`, `chainId`, `ph`, `blk`, `accs`, `tx`,
                         `acc`, `s`, `e`, `res`, `after`] mp_tac) >> simp[]) >>
      strip_tac >> simp[]) >>
  simp[] >> metis_tac[]
QED
