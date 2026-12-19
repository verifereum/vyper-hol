(* Transaction entry and settlement facts over the EVM account world.
   Entry: run_create_entry, run_create_gas_budget, run_create_wf_state,
   run_create_entry_bounds, run_create_evm_state_ok, run_create_contract_fields,
   run_create_contract_call.
   Settlement: post_transaction_accounting_lookup, run_create_collision_contract,
   run_transaction_precompile_contract, run_transaction_wf_accounts. *)
Theory e2eTransactionBoundary
Ancestors
  arithmetic list pair combin
  vfmState vfmContext vfmBuffer vfmConstants vfmExecution
  vfmExecutionProp vfmRunCall vfmTotalBalance vfmCalldataBound
  vfmReturndataBound vfmAccountFrame vfmSameFrame vfmStoragePredicates
  vfmProg[qualified,ignore_grammar] e2eDefs[qualified,ignore_grammar]

Triviality initial_state_entry:
  initial_state dom static chainId ph blk accs tx = SOME s ==>
  ?ctxt accesses debited authAccesses authRefund.
    s.contexts = [(ctxt, s.rollback)] /\ s.msdomain = dom /\
    s.rollback = initial_rollback s.originalAccounts accesses /\
    pre_transaction_updates accs (base_fee_per_blob_gas blk.excessBlobGas) tx =
      SOME debited /\
    process_authorizations chainId tx.authorizationList debited
      (initial_access_sets blk.coinBase
        (callee_from_tx_to tx.from tx.nonce tx.to) tx) 0 =
      (s.originalAccounts, authAccesses, authRefund) /\
    s.txParams = initial_tx_params chainId ph blk tx authRefund /\
    (ctxt.msgParams.code, accesses) =
      code_from_tx s.originalAccounts authAccesses tx /\
    ctxt.msgParams.callee = callee_from_tx_to tx.from tx.nonce tx.to /\
    ctxt.msgParams.caller = tx.from /\ ctxt.msgParams.static = static /\
    ctxt.msgParams.value = tx.value /\
    ctxt.msgParams.data = buffer_of_list (if tx.to = NONE then [] else tx.data) /\
    ctxt.msgParams.outputTo =
      (if IS_SOME tx.to then empty_return_destination
       else Code (callee_from_tx_to tx.from tx.nonce tx.to)) /\
    ctxt.msgParams.gasLimit <= tx.gasLimit /\ tx.gasLimit <= 2 ** 24 /\
    ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\
    ctxt.returnData = [] /\ ctxt.memory = empty_buffer /\
    ctxt.jumpDest = NONE /\ ctxt.gasUsed = 0
Proof
  strip_tac >> gvs[initial_state_def, AllCaseEqs()] >>
  rpt (pairarg_tac >> gvs[]) >>
  gvs[apply_intrinsic_cost_def, AllCaseEqs(), initial_msg_params_def] >>
  `tx.gasLimit <= 2 ** 24` by
    (qpat_x_assum `pre_transaction_updates _ _ _ = SOME _` mp_tac >>
     rw[pre_transaction_updates_def, AllCaseEqs()]) >>
  Cases_on `tx.to` >> gvs[] >> metis_tac[]
QED

(* The snapshot precedes the value transfer, including on creation. *)
Theorem run_create_entry:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  ?start ctxt rb accesses debited authAccesses authRefund.
    initial_state dom static chainId ph blk accs tx = SOME start /\
    start.contexts = s.contexts /\ start.rollback = rb /\
    s.contexts = [(ctxt, rb)] /\ s.msdomain = dom /\
    rb = initial_rollback acc accesses /\
    pre_transaction_updates accs (base_fee_per_blob_gas blk.excessBlobGas) tx =
      SOME debited /\
    process_authorizations chainId tx.authorizationList debited
      (initial_access_sets blk.coinBase
        (callee_from_tx_to tx.from tx.nonce tx.to) tx) 0 =
      (acc, authAccesses, authRefund) /\
    s.txParams = initial_tx_params chainId ph blk tx authRefund /\
    (ctxt.msgParams.code, accesses) = code_from_tx acc authAccesses tx /\
    ctxt.msgParams.callee = callee_from_tx_to tx.from tx.nonce tx.to /\
    ctxt.msgParams.caller = tx.from /\ ctxt.msgParams.static = static /\
    ctxt.msgParams.value = tx.value /\
    ctxt.msgParams.data = buffer_of_list (if tx.to = NONE then [] else tx.data) /\
    e2eDefs$frame_fresh ctxt /\ ctxt.gasUsed = 0 /\
    rb.accounts = acc /\ rb.tStorage = empty_transient_storage /\ rb.toDelete = [] /\
    s.rollback.tStorage = rb.tStorage /\ s.rollback.toDelete = rb.toDelete /\
    unused_gas (MAP FST s.contexts) <= tx.gasLimit /\ tx.gasLimit <= 2 ** 24 /\
    (case tx.to of
     | SOME a =>
       ctxt.msgParams.outputTo = empty_return_destination /\
       p = (if fIN a precompile_addresses then SOME a else NONE) /\
       s.originalAccounts = acc /\
       s.rollback.accounts = transfer_value tx.from a tx.value acc
     | NONE =>
       ctxt.msgParams.outputTo = Code ctxt.msgParams.callee /\ p = NONE /\
       ctxt.msgParams.code = tx.data /\
       ~(account_already_created (lookup_account ctxt.msgParams.callee acc)) /\
       s.originalAccounts =
         update_account ctxt.msgParams.callee empty_account_state acc /\
       s.rollback.accounts = transfer_value tx.from ctxt.msgParams.callee tx.value
         (increment_nonce ctxt.msgParams.callee (clear_storage ctxt.msgParams.callee acc)))
Proof
  strip_tac >>
  Cases_on `initial_state dom static chainId ph blk accs tx` >>
  gvs[run_create_def] >>
  drule initial_state_entry >> strip_tac >>
  Cases_on `tx.to` >>
  gvs[AllCaseEqs(), initial_rollback_def, callee_from_tx_to_def, code_from_tx_def,
      unused_gas_def, e2eDefsTheory.frame_fresh_def] >>
  metis_tac[]
QED

Theorem run_create_gas_budget:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  LENGTH s.contexts = 1 /\ unused_gas (MAP FST s.contexts) < 2 ** 64
Proof
  strip_tac >> drule run_create_entry >> strip_tac >> gvs[]
QED

Theorem run_create_wf_state:
  wf_accounts accs /\
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  wf_accounts acc /\ wf_state s
Proof
  strip_tac >>
  drule run_create_entry >> strip_tac >>
  drule_all wf_initial_state >> strip_tac >>
  gvs[wf_state_def, all_accounts_def, FRONT_DEF, stack_room_ok_def,
      gas_stack_ok_def, outputTo_consistent_stack_def, initial_rollback_def] >>
  Cases_on `tx.to` >> gvs[] >>
  irule wf_accounts_transfer_value >>
  irule wf_accounts_increment_nonce >>
  gvs[account_already_created_def, lookup_account_def, clear_storage_apply]
QED

Theorem run_create_entry_bounds:
  total_balance accs < 2 ** 256 /\
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  balance_bounded (2 ** 256 - 1) s /\ calldata_bounded s /\
  returndata_bounded s /\ s.txParams.gasPrice < 2 ** 256 /\
  (FST (HD s.contexts)).msgParams.value < 2 ** 256 /\
  tx.value <= (lookup_account tx.from acc).balance /\
  total_balance acc <= total_balance accs
Proof
  strip_tac >>
  drule run_create_entry >> strip_tac >>
  drule initial_state_total_balance >> strip_tac >>
  drule initial_state_calldata_bounded >> strip_tac >>
  drule initial_state_returndata_bounded >> strip_tac >>
  `tx.value <= (lookup_account tx.from acc).balance` by gvs[] >>
  `total_balance s.rollback.accounts = total_balance acc` by
    (Cases_on `tx.to` >> gvs[total_balance_transfer_value]) >>
  `0 < tx.gasLimit` by gvs[calldata_floor_cost_def, base_cost_def] >>
  assume_tac (Q.SPECL [`tx.from`, `acc`]
    (GEN_ALL lookup_balance_le_total_balance)) >>
  gvs[balance_bounded_one_context, calldata_bounded_def,
      memory_paid_def, returndata_bounded_def, initial_tx_params_def] >>
  irule LESS_EQ_LESS_TRANS >>
  qexists_tac `tx.gasLimit * tx.gasPrice` >>
  simp[LE_MULT_CANCEL_LBARE] >> decide_tac
QED

Theorem run_create_evm_state_ok:
  wf_accounts accs /\ total_balance accs < 2 ** 256 /\
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  e2eDefs$evm_state_ok s
Proof
  strip_tac >>
  drule_all run_create_wf_state >> strip_tac >>
  drule_all run_create_entry_bounds >> simp[e2eDefsTheory.evm_state_ok_def]
QED

Triviality initial_state_contract_fields:
  initial_state dom static chainId ph blk accs tx = SOME start /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a start.rollback.accounts).code = (lookup_account a accs).code /\
  (lookup_account a start.rollback.accounts).storage = (lookup_account a accs).storage
Proof
  strip_tac >>
  drule initial_state_entry >> strip_tac >>
  drule vfmExecutionPropTheory.pre_transaction_updates_contract >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  `lookup_account a start.originalAccounts = lookup_account a debited` by
    (drule vfmExecutionPropTheory.process_authorizations_contract >> simp[NULL_EQ]) >>
  gvs[initial_rollback_def]
QED

(* Nonempty installed code rules out creation at that address. *)
Theorem run_create_contract_fields:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc).code = (lookup_account a accs).code /\
  (lookup_account a acc).storage = (lookup_account a accs).storage /\
  (lookup_account a s.rollback.accounts).code = (lookup_account a accs).code /\
  (lookup_account a s.rollback.accounts).storage =
    (lookup_account a accs).storage /\
  ~account_empty (lookup_account a s.originalAccounts)
Proof
  strip_tac >>
  drule run_create_entry >> strip_tac >>
  drule_all initial_state_contract_fields >> strip_tac >>
  gvs[initial_rollback_def] >>
  Cases_on `tx.to` >>
  gvs[transfer_value_preserves_code, transfer_value_preserves_storage,
      account_empty_def, NULL_EQ] >>
  `a <> ctxt.msgParams.callee` by
    (strip_tac >> gvs[account_already_created_def, NULL_EQ]) >>
  gvs[increment_nonce_def, update_account_def, lookup_account_def,
      APPLY_UPDATE_THM, clear_storage_apply]
QED

(* The entry frame's code agrees with installed non-delegation code. *)
Theorem run_create_contract_call:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) /\
  tx.to = SOME a /\ (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc).code = (lookup_account a accs).code /\
  (lookup_account a acc).storage = (lookup_account a accs).storage /\
  (lookup_account a s.rollback.accounts).code = (FST (HD s.contexts)).msgParams.code
Proof
  strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  gvs[code_from_tx_def, get_delegate_def]
QED

Triviality handle_step_memory_rollback:
  s.contexts = [(ctxt, rb)] /\ ctxt.msgParams.outputTo = Memory r ==>
  (SND (handle_step e s)).rollback = s.rollback
Proof
  strip_tac >>
  Cases_on `vfm_abort e` >> gvs[handle_step_def, reraise_def] >>
  gvs[handle_def, handle_create_def,
       get_return_data_def, get_output_to_def, bind_def, get_current_context_def,
       return_def, reraise_def] >>
  gvs[handle_exception_def, ignore_bind_def, bind_def, get_gas_left_def,
       get_current_context_def, consume_gas_def, assert_def, fail_def,
       set_current_context_def, set_return_data_def, get_num_contexts_def,
       return_def, reraise_def] >>
  rw[] >>
  gvs[bind_def, get_current_context_def, set_current_context_def,
      assert_def, return_def, fail_def, reraise_def] >>
  COND_CASES_TAC >> gvs[reraise_def]
QED

Theorem root_precompile_rollback:
  s.contexts = [(ctxt, rb)] /\ ctxt.msgParams.outputTo = Memory r ==>
  (SND (handle (dispatch_precompiles addr) handle_step s)).rollback = s.rollback
Proof
  strip_tac >>
  Cases_on `dispatch_precompiles addr s : unit execution_result` >>
  rename1 `dispatch_precompiles addr s = (res, mid)` >>
  `mid.rollback = s.rollback` by
    metis_tac[preserves_rollback_def, preserves_rollback_dispatch_precompiles] >>
  `same_frame_rel s mid` by
    metis_tac[preserves_same_frame_def, preserves_same_frame_dispatch_precompiles,
              NOT_CONS_NIL] >>
  `?c saved. mid.contexts = [(c, saved)] /\ c.msgParams.outputTo = Memory r` by
    (gvs[same_frame_rel_def, LENGTH_EQ_NUM_compute] >>
     rename1 `mid.contexts = [head]` >>
     PairCases_on `head` >> gvs[]) >>
  Cases_on `res` >> gvs[handle_def] >>
  metis_tac[handle_step_memory_rollback]
QED

(* Settlement credits only balances and empties accounts in a successful
   frame's deletion queue. *)
Theorem post_transaction_accounting_lookup:
  post_transaction_accounting blk tx e acc s = (r,acc') ==>
  !a. ?balance.
    lookup_account a acc' =
    if e = NONE /\ MEM a s.rollback.toDelete then empty_account_state
    else
      (lookup_account a (if e = NONE then s.rollback.accounts else acc))
        with balance := balance
Proof
  simp[post_transaction_accounting_def] >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  gen_tac >>
  Cases_on `e` >> Cases_on `MEM a s.rollback.toDelete` >>
  gvs[vfmExecutionPropTheory.lookup_account_two_credits, account_state_component_equality,
       vfmExecutionPropTheory.lookup_account_process_deletions_other,
       vfmExecutionPropTheory.lookup_account_process_deletions_deleted]
QED

Triviality wf_post_transaction_accounting:
  post_transaction_accounting blk tx e acc s = (r,acc') /\
  wf_accounts (if e = NONE then s.rollback.accounts else acc) ==>
  wf_accounts acc'
Proof
  strip_tac >> drule post_transaction_accounting_lookup >> strip_tac >>
  qmatch_asmsub_abbrev_tac `wf_accounts accounts` >>
  gvs[wf_accounts_def] >>
  gen_tac >> rename1 `wf_account_state (acc' a)` >>
  qpat_x_assum `!a. ?balance. lookup_account a acc' = _`
    (qspec_then `a` strip_assume_tac) >>
  qpat_x_assum `!x. wf_account_state (accounts x)` (qspec_then `a` assume_tac) >>
  Cases_on `e = NONE /\ MEM a s.rollback.toDelete` >>
  gvs[GSYM lookup_account_def, Abbr`accounts`, wf_account_state_def,
      empty_account_state_def]
QED

Triviality run_create_collision_accounting:
  run_create dom static chainId ph blk accs tx = SOME (INL (r,acc')) ==>
  ?start s.
    initial_state dom static chainId ph blk accs tx = SOME start /\
    post_transaction_accounting blk tx (SOME AddressCollision)
      start.rollback.accounts s = (r,acc')
Proof
  strip_tac >>
  gvs[run_create_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem run_create_collision_contract:
  run_create dom static chainId ph blk accs tx = SOME (INL (r,acc')) /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc').code = (lookup_account a accs).code /\
  (lookup_account a acc').storage = (lookup_account a accs).storage
Proof
  strip_tac >>
  drule run_create_collision_accounting >> strip_tac >>
  drule_all initial_state_contract_fields >> strip_tac >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >> gvs[]
QED

Triviality run_create_precompile_rollback:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,SOME pre)) ==>
  (SND (handle (dispatch_precompiles pre) handle_step s)).rollback = s.rollback
Proof
  strip_tac >> drule run_create_entry >> strip_tac >>
  Cases_on `tx.to` >> gvs[empty_return_destination_def, AllCaseEqs()] >>
  metis_tac[root_precompile_rollback]
QED

Theorem run_transaction_precompile_contract:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,SOME pre)) /\
  run_transaction dom static chainId ph blk accs tx = SOME (r,acc') /\
  (lookup_account a accs).code <> [] /\
  ~is_delegation (lookup_account a accs).code ==>
  (lookup_account a acc').code = (lookup_account a accs).code /\
  (lookup_account a acc').storage = (lookup_account a accs).storage
Proof
  strip_tac >>
  drule run_create_precompile_rollback >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  drule_all initial_state_contract_fields >> strip_tac >>
  gvs[run_transaction_def, AllCaseEqs(), initial_rollback_def] >>
  Cases_on `tx.to` >> gvs[] >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  rename1 `handle (dispatch_precompiles _) handle_step s = (INR exc, settled)` >>
  Cases_on `exc` >>
  gvs[transfer_value_preserves_code, transfer_value_preserves_storage]
QED

Theorem run_transaction_wf_accounts:
  wf_accounts accs /\
  run_transaction dom static chainId ph blk accs tx = SOME (r,acc') ==>
  wf_accounts acc'
Proof
  strip_tac >> gvs[run_transaction_def, AllCaseEqs()]
  >~ [`run_create _ _ _ _ _ _ _ = SOME (INL _)`]
  >- (
    drule run_create_collision_accounting >> strip_tac >>
    drule_all wf_initial_state >> strip_tac >>
    gvs[wf_state_def, all_accounts_def] >>
    drule wf_post_transaction_accounting >> simp[]) >>
  drule_all run_create_wf_state >> strip_tac
  >~ [`run _ = SOME _`]
  >- (
    drule_all run_preserves_wf_state >> strip_tac >>
    gvs[wf_state_def, all_accounts_def] >>
    drule wf_post_transaction_accounting >> CASE_TAC >> gvs[]) >>
  drule run_create_precompile_rollback >> strip_tac >>
  gvs[wf_state_def, all_accounts_def] >>
  drule wf_post_transaction_accounting >> CASE_TAC >> gvs[]
QED
