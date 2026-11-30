(* Transaction entry and settlement facts over the EVM account world. *)
Theory e2eTransactionBoundary
Ancestors
  arithmetic list pair combin
  vfmState vfmContext vfmBuffer vfmConstants vfmExecution
  vfmExecutionProp vfmRunCall vfmTotalBalance vfmCalldataBound
  vfmReturndataBound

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
  ?ctxt rb accesses debited authAccesses authRefund.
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
    ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\
    ctxt.returnData = [] /\ ctxt.memory = empty_buffer /\
    ctxt.jumpDest = NONE /\ ctxt.gasUsed = 0 /\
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
       let a = ctxt.msgParams.callee in
       ctxt.msgParams.outputTo = Code a /\ p = NONE /\
       ~(account_already_created (lookup_account a acc)) /\
       s.originalAccounts = update_account a empty_account_state acc /\
       s.rollback.accounts = transfer_value tx.from a tx.value
         (increment_nonce a (clear_storage a acc)))
Proof
  strip_tac >>
  Cases_on `initial_state dom static chainId ph blk accs tx` >>
  gvs[run_create_def] >>
  drule initial_state_entry >> strip_tac >>
  Cases_on `tx.to` >>
  gvs[AllCaseEqs(), initial_rollback_def, callee_from_tx_to_def,
      unused_gas_def] >>
  metis_tac[]
QED

Theorem run_create_gas_budget:
  run_create dom static chainId ph blk accs tx = SOME (INR (acc,s,p)) ==>
  LENGTH s.contexts = 1 /\ unused_gas (MAP FST s.contexts) < 2 ** 64
Proof
  strip_tac >> drule run_create_entry >> strip_tac >> gvs[]
QED
