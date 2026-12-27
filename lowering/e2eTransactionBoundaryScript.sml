(* Transaction entry facts for Vyper's frame and EVM state invariants. *)
Theory e2eTransactionBoundary
Ancestors
  arithmetic list pair combin
  vfmState vfmContext vfmBuffer vfmConstants vfmExecution
  vfmExecutionProp vfmRunCall vfmTotalBalance vfmCalldataBound
  vfmReturndataBound vfmAccountFrame vfmSameFrame vfmStoragePredicates
  vfmProg[qualified,ignore_grammar] e2eDefs[qualified,ignore_grammar]
  vfmTransactionFrame[ignore_grammar]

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
  PURE_REWRITE_TAC[e2eDefsTheory.frame_fresh_def, GSYM CONJ_ASSOC] >>
  ACCEPT_TAC (PURE_REWRITE_RULE [GSYM CONJ_ASSOC]
    vfmTransactionFrameTheory.run_create_entry_fields)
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
