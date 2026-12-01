(* verifereum-only facts about a run of blocks: where each transaction of
   run_blocks starts, the canonical system contracts, and the ether the
   withdrawals add. No vyper-hol constants, so the theory can move to
   verifereum as is. *)
Theory e2eBlockRun
Ancestors
  arithmetic list pair
  vfmState vfmContext vfmConstants vfmExecution vfmCompute vfmSystemContracts

(* The run of the blocks bs up to transaction k of block j, as run_blocks
   and run_block compute it (run_block_system_eq): the blocks before j in
   full, then block j's size and header checks, its two system calls and
   its first k transactions. Gives the block hashes, the accounts and the
   domain that transaction k of block j starts from. *)
Definition run_blocks_to_tx_def:
  run_blocks_to_tx dom chainId prevHashes parent accounts bs j k =
  case run_blocks dom chainId prevHashes parent accounts (TAKE j bs) of
    NONE => NONE
  | SOME (_, h, p, a, d) =>
  if (EL j bs).rlpSize > max_rlp_block_size then NONE else
  if header_invalid p (EL j bs) then NONE else
  case run_system_transaction F d chainId h (EL j bs) a beacon_roots_address
         (word_to_bytes (EL j bs).parentBeaconBlockRoot T) of
    NONE => NONE
  | SOME (_, a, d) =>
  case run_system_transaction F d chainId h (EL j bs) a history_storage_address
         (word_to_bytes p.hash T) of
    NONE => NONE
  | SOME (_, a, d) =>
  case run_transactions d F chainId h (EL j bs) a [] (TAKE k (EL j bs).transactions) of
    NONE => NONE
  | SOME (_, a, d) => SOME (h, a, d)
End

(* The block hashes transaction k of block j sees: run_blocks conses one
   hash per block onto the hashes it started with. *)
Theorem run_blocks_to_tx_hashes:
  run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) ==>
  h = REVERSE (MAP (λb. b.hash) (TAKE j bs)) ++ ph
Proof
  cheat
QED

(* The four system contracts hold their canonical code. *)
Definition system_code_ok_def:
  system_code_ok accs <=>
    (lookup_account beacon_roots_address accs).code = beacon_roots_code /\
    (lookup_account history_storage_address accs).code = history_storage_code /\
    (lookup_account withdrawal_request_contract accs).code =
      withdrawal_request_code /\
    (lookup_account consolidation_request_contract accs).code =
      consolidation_request_code
End

(* The ether the withdrawals of the blocks bs add, in wei. *)
Definition blocks_withdrawn_def:
  blocks_withdrawn bs =
    SUM (MAP (λb. SUM (MAP (λw. w.withdrawalAmount * 10 ** 9) b.withdrawals)) bs)
End

(* run_blocks_to_tx follows run_blocks: on a successful run, every
   transaction starts where run_blocks_to_tx says, and its receipt is the
   one run_blocks returns. *)
Theorem run_blocks_to_tx_receipt:
  run_blocks dom chainId ph parent accs bs = SOME (rss, hs, p, accs', dom') /\
  j < LENGTH bs /\ k < LENGTH (EL j bs).transactions ==>
  ?h a d a'.
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) /\
    run_transaction d F chainId h (EL j bs) a (EL k (EL j bs).transactions) =
      SOME (EL k (EL j rss), a') /\
    run_blocks_to_tx dom chainId ph parent accs bs j (SUC k) =
      SOME (h, a', (EL k (EL j rss)).domain)
Proof
  cheat
QED
