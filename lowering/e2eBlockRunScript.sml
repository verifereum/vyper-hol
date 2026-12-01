(* verifereum-only facts about a run of blocks: where each transaction of
   run_blocks starts, the canonical system contracts, and the ether the
   withdrawals add. No vyper-hol constants, so the theory can move to
   verifereum as is. *)
Theory e2eBlockRun
Ancestors
  arithmetic list pair rich_list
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

Theorem run_blocks_snoc[local]:
  run_blocks dom chainId ph parent accs (SNOC b bs) =
  OPTION_BIND (run_blocks dom chainId ph parent accs bs)
    (λ(rss, h, p, a, d).
      OPTION_MAP (λ(rs, a', d'). (SNOC rs rss, b.hash::h, b, a', d'))
        (run_block d chainId h p a b))
Proof
  simp[vfmExecutionTheory.run_blocks_def, FOLDL_SNOC]
QED

Theorem run_blocks_snoc_some[local]:
  run_blocks dom chainId ph parent accs (SNOC b bs) = SOME (rss', h', p', a', d') <=>
  ?rss h p a d rs.
    run_blocks dom chainId ph parent accs bs = SOME (rss, h, p, a, d) /\
    run_block d chainId h p a b = SOME (rs, a', d') /\
    rss' = SNOC rs rss /\ h' = b.hash::h /\ p' = b
Proof
  simp[run_blocks_snoc, EXISTS_PROD, EQ_SYM_EQ, GSYM RIGHT_EXISTS_AND_THM]
QED

Theorem run_blocks_hashes[local]:
  !bs rss h p a d.
    run_blocks dom chainId ph parent accs bs = SOME (rss, h, p, a, d) ==>
    h = REVERSE (MAP (λb. b.hash) bs) ++ ph
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[vfmExecutionTheory.run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_blocks_snoc_some] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >>
  simp[MAP_SNOC, REVERSE_SNOC]
QED

(* The block hashes transaction k of block j sees: run_blocks conses one
   hash per block onto the hashes it started with. *)
Theorem run_blocks_to_tx_hashes:
  run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) ==>
  h = REVERSE (MAP (λb. b.hash) (TAKE j bs)) ++ ph
Proof
  Cases_on `run_blocks dom chainId ph parent accs (TAKE j bs)` >-
    simp[run_blocks_to_tx_def] >>
  rename1 `_ = SOME prefix` >>
  PairCases_on `prefix` >>
  drule run_blocks_hashes >>
  simp[run_blocks_to_tx_def, AllCaseEqs(), EXISTS_PROD] >>
  rpt strip_tac >> gvs[]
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

Theorem run_transactions_snoc[local]:
  run_transactions d F chainId h b a [] (SNOC tx ts) =
  OPTION_BIND (run_transactions d F chainId h b a [] ts)
    (λ(rs, a', d').
      if tx.gasLimit > b.gasLimit - SUM (MAP (λr. r.gasUsed) rs) \/
         (case tx.maxFeePerGas of SOME x => x | NONE => tx.gasPrice) <
           b.baseFeePerGas
      then NONE
      else OPTION_MAP (λ(r, a''). (SNOC r rs, a'', r.domain))
             (run_transaction d' F chainId h b a' tx))
Proof
  let
    val fold = run_transactions_fold |> Q.INST [`rs` |-> `[]`]
                 |> SIMP_RULE (srw_ss()) []
  in
    simp[GSYM fold, FOLDL_SNOC]
  end
QED

Theorem run_transactions_snoc_some[local]:
  run_transactions d F chainId h b a [] (SNOC tx ts) = SOME (rs', a', d') <=>
  ?rs a0 d0 r.
    run_transactions d F chainId h b a [] ts = SOME (rs, a0, d0) /\
    tx.gasLimit <= b.gasLimit - SUM (MAP (λr. r.gasUsed) rs) /\
    b.baseFeePerGas <=
      (case tx.maxFeePerGas of SOME x => x | NONE => tx.gasPrice) /\
    run_transaction d0 F chainId h b a0 tx = SOME (r, a') /\
    rs' = SNOC r rs /\ d' = r.domain
Proof
  simp[run_transactions_snoc, EXISTS_PROD, COND_RAND, COND_RATOR,
       GSYM RIGHT_EXISTS_AND_THM, EQ_SYM_EQ, NOT_LESS, NOT_GREATER] >>
  metis_tac[]
QED

Theorem run_blocks_receipt_prefix[local]:
  !bs rss h p a d.
    run_blocks dom chainId ph parent accs bs = SOME (rss, h, p, a, d) ==>
    LENGTH rss = LENGTH bs /\
    !j. j <= LENGTH bs ==> ?h0 p0 a0 d0.
      run_blocks dom chainId ph parent accs (TAKE j bs) =
        SOME (TAKE j rss, h0, p0, a0, d0)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[vfmExecutionTheory.run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_blocks_snoc_some] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[LENGTH_SNOC] >>
  rpt strip_tac >>
  Cases_on `j <= LENGTH bs` >-
    (res_tac >> gvs[TAKE_SNOC]) >>
  `j = SUC (LENGTH bs)` by decide_tac >>
  gvs[run_blocks_snoc, TAKE_LENGTH_TOO_LONG]
QED

Theorem run_transactions_receipt_prefix[local]:
  !ts rs a' d'.
    run_transactions d F chainId h b a [] ts = SOME (rs, a', d') ==>
    LENGTH rs = LENGTH ts /\
    !k. k <= LENGTH ts ==> ?a0 d0.
      run_transactions d F chainId h b a [] (TAKE k ts) =
        SOME (TAKE k rs, a0, d0)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[run_transactions_def] >>
  rpt gen_tac >> strip_tac >>
  simp[run_transactions_snoc_some] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[LENGTH_SNOC] >>
  rpt strip_tac >>
  Cases_on `k <= LENGTH ts` >-
    (res_tac >> gvs[TAKE_SNOC]) >>
  `k = SUC (LENGTH ts)` by decide_tac >>
  gvs[run_transactions_snoc_some, TAKE_LENGTH_TOO_LONG] >>
  metis_tac[]
QED

(* Once the block has opened, all positions share the same transaction fold. *)
Theorem run_blocks_to_tx_same_block:
  run_blocks_to_tx dom chainId ph parent accs bs j k =
  OPTION_BIND (run_blocks_to_tx dom chainId ph parent accs bs j 0)
    (λ(h, a, d).
      OPTION_MAP (λ(_, a', d'). (h, a', d'))
        (run_transactions d F chainId h (EL j bs) a []
          (TAKE k (EL j bs).transactions)))
Proof
  simp[run_blocks_to_tx_def, run_transactions_def] >>
  rpt (CASE_TAC >> gvs[])
QED

Theorem run_blocks_to_tx_next_tx_eq:
  k < LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j 0 = SOME (h, a, d) /\
  run_transactions d F chainId h (EL j bs) a [] (TAKE k (EL j bs).transactions) =
    SOME (rs, a0, d0) ==>
  run_blocks_to_tx dom chainId ph parent accs bs j (SUC k) =
    OPTION_MAP (λ(_, a', d'). (h, a', d'))
      (run_transactions d0 F chainId h (EL j bs) a0 (REVERSE rs)
        [EL k (EL j bs).transactions])
Proof
  strip_tac >>
  simp[run_blocks_to_tx_same_block, TAKE_SUC_BY_TAKE, run_transactions_snoc,
       run_transactions_def, MAP_REVERSE, SUM_REVERSE, REVERSE_SNOC] >>
  rpt (CASE_TAC >> gvs[])
QED

Theorem run_blocks_to_tx_next_tx:
  k < LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j (SUC k) = SOME (h, a', d') ==>
  ?a d r.
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h, a, d) /\
    run_transaction d F chainId h (EL j bs) a (EL k (EL j bs).transactions) =
      SOME (r, a') /\
    d' = r.domain
Proof
  simp[run_blocks_to_tx_same_block |> Q.INST [`k` |-> `SUC k:num`],
       EXISTS_PROD, GSYM RIGHT_EXISTS_AND_THM] >>
  rpt strip_tac >>
  gvs[TAKE_SUC_BY_TAKE, run_transactions_snoc_some] >>
  simp[run_blocks_to_tx_same_block] >>
  metis_tac[]
QED

Theorem run_blocks_to_tx_empty:
  (EL j bs).transactions = [] ==>
  run_blocks_to_tx dom chainId ph parent accs bs j k =
    run_blocks_to_tx dom chainId ph parent accs bs j 0
Proof
  simp[run_blocks_to_tx_def]
QED

Theorem run_blocks_at[local]:
  run_blocks dom chainId ph parent accs bs = SOME (rss, hs, p, a', d') /\
  j < LENGTH bs ==>
  ?h p0 a0 d0 a1 d1.
    run_blocks dom chainId ph parent accs (TAKE j bs) =
      SOME (TAKE j rss, h, p0, a0, d0) /\
    run_block d0 chainId h p0 a0 (EL j bs) = SOME (EL j rss, a1, d1)
Proof
  strip_tac >>
  drule run_blocks_receipt_prefix >> strip_tac >>
  first_x_assum (qspec_then `SUC j` mp_tac) >>
  impl_tac >- decide_tac >>
  simp[TAKE_SUC_BY_TAKE, run_blocks_snoc_some, SNOC_11] >>
  metis_tac[]
QED

Theorem run_transactions_at[local]:
  run_transactions d F chainId h b a [] b.transactions = SOME (rs, a', d') /\
  k < LENGTH b.transactions ==>
  ?a0 d0 a1.
    run_transactions d F chainId h b a [] (TAKE k b.transactions) =
      SOME (TAKE k rs, a0, d0) /\
    run_transaction d0 F chainId h b a0 (EL k b.transactions) =
      SOME (EL k rs, a1) /\
    run_transactions d F chainId h b a [] (TAKE (SUC k) b.transactions) =
      SOME (TAKE (SUC k) rs, a1, (EL k rs).domain)
Proof
  strip_tac >>
  drule run_transactions_receipt_prefix >> strip_tac >>
  first_x_assum (qspec_then `SUC k` mp_tac) >>
  impl_tac >- decide_tac >>
  simp[TAKE_SUC_BY_TAKE, run_transactions_snoc_some, SNOC_11] >>
  metis_tac[]
QED

(* A successful block exposes both the transaction fold and the end-of-block
   steps that follow it. *)
Theorem run_blocks_to_tx_block_end[local]:
  run_blocks dom chainId ph parent accs (TAKE j bs) = SOME (rss, h, p, a, d) /\
  run_block d chainId h p a (EL j bs) = SOME (rs, a', d') ==>
  ?a0 d0 a1 d1 aw dw deposits withdrawals ar dr consolidations.
    run_blocks_to_tx dom chainId ph parent accs bs j 0 = SOME (h, a0, d0) /\
    run_transactions d0 F chainId h (EL j bs) a0 [] (EL j bs).transactions =
      SOME (rs, a1, d1) /\
    run_blocks_to_tx dom chainId ph parent accs bs j (LENGTH (EL j bs).transactions) =
      SOME (h, a1, d1) /\
    process_withdrawals (EL j bs).withdrawals (a1, d1) = SOME (aw, dw) /\
    extract_deposit_requests (FLAT (MAP (λr. r.logs) rs)) = SOME deposits /\
    run_system_transaction T dw chainId h (EL j bs) aw withdrawal_request_contract [] =
      SOME (withdrawals, ar, dr) /\
    run_system_transaction T dr chainId h (EL j bs) ar consolidation_request_contract [] =
      SOME (consolidations, a', d') /\
    ~block_invalid rs deposits [withdrawals] [consolidations] (EL j bs)
Proof
  simp[run_block_system_eq, AllCaseEqs(), EXISTS_PROD] >>
  rpt strip_tac >>
  simp[run_blocks_to_tx_def, run_transactions_def] >>
  metis_tac[]
QED

Theorem run_blocks_to_tx_next_block_eq:
  SUC j < LENGTH bs ==>
  run_blocks_to_tx dom chainId ph parent accs bs (SUC j) 0 =
    OPTION_BIND (run_blocks dom chainId ph parent accs (TAKE j bs))
      (λ(_, h, p, a, d).
        OPTION_BIND (run_block d chainId h p a (EL j bs))
          (λ(_, a', d').
            run_blocks_to_tx d' chainId ((EL j bs).hash::h) (EL j bs) a'
              (DROP (SUC j) bs) 0 0))
Proof
  strip_tac >>
  `j < LENGTH bs` by decide_tac >>
  Cases_on `run_blocks dom chainId ph parent accs (TAKE j bs)` >-
    simp[run_blocks_to_tx_def, TAKE_SUC_BY_TAKE, run_blocks_snoc] >>
  rename1 `_ = SOME prefix` >>
  PairCases_on `prefix` >>
  rename1 `_ = SOME (_, ph0, p0, a0, d0)` >>
  Cases_on `run_block d0 chainId ph0 p0 a0 (EL j bs)` >-
    simp[run_blocks_to_tx_def, TAKE_SUC_BY_TAKE, run_blocks_snoc] >>
  rename1 `run_block _ _ _ _ _ _ = SOME result` >>
  PairCases_on `result` >>
  simp[run_blocks_to_tx_def, TAKE_SUC_BY_TAKE, run_blocks_snoc, EL_DROP] >>
  simp[vfmExecutionTheory.run_blocks_def]
QED

(* Opening the next block requires successful settlement of the current
   block, including when its transaction list is empty. *)
Theorem run_blocks_to_tx_next_block:
  SUC j < LENGTH bs /\
  run_blocks_to_tx dom chainId ph parent accs bs (SUC j) 0 = SOME (h', a', d') ==>
  ?h a d rs aw dw deposits withdrawals ar dr consolidations ab db
   beacon_result ah dh history_result.
    run_blocks_to_tx dom chainId ph parent accs bs j (LENGTH (EL j bs).transactions) =
      SOME (h, a, d) /\
    process_withdrawals (EL j bs).withdrawals (a, d) = SOME (aw, dw) /\
    extract_deposit_requests (FLAT (MAP (λr. r.logs) rs)) = SOME deposits /\
    run_system_transaction T dw chainId h (EL j bs) aw withdrawal_request_contract [] =
      SOME (withdrawals, ar, dr) /\
    run_system_transaction T dr chainId h (EL j bs) ar consolidation_request_contract [] =
      SOME (consolidations, ab, db) /\
    ~block_invalid rs deposits [withdrawals] [consolidations] (EL j bs) /\
    h' = (EL j bs).hash::h /\
    (EL (SUC j) bs).rlpSize <= max_rlp_block_size /\
    ~header_invalid (EL j bs) (EL (SUC j) bs) /\
    run_system_transaction F db chainId h' (EL (SUC j) bs) ab beacon_roots_address
      (word_to_bytes (EL (SUC j) bs).parentBeaconBlockRoot T) =
        SOME (beacon_result, ah, dh) /\
    run_system_transaction F dh chainId h' (EL (SUC j) bs) ah history_storage_address
      (word_to_bytes (EL j bs).hash T) =
        SOME (history_result, a', d')
Proof
  strip_tac >>
  `j < LENGTH bs` by decide_tac >>
  qpat_x_assum `run_blocks_to_tx _ _ _ _ _ _ (SUC j) 0 = _` mp_tac >>
  simp[Once run_blocks_to_tx_def, run_transactions_def, AllCaseEqs(),
       EXISTS_PROD, TAKE_SUC_BY_TAKE, run_blocks_snoc_some, NOT_GREATER] >>
  rpt strip_tac >>
  drule_all run_blocks_to_tx_block_end >> strip_tac >>
  metis_tac[]
QED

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
  strip_tac >>
  drule_all run_blocks_at >> strip_tac >>
  drule_all run_blocks_to_tx_block_end >> strip_tac >>
  drule_all run_transactions_at >> strip_tac >>
  rename1 `run_transaction pre_d F chainId hashes (EL j bs) pre_a
             (EL k (EL j bs).transactions) = SOME (EL k (EL j rss), post_a)` >>
  qexistsl_tac [`hashes`, `pre_a`, `pre_d`, `post_a`] >>
  simp[run_blocks_to_tx_same_block]
QED
