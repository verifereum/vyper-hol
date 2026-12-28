(* A block run supplies the transaction history of a deployed contract. *)
Theory e2eBlockHistory
Ancestors
  arithmetic list pair
  vfmState vfmContext vfmExecution vfmExecutionProp vfmRunCall vfmAccountDeletion
  vfmConstants vfmTotalBalance vfmSystemContracts
  vfmBlockRun vfmBlockFrame vfmTransactionFrame[ignore_grammar]
  e2eTransactionBoundary e2eTransactionHistory

fun assume_conjuncts th = map_every assume_tac (CONJUNCTS th);

Triviality run_create_outside_system_addresses:
  system_code_ok accs /\ tx.to = NONE /\
  a = callee_from_tx_to tx.from tx.nonce NONE /\
  run_create dom F chainId ph blk accs tx = SOME (INR (acc,s,NONE)) ==>
  ~MEM a [beacon_roots_address; history_storage_address;
          withdrawal_request_contract; consolidation_request_contract]
Proof
  strip_tac >> disch_tac >>
  drule_all system_code_ok_lookup >> disch_tac >>
  drule canonical_system_code_installed >> strip_tac >>
  drule_all run_create_contract_fields >> strip_tac >>
  drule run_create_entry >> strip_tac >>
  gvs[lookup_account_update_account_same, account_empty_def, empty_account_state_def]
QED

val history_refl = CONJUNCT1 (SPEC_ALL history_rules);
val history_tx = CONJUNCT1 (CONJUNCT2 (SPEC_ALL history_rules));
val history_other = CONJUNCT2 (CONJUNCT2 (SPEC_ALL history_rules));

Triviality history_trans:
  history H mods exps am a accs accs' ==>
  !final. history H mods exps am a accs' final ==> history H mods exps am a accs final
Proof
  qid_spec_tac `accs'` >> qid_spec_tac `accs` >>
  ho_match_mp_tac history_ind >>
  conj_tac >- simp[] >>
  conj_tac >> rpt strip_tac >> first_x_assum drule >> strip_tac
  >- (drule_all history_tx >> simp[]) >>
  drule_all history_other >> simp[]
QED

Triviality history_snoc_transaction:
  history H mods exps am a start accs /\
  tx_ok H mods exps am a dom chainId ph blk accs tx /\
  run_transaction dom F chainId ph blk accs tx = SOME (r,accs') ==>
  history H mods exps am a start accs'
Proof
  strip_tac >> drule history_trans >>
  disch_then (qspec_then `accs'` match_mp_tac) >>
  `history H mods exps am a accs' accs'` by irule history_refl >>
  drule_all history_tx >> simp[]
QED

Triviality history_snoc_other:
  history H mods exps am a start accs /\
  (lookup_account a accs').code = (lookup_account a accs).code /\
  (lookup_account a accs').storage = (lookup_account a accs).storage /\
  wf_accounts accs' /\ total_balance accs' < 2 ** 256 ==>
  history H mods exps am a start accs'
Proof
  strip_tac >> drule history_trans >>
  disch_then (qspec_then `accs'` match_mp_tac) >>
  `history H mods exps am a accs' accs'` by irule history_refl >>
  drule_all history_other >> simp[]
QED

Triviality run_blocks_to_tx_history_prefix:
  system_code_ok accs /\ wf_accounts accs /\ (?d. dom = Collect d) /\
  j < LENGTH bs /\ total_balance accs + blocks_withdrawn (TAKE j bs) < 2 ** 256 /\
  ~MEM a [beacon_roots_address; history_storage_address;
          withdrawal_request_contract; consolidation_request_contract] /\
  m < LENGTH (EL i bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h1,accs0,d1) /\
  run_transaction d1 F chainId h1 (EL i bs) accs0 (EL m (EL i bs).transactions) =
    SOME (dr,accs1) /\
  (!n l h u d.
     (i < n \/ i = n /\ m < l) /\ (n < j \/ n = j /\ l <= k) /\
     n < LENGTH bs /\ l < LENGTH (EL n bs).transactions /\
     run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (h,u,d) ==>
     tx_ok H mods exps am a d chainId h (EL n bs) u (EL l (EL n bs).transactions))
  ==>
  !n l h u d.
    n < LENGTH bs /\ l <= LENGTH (EL n bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (h,u,d) /\
    (i < n \/ i = n /\ m < l) /\ (n < j \/ n = j /\ l <= k) ==>
    history H mods exps am a accs1 u
Proof
  disch_then assume_conjuncts >>
  mp_tac (BETA_RULE (Q.INST [`P` |->
    `λn l h u d. (i < n \/ i = n /\ m < l) /\ (n < j \/ n = j /\ l <= k) ==>
        history H mods exps am a accs1 u`] run_blocks_to_tx_ind)) >>
  impl_tac
  >- (conj_tac >- simp[] >>
      conj_tac >- suspend "transaction" >>
      suspend "boundary") >>
  simp[GSYM AND_IMP_INTRO, CONJ_ASSOC]
QED

Resume run_blocks_to_tx_history_prefix[transaction]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  rename1 `l < LENGTH (EL n bs).transactions` >>
  Cases_on `n = i /\ l = m` >- (gvs[] >> irule history_refl) >>
  rename1 `(_ ==> history H mods exps am a accs1 prev_a)` >>
  `history H mods exps am a accs1 prev_a` by
    (qpat_assum `(_ ==> history H mods exps am a accs1 prev_a)`
       match_mp_tac >> decide_tac) >>
  `tx_ok H mods exps am a d chainId h (EL n bs) prev_a (EL l (EL n bs).transactions)` by
    (qpat_assum `!n l h u d. _ ==> tx_ok _ _ _ _ _ _ _ _ _ _ _`
       (qspecl_then [`n`, `l`, `h`, `prev_a`, `d`] match_mp_tac) >>
     simp[] >> decide_tac) >>
  drule_all history_snoc_transaction >> simp[]
QED

Resume run_blocks_to_tx_history_prefix[boundary]:
  rpt gen_tac >> strip_tac >> disch_tac >>
  rename1 `run_blocks_to_tx _ _ _ _ _ _ (SUC n) 0 = SOME (next_h,next_a,next_d)` >>
  rename1 `run_blocks_to_tx _ _ _ _ _ _ n (LENGTH _) = SOME (prev_h,prev_a,prev_d)` >>
  `n < j /\ n < LENGTH bs` by decide_tac >>
  `history H mods exps am a accs1 prev_a` by
    (qpat_assum `(_ ==> history H mods exps am a accs1 prev_a)` match_mp_tac >>
     Cases_on `i = n` >> fs[] >> decide_tac) >>
  drule_all_then assume_conjuncts (SIMP_RULE (srw_ss()) []
    (Q.INST [`j` |-> `n`, `k` |-> `LENGTH (EL n bs).transactions`]
      run_blocks_to_tx_invariant)) >>
  drule_all run_blocks_to_tx_boundary_frame >> strip_tac >>
  `SUC n <= j` by decide_tac >>
  `total_balance next_a < 2 ** 256` by
    (mp_tac (Q.INST [`j` |-> `SUC n`, `k` |-> `0:num`, `limit` |-> `j`,
       `a` |-> `next_a`, `h` |-> `next_h`, `d` |-> `next_d`]
       run_blocks_to_tx_balance_bound) >>
     impl_tac >- asm_simp_tac bool_ss [ZERO_LESS_EQ] >> decide_tac) >>
  `(lookup_account a next_a).code = (lookup_account a prev_a).code /\
   (lookup_account a next_a).storage = (lookup_account a prev_a).storage` by
    (first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
  drule_all history_snoc_other >> simp[]
QED

Finalise run_blocks_to_tx_history_prefix[local]

Triviality run_blocks_to_tx_block_env_ok:
  i <= n /\ l < LENGTH (EL n bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h1,accs0,d1) /\
  run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (h,u,d) /\
  block_env_ok chainId h1 (EL i bs) /\
  (!n'. i < n' /\ n' <= n /\ (EL n' bs).transactions <> [] ==>
        block_env_ok chainId (REVERSE (MAP (λb. b.hash) (TAKE n' bs)) ++ ph)
          (EL n' bs)) ==>
  block_env_ok chainId h (EL n bs)
Proof
  strip_tac >>
  `(EL n bs).transactions <> []` by (strip_tac >> fs[]) >>
  every_drule_at_then Any assume_tac run_blocks_to_tx_hashes >>
  Cases_on `n = i`
  >- fs[] >>
  `i < n` by decide_tac >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[]
QED

(* The calls_within premise is blocks_within unfolded. The definition
   lives with the headline, which will import this theory. *)
Theorem run_blocks_to_tx_history:
  system_code_ok accs /\ wf_accounts accs /\ (?d. dom = Collect d) /\
  i < LENGTH bs /\ m < LENGTH (EL i bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h1,accs0,d1) /\
  block_env_ok chainId h1 (EL i bs) /\
  dtx = EL m (EL i bs).transactions /\ dtx.to = NONE /\
  a = callee_from_tx_to dtx.from dtx.nonce NONE /\
  run_create d1 F chainId h1 (EL i bs) accs0 dtx = SOME (INR (acc0,s0,NONE)) /\
  run_transaction d1 F chainId h1 (EL i bs) accs0 dtx = SOME (dr,accs1) /\
  (i < j \/ i = j /\ m < k) /\
  j < LENGTH bs /\ k < LENGTH (EL j bs).transactions /\
  run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h2,accs2,d2) /\
  total_balance accs + blocks_withdrawn (TAKE j bs) < 2 ** 256 /\
  (!n. i < n /\ n <= j /\ (EL n bs).transactions <> [] ==>
       block_env_ok chainId (REVERSE (MAP (λb. b.hash) (TAKE n bs)) ++ ph) (EL n bs)) /\
  (!n l h u d acc s p.
    (i < n \/ i = n /\ m < l) /\ (n < j \/ n = j /\ l <= k) /\
    n < LENGTH bs /\ l < LENGTH (EL n bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (h,u,d) /\
    run_create d F chainId h (EL n bs) u (EL l (EL n bs).transactions) =
      SOME (INR (acc,s,p)) ==> calls_within H mods exps am a s) ==>
  history H mods exps am a accs1 accs2 /\
  tx_ok H mods exps am a d2 chainId h2 (EL j bs) accs2 (EL k (EL j bs).transactions)
Proof
  disch_then assume_conjuncts >>
  `m <= LENGTH (EL i bs).transactions /\ k <= LENGTH (EL j bs).transactions`
    by decide_tac >>
  `system_code_ok accs0` by
    (mp_tac (Q.INST [`j` |-> `i`, `k` |-> `m`, `h` |-> `h1`,
       `a` |-> `accs0`, `d` |-> `d1`] run_blocks_to_tx_invariant) >>
     simp[]) >>
  drule_all run_create_outside_system_addresses >> strip_tac >>
  `!n l h u d.
    (i < n \/ i = n /\ m < l) /\ (n < j \/ n = j /\ l <= k) /\
    n < LENGTH bs /\ l < LENGTH (EL n bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (h,u,d) ==>
    tx_ok H mods exps am a d chainId h (EL n bs) u (EL l (EL n bs).transactions)` by
    (rpt gen_tac >> disch_then assume_conjuncts >>
     `i <= n /\ n <= j /\ l <= LENGTH (EL n bs).transactions` by decide_tac >>
     `?x. d = Collect x` by
       (mp_tac (Q.INST [`j` |-> `n`, `k` |-> `l`, `a` |-> `u`]
          run_blocks_to_tx_invariant) >> simp[]) >>
     `block_env_ok chainId h (EL n bs)` by
       (mp_tac run_blocks_to_tx_block_env_ok >>
        impl_tac >- (simp[] >> metis_tac[LESS_EQ_TRANS]) >> simp[]) >>
     simp[tx_ok_def] >> rpt gen_tac >> strip_tac >>
     qpat_assum `!n l h u d acc s p. _ ==> calls_within _ _ _ _ _ _`
       (qspecl_then [`n`, `l`, `h`, `u`, `d`, `acc`, `s`, `p`] mp_tac) >>
     simp[]) >>
  qpat_x_assum `dtx = EL _ _` SUBST_ALL_TAC >>
  conj_tac
  >- (mp_tac run_blocks_to_tx_history_prefix >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`j`, `k`, `h2`, `accs2`, `d2`] mp_tac) >>
      simp[]) >>
  qpat_assum `!n l h u d. _ ==> tx_ok _ _ _ _ _ _ _ _ _ _ _`
    (qspecl_then [`j`, `k`, `h2`, `accs2`, `d2`] mp_tac) >> simp[]
QED
