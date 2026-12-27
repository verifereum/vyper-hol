Theory e2eGuardedLifecycle
Ancestors
  arithmetic list pair pred_set
  vfmState vfmContext vfmExecution vfmRunCall vfmTotalBalance vfmSystemContracts
  vfmBlockRun vfmBlockFrame vfmTransactionFrame
  e2eTransactionHistory e2eBlockHistory
  e2eTransactionEntry e2eDeployed e2eModsLifecycle e2eModsDeployed
  e2eModsTopsDraft[qualified,ignore_grammar] e2eModsDefs e2eDefs
  e2eCorrectness[qualified,ignore_grammar]
  asmOptimizer compileUnit frameOutcome callTrace
  vyperInterpreter vyperStorageFootprint vyperTypeInitialState

Theorem call_ready_mods_entry:
  !mods exps runtime_bc am tx es.
    call_ready_mods mods exps runtime_bc
      (am with pending_deletions := []) tx.target /\
    call_tx_well_typed tx /\ call_entry_rel tx.target am tx es ==>
    source_typing_ok_mods mods exps am tx /\
    call_state_rel_mods mods exps runtime_bc am tx es
Proof
  rpt gen_tac >> strip_tac >>
  `!world tx'. storage_ok ([],[]) world tx'` by
    simp[e2eCorrectnessTheory.storage_ok_def, e2eCorrectnessTheory.horizon_ok_def,
         regions_consistent_def, storage_locks_separated_def,
         storage_well_formed_on_def] >>
  `deployed_mods ([],[]) mods exps runtime_bc am tx.target tx.target` by
    (fs[call_ready_mods_def, deployed_mods_def, account_immutables_def,
        source_typing_ok_mods_def, source_deployment_rel_mods_def,
        layouts_agree_mods_def, machine_well_typed_def] >>
     first_assum ACCEPT_TAC) >>
  drule_all (iffRL (Q.INST [`H` |-> `([],[])`, `p` |-> `tx.target`]
    call_premises_deployed_mods)) >> simp[]
QED

Definition entry_preserves_guarded_mods_def:
  entry_preserves_guarded_mods =
    λmods exps runtime_bc am a P dom chainId ph blk accs tx.
    !acc s e.
      run_create dom F chainId ph blk accs tx = SOME (INR (acc,s,NONE)) /\
      entry_into a s e /\
      accounts_well_typed (SND (HD e.contexts)).accounts /\
      P (lookup_account a e.rollback.accounts, e.rollback.tStorage a) /\
      P (lookup_account a (SND (HD e.contexts)).accounts,
         (SND (HD e.contexts)).tStorage a) ==>
      call_ready_mods mods exps runtime_bc
        ((entry_world am e) with pending_deletions := []) a /\
      (!r after.
         run_call e = SOME (r,after) /\ (e = s ==> r = INR NONE) /\
         (frame_resource_starved e r after \/
          e2eModsTopsDraft$calldata_result_rel_guarded_mods mods exps (entry_world am e)
            (entry_txn e) e r after) ==>
         P (lookup_account a after.rollback.accounts,
            if e = s then empty_transient_storage a else after.rollback.tStorage a))
End

Theorem run_transaction_guarded_preserves_account_mods:
  !fin policy mods exps deploy_bc runtime_bc am a P dom chainId ph blk accs tx tr final.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc,runtime_bc) /\
    (!account account' ts.
       P (account,ts) /\ account'.code = account.code /\ account'.storage = account.storage ==>
       P (account',ts)) /\
    (!account ts. P (account,ts) ==> account.code <> [] /\ ~is_delegation account.code) /\
    (!account ts. P (account,ts) ==> P (account,empty_transient_storage a)) /\
    (?d. dom = Collect d) /\ block_env_ok chainId ph blk /\
    wf_accounts accs /\ total_balance accs < 2 ** 256 /\
    P (lookup_account a accs, empty_transient_storage a) /\
    entry_preserves_guarded_mods mods exps runtime_bc am a P dom chainId ph blk accs tx /\
    run_transaction dom F chainId ph blk accs tx = SOME (tr,final) ==>
    wf_accounts final /\ total_balance final < 2 ** 256 /\
    P (lookup_account a final, empty_transient_storage a)
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  mp_tac (Q.INST [`accs'` |-> `final`] run_transaction_preserves_account) >>
  impl_tac >- (
    simp[] >> NTAC 3 (conj_tac >- first_assum ACCEPT_TAC) >>
    rpt gen_tac >>
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
    suspend "entry") >>
  simp[]
QED

Resume run_transaction_guarded_preserves_account_mods[entry]:
  `(lookup_account a accs).code <> [] /\
   ~is_delegation (lookup_account a accs).code /\
   ~is_delegation (lookup_account a (SND (HD e.contexts)).accounts).code` by
    metis_tac[] >>
  drule_all run_create_entry_into_invariants >> strip_tac >>
  drule_all transaction_accounts_well_typed >> strip_tac >>
  qpat_assum `entry_preserves_guarded_mods _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o SIMP_RULE bool_ss [entry_preserves_guarded_mods_def]) >>
  disch_then (qspecl_then [`acc`, `s`, `e`] mp_tac) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`p` |-> `NONE : address option`] run_create_call_premises) >>
  simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`mods`, `exps`, `runtime_bc`, `entry_world am e`,
    `entry_txn e`, `e`] call_ready_mods_entry) >> simp[] >> strip_tac >>
  drule_all e2eModsTopsDraftTheory.vyper_call_correct_guarded_mods >> strip_tac >>
  gvs[]
QED

Finalise run_transaction_guarded_preserves_account_mods

Theorem run_blocks_to_tx_guarded_preserves_account_mods:
  !fin policy mods exps deploy_bc runtime_bc am a P dom chainId ph parent accs bs
   i m h0 start d0 j k h final d.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc,runtime_bc) /\
    (!account account' ts.
       P (account,ts) /\ account'.code = account.code /\ account'.storage = account.storage ==>
       P (account',ts)) /\
    (!account ts. P (account,ts) ==> account.code <> [] /\ ~is_delegation account.code) /\
    (!account ts. P (account,ts) ==> P (account,empty_transient_storage a)) /\
    system_code_ok accs /\ wf_accounts accs /\ (?x. dom = Collect x) /\
    total_balance accs + blocks_withdrawn (TAKE j bs) < 2 ** 256 /\
    ~MEM a [beacon_roots_address; history_storage_address;
            withdrawal_request_contract; consolidation_request_contract] /\
    (i < j \/ i = j /\ m <= k) /\
    m <= LENGTH (EL i bs).transactions /\
    j < LENGTH bs /\ k <= LENGTH (EL j bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h0,start,d0) /\
    P (lookup_account a start, empty_transient_storage a) /\
    (!n l h' current d'.
       (i < n \/ i = n /\ m <= l) /\ (n < j \/ n = j /\ l < k) /\
       l < LENGTH (EL n bs).transactions /\
       P (lookup_account a current, empty_transient_storage a) /\
       run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (h',current,d') ==>
       block_env_ok chainId h' (EL n bs) /\
       entry_preserves_guarded_mods mods exps runtime_bc am a P
         d' chainId h' (EL n bs) current (EL l (EL n bs).transactions)) /\
    run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h,final,d) ==>
    wf_accounts final /\ total_balance final < 2 ** 256 /\
    P (lookup_account a final, empty_transient_storage a)
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  `total_balance final < 2 ** 256 /\ wf_accounts final` by
    (drule_all (Q.INST [`a` |-> `final`] run_blocks_to_tx_invariant) >>
     strip_tac >> conj_tac >- (
       irule LESS_EQ_LESS_TRANS >>
       qexists_tac `total_balance accs + blocks_withdrawn (TAKE j bs)` >>
       asm_rewrite_tac[]) >>
     first_assum ACCEPT_TAC) >>
  simp[] >>
  qabbrev_tac `Q = λn l hs curr cd.
       run_blocks_to_tx dom chainId ph parent accs bs n l = SOME (hs,curr,cd) /\
       (i < n \/ i = n /\ m <= l) /\ (n < j \/ n = j /\ l <= k) ==>
       P (lookup_account a curr, empty_transient_storage a)` >>
  mp_tac (Q.INST [`P` |-> `Q`] run_blocks_to_tx_ind) >>
  qunabbrev_tac `Q` >> BETA_TAC >>
  impl_tac >- (
    conj_tac >- (rpt strip_tac >> `i = 0 /\ m = 0` by decide_tac >> gvs[]) >>
    conj_tac >- suspend "transaction" >>
    suspend "boundary") >>
  disch_then (qspecl_then [`j`, `k`, `h`, `final`, `d`] mp_tac) >> simp[]
QED

Resume run_blocks_to_tx_guarded_preserves_account_mods[transaction]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rename1 `l < LENGTH (EL n bs).transactions` >>
  rename1 `run_blocks_to_tx _ _ _ _ _ _ n l = SOME (hs,prev,pd)` >>
  rename1 `run_transaction pd F _ hs _ prev _ = SOME (rcpt,next)` >>
  Cases_on `i = n /\ m = SUC l` >- gvs[] >>
  Q.SUBGOAL_THEN `(i < n \/ i = n /\ m <= l) /\ (n < j \/ n = j /\ l < k)`
    (CONJUNCTS_THEN ASSUME_TAC) >- decide_tac >>
  `P (lookup_account a prev, empty_transient_storage a)` by
    (qpat_assum `_ ==> P (lookup_account a prev, _)` match_mp_tac >>
     simp[] >> decide_tac) >>
  qpat_assum `!n l hs curr cd. _ ==> block_env_ok _ _ _ /\ _`
    (qspecl_then [`n`, `l`, `hs`, `prev`, `pd`] mp_tac) >>
  simp[] >> strip_tac >>
  `l <= LENGTH (EL n bs).transactions /\ n <= j` by decide_tac >>
  drule_all run_blocks_to_tx_invariant >> strip_tac >>
  drule_all (Q.INST [`j` |-> `n`, `k` |-> `l`, `limit` |-> `j`, `a` |-> `prev`]
    run_blocks_to_tx_balance_bound) >> strip_tac >>
  `total_balance prev < 2 ** 256` by decide_tac >>
  mp_tac (Q.SPECL [`fin`, `policy`, `mods`, `exps`, `deploy_bc`, `runtime_bc`,
    `am`, `a`, `P`, `pd`, `chainId`, `hs`, `EL n bs`, `prev`,
    `EL l (EL n bs).transactions`, `rcpt`, `next`]
    run_transaction_guarded_preserves_account_mods) >>
  simp[] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Resume run_blocks_to_tx_guarded_preserves_account_mods[boundary]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  rename1 `run_blocks_to_tx _ _ _ _ _ _ (SUC n) 0 = SOME (new_h,next,new_d)` >>
  rename1 `run_blocks_to_tx _ _ _ _ _ _ n (LENGTH _) = SOME (old_h,prev,old_d)` >>
  Cases_on `i = SUC n /\ m = 0` >- gvs[] >>
  `n < LENGTH bs` by decide_tac >>
  `P (lookup_account a prev, empty_transient_storage a)` by
    (qpat_assum `_ ==> P (lookup_account a prev, _)` match_mp_tac >>
     simp[] >> Cases_on `i = n` >> fs[] >> decide_tac) >>
  drule_all (SIMP_RULE bool_ss [LESS_EQ_REFL]
    (Q.INST [`j` |-> `n`, `k` |-> `LENGTH (EL n bs).transactions`, `a` |-> `prev`]
      run_blocks_to_tx_invariant)) >> strip_tac >>
  mp_tac (Q.INST [`j` |-> `n`, `a` |-> `prev`, `a'` |-> `next`,
    `h` |-> `old_h`, `h'` |-> `new_h`, `d` |-> `old_d`, `d'` |-> `new_d`]
    run_blocks_to_tx_boundary_frame) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_assum `!addr. ~MEM addr _ ==> _`
    (qspec_then `a` (fn th => qpat_assum `~MEM a _` (strip_assume_tac o MATCH_MP th))) >>
  qpat_assum `!account account' ts. _ ==> P (account',ts)`
    (qspecl_then [`lookup_account a prev`, `lookup_account a next`,
      `empty_transient_storage a`] mp_tac) >> simp[]
QED

Finalise run_blocks_to_tx_guarded_preserves_account_mods
