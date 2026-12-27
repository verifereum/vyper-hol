(* Deploy a Vyper program by a transaction in one block of a chain run by
   verifereum's run_blocks, call it by a transaction in a later position:
   the call behaves as the source says. A corollary of
   vyper_deploy_then_call_mods: the blocks between the two transactions
   give a history. *)
Theory e2eDeployThenCallBlocks
Ancestors
  arithmetic list pair finite_set
  e2eDefs[qualified,ignore_grammar]
  e2eModsDeployed e2eModsDefs e2eDeployThenCall
  e2eTransactionHistory e2eTransactionDeployed compileUnit callTrace frameOutcome
  e2eBlockHistory vfmBlockRun vfmBlockFrame
  vfmState vfmContext vfmConstants vfmExecution vfmExecutionProp
  vfmTotalBalance vfmSystemContracts vyperInterpreter

fun assume_conjuncts th = map_every assume_tac (CONJUNCTS th);

(* Every transaction after transaction m of block i, up to and including
   transaction k of block j, keeps its calls into a within H. *)
Definition blocks_within_def:
  blocks_within H mods exps am a dom chainId ph parent accs bs i m j k <=>
    !j' k' h accs' d acc s p.
      (i < j' \/ i = j' /\ m < k') /\ (j' < j \/ j' = j /\ k' <= k) /\
      j' < LENGTH bs /\ k' < LENGTH (EL j' bs).transactions /\
      run_blocks_to_tx dom chainId ph parent accs bs j' k' = SOME (h, accs', d) /\
      run_create d F chainId h (EL j' bs) accs' (EL k' (EL j' bs).transactions) =
        SOME (INR (acc, s, p)) ==>
      calls_within H mods exps am a s
End

Theorem vyper_deploy_then_call_blocks_mods:
  !fin policy mods exps deploy_bc runtime_bc H lay args args_bytes
   dom chainId ph parent accs bs i m h1 accs0 d1 dtx acc0 s0 dr accs1 a.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    horizon_ok H /\
    wf_accounts accs /\ total_balance accs + blocks_withdrawn (TAKE i bs) < 2 ** 256 /\
    system_code_ok accs /\
    (?d. dom = Collect d) /\
    i < LENGTH bs /\ m < LENGTH (EL i bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h1, accs0, d1) /\
    block_env_ok chainId h1 (EL i bs) /\
    dtx = EL m (EL i bs).transactions /\
    dtx.to = NONE /\ dtx.data = deploy_bc ++ args_bytes /\
    a = callee_from_tx_to dtx.from dtx.nonce NONE /\
    ~fIN a precompile_addresses /\
    run_create d1 F chainId h1 (EL i bs) accs0 dtx = SOME (INR (acc0, s0, NONE)) /\
    deploy_ok H mods exps lay args args_bytes s0 /\
    run_transaction d1 F chainId h1 (EL i bs) accs0 dtx = SOME (dr, accs1) /\
    dr.result = NONE /\ (lookup_account a accs1).code <> []
    ==>
    ?gs am rqs.
      load_contract (SOME (MAP SND (call_trace s0))) gs
        (deploy_world lay s0) (deploy_txn args s0) mods exps = INL (am, rqs) /\
      deployed_mods H mods exps runtime_bc (source_world am accs1) a a /\
      !j k h2 accs2 d2 ctx acc s p.
        (i < j \/ i = j /\ m < k) /\
        j < LENGTH bs /\ k < LENGTH (EL j bs).transactions /\
        run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h2, accs2, d2) /\
        total_balance accs + blocks_withdrawn (TAKE j bs) < 2 ** 256 /\
        (!j'. i < j' /\ j' <= j /\ (EL j' bs).transactions <> [] ==>
              block_env_ok chainId (REVERSE (MAP (λb. b.hash) (TAKE j' bs)) ++ ph)
                (EL j' bs)) /\
        ctx = EL k (EL j bs).transactions /\ ctx.to = SOME a /\
        blocks_within H mods exps am a dom chainId ph parent accs bs i m j k /\
        run_create d2 F chainId h2 (EL j bs) accs2 ctx = SOME (INR (acc, s, p))
        ==>
        p = NONE /\
        ?exc s'.
          run_call s = SOME (INR exc, s') /\
          run_transaction d2 F chainId h2 (EL j bs) accs2 ctx =
            SOME (post_transaction_accounting (EL j bs) ctx exc acc s') /\
          (frame_starved s (INR exc) s' \/
           calldata_result_rel_mods H mods exps (entry_world am s) (entry_txn s)
             s (INR exc) s')
Proof
  rpt gen_tac >> disch_then assume_conjuncts >>
  `m <= LENGTH (EL i bs).transactions` by decide_tac >>
  mp_tac (Q.INST [`j` |-> `i`, `k` |-> `m`, `h` |-> `h1`,
    `a` |-> `accs0`, `d` |-> `d1`] run_blocks_to_tx_invariant) >>
  impl_tac >- simp[] >> disch_then assume_conjuncts >>
  `total_balance accs0 < 2 ** 256` by
    (mp_tac (Q.INST [`j` |-> `i`, `k` |-> `m`, `h` |-> `h1`,
       `a` |-> `accs0`, `d` |-> `d1`, `limit` |-> `i`]
       run_blocks_to_tx_balance_bound) >> simp[]) >>
  qspecl_then [`fin`, `policy`, `mods`, `exps`, `deploy_bc`, `runtime_bc`,
               `H`, `lay`, `args`, `args_bytes`, `d1`, `chainId`, `h1`,
               `EL i bs`, `accs0`, `dtx`, `acc0`, `s0`, `dr`, `accs1`, `a`]
    mp_tac vyper_deploy_then_call_mods >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `gs` (qx_choose_then `am`
    (qx_choose_then `rqs` strip_assume_tac))) >>
  qexistsl_tac [`gs`, `am`, `rqs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then assume_conjuncts >>
  qpat_x_assum `blocks_within _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o REWRITE_RULE [blocks_within_def]) >>
  mp_tac run_blocks_to_tx_history >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_conjuncts >>
  `tx_ok H mods exps am a d2 chainId h2 (EL j bs) accs2 ctx` by
    (qpat_assum `ctx = EL k (EL j bs).transactions`
       (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `!accs2 dom' chainId' ph' blk' ctx acc s p. _ ==> _`
    (qspecl_then [`accs2`, `d2`, `chainId`, `h2`, `EL j bs`, `ctx`,
                  `acc`, `s`, `p`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

(* The same, read off a successful run_blocks: the call's receipt in its
   result is the settled run of the call. *)
Theorem vyper_deploy_then_call_blocks_receipt_mods:
  !fin policy mods exps deploy_bc runtime_bc H lay args args_bytes
   dom chainId ph parent accs bs rss hs p' accs' dom'
   i m h1 accs0 d1 dtx acc0 s0 dr accs1 a.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    horizon_ok H /\
    wf_accounts accs /\ total_balance accs + blocks_withdrawn (TAKE i bs) < 2 ** 256 /\
    system_code_ok accs /\
    (?d. dom = Collect d) /\
    run_blocks dom chainId ph parent accs bs = SOME (rss, hs, p', accs', dom') /\
    i < LENGTH bs /\ m < LENGTH (EL i bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h1, accs0, d1) /\
    block_env_ok chainId h1 (EL i bs) /\
    dtx = EL m (EL i bs).transactions /\
    dtx.to = NONE /\ dtx.data = deploy_bc ++ args_bytes /\
    a = callee_from_tx_to dtx.from dtx.nonce NONE /\
    ~fIN a precompile_addresses /\
    run_create d1 F chainId h1 (EL i bs) accs0 dtx = SOME (INR (acc0, s0, NONE)) /\
    deploy_ok H mods exps lay args args_bytes s0 /\
    run_transaction d1 F chainId h1 (EL i bs) accs0 dtx = SOME (dr, accs1) /\
    dr.result = NONE /\ (lookup_account a accs1).code <> []
    ==>
    ?gs am rqs.
      load_contract (SOME (MAP SND (call_trace s0))) gs
        (deploy_world lay s0) (deploy_txn args s0) mods exps = INL (am, rqs) /\
      deployed_mods H mods exps runtime_bc (source_world am accs1) a a /\
      !j k h2 accs2 d2 ctx acc s p.
        (i < j \/ i = j /\ m < k) /\
        j < LENGTH bs /\ k < LENGTH (EL j bs).transactions /\
        run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h2, accs2, d2) /\
        total_balance accs + blocks_withdrawn (TAKE j bs) < 2 ** 256 /\
        (!j'. i < j' /\ j' <= j /\ (EL j' bs).transactions <> [] ==>
              block_env_ok chainId (REVERSE (MAP (λb. b.hash) (TAKE j' bs)) ++ ph)
                (EL j' bs)) /\
        ctx = EL k (EL j bs).transactions /\ ctx.to = SOME a /\
        blocks_within H mods exps am a dom chainId ph parent accs bs i m j k /\
        run_create d2 F chainId h2 (EL j bs) accs2 ctx = SOME (INR (acc, s, p))
        ==>
        p = NONE /\
        ?exc s'.
          run_call s = SOME (INR exc, s') /\
          EL k (EL j rss) =
            FST (post_transaction_accounting (EL j bs) ctx exc acc s') /\
          (frame_starved s (INR exc) s' \/
           calldata_result_rel_mods H mods exps (entry_world am s) (entry_txn s)
             s (INR exc) s')
Proof
  rpt gen_tac >> disch_then assume_conjuncts >>
  qspecl_then [`fin`, `policy`, `mods`, `exps`, `deploy_bc`, `runtime_bc`,
               `H`, `lay`, `args`, `args_bytes`, `dom`, `chainId`, `ph`,
               `parent`, `accs`, `bs`, `i`, `m`, `h1`, `accs0`, `d1`,
               `dtx`, `acc0`, `s0`, `dr`, `accs1`, `a`]
    mp_tac vyper_deploy_then_call_blocks_mods >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `gs` (qx_choose_then `am`
    (qx_choose_then `rqs` strip_assume_tac))) >>
  qexistsl_tac [`gs`, `am`, `rqs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> disch_then assume_conjuncts >>
  qpat_x_assum `!j k h2 accs2 d2 ctx acc s p. _ ==> _`
    (qspecl_then [`j`, `k`, `h2`, `accs2`, `d2`, `ctx`, `acc`, `s`, `p`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `exc` (qx_choose_then `s'` assume_conjuncts))) >>
  mp_tac (Q.INST [`p` |-> `p'`] run_blocks_to_tx_receipt) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`exc`, `s'`] >>
  Cases_on `post_transaction_accounting (EL j bs) ctx exc acc s'` >> gvs[]
QED

(* The one-module instance. *)
Theorem vyper_deploy_then_call_blocks:
  !fin policy tops deploy_bc runtime_bc H lay args args_bytes
   dom chainId ph parent accs bs i m h1 accs0 d1 dtx acc0 s0 dr accs1 a.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    horizon_ok H /\
    wf_accounts accs /\ total_balance accs + blocks_withdrawn (TAKE i bs) < 2 ** 256 /\
    system_code_ok accs /\
    (?d. dom = Collect d) /\
    i < LENGTH bs /\ m < LENGTH (EL i bs).transactions /\
    run_blocks_to_tx dom chainId ph parent accs bs i m = SOME (h1, accs0, d1) /\
    block_env_ok chainId h1 (EL i bs) /\
    dtx = EL m (EL i bs).transactions /\
    dtx.to = NONE /\ dtx.data = deploy_bc ++ args_bytes /\
    a = callee_from_tx_to dtx.from dtx.nonce NONE /\
    ~fIN a precompile_addresses /\
    run_create d1 F chainId h1 (EL i bs) accs0 dtx = SOME (INR (acc0, s0, NONE)) /\
    deploy_ok H [(NONE, tops)] [] lay args args_bytes s0 /\
    run_transaction d1 F chainId h1 (EL i bs) accs0 dtx = SOME (dr, accs1) /\
    dr.result = NONE /\ (lookup_account a accs1).code <> []
    ==>
    ?gs am rqs.
      load_contract (SOME (MAP SND (call_trace s0))) gs
        (deploy_world lay s0) (deploy_txn args s0) [(NONE, tops)] [] =
        INL (am, rqs) /\
      deployed H tops runtime_bc (source_world am accs1) a a /\
      !j k h2 accs2 d2 ctx acc s p.
        (i < j \/ i = j /\ m < k) /\
        j < LENGTH bs /\ k < LENGTH (EL j bs).transactions /\
        run_blocks_to_tx dom chainId ph parent accs bs j k = SOME (h2, accs2, d2) /\
        total_balance accs + blocks_withdrawn (TAKE j bs) < 2 ** 256 /\
        (!j'. i < j' /\ j' <= j /\ (EL j' bs).transactions <> [] ==>
              block_env_ok chainId (REVERSE (MAP (λb. b.hash) (TAKE j' bs)) ++ ph)
                (EL j' bs)) /\
        ctx = EL k (EL j bs).transactions /\ ctx.to = SOME a /\
        blocks_within H [(NONE, tops)] [] am a dom chainId ph parent accs bs
          i m j k /\
        run_create d2 F chainId h2 (EL j bs) accs2 ctx = SOME (INR (acc, s, p))
        ==>
        p = NONE /\
        ?exc s'.
          run_call s = SOME (INR exc, s') /\
          run_transaction d2 F chainId h2 (EL j bs) accs2 ctx =
            SOME (post_transaction_accounting (EL j bs) ctx exc acc s') /\
          (frame_starved s (INR exc) s' \/
           calldata_result_rel H tops (entry_world am s) (entry_txn s)
             s (INR exc) s')
Proof
  rpt gen_tac >>
  qspecl_then [`fin`, `policy`, `[(NONE, tops)]`, `[]`, `deploy_bc`,
               `runtime_bc`, `H`, `lay`, `args`, `args_bytes`, `dom`, `chainId`,
               `ph`, `parent`, `accs`, `bs`, `i`, `m`, `h1`, `accs0`, `d1`,
               `dtx`, `acc0`, `s0`, `dr`, `accs1`, `a`]
    mp_tac vyper_deploy_then_call_blocks_mods >>
  REWRITE_TAC[compile_vyper_mods_singleton, deployed_mods_singleton,
              calldata_result_rel_mods_singleton]
QED
