(* Deploy a Vyper program by one transaction, call it by a later one, with
   any transactions and other world changes in between: the call behaves as
   the source says. Stated over verifereum's run_create and run_transaction. *)
Theory e2eDeployThenCall
Ancestors
  arithmetic list pair finite_set
  e2eDefs[qualified,ignore_grammar] e2eLifecycle
  e2eDeployed e2eModsDeployed e2eModsDefs e2eDeployHandoff
  e2eTransactionBoundary e2eTransactionHistory e2eTransactionEntry
  e2eTransactionDeployed compileUnit asmOptimizer callTrace frameOutcome
  vfmState vfmContext vfmExecution vfmExecutionProp vfmRunCall vfmTotalBalance
  vfmProg[qualified,ignore_grammar] vfmBlockRun vfmTransactionFrame[ignore_grammar]
  vyperInterpreter

Triviality post_transaction_accounting_result:
  post_transaction_accounting blk tx exc acc s = (r, accs) ==>
  r.result = exc
Proof
  simp[post_transaction_accounting_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[]
QED

Theorem vyper_deploy_then_call_mods:
  !fin policy mods exps deploy_bc runtime_bc H lay args args_bytes
   dom chainId ph blk accs dtx acc0 s0 dr accs1 a.
    fin IN accepted_finalizers /\
    compile_vyper_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    horizon_ok H /\
    wf_accounts accs /\ total_balance accs < 2 ** 256 /\
    (?d. dom = Collect d) /\ block_env_ok chainId ph blk /\
    dtx.to = NONE /\ dtx.data = deploy_bc ++ args_bytes /\
    a = callee_from_tx_to dtx.from dtx.nonce NONE /\
    ~fIN a precompile_addresses /\
    run_create dom F chainId ph blk accs dtx = SOME (INR (acc0, s0, NONE)) /\
    deploy_ok H mods exps lay args args_bytes s0 /\
    run_transaction dom F chainId ph blk accs dtx = SOME (dr, accs1) /\
    dr.result = NONE /\ (lookup_account a accs1).code <> []
    ==>
    ?gs am rqs.
      load_contract (SOME (MAP SND (call_trace s0))) gs
        (deploy_world lay s0) (deploy_txn args s0) mods exps = INL (am, rqs) /\
      deployed_mods H mods exps runtime_bc (source_world am accs1) a a /\
      !accs2 dom' chainId' ph' blk' ctx acc s p.
        history H mods exps am a accs1 accs2 /\
        ctx.to = SOME a /\
        tx_ok H mods exps am a dom' chainId' ph' blk' accs2 ctx /\
        run_create dom' F chainId' ph' blk' accs2 ctx = SOME (INR (acc, s, p))
        ==>
        p = NONE /\
        ?exc s'.
          run_call s = SOME (INR exc, s') /\
          run_transaction dom' F chainId' ph' blk' accs2 ctx =
            SOME (post_transaction_accounting blk' ctx exc acc s') /\
          (frame_starved s (INR exc) s' \/
           calldata_result_rel_mods H mods exps (entry_world am s) (entry_txn s)
             s (INR exc) s')
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`acc` |-> `acc0`, `s` |-> `s0`]
    run_create_deploy_premises_mods) >>
  impl_tac >- simp[] >> strip_tac >>
  drule run_create_gas_budget >> strip_tac >>
  `run_call s0 = run s0` by simp[run_call_eq_run_single_context] >>
  `?exc after. run_call s0 = SOME (INR exc, after) /\
    post_transaction_accounting blk dtx exc acc0 after = (dr, accs1)` by
    (gvs[run_transaction_def, AllCaseEqs()] >> metis_tac[]) >>
  `exc = NONE` by (drule post_transaction_accounting_result >> simp[]) >>
  qpat_x_assum `exc = NONE` SUBST_ALL_TAC >>
  drule post_transaction_accounting_lookup >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  `~MEM a after.rollback.toDelete` by
    (strip_tac >> fs[empty_account_state_def]) >>
  `(deploy_txn args s0).target = a` by simp[] >>
  `~MEM (deploy_txn args s0).target after.rollback.toDelete` by metis_tac[] >>
  drule_all e2e_deploy_handoff_mods >> strip_tac >>
  `wf_accounts accs1` by (drule_all run_transaction_wf_accounts >> simp[]) >>
  `total_balance accs1 < 2 ** 256` by
    (drule run_transaction_total_balance >> strip_tac >> decide_tac) >>
  `source_world (next_source_machine am' after) accs1 = source_world am' accs1` by
    simp[source_world_def, e2eDefsTheory.next_source_machine_def] >>
  `deployed_mods H mods exps runtime_bc (source_world am' accs1) a a` by
    (qpat_assum `source_world (next_source_machine _ _) _ = _`
       (fn eq => PURE_ONCE_REWRITE_TAC [GSYM eq]) >>
     irule deployed_mods_source_world >>
     gvs[vfmExecutionPropTheory.lookup_account_process_deletions_other]) >>
  qexistsl_tac [`gs`, `am'`, `rqs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`accs` |-> `accs1`, `accs'` |-> `accs2`, `am` |-> `am'`]
    history_deployed_mods) >>
  impl_tac >- gvs[] >> strip_tac >>
  drule_all run_create_call_correct_deployed_mods >> simp[]
QED

(* The one-module instance. *)
Theorem vyper_deploy_then_call:
  !fin policy tops deploy_bc runtime_bc H lay args args_bytes
   dom chainId ph blk accs dtx acc0 s0 dr accs1 a.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    horizon_ok H /\
    wf_accounts accs /\ total_balance accs < 2 ** 256 /\
    (?d. dom = Collect d) /\ block_env_ok chainId ph blk /\
    dtx.to = NONE /\ dtx.data = deploy_bc ++ args_bytes /\
    a = callee_from_tx_to dtx.from dtx.nonce NONE /\
    ~fIN a precompile_addresses /\
    run_create dom F chainId ph blk accs dtx = SOME (INR (acc0, s0, NONE)) /\
    deploy_ok H [(NONE, tops)] [] lay args args_bytes s0 /\
    run_transaction dom F chainId ph blk accs dtx = SOME (dr, accs1) /\
    dr.result = NONE /\ (lookup_account a accs1).code <> []
    ==>
    ?gs am rqs.
      load_contract (SOME (MAP SND (call_trace s0))) gs
        (deploy_world lay s0) (deploy_txn args s0) [(NONE, tops)] [] =
        INL (am, rqs) /\
      deployed H tops runtime_bc (source_world am accs1) a a /\
      !accs2 dom' chainId' ph' blk' ctx acc s p.
        history H [(NONE, tops)] [] am a accs1 accs2 /\
        ctx.to = SOME a /\
        tx_ok H [(NONE, tops)] [] am a dom' chainId' ph' blk' accs2 ctx /\
        run_create dom' F chainId' ph' blk' accs2 ctx = SOME (INR (acc, s, p))
        ==>
        p = NONE /\
        ?exc s'.
          run_call s = SOME (INR exc, s') /\
          run_transaction dom' F chainId' ph' blk' accs2 ctx =
            SOME (post_transaction_accounting blk' ctx exc acc s') /\
          (frame_starved s (INR exc) s' \/
           calldata_result_rel H tops (entry_world am s) (entry_txn s)
             s (INR exc) s')
Proof
  rpt gen_tac >>
  qspecl_then [`fin`, `policy`, `[(NONE, tops)]`, `[]`, `deploy_bc`,
               `runtime_bc`, `H`, `lay`, `args`, `args_bytes`,
               `dom`, `chainId`, `ph`, `blk`, `accs`, `dtx`,
               `acc0`, `s0`, `dr`, `accs1`, `a`]
    mp_tac vyper_deploy_then_call_mods >>
  simp[compile_vyper_mods_singleton, deployed_mods_singleton,
       calldata_result_rel_mods_singleton]
QED
