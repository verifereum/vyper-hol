Theory e2eNonreentrantWitness
Ancestors
  e2eWitnessCompute e2eDefs e2eDeployDefs e2eCorrectness
  e2eDeployed e2eDeployEntry
  immutableSectionRel alist integer_word option vyperStorageFootprint
  compileVyper e2eProducers vfmRunCall callTrace
  vyperCalldata vyperInterpreter
  e2eGasSufficient e2eGasSufficientTop[qualified,ignore_grammar]
  frameGas e2eWitnessTrace immSectionDead vfmConstants
Libs
  finite_mapLib computeLib wordsLib intReduce cv_transLib

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [alistTheory.fmap_to_alist_FEMPTY, integer_wordTheory.i2w_pos])

(* This fixture uses ordinary function declarations for both getters.
   Both getters meet the call correctness and outer gas-sufficiency premises
   after the same optimized deployment. The ordinary getter also satisfies
   valid_vyper_call. The storage horizons cover every source gas filling.
   The call gas theorem's guards at arbitrary added frame gas need a
   separate proof. *)
local
  val tops = ``
    [FunctionDecl External Nonpayable F F "get" [] [] (BaseT (UintT 256))
       [Return (SOME (Literal (BaseT (UintT 256)) (IntL 42)))];
     FunctionDecl External Nonpayable T F "locked_get" [] [] (BaseT (UintT 256))
       [Return (SOME (Literal (BaseT (UintT 256)) (IntL 43)))]]``

  val () = computeLib.add_funs (map cv_eval [
    ``vyperABIEntries$abi_method_id FEMPTY "get" []``,
    ``vyperABIEntries$abi_method_id FEMPTY "locked_get" []``,
    ``function_selector "get" []``,
    ``function_selector "locked_get" []``])
  val normalize_bytes =
    PURE_ONCE_REWRITE_CONV [GSYM wordsTheory.n2w_mod] THENC
    DEPTH_CONV wordsLib.SIZES_CONV THENC numLib.REDUCE_CONV
  val compile = CONV_RULE (RAND_CONV normalize_bytes) (EVAL ``
    compile_vyper asm_opt_finalizer (o1_policy all_capabilities) ^tops``)
  val (deploy_bc, runtime_bc) =
    pairSyntax.dest_pair (optionSyntax.dest_some (rhs (concl compile)))
  val am_dep = ``initial_machine_state with
    layouts := [(2w, ([], [((NONE, "$.nonreentrant_key"),
                           context$global_nonreentrant_slot)]))]``
  val tx_dep = ``p23_deploy_tx with code := ^deploy_bc``
  val es_dep = ``
    <| contexts := [(p23_frame ^deploy_bc [] (Code 2w), p23_dep_rollback)];
       txParams := p23_tx_params; rollback := p23_dep_rollback;
       originalAccounts := empty_accounts; msdomain := Collect empty_domain |>``
  val dep_run = cv_eval ``run_call ^es_dep``
  fun run_post th =
    snd (pairSyntax.dest_pair (optionSyntax.dest_some (rhs (concl th))))
  val es_dep_post = run_post dep_run
  val load = EVAL ``load_contract (SOME []) gs ^am_dep ^tx_dep [(NONE,^tops)] []``
  val (am_dep_post, _) = pairSyntax.dest_pair (fst (sumSyntax.dest_inl (rhs (concl load))))
  val am_call = ``next_source_machine ^am_dep_post ^es_dep_post``
  val call_tx = ``\name data. p23_call_tx with
    <| function_name := name; calldata := data; code := ^runtime_bc |>``
  val get_data_eval = EVAL ``p23_get_calldata``
  val get_data = rhs (concl get_data_eval)
  val get_calldata_encodes = TRANS (SYM get_data_eval) p23_get_calldata_encodes
  val locked_data = rhs (concl (EVAL ``function_selector "locked_get" []``))
  val get_tx = rhs (concl (DEPTH_CONV BETA_CONV ``^call_tx "get" ^get_data``))
  val locked_tx =
    rhs (concl (DEPTH_CONV BETA_CONV ``^call_tx "locked_get" ^locked_data``))
  val call_world = ``process_deletions (^es_dep_post).rollback.toDelete
    (^es_dep_post).rollback.accounts``
  val call_accounts = ``update_account 2w
    (empty_account_state with code := ^runtime_bc)
    empty_accounts``
  val call_world_eval = EVAL call_world
  val call_rollback = ``p23_dep_rollback with accounts := ^call_accounts``
  val call_es = ``\data.
    <| contexts := [(p23_frame ^runtime_bc data
                      (Memory <| offset := 0; size := 0 |>), ^call_rollback)];
       txParams := p23_tx_params; rollback := ^call_rollback;
       originalAccounts := ^call_accounts; msdomain := Collect empty_domain |>``
  fun call_frame data =
    rhs (concl (BETA_CONV ``^call_es ^data``))
  val get_es = call_frame get_data
  val locked_es = call_frame locked_data
  val get_run = cv_eval ``run_call ^get_es``
  val locked_run = cv_eval ``run_call ^locked_es``
  val get_post = run_post get_run
  val locked_post = run_post locked_run
  fun quiet es =
    MATCH_MP frame_quiet_obs (EQT_ELIM (cv_eval
      ``frame_quiet_tr (LENGTH (^es).contexts) ^es (step ^es)``))
  val dep_trace = quiet es_dep
  val get_trace = quiet get_es
  val locked_trace = quiet locked_es
  val am_call_eval = EVAL am_call
  val dep_tx_eval = EVAL tx_dep
  val check_dep = EVAL ``check_contract T (^am_dep).layouts 2w [(NONE,^tops)]``
  val check_run = EVAL ``check_contract F (^am_dep).layouts 2w [(NONE,^tops)]``
  val ctor_encoding = EVAL ``constructor_args_encode ^tops ^tx_dep []``
  val dep_env = EVAL ``tx_block_fields_rel ^tx_dep p23_tx_params``

  val deploy_witnesses = [``p23_frame ^deploy_bc [] (Code 2w)``,
                          ``p23_dep_rollback``, ``[] : word8 list``]
  val account_simps = [
    vfmStateTheory.lookup_account_def, vfmStateTheory.empty_accounts_def,
    vfmStateTheory.empty_account_state_def, combinTheory.APPLY_UPDATE_THM]
  val frame_wf = [
    vfmExecutionPropTheory.wf_state_def, vfmExecutionPropTheory.wf_context_def,
    vfmExecutionPropTheory.all_accounts_def,
    vfmExecutionPropTheory.stack_room_ok_def, vfmExecutionPropTheory.gas_stack_ok_def,
    vfmExecutionPropTheory.outputTo_consistent_stack_def,
    vfmExecutionPropTheory.outputTo_consistent_ctx_def,
    vfmReturndataBoundTheory.returndata_bounded_def]
  val tx_wt = vyperTypeContractSoundnessTheory.call_tx_well_typed_def
  val machine_wt = [
    vyperTypeInitialStateTheory.machine_well_typed_def,
    vyperTypeInvariantsTheory.accounts_well_typed_def,
    vyperTypeInvariantsTheory.account_well_typed_def,
    vyperTypeInvariantsTheory.imms_well_typed_def]
  val empty_tx = vyperContextTheory.empty_call_txn_def
  val init_am = vyperInterpreterTheory.initial_machine_state_def

Triviality optimized_getters_deploy_typing:
  deploy_typing_ok ^tops ^am_dep ^tx_dep
Proof
  simp ([deploy_typing_ok_def, init_am, p23_deploy_tx_def, empty_tx,
         tx_wt, SIMP_RULE (srw_ss()) [init_am] check_dep] @ machine_wt @ account_simps)
QED

Triviality optimized_getters_deploy_state:
  deploy_state_rel ^tops ^deploy_bc ^am_dep ^tx_dep ^es_dep
Proof
  rewrite_tac[deploy_state_rel_def] >>
  MAP_EVERY exists_tac deploy_witnesses >>
  rewrite_tac[ctor_encoding, dep_env, dep_tx_eval] >>
  rpt conj_tac
  >~ [`wf_state _`]
  >- simp ([p23_frame_def, p23_dep_rollback_def,
            vfmExecutionPropTheory.wf_accounts_def,
            vfmExecutionPropTheory.wf_account_state_def] @ frame_wf @ account_simps) >>
  simp ([p23_frame_def, p23_dep_rollback_def,
         layouts_agree_def, init_am, vfmStateTheory.account_empty_def,
         value_transfer_ok_def, accounts_after_transfer_def,
         vfmExecutionPropTheory.all_accounts_def,
         vfmTotalBalanceTheory.balance_bounded_def, vfmTotalBalanceTheory.total_balance_def] @
        account_simps) >>
  simp [vfmTotalBalanceTheory.total_balance_def, pred_setTheory.SUM_IMAGE_ZERO,
        vyperInterpreterTheory.bind_arguments_def, listTheory.REV_DEF,
        tx_block_fields_rel_def, p23_tx_params_def,
        loweringStateRelDefsTheory.tx_env_ok_def] >>
  `SUM_IMAGE (\x : address. 0) UNIV = 0` by
    simp[pred_setTheory.SUM_IMAGE_ZERO] >>
  simp[]
QED

Triviality optimized_getters_source_typing:
  !name data. LENGTH data < 2 ** 256 ==>
    source_typing_ok ^tops ^am_call (^call_tx name data)
Proof
  rpt strip_tac >>
  `call_tx_well_typed (^call_tx name data)` by
    fs[p23_call_tx_def, empty_tx, tx_wt] >>
  `machine_well_typed ^am_call` by
    (rewrite_tac[am_call_eval] >>
     gvs machine_wt >>
     rpt gen_tac >> Cases_on `addr = 2w` >>
     simp (vfmExecutionTheory.process_deletions_def :: account_simps)) >>
  asm_rewrite_tac[source_typing_ok_def] >>
  rewrite_tac[am_call_eval, p23_call_tx_def, empty_tx] >>
  simp[SIMP_RULE (srw_ss()) [init_am, contextTheory.global_nonreentrant_slot_def] check_run] >>
  simp[global_cells_typed_def, account_immutables_def,
       vyperTypeContractTheory.constants_fold_module_def]
QED

Triviality optimized_getters_accounts:
  ^call_world = ^call_accounts
Proof
  PURE_REWRITE_TAC [call_world_eval] >>
  simp [FUN_EQ_THM, vfmStateTheory.update_account_def] >>
  qx_gen_tac `address` >> Cases_on `address = 2w` >>
  simp (account_simps @ [vfmStateTheory.account_state_component_equality,
                         vfmStateTheory.empty_storage_def, combinTheory.K_DEF,
                         FUN_EQ_THM])
QED

Triviality optimized_getters_balance:
  vfmTotalBalance$total_balance ^call_accounts = 0
Proof
  simp[vfmTotalBalanceTheory.total_balance_def, pred_setTheory.SUM_IMAGE_ZERO,
       vfmStateTheory.update_account_def] >>
  qx_gen_tac `address` >> Cases_on `address = 2w` >> simp account_simps
QED

Triviality optimized_getters_accounts_wf:
  vfmExecutionProp$wf_accounts ^call_accounts
Proof
  simp[vfmExecutionPropTheory.wf_accounts_def,
       vfmStateTheory.update_account_def] >>
  qx_gen_tac `address` >> Cases_on `address = 2w` >>
  simp (vfmExecutionPropTheory.wf_account_state_def :: account_simps)
QED

Triviality optimized_getters_call_state:
  !name data. LENGTH data < 2 ** 64 ==>
    call_state_rel ^tops ^runtime_bc ^am_call (^call_tx name data) (^call_es data)
Proof
  rpt strip_tac >>
  assume_tac optimized_getters_accounts_wf >>
  assume_tac optimized_getters_balance >>
  rewrite_tac[call_state_rel_def] >>
  MAP_EVERY exists_tac
    [``p23_frame ^runtime_bc data (Memory <|offset := 0; size := 0|>)``,
     call_rollback, ``[] : (context # rollback_state) list``] >>
  conj_tac >- simp[] >>
  conj_tac
  >- (rewrite_tac[evm_state_ok_def] >>
      conj_tac
      >- (rewrite_tac[vfmExecutionPropTheory.wf_state_def] >>
          rpt conj_tac
          >~ [`EVERY (wf_context o FST) _`]
          >- simp[p23_frame_def, vfmExecutionPropTheory.wf_context_def] >>
          simp ([p23_frame_def, p23_dep_rollback_def] @ frame_wf)) >>
      fs[vfmTotalBalanceTheory.balance_bounded_def, vfmExecutionPropTheory.all_accounts_def,
         vfmCalldataBoundTheory.calldata_bounded_def, p23_frame_def, p23_dep_rollback_def,
         vfmCalldataBoundTheory.memory_paid_def, vfmCalldataBoundTheory.frames_paid_def,
         vfmCalldataBoundTheory.outputs_fit_def, vfmReturndataBoundTheory.returndata_bounded_def]) >>
  conj_tac >- simp[] >>
  conj_tac >- simp[frame_fresh_def, p23_frame_def] >>
  conj_tac >- simp[p23_frame_def] >>
  conj_tac
  >- (rewrite_tac[frame_tx_rel_def] >>
      rpt conj_tac
      >~ [`_ = account_empty _`]
      >- simp ([p23_call_tx_def, empty_tx, vfmStateTheory.account_empty_def,
                vfmStateTheory.update_account_def] @
               account_simps) >>
      simp[p23_frame_def, p23_call_tx_def, empty_tx] >>
      simp[tx_block_fields_rel_def, p23_tx_params_def, loweringStateRelDefsTheory.tx_env_ok_def]) >>
  conj_tac
  >- (rewrite_tac[world_rel_def, next_source_machine_def, optimized_getters_accounts] >>
      conj_tac
      >- simp ([am_call_eval, p23_call_tx_def, empty_tx, LET_THM,
                value_transfer_ok_def] @ account_simps) >>
      conj_tac
      >- simp ([am_call_eval, p23_dep_rollback_def, p23_call_tx_def, empty_tx, LET_THM,
                accounts_after_transfer_def] @ account_simps) >>
      simp[am_call_eval, p23_dep_rollback_def, LET_THM]) >>
  simp ([next_source_machine_def, optimized_getters_accounts, am_call_eval,
         p23_frame_def, p23_call_tx_def, empty_tx, p23_dep_rollback_def, LET_THM,
         source_deployment_rel_def, layouts_agree_def, vfmStateTheory.update_account_def,
         immutableSectionRelTheory.installed_code_rel_def] @ account_simps) >>
  simp[immutableSectionRelTheory.immutables_section_rel_def,
       compileVyperTheory.compute_immutables_len_def, listTheory.APPEND_EQ_CONS] >>
  gvs (contextTheory.global_nonreentrant_slot_def ::
       vfmStateTheory.update_account_def :: account_simps)
QED

  fun instantiate_call name data th =
    let
      val instance = BETA_RULE (SPECL [name, data] th)
      val (bound, _) = dest_imp (concl instance)
    in
      MP instance (EQT_ELIM (EVAL bound))
    end
  val get_facts = map (instantiate_call ``"get"`` get_data)
    [optimized_getters_source_typing, optimized_getters_call_state]
  val locked_facts = map (instantiate_call ``"locked_get"`` locked_data)
    [optimized_getters_source_typing, optimized_getters_call_state]
  val get_lookup = EVAL
    ``vyperInterpreter$lookup_function NONE "get" External ^tops``

Triviality optimized_getter_valid:
  e2eDefs$valid_vyper_call ^tops ^get_tx
    (buffer_to_list (FST (HD (^get_es).contexts)).msgParams.data) (BaseT (UintT 256))
Proof
  simp[p23_frame_def, e2eDefsTheory.valid_vyper_call_def, p23_call_tx_def,
       empty_tx, get_lookup, vyperInterpreterTheory.bind_arguments_def,
       selectorDispatchTheory.calldata_encodes_def, get_calldata_encodes]
QED

  val get_horizon = ``([] : (bool # bytes32 # type_value) list, [] : num list)``
  val locked_horizon =
    ``([] : (bool # bytes32 # type_value) list, [context$global_nonreentrant_slot])``

  fun trace_bound es trace =
    prove (``LENGTH (call_trace ^es) < 2 ** 64``, simp[trace])

  fun call_storage_facts (horizon, tx, es, trace) =
    let
      val dispatch = EVAL ``calldata_dispatch ^tops (^tx).calldata``
      val storage = prove (``storage_ok ^horizon ^am_call ^tx``,
        simp[storage_ok_def, horizon_ok_def, regions_consistent_def, storage_locks_separated_def,
             storage_well_formed_on_def])
      val within = prove (``call_within ^horizon ^tops ^am_call ^tx ^es``,
        simp[call_within_def, dispatch, trace] >> gen_tac >> EVAL_TAC)
    in
      (trace_bound es trace, storage, within)
    end

  val (get_bound, get_storage, get_within) =
    call_storage_facts (get_horizon, get_tx, get_es, get_trace)
  val (locked_bound, locked_storage, locked_within) =
    call_storage_facts (locked_horizon, locked_tx, locked_es, locked_trace)
  val dep_bound = trace_bound es_dep dep_trace

  val accepted = prove (``asm_opt_finalizer IN accepted_finalizers``,
    simp[asmOptimizerTheory.accepted_finalizers_def])
  val compiler_args =
    [``asm_opt_finalizer``, ``o1_policy all_capabilities``, tops, deploy_bc, runtime_bc]
  val common_premises = [accepted, compile]
  val deploy_args = compiler_args @ [am_dep, tx_dep, es_dep]
  val deploy_premises =
    common_premises @ [optimized_getters_deploy_typing, optimized_getters_deploy_state]
  fun dep_horizon horizon = prove
    (``horizon_ok ^horizon``,
     simp[horizon_ok_def, regions_consistent_def, storage_locks_separated_def])
  val dep_evm_state = prove
    (``evm_state_ok ^es_dep``,
     irule (iffRL
              (MATCH_MP deploy_state_rel_evm_state_ok optimized_getters_deploy_state)) >>
     simp[p23_frame_def])
  val dep_h_storage = prove
    (``(lookup_account (^tx_dep).target (^am_dep).accounts).storage = empty_storage``,
     simp ([dep_tx_eval, tx_wt, init_am] @ account_simps))
  val dep_h_transient = prove
    (``(^am_dep).tStorage (^tx_dep).target = empty_storage``,
     simp ([dep_tx_eval, tx_wt, init_am] @ account_simps @
           [vfmContextTheory.empty_transient_storage_def]))
  val dep_load_trace_eval = EVAL
    ``SND (load_contract_trace (SOME []) gs ^am_dep ^tx_dep
        [(NONE, ^tops)] [])``
  val dep_load_trace = prove
    (``!gs. SND (load_contract_trace (SOME []) gs ^am_dep ^tx_dep
        [(NONE, ^tops)] []) = []``,
     gen_tac >> PURE_REWRITE_TAC [dep_load_trace_eval] >> REFL_TAC)
  fun dep_within horizon = prove
    (``deploy_within ^horizon ^tops ^am_dep ^tx_dep ^es_dep``,
     simp[deploy_within_def,
          dep_trace, dep_load_trace,
          storage_observations_ok_def, storage_trace_regions_def,
          storage_trace_locks_def, storage_roots_fit_def,
          storage_trace_backends_well_formed_def])
  val dep_entry = prove
    (``deploy_entry_rel ^tops ^deploy_bc ^am_dep ^tx_dep ^es_dep``,
     rewrite_tac[deploy_entry_rel_state] >>
     metis_tac[optimized_getters_deploy_state, dep_evm_state, dep_h_storage,
               dep_h_transient])

  val dep_not_starved = prove
    (``~frame_starved ^es_dep (INR NONE) ^es_dep_post``,
     simp[frame_starved_def, frameOutcomeTheory.frame_outcome_def])
  val dep_target = EVAL ``(^tx_dep).target``
  val dep_survives = EQT_ELIM ((REWRITE_CONV [dep_target] THENC EVAL)
    ``~MEM (^tx_dep).target (^es_dep_post).rollback.toDelete``)

  (* Each getter uses the handoff at its own storage horizon. *)
  fun deploy_handoff (horizon, tx) =
    let
      val dep_result = MATCH_MP
        (SPECL (deploy_args @ [horizon]) e2e_deploy_correctness_deployed)
        (LIST_CONJ (common_premises @ [optimized_getters_deploy_typing,
          dep_entry, dep_bound, dep_horizon horizon, dep_within horizon]))
      val call_target = EVAL ``(^tx).target``
    in
      prove
        (``deployed ^horizon ^tops ^runtime_bc ^am_call (^tx).target (^tx).target``,
         mp_tac dep_result >>
         (* Keep the evaluated records in the form used by the run and load facts. *)
         SIMP_TAC bool_ss [dep_run, dep_trace, dep_not_starved, dep_survives,
                           optionTheory.SOME_11, pairTheory.PAIR_EQ, listTheory.MAP] >>
         disch_then (mp_tac o REWRITE_RULE [gas_readings_rel_def]) >>
         (* Fill the observed slots with their values and use an empty tail. *)
         disch_then (qx_choosel_then [`slots`, `unused`]
           (qspecl_then [`MAP THE slots`, `[]`] mp_tac o CONJUNCT2)) >>
         impl_tac
         >- (simp[listTheory.LIST_REL_MAP2] >> irule listTheory.EVERY2_refl >>
             Cases >> simp[]) >>
         SIMP_TAC bool_ss [listTheory.APPEND_NIL] >>
         disch_then (qspecl_then [`^am_dep_post`, `[]`] mp_tac o CONJUNCT2) >>
         SIMP_TAC bool_ss [load, call_target, dep_target])
    end

  val deploy_gas = MATCH_MP
    (SPECL (deploy_args @ [locked_horizon])
       e2eGasSufficientTopTheory.e2e_deploy_gas_sufficient)
    (LIST_CONJ (common_premises @ [optimized_getters_deploy_typing,
                                   dep_entry, dep_horizon locked_horizon]))

  fun check_call (horizon, tx, es, run, entry_facts, bound, storage, within) =
    let
      val provider = ``(^tx).target``
      val args = compiler_args @ [am_call, tx, es, horizon, provider]
      (* Project the needed fields without evaluating the whole records. *)
      val tx_projection = REWRITE_CONV
        [p23_call_tx_def, vyperContextTheory.call_txn_accfupds, combinTheory.K_THM]
      val call_target = tx_projection provider
      val call_code = tx_projection ``(^tx).code``
      val installed_code = EQT_ELIM
        ((REWRITE_CONV [call_target, call_code, next_source_machine_def,
                        vyperInterpreterTheory.abstract_machine_accfupds,
                        combinTheory.K_THM, optimized_getters_accounts] THENC
          REWRITE_CONV [vfmStateTheory.lookup_account_def,
                        vfmStateTheory.update_account_def,
                        vfmStateTheory.account_state_accfupds,
                        combinTheory.APPLY_UPDATE_THM, combinTheory.K_THM])
         ``(lookup_account ^provider (^am_call).accounts).code = (^tx).code``)
      val call_entry_premises = CONJUNCTS (CONJUNCT2
        (MATCH_MP (iffLR call_premises_deployed)
          (LIST_CONJ (entry_facts @ [storage, installed_code]))))
      val handoff = deploy_handoff (horizon, tx)
      val premises = common_premises @ [handoff] @ call_entry_premises
      val call_result = MATCH_MP
        (SPECL args vyper_call_correct_deployed)
        (LIST_CONJ (premises @ [bound, within]))
      val post = run_post run
      (* Project out the guard fields before evaluating. The unused fields
         include the compiled code and the full account maps. *)
      val call_survives = EQT_ELIM ((REWRITE_CONV
        [call_target, vfmContextTheory.execution_state_accessors,
         vfmContextTheory.execution_state_accfupds,
         vfmContextTheory.rollback_state_accessors,
         vfmContextTheory.rollback_state_accfupds, combinTheory.K_THM] THENC EVAL)
        ``~MEM (^tx).target (^post).rollback.toDelete``)
      val call_depth = EQT_ELIM ((REWRITE_CONV
        [vfmContextTheory.execution_state_accessors,
         vfmContextTheory.execution_state_accfupds, combinTheory.K_THM,
         listTheory.LENGTH] THENC EVAL) ``~(2 <= LENGTH (^es).contexts)``)
      val call_entered = prove
        (``frame_entered_at ^am_call ^es``,
         SIMP_TAC bool_ss [frame_entered_at_def, call_depth])
      val _ = prove
        (``deployed ^horizon ^tops ^runtime_bc
             (next_source_machine ^am_call ^post) ^provider (^tx).target``,
         mp_tac call_result >>
         disch_then (qx_choosel_then [`r`, `es'`]
           (CONJUNCTS_THEN2
             (strip_assume_tac o PURE_REWRITE_RULE
               [run, optionTheory.SOME_11, pairTheory.PAIR_EQ] o SYM)
             (mp_tac o CONJUNCT2))) >>
         ASM_SIMP_TAC bool_ss
           [call_survives, call_entered, world_after_call_def,
            sumTheory.sum_case_def, optionTheory.option_case_def])
    in
      MATCH_MP
        (SPECL args vyper_call_gas_sufficient_deployed)
        (LIST_CONJ premises)
    end
  val get_gas = check_call
    (get_horizon, get_tx, get_es, get_run, get_facts, get_bound, get_storage, get_within)
  val locked_gas = check_call
    (locked_horizon, locked_tx, locked_es, locked_run, locked_facts,
     locked_bound, locked_storage, locked_within)

  val witnesses = [
    ``o1_policy all_capabilities``, tops, deploy_bc, runtime_bc, am_dep,
    tx_dep, es_dep, es_dep_post, am_dep_post, get_tx, get_es, get_post,
    locked_tx, locked_es, locked_post, get_horizon, locked_horizon]
  val call_facts = map EVAL [
    ``calldata_dispatch ^tops (^get_tx).calldata =
      SOME ((^get_tx).function_name, (^get_tx).args)``,
    ``calldata_dispatch ^tops (^locked_tx).calldata =
      SOME ((^locked_tx).function_name, (^locked_tx).args)``,
    ``vyperInterpreter$lookup_function NONE (^locked_tx).function_name External ^tops``,
    ``FST (call_external (SOME []) [] ^am_call ^get_tx) = INL (IntV 42)``,
    ``FST (call_external (SOME []) [] ^am_call ^locked_tx) = INL (IntV 43)``,
    ``(FST (HD (^get_post).contexts)).returnData = word_to_bytes (42w : bytes32) T``,
    ``(FST (HD (^locked_post).contexts)).returnData = word_to_bytes (43w : bytes32) T``]
  val deploy_guard = REWRITE_RULE [] (EVAL
    ``deploy_storage_ok ^tops ^am_dep ^tx_dep [] []``)
in

Theorem asm_opt_nonreentrant_deploy_and_call_premises_jointly_satisfiable:
  ?policy tops deploy_bc runtime_bc am_dep tx_dep es_dep es_dep'
     am_dep' tx_get es_get es_get' tx_locked es_locked es_locked' H_get H_locked.
    asm_opt_finalizer IN accepted_finalizers /\
    compile_vyper asm_opt_finalizer policy tops = SOME (deploy_bc,runtime_bc) /\
    deploy_typing_ok tops am_dep tx_dep /\
    deploy_state_rel tops deploy_bc am_dep tx_dep es_dep /\
    LENGTH (call_trace es_dep) < 2 ** 64 /\
    run_call es_dep = SOME (INR NONE,es_dep') /\
    call_trace es_dep = [] /\ gas_readings es_dep = [] /\
    deploy_storage_ok tops am_dep tx_dep [] [] /\
    load_contract (SOME []) [] am_dep tx_dep [(NONE,tops)] [] = INL (am_dep',[]) /\
    source_typing_ok tops (next_source_machine am_dep' es_dep') tx_get /\
    call_state_rel tops runtime_bc (next_source_machine am_dep' es_dep') tx_get es_get /\
    LENGTH (call_trace es_get) < 2 ** 64 /\
    storage_ok H_get (next_source_machine am_dep' es_dep') tx_get /\
    call_within H_get tops (next_source_machine am_dep' es_dep') tx_get es_get /\
    e2eDefs$valid_vyper_call tops tx_get
      (buffer_to_list (FST (HD es_get.contexts)).msgParams.data) (BaseT (UintT 256)) /\
    calldata_dispatch tops tx_get.calldata =
      SOME (tx_get.function_name,tx_get.args) /\
    call_trace es_get = [] /\ gas_readings es_get = [] /\
    run_call es_get = SOME (INR NONE,es_get') /\
    FST (call_external (SOME []) [] (next_source_machine am_dep' es_dep') tx_get) =
      INL (IntV 42) /\
    (FST (HD es_get'.contexts)).returnData = word_to_bytes (42w : bytes32) T /\
    source_typing_ok tops (next_source_machine am_dep' es_dep') tx_locked /\
    call_state_rel tops runtime_bc (next_source_machine am_dep' es_dep') tx_locked es_locked /\
    LENGTH (call_trace es_locked) < 2 ** 64 /\
    storage_ok H_locked (next_source_machine am_dep' es_dep') tx_locked /\
    call_within H_locked tops (next_source_machine am_dep' es_dep') tx_locked es_locked /\
    calldata_dispatch tops tx_locked.calldata =
      SOME (tx_locked.function_name,tx_locked.args) /\
    (?mut args dflts ret body.
      vyperInterpreter$lookup_function NONE tx_locked.function_name External tops =
        SOME (mut,T,args,dflts,ret,body)) /\
    call_trace es_locked = [] /\ gas_readings es_locked = [] /\
    run_call es_locked = SOME (INR NONE,es_locked') /\
    FST (call_external (SOME []) [] (next_source_machine am_dep' es_dep') tx_locked) =
      INL (IntV 43) /\
    (FST (HD es_locked'.contexts)).returnData = word_to_bytes (43w : bytes32) T
Proof
  MAP_EVERY exists_tac witnesses >>
  rewrite_tac (deploy_premises @ [dep_bound, deploy_guard,
         dep_run, dep_trace, load, get_trace, get_run, optimized_getter_valid,
         locked_trace, locked_run] @
        get_facts @ locked_facts @
        [get_bound, get_storage, get_within, locked_bound, locked_storage, locked_within] @
        call_facts) >>
  simp[]
QED

local
  fun code_has_no_calls code =
    let val parsed = cv_eval ``parse_code 0 FEMPTY ^code`` in
      EQT_ELIM ((REWRITE_CONV [parsed, rich_listTheory.COUNT_LIST_GENLIST] THENC EVAL) ``
        EVERY (\pc. ~MEM (FLOOKUP (parse_code 0 FEMPTY ^code) pc)
          [SOME Call; SOME StaticCall; SOME DelegateCall; SOME Create; SOME Create2])
          (COUNT_LIST (LENGTH ^code))``)
    end
  val runtime_has_no_calls = code_has_no_calls runtime_bc
  fun raised_trace es code well_formed no_calls =
    let
      val entry_code =
        prove (``(FST (HD (^es).contexts)).msgParams.code = ^code``, simp[p23_frame_def])
    in
      CONJUNCT2 (MATCH_MP (SPEC_ALL call_trace_empty_without_call_opcodes)
        (LIST_CONJ [well_formed, entry_code, no_calls]))
    end
  fun call_raised_trace es facts =
    let
      val well_formed = prove (``wf_state ^es``,
        mp_tac (List.nth (facts, 1)) >> simp[call_state_rel_def, evm_state_ok_def])
    in
      raised_trace es runtime_bc well_formed runtime_has_no_calls
    end
  val get_raised_trace = call_raised_trace get_es get_facts
  val locked_raised_trace = call_raised_trace locked_es locked_facts
  val dep_wf = CONJUNCT1 (REWRITE_RULE [evm_state_ok_def] dep_evm_state)
  val dep_raised_trace = raised_trace es_dep deploy_bc dep_wf (code_has_no_calls deploy_bc)
  val deploy_code_fits = EQT_ELIM ((REWRITE_CONV [imm_len_def] THENC EVAL) ``
    ~(max_code_size < LENGTH ^runtime_bc + imm_len ^tops)``)

  val dispatch_facts = map EVAL [
    ``calldata_dispatch ^tops (^get_tx).calldata``,
    ``calldata_dispatch ^tops (^locked_tx).calldata``,
    ``vyperInterpreter$lookup_function NONE "locked_get" External ^tops``]
  fun selected_source_facts (tx, name) =
    let
      val selected = ``^tx with <| function_name := ^name; args := [] |>``
    in
      map (SIMP_RULE (srw_ss()) [] o EVAL) [
        ``call_storage_ok ^am_call ^selected [] gs``,
        ``FST (call_external (SOME []) obs ^am_call ^selected)``]
    end
  val gas_source_facts =
    selected_source_facts (get_tx, ``"get"``) @
    selected_source_facts (locked_tx, ``"locked_get"``)

  fun call_added_gas_guards (horizon, tx, es, within, trace, raised_trace) =
    prove (``!g'.
      call_within ^horizon ^tops ^am_call ^tx (add_frame_gas g' ^es) /\
      (!f vals.
        calldata_dispatch ^tops (^tx).calldata = SOME (f, vals) ==>
        (!obs. ~gas_source_exempt ^tops
          (^tx with <| function_name := f; args := vals |>)
          (call_external (SOME (MAP SND (call_trace (add_frame_gas g' ^es))))
            obs ^am_call (^tx with <| function_name := f; args := vals |>))) /\
        LENGTH (call_trace (add_frame_gas g' ^es)) < 2 ** 64)``,
      gen_tac >> conj_tac
      >- (mp_tac within >> simp[call_within_def, trace, raised_trace]) >>
      simp (dispatch_facts @ gas_source_facts @
            [raised_trace, gas_source_exempt_def, source_exempt_def]))

  fun call_no_out_of_gas es headline guards =
    prove (``?g. !g'. g <= g' ==> ~frame_raises (add_frame_gas g' ^es) OutOfGas``,
      mp_tac headline >>
      disch_then (qx_choose_then `g` assume_tac) >>
      qexists_tac `g` >> gen_tac >> strip_tac >>
      first_x_assum (drule_then strip_assume_tac) >>
      first_x_assum (fn conditional => ACCEPT_TAC
        (MATCH_MP conditional (Q.SPEC `g'` guards))))
in

(* Both selected calls meet the per-run storage and exemption checks. *)
Theorem asm_opt_nonreentrant_call_gas_sufficiency_nonvacuity:
  ?policy tops deploy_bc runtime_bc am tx_get es_get tx_locked es_locked.
    asm_opt_finalizer IN accepted_finalizers /\
    compile_vyper asm_opt_finalizer policy tops = SOME (deploy_bc,runtime_bc) /\
    source_typing_ok tops am tx_get /\ call_state_rel tops runtime_bc am tx_get es_get /\
    source_typing_ok tops am tx_locked /\ call_state_rel tops runtime_bc am tx_locked es_locked /\
    calldata_dispatch tops tx_get.calldata = SOME ("get",[]) /\
    calldata_dispatch tops tx_locked.calldata = SOME ("locked_get",[]) /\
    (?mut args dflts ret body.
      vyperInterpreter$lookup_function NONE "locked_get" External tops =
        SOME (mut,T,args,dflts,ret,body)) /\
    !tx es g' f vals.
      ((tx,es) = (tx_get,es_get) \/ (tx,es) = (tx_locked,es_locked)) /\
      calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
      (!gs. call_storage_ok am
         (tx with <| function_name := f; args := vals |>)
         (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
      (!obs. ~gas_source_exempt tops
         (tx with <| function_name := f; args := vals |>)
         (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
            obs am (tx with <| function_name := f; args := vals |>))) /\
      LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64
Proof
  MAP_EVERY exists_tac
    [``o1_policy all_capabilities``, tops, deploy_bc, runtime_bc, am_call,
     get_tx, get_es, locked_tx, locked_es] >>
  rewrite_tac (common_premises @ get_facts @ locked_facts @ dispatch_facts) >>
  simp[] >>
  rpt gen_tac >> strip_tac >>
  gvs (dispatch_facts @ gas_source_facts @
       [get_raised_trace, locked_raised_trace, gas_source_exempt_def, source_exempt_def])
QED

Theorem asm_opt_get_call_added_gas_guards =
  call_added_gas_guards (get_horizon, get_tx, get_es, get_within, get_trace, get_raised_trace)

Theorem asm_opt_locked_get_call_added_gas_guards =
  call_added_gas_guards
    (locked_horizon, locked_tx, locked_es, locked_within, locked_trace, locked_raised_trace)

Theorem asm_opt_getters_deploy_added_gas_guards:
  !g'.
    deploy_within ^locked_horizon ^tops ^am_dep ^tx_dep (add_frame_gas g' ^es_dep) /\
    (!obs. ~deploy_gas_source_exempt ^tops
      (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' ^es_dep))))
        obs ^am_dep ^tx_dep [(NONE, ^tops)] [])) /\
    LENGTH (call_trace (add_frame_gas g' ^es_dep)) < 2 ** 64
Proof
  gen_tac >> conj_tac
  >- (mp_tac (dep_within locked_horizon) >>
      simp[deploy_within_def, dep_trace, dep_raised_trace]) >>
  simp[dep_raised_trace, load, deploy_gas_source_exempt_def,
       ctorDeployDefsTheory.deploy_source_exempt_def]
QED

Theorem asm_opt_get_call_no_out_of_gas =
  call_no_out_of_gas get_es get_gas asm_opt_get_call_added_gas_guards

Theorem asm_opt_locked_get_call_no_out_of_gas =
  call_no_out_of_gas locked_es locked_gas asm_opt_locked_get_call_added_gas_guards

Theorem asm_opt_getters_deploy_no_out_of_gas:
  ?g. !g'. g <= g' ==>
    ?r es'. run_call (add_frame_gas g' ^es_dep) = SOME (r, es') /\
      r <> INR (SOME OutOfGas)
Proof
  mp_tac deploy_gas >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> gen_tac >> strip_tac >>
  first_x_assum (drule_then
    (qx_choosel_then [`r`, `es'`] strip_assume_tac)) >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >>
  qspec_then `g'` strip_assume_tac asm_opt_getters_deploy_added_gas_guards >>
  metis_tac[deploy_code_fits]
QED

end
end
