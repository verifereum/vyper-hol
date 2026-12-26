(* Closed deploy-and-call premise witness, with concrete typing, finite-storage,
   entry-state and result facts for the canonical p23 fixture. *)
Theory e2eWitness
Ancestors
  e2eWitnessCompute e2eDefs e2eDeployDefs
  e2eDeployed e2eDeployEntry e2eDeployHandoff e2eComposition
  immutableSectionRel alist integer_word option vyperStorageFootprint
  compileVyper e2eProducers e2eCorrectness callTrace frameOutcome
  vyperCalldata vyperInterpreter vfmCalldataBound vfmReturndataBound
  vfmExecutionProp vfmTotalBalance vfmProg vfmBuffer
  vfmExecution vfmContext vfmState vfmConstants
Libs
  finite_mapLib computeLib wordsLib cv_transLib

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [alistTheory.fmap_to_alist_FEMPTY, integer_wordTheory.i2w_pos])

(* The shared and frame-specific premises of the deploy and call tops. *)
Definition vyper_deploy_and_call_premises_def:
  vyper_deploy_and_call_premises fin policy tops deploy_bc runtime_bc
      am_dep tx_dep es_dep am_call tx_call es_call H <=>
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am_dep tx_dep /\
    deploy_state_rel tops deploy_bc am_dep tx_dep es_dep /\
    LENGTH (call_trace es_dep) < 2 ** 64 /\
    source_typing_ok tops am_call tx_call /\
    call_state_rel tops runtime_bc am_call tx_call es_call /\
    LENGTH (call_trace es_call) < 2 ** 64 /\
    storage_ok H am_call tx_call /\
    call_within H tops am_call tx_call es_call
End

val p23_check_dep = EVAL ``check_contract T [] 2w [(NONE, p23_tops)]``;
val p23_check_run = EVAL ``check_contract F [] 2w [(NONE, p23_tops)]``;
val p23_deploy_code_length_eval = EVAL ``LENGTH p23_deploy_bc``;
val p23_runtime_length_eval = EVAL ``LENGTH p23_runtime_bc``;
val p23_initial_imms = EVAL
  ``initial_immutables (type_env_all_modules [(NONE,p23_tops)]) [(NONE,p23_tops)]``;

val p23_constants_eval = EVAL
  ``evaluate_all_constants
      (deploy_evaluation_context p23_tops initial_machine_state p23_deploy_tx)
      (initial_machine_state with
        <| immutables := [(2w, THE (initial_immutables
             (type_env_all_modules [(NONE,p23_tops)]) [(NONE,p23_tops)]))];
           exports := [(2w,[])] |>) 2w [(NONE,p23_tops)]``;
val p23_constants_eval_expanded = SIMP_RULE (srw_ss())
  [vyperInterpreterTheory.initial_machine_state_def, p23_deploy_tx_def,
   vyperContextTheory.empty_call_txn_def, p23_initial_imms] p23_constants_eval;

Theorem p23_deploy_typing:
  deploy_typing_ok p23_tops initial_machine_state p23_deploy_tx
Proof
  simp[deploy_typing_ok_constants_ready,
       vyperInterpreterTheory.initial_machine_state_def,
       p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def,
       p23_check_dep, p23_check_run, p23_initial_imms] >>
  simp[vyperTypeInitialStateTheory.machine_well_typed_def,
       vyperTypeInvariantsTheory.accounts_well_typed_def,
       vyperTypeInvariantsTheory.account_well_typed_def,
       vfmStateTheory.lookup_account_def, vfmStateTheory.empty_accounts_def,
       vfmStateTheory.empty_account_state_def,
       vyperTypeContractSoundnessTheory.call_tx_well_typed_def,
       p23_deploy_code_length_eval,
       vyperTypeEntryReadinessTheory.checked_deployment_constants_ready_def] >>
  simp[p23_constants_eval_expanded,
       vyperTypeEntryReadinessTheory.deployment_constants_output_typed_def,
       vyperTypeInvariantsTheory.imms_well_typed_def,
       p23_tops_def] >>
  rpt gen_tac >> Cases_on `id = "X"` >>
  simp[finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> gvs[vyperTypingTheory.value_has_type_def,
                       vyperTypingTheory.well_formed_type_value_def]
QED

val p23_constructor_encoding_eval = EVAL
  ``constructor_args_encode p23_tops p23_deploy_tx []``;
val p23_deploy_env_eval = EVAL
  ``tx_block_fields_rel p23_deploy_tx p23_tx_params``;

(* No account holds any balance before the deployment. *)
Theorem p23_total_balance_empty[local]:
  vfmTotalBalance$total_balance empty_accounts = 0
Proof
  simp[vfmTotalBalanceTheory.total_balance_def, pred_setTheory.SUM_IMAGE_ZERO,
       vfmStateTheory.lookup_account_def, vfmStateTheory.empty_accounts_def,
       vfmStateTheory.empty_account_state_def]
QED

Theorem p23_deploy_state:
  deploy_state_rel p23_tops p23_deploy_bc initial_machine_state p23_deploy_tx
    p23_es_dep
Proof
  rewrite_tac[deploy_state_rel_def, p23_constructor_encoding_eval,
              p23_deploy_env_eval] >>
  qexistsl [`p23_frame p23_deploy_bc [] (Code 2w)`,
            `p23_dep_rollback`, `[]`, `[]`] >>
  rewrite_tac[p23_constructor_encoding_eval, p23_deploy_env_eval] >>
  simp[p23_es_dep_def, p23_frame_def, p23_dep_rollback_def] >>
  simp[vfmExecutionPropTheory.wf_state_def,
       vfmExecutionPropTheory.wf_context_def,
       vfmExecutionPropTheory.all_accounts_def,
       vfmExecutionPropTheory.stack_room_ok_def,
       vfmExecutionPropTheory.gas_stack_ok_def,
       vfmExecutionPropTheory.outputTo_consistent_stack_def,
       vfmExecutionPropTheory.outputTo_consistent_ctx_def,
       vfmExecutionPropTheory.wf_accounts_def,
       vfmStateTheory.empty_accounts_def,
       p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def,
       vyperInterpreterTheory.initial_machine_state_def,
       value_transfer_ok_def, accounts_after_transfer_def] >>
  simp[layouts_agree_def, p23_tops_def,
       vfmStateTheory.account_empty_def, vfmStateTheory.lookup_account_def,
       vfmStateTheory.empty_accounts_def, vfmStateTheory.empty_account_state_def,
       vyperInterpreterTheory.bind_arguments_def, listTheory.REV_DEF,
       tx_block_fields_rel_def, p23_tx_params_def,
       loweringStateRelDefsTheory.tx_env_ok_def,
       vfmTotalBalanceTheory.balance_bounded_def, p23_total_balance_empty,
       vfmExecutionPropTheory.all_accounts_def,
       vfmReturndataBoundTheory.returndata_bounded_def]
QED

val p23_call_machine_eval = EVAL ``p23_am_call``;

val p23_runtime_art = optionSyntax.dest_some (rhs (concl p23_check_run));

Triviality p23_deployed_immutables_typed:
  global_cells_typed p23_tops (^p23_runtime_art).cta_bare_globals
    (account_immutables p23_am_dep_post p23_deploy_tx.target) /\
  imms_well_typed (account_immutables p23_am_dep_post p23_deploy_tx.target)
Proof
  simp[account_immutables_def, p23_am_dep_post_def, p23_deploy_tx_def,
       vyperContextTheory.empty_call_txn_def, p23_tops_def] >>
  conj_tac >-
   (rw[global_cells_typed_def, vyperStateTheory.get_source_immutables_def,
       finite_mapTheory.FLOOKUP_UPDATE] >> gvs[] >> EVAL_TAC) >>
  simp[vyperTypeInvariantsTheory.imms_well_typed_def,
       finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt gen_tac >> Cases_on `id = "X"` >> simp[] >>
  rpt strip_tac >>
  gvs[vyperTypingTheory.value_has_type_def, vyperTypingTheory.well_formed_type_value_def]
QED

val p23_deployed_immutables_typed_eval =
  SIMP_RULE (srw_ss()) [account_immutables_def, p23_am_dep_post_def,
    p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def, p23_tops_def]
    p23_deployed_immutables_typed;

Theorem p23_source_typing:
  source_typing_ok p23_tops p23_am_call p23_call_tx
Proof
  simp[source_typing_ok_def, p23_call_machine_eval, p23_call_tx_def,
       vyperContextTheory.empty_call_txn_def, p23_check_run,
       account_immutables_def,
       vyperTypeInitialStateTheory.machine_well_typed_def] >>
  simp[p23_tops_def, vyperTypeContractTheory.constants_fold_module_def,
       vyperTypeContractSoundnessTheory.call_tx_well_typed_def,
       p23_runtime_length_eval, p23_get_calldata_def,
       p23_deployed_immutables_typed_eval] >>
  rw[vyperTypeInvariantsTheory.accounts_well_typed_def] >>
  Cases_on `addr = 2w` >>
  simp[vyperTypeInvariantsTheory.account_well_typed_def,
       vfmStateTheory.lookup_account_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem p23_immutables_section:
  immutables_section_rel p23_tops
    (account_immutables p23_am_dep_post p23_deploy_tx.target)
    (word_to_bytes (42w : bytes32) T)
Proof
  simp[immutableSectionRelTheory.immutables_section_rel_def,
       account_immutables_def, p23_am_dep_post_def, p23_deploy_tx_def,
       vyperContextTheory.empty_call_txn_def, p23_tops_def] >>
  conj_tac >- EVAL_TAC >>
  rpt gen_tac >>
  simp[listTheory.APPEND_EQ_CONS] >>
  rpt strip_tac >> gvs[listTheory.APPEND_EQ_CONS] >>
  qexistsl [`BaseTV (UintT 256)`, `IntV 42`] >> EVAL_TAC >>
  simp[integerTheory.INT_LT_REFL] >> EVAL_TAC
QED
val p23_get_lookup_eval = EVAL
  ``vyperInterpreter$lookup_function NONE "get" External p23_tops``;

Theorem p23_valid_call:
  valid_vyper_call p23_tops p23_call_tx p23_get_calldata (BaseT (UintT 256))
Proof
  simp[valid_vyper_call_def, p23_call_tx_def,
       vyperContextTheory.empty_call_txn_def, p23_get_lookup_eval,
       vyperInterpreterTheory.bind_arguments_def,
       selectorDispatchTheory.calldata_encodes_def,
       p23_get_calldata_encodes]
QED

val p23_src_call_eval = EVAL
  ``call_external (SOME []) gs p23_am_call p23_call_tx``;

val p23_dso_eval = REWRITE_RULE []
  (EVAL ``deploy_storage_ok p23_tops initial_machine_state p23_deploy_tx [] []``);

Theorem not_starved_on_success:
  ~frame_resource_starved es (INR NONE) es'
Proof
  simp[frame_resource_starved_def, frame_outcome_def] >>
  rpt gen_tac >> disj2_tac >> disj1_tac >> rpt strip_tac >>
  (namedCases_on `rest` ["", "parent_frame outer_frames"]
   >- gvs[] >>
   PairCases_on `parent_frame` >> gvs[])
QED

val p23_committed_code_eval = EVAL
  ``(lookup_account 2w
      (process_deletions p23_es_dep_post.rollback.toDelete
        p23_es_dep_post.rollback.accounts)).code =
      p23_runtime_bc ++ word_to_bytes (42w : bytes32) T``;

(* The call starts with no balance anywhere and no return data. *)
Theorem p23_call_bounds[local]:
  balance_bounded (2 ** 256 - 1) p23_es_call /\ returndata_bounded p23_es_call
Proof
  `vfmTotalBalance$total_balance
     (process_deletions p23_es_dep_post.rollback.toDelete
        p23_es_dep_post.rollback.accounts) = 0` by
    (simp[vfmTotalBalanceTheory.total_balance_def,
          pred_setTheory.SUM_IMAGE_ZERO] >>
     simp[p23_es_dep_post_def, vfmExecutionTheory.process_deletions_def,
          vfmStateTheory.lookup_account_def] >>
     qx_gen_tac `address` >> EVAL_TAC >>
     Cases_on `2w = address` >> simp[] >> EVAL_TAC) >>
  rewrite_tac[p23_es_call_from_post] >>
  simp[p23_es_call_of_def, LET_THM, vfmTotalBalanceTheory.balance_bounded_def,
       vfmReturndataBoundTheory.returndata_bounded_def,
       vfmExecutionPropTheory.all_accounts_def, p23_frame_def]
QED

Theorem p23_call_state:
  call_state_rel p23_tops p23_runtime_bc p23_am_call p23_call_tx p23_es_call
Proof
  rewrite_tac[call_state_rel_def, frame_fresh_def, frame_tx_rel_def,
              world_rel_def, evm_state_ok_def, p23_call_bounds] >>
  rewrite_tac[p23_es_call_from_post, p23_es_call_of_def] >>
  simp[LET_THM] >>
  simp[p23_frame_def, p23_call_tx_def, vyperContextTheory.empty_call_txn_def,
       p23_am_call_def, next_source_machine_def,
       value_transfer_ok_def, accounts_after_transfer_def,
       tx_block_fields_rel_def, p23_tx_params_def,
       loweringStateRelDefsTheory.tx_env_ok_def] >>
  simp[vfmExecutionPropTheory.wf_state_def,
       vfmExecutionPropTheory.wf_context_def,
       vfmExecutionPropTheory.all_accounts_def,
       vfmExecutionPropTheory.stack_room_ok_def,
       vfmExecutionPropTheory.gas_stack_ok_def,
       vfmExecutionPropTheory.outputTo_consistent_stack_def,
       vfmExecutionPropTheory.outputTo_consistent_ctx_def,
       vfmCalldataBoundTheory.calldata_bounded_def,
       vfmCalldataBoundTheory.memory_paid_def,
       vfmCalldataBoundTheory.frames_paid_def,
       vfmCalldataBoundTheory.outputs_fit_def,
       p23_get_calldata_def,
       account_immutables_def, source_deployment_rel_def,
       p23_am_dep_post_def, layouts_agree_def, p23_tops_def] >>
  rewrite_tac[EQT_ELIM p23_committed_code_eval] >>
  simp[p23_runtime_length_eval] >>
  conj_tac
  >- (simp[vfmExecutionPropTheory.wf_accounts_def,
           p23_es_dep_post_def, vfmExecutionTheory.process_deletions_def,
           vfmStateTheory.lookup_account_def,
           vfmExecutionPropTheory.wf_account_state_def] >>
      qx_gen_tac `address` >> EVAL_TAC >>
      Cases_on `2w = address` >> simp[] >> EVAL_TAC) >>
  conj_tac
  >- (simp[vfmStateTheory.account_empty_def, EQT_ELIM p23_committed_code_eval] >>
      EVAL_TAC) >>
  reverse conj_tac >-
    (strip_tac >> mp_tac p23_runtime_length_eval >> simp[]) >>
  rewrite_tac[immutableSectionRelTheory.installed_code_rel_def] >>
  qexists_tac `word_to_bytes (42w : bytes32) T` >>
  simp[] >>
  mp_tac p23_immutables_section >>
  simp[account_immutables_def, p23_am_dep_post_def, p23_deploy_tx_def,
       vyperContextTheory.empty_call_txn_def, p23_tops_def]
QED


(* ===== Both conclusions on p23, and their guards ===== *)

Theorem p23_deploy_storage_ok:
  deploy_storage_ok p23_tops initial_machine_state p23_deploy_tx [] []
Proof
  simp[p23_dso_eval]
QED

val p23_load_trace_eval = EVAL
  ``SND (load_contract_trace (SOME []) gs initial_machine_state
      p23_deploy_tx [(NONE, p23_tops)] [])``;

Theorem p23_load_trace[local]:
  !gs. SND (load_contract_trace (SOME []) gs initial_machine_state
      p23_deploy_tx [(NONE, p23_tops)] []) = []
Proof
  gen_tac >> PURE_REWRITE_TAC [p23_load_trace_eval] >> REFL_TAC
QED

Theorem p23_deploy_within[local]:
  deploy_within ([], []) p23_tops initial_machine_state p23_deploy_tx p23_es_dep
Proof
  simp[deploy_within_def,
       p23_load, p23_load_trace, p23_dep_trace,
       storage_observations_ok_def, storage_trace_regions_def,
       storage_trace_locks_def, storage_roots_fit_def,
       storage_trace_backends_well_formed_def]
QED

Theorem gas_readings_rel_empty[local]:
  (!gs. P gs) ==> gas_readings_rel [] P
Proof
  strip_tac >> simp[gas_readings_rel_def] >>
  qexists `[]` >> simp[]
QED

val p23_dep_sources_eval =
  EVAL ``ALOOKUP p23_am_dep_post.sources p23_deploy_tx.target``;

(* The deployment's committed state, at ML top level: the tactic budget is
   too small to compute it inside a proof. *)
val p23_dep_code_eval = EVAL
  ``p23_runtime_bc ++ word_to_bytes (42w : bytes32) T =
    (lookup_account p23_deploy_tx.target p23_es_dep_post.rollback.accounts).code``;
val p23_dep_evm_accts = EVAL
  ``process_deletions p23_es_dep_post.rollback.toDelete
      (update_account p23_deploy_tx.target
         (lookup_account p23_deploy_tx.target p23_es_dep_post.rollback.accounts with
            code := (lookup_account p23_deploy_tx.target p23_am_dep_post.accounts).code)
         p23_es_dep_post.rollback.accounts)``;
val p23_dep_src_accts = EVAL ``p23_am_dep_post.accounts``;
val p23_dep_src_ts = EVAL ``p23_am_dep_post.tStorage``;
val p23_dep_evm_ts = EVAL ``p23_es_dep_post.rollback.tStorage``;

Theorem p23_deploy_result:
  deploy_call_result_rel p23_tops p23_runtime_bc initial_machine_state
    p23_deploy_tx p23_es_dep (INR NONE) p23_es_dep_post
Proof
  assume_tac p23_immutables_section >>
  simp[deploy_call_result_rel_def, p23_dep_trace] >>
  irule gas_readings_rel_empty >> simp[p23_load, deploy_result_rel_def] >>
  rpt strip_tac >>
  simp[p23_dep_sources_eval, GSYM (EQT_ELIM p23_dep_code_eval)] >>
  conj_tac >- (
    simp[installed_code_rel_def] >>
    qexists `word_to_bytes (42w:bytes32) T` >> simp[]) >>
  conj_tac >- (
    simp[frame_outcome_def, p23_es_dep_def, p23_frame_def,
         p23_es_dep_post_def, p23_am_dep_post_def] >>
    EVAL_TAC >> simp[vfmContextTheory.transaction_parameters_component_equality]) >>
  rewrite_tac[p23_dep_evm_accts] >>
  rewrite_tac[p23_dep_src_accts, p23_dep_src_ts, p23_dep_evm_ts] >>
  simp[loweringStateRelDefsTheory.accounts_agree_def,
       loweringStateRelDefsTheory.storage_agree_def,
       loweringStateRelDefsTheory.transient_agree_def,
       call_requests_def, p23_dep_trace] >>
  simp[initial_evaluation_context_def, p23_deploy_tx_def,
       vyperContextTheory.empty_call_txn_def, vfmStateTheory.lookup_storage_def,
       vfmStateTheory.empty_accounts_def, vfmStateTheory.empty_account_state_def,
       vfmContextTheory.empty_transient_storage_def, combinTheory.APPLY_UPDATE_THM,
       vfmStateTheory.account_state_component_equality] >>
  rw[] >> simp[vfmStateTheory.empty_storage_def]
QED

Theorem p23_call_result:
  call_result_rel ([], []) p23_tops p23_am_call p23_call_tx
    p23_es_call (INR NONE) p23_es_call_post
Proof
  simp[call_result_rel_def, p23_call_trace] >>
  irule gas_readings_rel_empty >>
  simp[p23_src_call_eval, storage_ok_def, horizon_ok_def, regions_consistent_def,
       storage_locks_separated_def, storage_well_formed_on_def] >>
  gen_tac >>
  simp[call_result_rel_at_def, p23_call_trace, LET_THM] >>
  simp[p23_src_call_eval, effects_agree_def] >> rpt strip_tac >>
  qexists `word_to_bytes (42w:bytes32) T` >>
  conj_tac >- (rewrite_tac[tx_return_bytes_def] >> EVAL_TAC >> simp[] >> EVAL_TAC) >>
  conj_tac >- (
    simp[frame_outcome_def, p23_es_call_from_post, p23_es_call_of_def,
         p23_frame_def, p23_es_call_post_def] >>
    EVAL_TAC >> simp[vfmContextTheory.transaction_parameters_component_equality]) >>
  simp[loweringStateRelDefsTheory.accounts_agree_def,
       loweringStateRelDefsTheory.storage_agree_def,
       loweringStateRelDefsTheory.transient_agree_def,
       p23_es_call_post_def, vfmContextTheory.empty_transient_storage_def,
       vfmStateTheory.empty_storage_def, call_requests_def, p23_call_trace] >>
  simp[vfmExecutionTheory.process_deletions_def, initial_evaluation_context_def,
       p23_call_tx_def, vfmStateTheory.account_state_component_equality]
QED

val p23_dispatch_eval = EVAL ``calldata_dispatch p23_tops p23_call_tx.calldata``;

Theorem p23_dispatched_tx[local]:
  p23_call_tx with <| function_name := "get"; args := [] |> = p23_call_tx
Proof
  simp[p23_call_tx_def, vyperContextTheory.empty_call_txn_def]
QED

Triviality p23_delegation_bytes:
  get_delegate (make_delegation 0x202w) = SOME 0x202w /\
  LENGTH (p23_runtime_bc ++ word_to_bytes (42w : bytes32) T) = 114
Proof
  simp[vfmContextTheory.make_delegation_def, vfmContextTheory.get_delegate_def,
       vfmContextTheory.is_delegation_def, vfmContextTheory.delegation_prefix_def,
       byteTheory.word_of_bytes_word_to_bytes, dividesTheory.compute_divides,
       p23_runtime_length_eval]
QED

local
  val payload = ``p23_runtime_bc ++ word_to_bytes (42w : bytes32) T``
  val target_account = ``empty_account_state with code := make_delegation 0x202w``
  val accounts = ``update_account 0x200w ^target_account
    (update_account 0x202w (empty_account_state with code := ^payload)
      empty_accounts)``
  val tx = ``p23_call_tx with <|target := 0x200w; sender := 0x201w|>``
  val imms = ``account_immutables p23_am_dep_post p23_deploy_tx.target``
  val am = ``initial_machine_state with
    <|accounts := ^accounts; sources := [(0x200w, [(NONE, p23_tops)])];
      immutables := [(0x200w, ^imms)]|>``
  val delegated_check_run = EVAL ``check_contract F [] (0x200w : address) [(NONE,p23_tops)]``
  val rb = ``p23_dep_rollback with accounts := ^accounts``
  val domain = ``Collect empty_domain``
  val mem = ``buffer_of_list (p23_get_calldata ++ REPLICATE 28 0w)``
  val stack = ``[1000000w; 0x200w; 0w; 0w; 4w; 0w; 32w] : bytes32 list``
  val no_output = ``Memory <|offset := 0; size := 0|>``
  val output = ``Memory <|offset := 0; size := 32|>``
  val parent_base = ``p23_frame [0xf1w; 0w] [] ^no_output``
  val params = ``(^parent_base).msgParams with <|callee := 0x201w; gasLimit := 2000000|>``
  val parent = ``^parent_base with <|msgParams := ^params; stack := ^stack;
    gasUsed := 3; memory := ^mem|>``
  val caller = ``<|contexts := [(^parent, ^rb)]; txParams := p23_tx_params;
    rollback := ^rb; originalAccounts := ^accounts; msdomain := ^domain|>``
  val call_rb = ``vfmProg$accesses_add 0x202w (vfmProg$accesses_add 0x200w ^rb)``
  val call_domain = ``vfmProg$msdomain_add 0x202w (vfmProg$msdomain_add 0x200w ^domain)``
  val parent_waiting = ``^parent with <|stack := []; gasUsed := 1005203|>``
  val waiting = ``^caller with <|rollback := ^call_rb; msdomain := ^call_domain;
    contexts := [(^parent_waiting, ^rb)]|>``
  val child_base = ``p23_frame ^payload p23_get_calldata ^output``
  val child = ``^child_base with msgParams :=
    (^child_base).msgParams with <|caller := 0x201w; callee := 0x200w|>``
  val entry = ``^waiting with contexts := [(^child, ^call_rb); (^parent_waiting, ^rb)]``
  val normalize_entry = SIMP_CONV (srw_ss())
    [vfmProgTheory.accesses_add_def, vfmProgTheory.msdomain_add_def,
     vfmContextTheory.make_delegation_def, vfmContextTheory.delegation_prefix_def,
     p23_dep_rollback_def, vfmContextTheory.empty_domain_def, combinTheory.o_THM]
  val observed_run =
    (normalize_entry THENC cv_eval_pat (cvSome (cvTuple [cvEval EVAL, cvEval EVAL, cvRaw])))
    ``case run_call ^entry of
      | SOME (r, s) => SOME (r, (case s.contexts of
          | [(c, _)] => SOME (c.stack, s.rollback.toDelete)
          | _ => NONE), s)
      | NONE => NONE``
  val (_, observed_post) = pairSyntax.dest_pair (optionSyntax.dest_some (rhs (concl observed_run)))
  val (_, post) = pairSyntax.dest_pair observed_post
  val quiet = (normalize_entry THENC cv_eval)
    ``frame_quiet_tr 2 ^entry (step ^entry)``
  val dispatched_tx = ``^tx with <|function_name := "get"; args := []|>``
  val delegated_src_call =
    SIMP_RULE (srw_ss()) [] (EVAL ``call_external (SOME []) gs ^am ^tx``)
  val delegated_abi_return =
    SIMP_RULE (srw_ss()) [] (EVAL ``tx_return_bytes p23_tops ^tx (IntV 42) out``)
  val delegated_storage_trace =
    SIMP_RULE (srw_ss()) [] (EVAL ``source_storage_trace ^am ^dispatched_tx [] gobs``)
  val prepared = Q.INST
    [`op` |-> `Call`, `s` |-> `^caller`, `caller` |-> `^parent`,
     `cb` |-> `^rb`, `cs` |-> `[]`, `rb` |-> `^rb`, `d` |-> `^domain`,
     `ss` |-> `^stack`, `p` |-> `^params`, `m` |-> `^mem`, `g` |-> `3`,
     `vOff` |-> `1`, `gas` |-> `1000000`, `addr` |-> `0x200w`, `value` |-> `0`,
     `argsOffset` |-> `0`, `argsSize` |-> `4`, `retOffset` |-> `0`, `retSize` |-> `32`,
     `offset` |-> `0`, `sz` |-> `32`, `em` |-> `^mem`,
     `toAccount` |-> `^target_account`, `vCost` |-> `0`, `cCost` |-> `0`,
     `dCost` |-> `2600`, `newRb` |-> `^call_rb`, `newDom` |-> `^call_domain`,
     `calleeCode` |-> `^payload`, `mCost` |-> `0`, `dynamicGas` |-> `1005200`,
     `stipend` |-> `1000000`, `gasCost` |-> `1005200`]
    vfmProgTheory.step_call_prepared
in
Triviality p23_call_at_zero:
  FLOOKUP (parse_code 0 FEMPTY [0xf1w; 0w]) 0 = SOME Call
Proof
  simp[Once vfmContextTheory.parse_code_def,
       vfmOperationTheory.parse_opcode_cond_thm, vfmOperationTheory.opcode_def] >>
  simp[Once vfmContextTheory.parse_code_def,
       vfmOperationTheory.parse_opcode_cond_thm, vfmOperationTheory.opcode_def] >>
  simp[Once vfmContextTheory.parse_code_def, finite_mapTheory.FLOOKUP_UPDATE]
QED

Triviality p23_delegated_call_prepared:
  step_call Call ^caller =
    proceed_call Call 0x201w 0x200w 0 0 4 ^payload 1000000 ^output ^waiting
Proof
  mp_tac prepared >>
  simp[p23_frame_def, p23_dep_rollback_def, p23_get_calldata_def,
       vfmExecutionTheory.call_has_value_def, vfmExecutionTheory.max_expansion_range_def,
       vfmProgTheory.expanded_memory_def, vfmProgTheory.memory_expand_by_def,
       vfmProgTheory.memory_cost_def, vfmExecutionTheory.memory_expansion_cost_def,
       vfmConstantsTheory.word_size_def, vfmBufferTheory.buffer_length_of_list,
       vfmExecutionPropTheory.lookup_account_update_account_same,
       vfmExecutionPropTheory.lookup_account_update_account_other,
       vfmProgTheory.delegate_check_def, p23_delegation_bytes,
       vfmProgTheory.access_check_def, vfmProgTheory.msdomain_add_def,
       vfmProgTheory.access_cost_def, vfmProgTheory.accesses_add_def,
       vfmConstantsTheory.cold_access_cost_def, vfmExecutionTheory.call_gas_def,
       wordsTheory.w2w_n2w, arithmeticTheory.MAX_DEF, arithmeticTheory.MIN_DEF]
QED

Triviality p23_delegated_call_step:
  next_opcode (FST (HD (^caller).contexts)) = SOME Call /\
  step ^caller = (INL (), ^entry)
Proof
  conj_tac >- simp[next_opcode_def, p23_frame_def, p23_call_at_zero] >>
  `~fIN (0x200w : address) precompile_addresses` by
    (simp[vfmContextTheory.precompile_addresses_def, finite_setTheory.fIN_fset_ABS] >>
     EVAL_TAC) >>
  `buffer_take 0 4 ^mem = p23_get_calldata` by
    simp[vfmBufferTheory.buffer_take_to_list, p23_get_calldata_def] >>
  simp[vfmExecutionTheory.step_def, vfmExecutionTheory.get_current_context_def,
       vfmExecutionTheory.handle_def, vfmExecutionTheory.bind_def,
       vfmExecutionTheory.ignore_bind_def, vfmExecutionTheory.return_def,
       vfmExecutionTheory.inc_pc_or_jump_def, vfmExecutionTheory.is_call_def,
       vfmExecutionTheory.step_inst_def, p23_frame_def, p23_call_at_zero,
       SIMP_RULE (srw_ss()) [p23_frame_def] p23_delegated_call_prepared] >>
  simp[vfmExecutionTheory.proceed_call_def, vfmExecutionTheory.get_rollback_def,
       vfmExecutionTheory.read_memory_def, vfmExecutionTheory.get_caller_def,
       vfmExecutionTheory.get_value_def, vfmExecutionTheory.get_static_def,
       vfmExecutionTheory.push_context_def, vfmExecutionTheory.get_current_context_def,
       vfmExecutionTheory.bind_def, vfmExecutionTheory.ignore_bind_def,
       vfmExecutionTheory.return_def, vfmContextTheory.initial_context_def,
       vfmContextTheory.initial_msg_params_def, p23_frame_def]
QED

Triviality p23_delegated_call_return:
  run_call ^entry = SOME (INL (), ^post) /\
  (FST (HD (^post).contexts)).stack = [1w] /\
  (^post).rollback.toDelete = []
Proof
  mp_tac observed_run >>
  Cases_on `run_call ^entry` >> simp[] >>
  PairCases_on `x` >> simp[] >> strip_tac >> gvs[] >>
  Cases_on `(^post).contexts` >> fs[] >>
  PairCases_on `h` >> Cases_on `t` >> fs[]
QED

Triviality p23_delegated_accounts:
  wf_accounts ^accounts /\
  vfmTotalBalance$total_balance ^accounts = 0 /\
  accounts_well_typed ^accounts
Proof
  simp[vfmExecutionPropTheory.wf_accounts_def,
       vfmExecutionPropTheory.wf_account_state_def,
       vfmTotalBalanceTheory.total_balance_def, pred_setTheory.SUM_IMAGE_ZERO,
       vyperTypeInvariantsTheory.accounts_well_typed_def,
       vyperTypeInvariantsTheory.account_well_typed_def,
       vfmStateTheory.lookup_account_def, vfmStateTheory.update_account_def,
       combinTheory.APPLY_UPDATE_THM, vfmStateTheory.empty_accounts_def,
       vfmStateTheory.empty_account_state_def, p23_delegation_bytes] >>
  rpt strip_tac >>
  rpt (IF_CASES_TAC >> simp[p23_delegation_bytes])
QED

Triviality p23_delegated_evm_entry:
  call_tx_well_typed ^tx /\ call_entry_rel 0x202w ^am ^tx ^entry /\
  LENGTH (^entry).contexts = 2 /\ frame_entered_at ^am ^entry
Proof
  simp[call_entry_rel_def, evm_state_ok_def, frame_fresh_def,
       frame_tx_rel_def, world_rel_def, frame_entered_at_def,
       p23_frame_def, p23_call_tx_def, vyperContextTheory.empty_call_txn_def,
       p23_dep_rollback_def, vfmProgTheory.accesses_add_def,
       vfmProgTheory.msdomain_add_def, vyperInterpreterTheory.initial_machine_state_def,
       value_transfer_ok_def, accounts_after_transfer_def,
       vfmStateTheory.account_empty_def, vfmStateTheory.empty_account_state_def,
       vfmExecutionPropTheory.lookup_account_update_account_same,
       vfmExecutionPropTheory.lookup_account_update_account_other,
       vfmContextTheory.make_delegation_def, vfmContextTheory.delegation_prefix_def,
       tx_block_fields_rel_def, p23_tx_params_def, loweringStateRelDefsTheory.tx_env_ok_def,
       vyperTypeContractSoundnessTheory.call_tx_well_typed_def,
       p23_get_calldata_def, p23_delegation_bytes] >>
  simp[vfmExecutionPropTheory.wf_state_def, vfmExecutionPropTheory.wf_context_def,
       vfmExecutionPropTheory.all_accounts_def, vfmExecutionPropTheory.stack_room_ok_def,
       vfmExecutionPropTheory.gas_stack_ok_def, vfmExecutionPropTheory.unused_gas_def,
       vfmExecutionPropTheory.outputTo_consistent_stack_def,
       vfmExecutionPropTheory.outputTo_consistent_ctx_def,
       vfmCalldataBoundTheory.calldata_bounded_def, vfmCalldataBoundTheory.memory_paid_def,
       vfmCalldataBoundTheory.frames_paid_def, vfmCalldataBoundTheory.outputs_fit_def,
       vfmCalldataBoundTheory.output_fits_def, vfmExecutionTheory.memory_cost_def,
       vfmConstantsTheory.word_size_def, vfmConstantsTheory.memory_cost_per_word_def,
       vfmReturndataBoundTheory.returndata_bounded_def,
       vfmTotalBalanceTheory.balance_bounded_def, vfmConstantsTheory.stack_limit_def,
       vfmConstantsTheory.context_limit_def,
       DECIDE ``!i:num. SUC i < 2 <=> i = 0``,
       SIMP_RULE (srw_ss()) [vfmStateTheory.empty_account_state_def,
         vfmContextTheory.make_delegation_def, vfmContextTheory.delegation_prefix_def]
         p23_delegated_accounts]
QED

Triviality p23_delegated_deployment:
  deployed ([], []) p23_tops p23_runtime_bc ^am 0x202w 0x200w
Proof
  simp[deployed_def, account_immutables_def,
       vfmExecutionPropTheory.lookup_account_update_account_same,
       vfmExecutionPropTheory.lookup_account_update_account_other,
       vfmContextTheory.make_delegation_def, vfmContextTheory.delegation_prefix_def,
       immutableSectionRelTheory.installed_code_rel_def] >>
  conj_tac >- simp[SIMP_RULE (srw_ss()) [account_immutables_def] p23_immutables_section] >>
  rw[] >>
  simp[storage_ok_def, horizon_ok_def, regions_consistent_def,
       storage_locks_separated_def, storage_well_formed_on_def,
       source_deployment_rel_def, layouts_agree_def,
       vyperInterpreterTheory.initial_machine_state_def, p23_tops_def] >>
  simp[source_typing_ok_def, account_immutables_def,
       SIMP_RULE (srw_ss()) [p23_tops_def] delegated_check_run,
       vyperTypeInitialStateTheory.machine_well_typed_def,
       SIMP_RULE (srw_ss()) [vfmContextTheory.make_delegation_def,
         vfmContextTheory.delegation_prefix_def] p23_delegated_accounts] >>
  simp[p23_am_dep_post_def, account_immutables_def, p23_deploy_tx_def,
       vyperContextTheory.empty_call_txn_def, p23_tops_def,
       vyperTypeContractTheory.constants_fold_module_def,
       p23_deployed_immutables_typed_eval]
QED

Triviality p23_delegated_trace:
  gas_readings ^entry = [] /\ call_trace ^entry = []
Proof
  irule frame_quiet_obs >>
  mp_tac (EQT_ELIM quiet) >>
  simp[]
QED

Triviality p23_delegated_dispatch:
  calldata_dispatch p23_tops (^tx).calldata = SOME ("get", []) /\
  ^tx with <|function_name := "get"; args := []|> = ^tx
Proof
  simp[p23_call_tx_def, vyperContextTheory.empty_call_txn_def,
       SIMP_RULE (srw_ss()) [p23_call_tx_def, vyperContextTheory.empty_call_txn_def]
         p23_dispatch_eval]
QED

Triviality p23_delegated_within:
  call_within ([], []) p23_tops ^am ^tx ^entry
Proof
  simp[call_within_def, p23_delegated_dispatch, p23_delegated_trace,
       delegated_storage_trace, storage_observations_ok_def,
       storage_trace_regions_def, storage_trace_locks_def,
       storage_roots_fit_def, storage_trace_backends_well_formed_def]
QED

Triviality p23_delegated_caller_success:
  ~frame_outcome ^entry (INL ()) ^post (SOME exc) out lgs
Proof
  strip_tac >>
  `(^entry).contexts = (^child, ^call_rb)::(^parent_waiting, ^rb)::[]` by simp[] >>
  `(^child).msgParams.outputTo = Memory <|offset := 0; size := 32|>` by
    simp[p23_frame_def] >>
  drule_all frameOutcomeTheory.frame_outcome_nested_caller >> strip_tac >>
  `(FST (HD (^post).contexts)).stack = [0w]` by simp[p23_frame_def] >>
  fs[p23_delegated_call_return]
QED

Triviality p23_delegated_headline:
  frame_outcome ^entry (INL ()) ^post NONE (word_to_bytes (42w : bytes32) T) [] /\
  calldata_result_rel ([], []) p23_tops ^am ^tx ^entry (INL ()) ^post /\
  deployed ([], []) p23_tops p23_runtime_bc
     (world_after_call ^am (INL () : unit + vfmExecution$exception option) ^post) 0x202w (^tx).target
Proof
  mp_tac (Q.SPECL [`K SOME`, `o1_policy all_capabilities`, `p23_tops`,
    `p23_deploy_bc`, `p23_runtime_bc`, `^am`, `^tx`, `^entry`, `([],[])`, `0x202w`]
    vyper_call_correct_deployed) >>
  impl_tac >-
    (mp_tac p23_delegated_deployment >>
     simp[p23_delegated_evm_entry, p23_delegated_within,
          p23_delegated_trace, p23_compile, asmOptimizerTheory.accepted_finalizers_def]) >>
  disch_then (qx_choosel_then [`r`, `post'`] strip_assume_tac) >>
  reverse (gvs[p23_delegated_call_return,
               p23_delegated_evm_entry])
  >- (qpat_x_assum `frame_starved _ _ _`
        (strip_assume_tac o REWRITE_RULE [frame_starved_def]) >>
      fs[SIMP_RULE (srw_ss()) [] p23_delegated_caller_success]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `calldata_result_rel _ _ _ _ _ _ _` mp_tac >>
  simp[calldata_result_rel_def, SIMP_RULE (srw_ss()) [] p23_delegated_dispatch,
       call_result_rel_def, p23_delegated_trace] >>
  disch_then (qx_choose_then `gs` (mp_tac o CONJUNCT1) o
    BETA_RULE o MATCH_MP gas_readings_rel_exists) >>
  PURE_REWRITE_TAC [call_result_rel_at_def, LET_THM] >>
  simp[SIMP_RULE (srw_ss()) [] p23_delegated_trace] >>
  simp[delegated_src_call, delegated_abi_return] >>
  strip_tac >> fs[]
QED

Theorem p23_eip7702_call:
  ?am tx caller_state es es'.
    tx.target = 0x200w /\
    tx.function_name = "get" /\
    get_delegate (lookup_account tx.target am.accounts).code = SOME 0x202w /\
    LENGTH (lookup_account tx.target am.accounts).code = 23 /\
    LENGTH p23_runtime_bc <> 23 /\
    LENGTH (lookup_account tx.target am.accounts).code <> LENGTH tx.code /\
    tx.code = p23_runtime_bc ++ word_to_bytes (42w : bytes32) T /\
    get_source_immutables NONE (account_immutables am tx.target) =
      FEMPTY |+ ("X", (BaseTV (UintT 256), IntV 42)) /\
    account_immutables am 0x202w = empty_immutables /\
    next_opcode (FST (HD caller_state.contexts)) = SOME Call /\
    step caller_state = (INL (), es) /\ LENGTH es.contexts = 2 /\
    K SOME IN accepted_finalizers /\
    compile_vyper (K SOME) (o1_policy all_capabilities) p23_tops =
      SOME (p23_deploy_bc, p23_runtime_bc) /\
    deployed ([], []) p23_tops p23_runtime_bc am 0x202w tx.target /\
    call_tx_well_typed tx /\ call_entry_rel 0x202w am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    call_within ([], []) p23_tops am tx es /\
    frame_entered_at am es /\
    ~MEM tx.target es'.rollback.toDelete /\ ~MEM 0x202w es'.rollback.toDelete /\
    run_call es = SOME (INL (), es') /\
    frame_outcome es (INL ()) es' NONE (word_to_bytes (42w : bytes32) T) [] /\
    calldata_result_rel ([], []) p23_tops am tx es (INL ()) es' /\
    deployed ([], []) p23_tops p23_runtime_bc
      (world_after_call am (INL ()) es') 0x202w tx.target
Proof
  MAP_EVERY exists_tac [am, tx, caller, entry, post] >>
  mp_tac (LIST_CONJ
    [p23_delegated_call_step, p23_delegated_evm_entry, p23_delegated_call_return,
     p23_delegated_within, p23_delegated_trace,
     p23_delegated_headline, p23_compile]) >>
  strip_tac >> asm_rewrite_tac[] >>
  qpat_x_assum `deployed _ _ _ (world_after_call _ _ _) _ _` mp_tac >>
  mp_tac p23_delegated_deployment >>
  simp[asmOptimizerTheory.accepted_finalizers_def,
       p23_call_tx_def, vyperContextTheory.empty_call_txn_def, p23_delegation_bytes,
       p23_runtime_length_eval, vfmExecutionPropTheory.LENGTH_make_delegation,
       vfmExecutionPropTheory.lookup_account_update_account_same, account_immutables_def,
       p23_am_dep_post_def, p23_deploy_tx_def, vyperStateTheory.get_source_immutables_def] >>
  SIMP_TAC bool_ss [world_after_call_def, sumTheory.sum_case_def]
QED
end

Theorem p23_storage_ok[local]:
  storage_ok ([], []) p23_am_call p23_call_tx
Proof
  simp[storage_ok_def, horizon_ok_def, regions_consistent_def, storage_locks_separated_def,
       storage_well_formed_on_def]
QED

val p23_storage_trace_eval =
  EVAL ``source_storage_trace p23_am_call p23_call_tx [] gobs``;

Theorem p23_call_within[local]:
  call_within ([], []) p23_tops p23_am_call p23_call_tx p23_es_call
Proof
  simp[call_within_def, p23_dispatch_eval, p23_dispatched_tx, p23_call_trace] >>
  simp[p23_storage_trace_eval, storage_observations_ok_def, storage_trace_regions_def,
       storage_trace_locks_def, storage_roots_fit_def,
       storage_trace_backends_well_formed_def]
QED

(* Check the live deployment-to-call handoff without storing its instances. *)
local
  val accepted = prove (``(K SOME) IN accepted_finalizers``,
    simp[asmOptimizerTheory.accepted_finalizers_def])
  val dep_bound = prove (``LENGTH (call_trace p23_es_dep) < 2 ** 64``,
    simp[p23_dep_trace])
  val call_bound = prove (``LENGTH (call_trace p23_es_call) < 2 ** 64``,
    simp[p23_call_trace])
  val provider_code = EQT_ELIM (SIMP_CONV (srw_ss())
    [p23_call_tx_def, vyperContextTheory.empty_call_txn_def,
     p23_es_call_from_post, p23_es_call_of_def, LET_THM, p23_frame_def]
    ``(lookup_account p23_call_tx.target p23_es_call.rollback.accounts).code =
      (FST (HD p23_es_call.contexts)).msgParams.code``)
  val call_entry_premises = CONJUNCTS (MATCH_MP call_state_rel_to_entry
    (LIST_CONJ [p23_source_typing, p23_call_state, provider_code]))
  val dep_horizon = prove
    (``horizon_ok ([], [])``,
     simp[horizon_ok_def, regions_consistent_def, storage_locks_separated_def])
  val dep_evm_state = prove
    (``evm_state_ok p23_es_dep``,
     irule (iffRL (MATCH_MP deploy_state_rel_single_frame_evm_state_ok
       (CONJ p23_deploy_state (EQT_ELIM (SIMP_CONV (srw_ss()) [p23_es_dep_def]
         ``LENGTH p23_es_dep.contexts = 1``))))) >>
     simp[p23_es_dep_def, p23_frame_def])
  val dep_h_storage = prove
    (``(lookup_account p23_deploy_tx.target
          initial_machine_state.accounts).storage = empty_storage``,
     simp[p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def,
          vyperInterpreterTheory.initial_machine_state_def,
          vfmStateTheory.lookup_account_def, vfmStateTheory.empty_accounts_def,
          vfmStateTheory.empty_account_state_def])
  val dep_h_transient = prove
    (``initial_machine_state.tStorage p23_deploy_tx.target = empty_storage``,
     simp[p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def,
          vyperInterpreterTheory.initial_machine_state_def,
          vfmContextTheory.empty_transient_storage_def])
  val dep_survives = prove
    (``~MEM p23_deploy_tx.target p23_es_dep_post.rollback.toDelete``,
     simp[p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def,
          p23_es_dep_post_def])
  val call_target = prove
    (``p23_call_tx.target = p23_deploy_tx.target``,
     simp[p23_call_tx_def, p23_deploy_tx_def,
          vyperContextTheory.empty_call_txn_def])
in
  val dep_thm = SIMP_RULE (srw_ss()) [] (Q.SPECL
    [`K SOME`, `o1_policy all_capabilities`, `p23_tops`, `p23_deploy_bc`,
     `p23_runtime_bc`, `initial_machine_state`, `p23_deploy_tx`, `p23_es_dep`,
     `([], [])`, `p23_es_dep_post`] e2e_deploy_handoff)
  val dep_entry = prove
    (``deploy_entry_rel p23_tops p23_deploy_bc initial_machine_state
        p23_deploy_tx p23_es_dep``,
     rewrite_tac[deploy_entry_rel_state] >>
     metis_tac[p23_deploy_state, dep_evm_state, dep_h_storage, dep_h_transient])
  val dep_prem = SIMP_RULE (srw_ss()) [] (LIST_CONJ [accepted, p23_compile,
                p23_deploy_typing, dep_entry, dep_bound, dep_horizon,
                p23_deploy_within, p23_dep_run, dep_survives])
  val dep_result = MATCH_MP dep_thm dep_prem
  val handoff = prove
    (``deployed ([], []) p23_tops p23_runtime_bc p23_am_call
         p23_call_tx.target p23_call_tx.target``,
     mp_tac dep_result >>
     simp[p23_dep_trace, p23_load, pairTheory.PAIR_EQ, p23_am_call_def,
          call_target] >>
     strip_tac >> first_assum ACCEPT_TAC)
  val call_result = MATCH_MP
    (Q.SPECL [`K SOME`, `o1_policy all_capabilities`, `p23_tops`,
      `p23_deploy_bc`, `p23_runtime_bc`, `p23_am_call`, `p23_call_tx`,
      `p23_es_call`, `([], [])`, `p23_call_tx.target`]
      vyper_call_correct_deployed)
    (LIST_CONJ ([accepted, p23_compile, handoff] @ call_entry_premises @
                [call_bound, p23_call_within]))
  val call_guard = prove
    (``~MEM p23_call_tx.target p23_es_call_post.rollback.toDelete /\
       frame_entered_at p23_am_call p23_es_call``,
     simp[frame_entered_at_def, p23_call_tx_def, p23_es_call_post_def,
          p23_es_call_from_post, p23_es_call_of_def])
  val call_handoff = CONJUNCT2 (SIMP_RULE (srw_ss())
    ([p23_call_run, pairTheory.PAIR_EQ, world_after_call_def] @
     CONJUNCTS call_guard) call_result)
  val _ = Lib.assert (aconv
    ``deployed ([], []) p23_tops p23_runtime_bc
        (next_source_machine p23_am_call p23_es_call_post)
        p23_call_tx.target p23_call_tx.target``)
    (concl call_handoff)
end

(* ===== The witness ===== *)

(* Neither frame reads gas, and the immutable getter needs no storage regions. *)
Theorem vyper_deploy_and_call_premises_jointly_satisfiable:
  ?fin policy tops deploy_bc runtime_bc am_dep tx_dep es_dep r_dep es_dep'
     am_dep' rqs_dep tx_call es_call r_call es_call' H.
    vyper_deploy_and_call_premises fin policy tops deploy_bc runtime_bc
      am_dep tx_dep es_dep (next_source_machine am_dep' es_dep')
      tx_call es_call H /\
    run_call es_dep = SOME (r_dep, es_dep') /\
    ~creation_resource_starved es_dep r_dep es_dep' /\
    gas_readings es_dep = [] /\
    deploy_storage_ok tops am_dep tx_dep (MAP SND (call_trace es_dep)) [] /\
    load_contract (SOME (MAP SND (call_trace es_dep))) [] am_dep tx_dep
      [(NONE, tops)] [] = INL (am_dep', rqs_dep) /\
    deploy_call_result_rel tops runtime_bc am_dep tx_dep es_dep r_dep es_dep' /\
    run_call es_call = SOME (r_call, es_call') /\
    ~frame_resource_starved es_call r_call es_call' /\
    gas_readings es_call = [] /\
    calldata_dispatch tops tx_call.calldata = SOME (tx_call.function_name, tx_call.args) /\
    calldata_result_rel H tops (next_source_machine am_dep' es_dep') tx_call
      es_call r_call es_call' /\
    FST (call_external (SOME []) [] (next_source_machine am_dep' es_dep')
           tx_call) = INL (IntV 42) /\
    (FST (HD es_call'.contexts)).returnData = word_to_bytes (42w : bytes32) T
Proof
  qexistsl [`K SOME`, `o1_policy all_capabilities`, `p23_tops`,
            `p23_deploy_bc`, `p23_runtime_bc`, `initial_machine_state`,
            `p23_deploy_tx`, `p23_es_dep`, `INR NONE`, `p23_es_dep_post`,
            `p23_am_dep_post`, `[]`, `p23_call_tx`, `p23_es_call`, `INR NONE`,
            `p23_es_call_post`, `([], [])`] >>
  REWRITE_TAC [GSYM p23_am_call_def, vyper_deploy_and_call_premises_def,
    p23_compile, p23_deploy_typing, p23_deploy_state, p23_source_typing,
    p23_call_state, p23_deploy_result,
    p23_dep_run, p23_call_run, p23_dep_trace, p23_call_trace,
    not_starved_on_success, p23_evm_return_42,
    p23_source_call_42, listTheory.MAP, p23_load,
    p23_deploy_storage_ok, p23_storage_ok, p23_call_within, p23_dispatch_eval] >>
  simp[asmOptimizerTheory.accepted_finalizers_def,
       calldata_result_rel_def, p23_dispatch_eval, p23_dispatched_tx,
       p23_call_result,
       creation_resource_starved_def, frame_outcome_def, p23_es_dep_def] >>
  simp[p23_call_tx_def, vyperContextTheory.empty_call_txn_def]
QED

local
  val proxy = ``[0xf4w; 0w] : word8 list``
  val payload = ``[0x34w; 0x5fw; 0x52w; 0x60w; 0x20w; 0x5fw; 0xf3w] : word8 list``
  val accounts = ``update_account 0x200w (empty_account_state with code := ^proxy)
    (update_account 0x202w (empty_account_state with code := ^payload) empty_accounts)``
  val tops = ``[
    FunctionDecl External Payable F F "amount" [] [] (BaseT (UintT 256))
      [Return (SOME (Builtin (BaseT (UintT 256)) (Env ValueSent) []))];
    FunctionDecl External Nonpayable F F "reject" [] [] NoneT []]``
  val am = ``initial_machine_state with
    <|accounts := ^accounts; sources := [(0x200w, [(NONE, ^tops)])]|>``
  val tx = ``p23_call_tx with
    <|sender := 0x201w; target := 0x200w; value := 1; is_delegate := T;
      function_name := "amount"; calldata := []; code := ^payload|>``
  val rb = ``p23_dep_rollback with accounts := ^accounts``
  val out = ``Memory <|offset := 0; size := 0|>``
  val parent_base = ``p23_frame ^proxy [] ^out``
  val child_base = ``p23_frame ^payload [] ^out``
  val parent = ``^parent_base with msgParams := (^parent_base).msgParams with
    <|caller := 0x201w; callee := 0x200w; value := 1; gasLimit := 2000000|>``
  val child = ``^child_base with msgParams := (^child_base).msgParams with
    <|caller := 0x201w; callee := 0x200w; value := 1|>``
  val caller = ``<|contexts := [(^parent, ^rb)]; txParams := p23_tx_params;
    rollback := ^rb; originalAccounts := ^accounts; msdomain := Collect empty_domain|>``
  val entry = ``^caller with contexts := [(^child, ^rb); (^parent, ^rb)]``
in
Theorem payable_delegatecall_nonvacuity:
  vfmExecution$proceed_call DelegateCall 0x200w 0x202w 0 0 0
    ^payload 1000000 ^out ^caller = (INL (), ^entry) /\
  world_rel ^am ^tx ^entry /\ frame_entered_at ^am ^entry /\
  LENGTH (^entry).contexts = 2 /\
  (^tx).is_delegate /\ (^tx).sender <> (^tx).target /\
  0x202w <> (^tx).sender /\ 0x202w <> (^tx).target /\
  (^tx).value = 1 /\
  (FST (HD (^entry).contexts)).msgParams.value = (^tx).value /\
  (lookup_account 0x202w (^am).accounts).code = (^tx).code /\
  (^entry).rollback.accounts = (^am).accounts /\
  (lookup_account (^tx).sender (^am).accounts).balance = 0 /\
  (lookup_account (^tx).target (^am).accounts).balance = 0 /\
  call_external (SOME []) [] ^am ^tx = (INL (IntV 1), ^am, []) /\
  call_external (SOME []) [] ^am (^tx with function_name := "reject") =
    (INR (Error (RuntimeError "not Payable")), ^am, [])
Proof
  conj_tac
  >- (simp[vfmExecutionTheory.proceed_call_def, vfmExecutionTheory.get_rollback_def,
           vfmExecutionTheory.read_memory_def, vfmExecutionTheory.get_caller_def,
           vfmExecutionTheory.get_value_def, vfmExecutionTheory.get_static_def,
           vfmExecutionTheory.push_context_def, vfmExecutionTheory.get_current_context_def,
           vfmExecutionTheory.bind_def, vfmExecutionTheory.ignore_bind_def,
           vfmExecutionTheory.return_def, vfmContextTheory.initial_context_def,
           vfmContextTheory.initial_msg_params_def, p23_frame_def,
           vfmContextTheory.precompile_addresses_def, finite_setTheory.fIN_fset_ABS] >>
      EVAL_TAC) >>
  simp[world_rel_def, frame_entered_at_def, value_transfer_ok_def,
       accounts_after_transfer_def, p23_frame_def, p23_dep_rollback_def,
       initial_machine_state_def,
       p23_call_tx_def, vyperContextTheory.empty_call_txn_def,
       vfmStateTheory.empty_account_state_def, vfmStateTheory.lookup_account_def,
       vfmStateTheory.update_account_def, vfmStateTheory.empty_accounts_def,
       combinTheory.APPLY_UPDATE_THM] >>
  EVAL_TAC >>
  simp[integerTheory.INT_LE, vfmExecutionTheory.process_deletions_def]
QED
end

local
  val parent_base = ``p23_frame [0xf0w; 0w] [] (Memory <|offset := 0; size := 0|>)``;
  val parent = ``^parent_base with <|gasUsed := 1000000;
    msgParams := (^parent_base).msgParams with <|callee := 1w; gasLimit := 2000000|> |>``;
  val owner = ``empty_account_state with <|balance := 1; code := [0xf0w; 0w]|>``;
  val factory_accounts = ``update_account 1w ^owner empty_accounts``;
  val start_rb = ``p23_dep_rollback with <|accounts := ^factory_accounts; tStorage := ts|>``;
  val saved_accounts = ``increment_nonce 1w ^factory_accounts``;
  val saved_rb = ``^start_rb with accounts := ^saved_accounts``;
  val unendowed = ``increment_nonce 2w (clear_storage 2w ^saved_accounts)``;
  val am = ``initial_machine_state with <|accounts := ^unendowed; tStorage := ts|>``;
  val tx = ``p23_deploy_tx with value := 1``;
  val funded = ``vfmExecution$transfer_value 1w 2w 1 ^unendowed``;
  val factory = ``p23_es_dep with <|contexts := [(^parent,^start_rb)];
    rollback := ^start_rb; originalAccounts := ^factory_accounts|>``;
  val child_tx = ``<|from := 1w; to := SOME 2w; value := 1; gasLimit := 1000000;
    data := []; nonce := 0; gasPrice := 0; accessList := []; blobVersionedHashes := [];
    maxFeePerGas := NONE; maxFeePerBlobGas := NONE; authorizationList := []|>``;
  val child = ``initial_context 2w p23_deploy_bc F (Code 2w) ^child_tx``;
  val entered = ``^factory with <|contexts := (^child,^saved_rb)::(^factory).contexts;
    rollback := ^start_rb with accounts := ^funded;
    originalAccounts := update_account 2w empty_account_state ^factory_accounts|>``;
  val args_eval = EVAL ``constructor_args_encode p23_tops ^tx []``;
in

Triviality factory_proceed_create:
  proceed_create 1w 2w 1 p23_deploy_bc 1000000 ^factory = (INL (),^entered)
Proof
  simp[proceed_create_def, ignore_bind_def, bind_def, update_accounts_def,
       get_rollback_def, get_original_def, set_original_def, p23_es_dep_def,
       push_context_def, return_def]
QED

Triviality factory_proceed_create_value:
  (lookup_account 2w (^entered).rollback.accounts).balance = 1 /\
  (lookup_account 1w (^entered).rollback.accounts).balance = 0 /\
  (lookup_account 1w (SND (HD (^entered).contexts)).accounts).nonce = 1
Proof
  simp[] >>
  simp[vfmExecutionTheory.transfer_value_def, increment_nonce_def, clear_storage_def,
       lookup_account_def, update_account_def, combinTheory.APPLY_UPDATE_THM,
       empty_accounts_def, empty_account_state_def]
QED

Triviality factory_proceed_create_balance:
  total_balance ^funded = 1 /\
  total_balance ^factory_accounts = 1
Proof
  `total_balance empty_accounts = 0` by
    simp[total_balance_def, pred_setTheory.SUM_IMAGE_ZERO, lookup_account_def,
         empty_accounts_def, empty_account_state_def] >>
  `total_balance ^factory_accounts = 1` by
    (mp_tac (Q.INST [`x` |-> `1w`, `v` |-> `^owner`, `a` |-> `empty_accounts`]
       total_balance_update_account) >>
     simp[lookup_account_def, empty_accounts_def, empty_account_state_def]) >>
  `1 <= (lookup_account 1w ^unendowed).balance` by
    simp[increment_nonce_def, clear_storage_def, lookup_account_def,
         update_account_def, combinTheory.APPLY_UPDATE_THM] >>
  simp[total_balance_transfer_value]
QED

Triviality factory_proceed_create_state_ok:
  evm_state_ok ^entered
Proof
  mp_tac factory_proceed_create_balance >>
  simp[evm_state_ok_def, balance_bounded_def, all_accounts_def,
       returndata_bounded_def, initial_context_def, initial_msg_params_def,
       p23_es_dep_def, p23_frame_def] >>
  simp[wf_state_def, wf_context_def, all_accounts_def, stack_room_ok_def,
       gas_stack_ok_def, unused_gas_def, outputTo_consistent_stack_def,
       outputTo_consistent_ctx_def, context_limit_def, stack_limit_def,
       DECIDE ``!i:num. SUC i < 2 <=> i = 0``] >>
  simp[calldata_bounded_def, memory_paid_def, frames_paid_def,
       outputs_fit_def, output_fits_def, memory_cost_def, word_size_def] >>
  simp[wf_accounts_def, wf_account_state_def, vfmExecutionTheory.transfer_value_def,
       increment_nonce_def, clear_storage_def, lookup_account_def, update_account_def,
       combinTheory.APPLY_UPDATE_THM, empty_accounts_def, empty_account_state_def] >>
  rpt strip_tac >> Cases_on `x = 2w` >> Cases_on `x = 1w` >> gvs[]
QED

Triviality factory_proceed_create_entry:
  ts (2w:address) = empty_storage ==>
  deploy_entry_rel p23_tops p23_deploy_bc ^am ^tx ^entered
Proof
  strip_tac >>
  PURE_REWRITE_TAC [deploy_entry_rel_def] >>
  qexistsl_tac [`^child`, `^saved_rb`, `(^factory).contexts`, `[]`] >>
  simp[factory_proceed_create_state_ok, args_eval, p23_es_dep_def] >>
  simp[frame_fresh_def, frame_tx_rel_def, world_rel_def,
       deploy_target_fresh_rel_def, initial_machine_state_def, initial_context_def,
       initial_msg_params_def, p23_deploy_tx_def, vyperContextTheory.empty_call_txn_def] >>
  simp[tx_block_fields_rel_def, p23_tx_params_def, loweringStateRelDefsTheory.tx_env_ok_def,
       account_empty_def, value_transfer_ok_def, accounts_after_transfer_def,
       vfmExecutionTheory.transfer_value_def, increment_nonce_def, clear_storage_def, lookup_account_def,
       update_account_def, combinTheory.APPLY_UPDATE_THM, empty_accounts_def,
       empty_account_state_def, layouts_agree_def, p23_tops_def,
       p23_dep_rollback_def, bind_arguments_def, listTheory.REV_DEF,
       FUN_EQ_THM] >>
  rw[combinTheory.APPLY_UPDATE_THM] >> gvs[]
QED

Theorem factory_create_nonvacuity:
  ts (2w:address) = empty_storage /\ ts 1w <> empty_storage ==>
  ?factory es am.
    proceed_create 1w 2w 1 p23_deploy_bc 1000000 factory = (INL (),es) /\
    deploy_entry_rel p23_tops p23_deploy_bc am ^tx es /\
    LENGTH factory.contexts = 1 /\ LENGTH es.contexts = 2 /\
    (FST (HD factory.contexts)).msgParams.callee = 1w /\
    (FST (HD es.contexts)).msgParams.outputTo = Code 2w /\
    es.rollback.tStorage = factory.rollback.tStorage /\
    es.rollback.tStorage 2w = empty_storage /\
    es.rollback.tStorage 1w <> empty_storage /\
    (lookup_account 2w es.rollback.accounts).balance = 1 /\
    (lookup_account 1w es.rollback.accounts).balance = 0 /\
    (lookup_account 1w (SND (HD es.contexts)).accounts).nonce = 1
Proof
  strip_tac >>
  qexistsl_tac [`^factory`, `^entered`, `^am`] >>
  simp[factory_proceed_create, factory_proceed_create_entry,
       factory_proceed_create_value,
       initial_context_def, initial_msg_params_def, p23_es_dep_def, p23_frame_def]
QED

end
