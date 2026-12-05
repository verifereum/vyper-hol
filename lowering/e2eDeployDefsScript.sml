(* PLAN 5.11 / D28: single-frame creation boundary, NOT a deployment proof.
 * TOP-LEVEL: constructor_args_encode, constructor_call_free, deploy_typing_ok,
 * deploy_storage_ok, deploy_state_rel, deploy_result_rel, deploy_call_result_rel.
 * Helpers: constructor_call_root, deploy_evaluation_context.
 * DAG: e2eDefs + syntax traversal + source entry readiness -> e2eDeployDefs;
 * e2eDeployDefs -> clean e2eDeployChecks and e2eCorrectness's planned admission.
 * No dependency on e2eCorrectness or an admitted deployment theory.
 *)
Theory e2eDeployDefs
Ancestors
  e2eDefs supportedStmtTraverse vyperTypeEntryReadiness
  vyperTypeContractSoundness vyperTypeDeploymentSoundness
  vyperTypeDeploymentMachine vyperTypeInvariants vyperTypeInitialState
  vyperTypeContractModes[qualified]
  vyperStorageLayoutSafety
  vyperInterpreter vyperABI vfmExecution vfmExecutionProp frameOutcome
  list immutableSectionRel compileEnv callTrace vyperStorageFootprint

(* ===== Canonical constructor ABI and syntactic Call exclusion ===== *)

Definition constructor_args_encode_def:
  constructor_args_encode tops tx bs <=>
    ?mut args body abi_vals.
      vyperInterpreter$lookup_function NONE "__init__" Deploy tops =
        SOME (mut, F, args, [], NoneT, body) /\
      LENGTH tx.args = LENGTH args /\
      IS_SOME (bind_arguments (type_env tops) args tx.args) /\
      vyper_to_abi_list (type_env tops) (MAP SND args) tx.args = SOME abi_vals /\
      bs = enc (Tuple (vyper_to_abi_types (type_env tops) (MAP SND args)))
               (ListV abi_vals)
End

(* All Call constructors, not just external calls or effectful roots, and the
 * precompile builtins (sha256, ecrecover, ecadd, ecmul): the constructor
 * source runs without the call oracle, while the EVM can fail their
 * STATICCALL for lack of gas. The existing total traversal inspects nested
 * statements, assignment indices, assert/raise reasons and expression
 * children, even in unsupported syntax. Pop and the other builtins remain
 * admitted by this test.
 *)
Definition constructor_call_root_def:
  constructor_call_root e <=>
    case e of
      Call ty target args default => T
    | Builtin ty bt args => precompile_builtin bt
    | _ => F
End

Definition constructor_call_free_def:
  constructor_call_free tops <=>
    !mut nr args dflts ret body.
      vyperInterpreter$lookup_function NONE "__init__" Deploy tops =
        SOME (mut, nr, args, dflts, ret, body) ==>
      ~supported_stmts_expr_exists constructor_call_root body
End

(* ===== The actual load_contract deployment context ===== *)

Definition deploy_evaluation_context_def:
  deploy_evaluation_context tops am tx =
    initial_evaluation_context ((tx.target, [(NONE, tops)]) :: am.sources)
      am.layouts (tx with created_in_tx := T) NONE with in_deploy := T
End

(* The constructor runs with created_in_tx set; the value transfer reads none
   of it. *)
Theorem value_transfer_created_in_tx:
  (value_transfer_ok (tx with created_in_tx := c) accs <=>
   value_transfer_ok tx accs) /\
  accounts_after_transfer (tx with created_in_tx := c) accs =
  accounts_after_transfer tx accs
Proof
  simp[value_transfer_ok_def, accounts_after_transfer_def]
QED

(* The deployment check and well-typed inputs supply both checker artifacts,
 * initial immutables and pre-constant readiness for load_contract
 * (deploy_typing_ok_constants_ready).
 *)
Definition deploy_typing_ok_def:
  deploy_typing_ok tops am tx <=>
    ?deploy_art.
      check_contract T am.layouts tx.target [(NONE, tops)] = SOME deploy_art /\
      machine_well_typed am /\ call_tx_well_typed tx
End

Theorem deploy_typing_ok_vtype_keys_distinct:
  deploy_typing_ok tops am tx ==>
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops))
Proof
  rw[deploy_typing_ok_def] >>
  `contract_namespaces_ok F [(NONE,tops)]` by
    metis_tac[vyperTypeContractStaticMapsTheory.check_contract_runtime_namespaces] >>
  drule vyperTypeContractStaticMapsTheory.contract_namespaces_ok_module_toplevel_vtype_keys >>
  disch_then (qspecl_then [`tops`, `NONE:num option`] mp_tac) >> simp[]
QED

Theorem deploy_typing_ok_constants_ready:
  deploy_typing_ok tops am tx <=>
    ?deploy_art runtime_art imms.
      check_contract T am.layouts tx.target [(NONE, tops)] = SOME deploy_art /\
      check_contract F am.layouts tx.target [(NONE, tops)] = SOME runtime_art /\
      machine_well_typed am /\ call_tx_well_typed tx /\
      initial_immutables (type_env_all_modules [(NONE, tops)]) [(NONE, tops)] =
        SOME imms /\
      checked_deployment_constants_ready (deploy_evaluation_context tops am tx)
        (am with <| immutables updated_by CONS (tx.target, imms);
                    exports updated_by CONS (tx.target, []) |>)
        tx.target [(NONE, tops)]
Proof
  simp[deploy_typing_ok_def] >> eq_tac >> strip_tac >- (
    drule check_contract_initial_immutables >> strip_tac >>
    drule_then strip_assume_tac
      vyperTypeContractModesTheory.check_contract_deploy_implies_runtime >>
    qexistsl [`deploy_art`, `runtime_art`, `imms`] >> simp[] >>
    `context_well_typed (deploy_evaluation_context tops am tx)` by
      gvs[deploy_evaluation_context_def, call_tx_well_typed_def,
          context_well_typed_def, initial_evaluation_context_def] >>
    mp_tac (Q.INST [`exps` |-> `[]`, `mods` |-> `[(NONE,tops)]`,
                    `cx` |-> `deploy_evaluation_context tops am tx`]
              checked_constructor_constants_ready) >>
    impl_tac >- gvs[deploy_evaluation_context_def] >>
    simp[]) >>
  metis_tac[]
QED

(* The finite storage guard for the constructor run at callee outcomes os and
   gas observations gs:
   the roots it touches fit the slot space, are pairwise equal or disjoint,
   miss the lock slots, and decode in the starting state and in every
   backend the run adopts. *)
Definition deploy_storage_ok_def:
  deploy_storage_ok tops am tx os gs <=>
    let cx = deploy_evaluation_context tops am tx in
    let obs = SND (load_contract_trace (SOME os) gs am tx [(NONE, tops)] []) in
    let (regions, locks) = storage_trace_horizon obs in
      storage_roots_fit obs /\ regions_consistent regions /\
      storage_locks_separated regions locks /\
      storage_well_formed_on cx (initial_state am []) regions /\
      storage_trace_backends_well_formed cx regions obs
End

(* ===== Fresh creation frame, live entry-transfer accounts ===== *)

Definition deploy_state_rel_def:
  deploy_state_rel tops deploy_bc am tx es <=>
    ?ctxt rb rest args_bytes.
      es.contexts = (ctxt, rb) :: rest /\
      wf_state es /\ returndata_bounded es /\ balance_bounded (2 ** 256 - 1) es /\
      (?d. es.msdomain = Collect d) /\
      account_empty (lookup_account tx.target es.originalAccounts) /\
      ctxt.jumpDest = NONE /\ ~ctxt.msgParams.static /\
      ctxt.msgParams.outputTo = Code tx.target /\
      ctxt.msgParams.code = deploy_bc ++ args_bytes /\
      tx.code = ctxt.msgParams.code /\
      ctxt.msgParams.parsed = parse_code 0 FEMPTY (deploy_bc ++ args_bytes) /\
      buffer_to_list ctxt.msgParams.data = [] /\
      tx.calldata = [] /\
      constructor_args_encode tops tx args_bytes /\
      ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\
      ctxt.returnData = [] /\ buffer_to_list ctxt.memory = [] /\
      value_transfer_ok tx am.accounts /\
      es.rollback.accounts = accounts_after_transfer tx am.accounts /\
      es.rollback.tStorage = am.tStorage /\ am.logs = [] /\
      es.rollback.toDelete = am.pending_deletions /\
      ctxt.msgParams.caller = tx.sender /\ ctxt.msgParams.callee = tx.target /\
      ctxt.msgParams.value = tx.value /\
      tx_block_fields_rel tx es.txParams /\
      tx.function_name = "__init__" /\ ~tx.is_static /\ tx.created_in_tx /\
      ALOOKUP am.sources tx.target = NONE /\ layouts_agree tops am tx
End

Theorem deploy_state_rel_single_frame:
  (?ctxt rb args_bytes.
      es.contexts = [(ctxt, rb)] /\
      wf_state es /\ balance_bounded (2 ** 256 - 1) es /\
      (?d. es.msdomain = Collect d) /\
      account_empty (lookup_account tx.target es.originalAccounts) /\
      ctxt.jumpDest = NONE /\ ~ctxt.msgParams.static /\
      ctxt.msgParams.outputTo = Code tx.target /\
      ctxt.msgParams.code = deploy_bc ++ args_bytes /\
      tx.code = ctxt.msgParams.code /\
      ctxt.msgParams.parsed = parse_code 0 FEMPTY (deploy_bc ++ args_bytes) /\
      buffer_to_list ctxt.msgParams.data = [] /\
      tx.calldata = [] /\
      constructor_args_encode tops tx args_bytes /\
      ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\
      ctxt.returnData = [] /\ buffer_to_list ctxt.memory = [] /\
      value_transfer_ok tx am.accounts /\
      es.rollback.accounts = accounts_after_transfer tx am.accounts /\
      es.rollback.tStorage = am.tStorage /\ am.logs = [] /\
      es.rollback.toDelete = am.pending_deletions /\
      ctxt.msgParams.caller = tx.sender /\ ctxt.msgParams.callee = tx.target /\
      ctxt.msgParams.value = tx.value /\
      tx_block_fields_rel tx es.txParams /\
      tx.function_name = "__init__" /\ ~tx.is_static /\ tx.created_in_tx /\
      ALOOKUP am.sources tx.target = NONE /\ layouts_agree tops am tx) ==>
  deploy_state_rel tops deploy_bc am tx es /\ LENGTH es.contexts = 1
Proof
  strip_tac >> conj_tac
  >- (PURE_REWRITE_TAC[deploy_state_rel_def] >>
      qexistsl_tac [`ctxt`, `rb`, `[]`, `args_bytes`] >>
      simp[vfmReturndataBoundTheory.returndata_bounded_def]) >>
  simp[]
QED

(* The constructor starts with empty return data. The entry relation also
   bounds returndata in any suspended frames and bounds account balances. *)
Theorem deploy_state_rel_call_outcomes_ok:
  deploy_state_rel tops deploy_bc am tx es ==>
  call_outcomes_ok am tx (MAP SND (call_trace es))
Proof
  strip_tac >>
  REWRITE_TAC[call_outcomes_ok_def] >>
  irule call_trace_outcomes_bounded >>
  gvs[deploy_state_rel_def, evm_state_ok_def,
      vfmReturndataBoundTheory.returndata_bounded_def]
QED

(* ===== Creation result cases ===== *)

(* Source installation is not EVM bytecode installation. On success the
 * deposited code is read before the pending deletions (a constructor's
 * delegate callee may self-destruct the new account); accounts are compared
 * after the deletions with the target's code masked to the source's, modulo
 * the storage bytes dead within the horizon H of the constructor run's
 * storage observations (accounts_agree), as are transient storage and the
 * outgoing call requests. Logs are compared concretely, as on the call side.
 *)
Definition deploy_result_rel_def:
  deploy_result_rel H tops runtime_bc tx es r es' src <=>
    case src of
      INL (am', rqs) =>
        if ALOOKUP am'.sources tx.target = NONE then
          (* the constructor self-destructed: no source installed, no code
             deposited *)
          frame_outcome es r es' NONE [] am'.logs /\
          (lookup_account tx.target es'.rollback.accounts).code = [] /\
          MEM tx.target es'.rollback.toDelete /\
          effects_agree H tx (am', rqs) es es'
        else
          let code = (lookup_account tx.target es'.rollback.accounts).code in
          installed_code_rel tops runtime_bc (account_immutables am' tx.target) code /\
          frame_outcome es r es' NONE code am'.logs /\
          accounts_agree H tx.target am'.accounts
            (process_deletions es'.rollback.toDelete
               (update_account tx.target
                  (lookup_account tx.target es'.rollback.accounts with
                     code := (lookup_account tx.target am'.accounts).code)
                  es'.rollback.accounts)) /\
          transient_agree H tx.target am'.tStorage es'.rollback.tStorage /\
          LIST_REL (request_agree H tx.target) rqs (call_requests es)
    | INR exc => exception_outcome_rel exc es r es'
End

(* The deployment relation at every gas filling, with the source run on the
   frame's own callee outcomes: where the constructor run's finite storage
   guard holds, its result relates at the run's own horizon. *)
Definition deploy_call_result_rel_def:
  deploy_call_result_rel tops runtime_bc am tx es r es' <=>
    let os = MAP SND (call_trace es) in
    gas_readings_rel (gas_readings es)
      (\gs. deploy_storage_ok tops am tx os gs ==>
            deploy_result_rel
              (storage_trace_horizon
                 (SND (load_contract_trace (SOME os) gs am tx [(NONE, tops)] [])))
              tops runtime_bc tx es r es'
              (load_contract (SOME os) gs am tx [(NONE, tops)] []))
End

