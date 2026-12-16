(* Focused PLAN 5.5 contract checks, not a satisfiability/correctness producer.
   In particular no run_call trace correctness or S1-S3 is assumed here. *)
Theory e2eBoundaryTest
Ancestors
  e2eDefs frameOutcome callTrace
  vyperInterpreter vyperContext vyperState vyperABI vyperAST vyperValue vyperCalldata
  vyperTypeContractSoundness vyperTypeInitialState vyperTypeContract
  vyperStorageLayoutSafety vyperRuntimeAccounts
  supportedProgram supportedDecls contractABI selectorDispatch
  vfmState[ignore_grammar] vfmExecution[ignore_grammar]
  list alist option pair words
Libs wordsLib cv_transLib

val _ = Parse.hide "body";

(* ===== Entry transfer is the actual source operation ===== *)
Theorem entry_transfer_source_effect:
  ~tx.is_delegate /\ value_transfer_ok tx st.accounts ==>
  vyperInterpreter$transfer_value tx.sender tx.target tx.value st =
    (INL (), st with accounts := accounts_after_transfer tx st.accounts)
Proof
  rw[value_transfer_ok_def, accounts_after_transfer_def,
     vyperInterpreterTheory.transfer_value_def,
     vyperStateTheory.bind_def, vyperStateTheory.ignore_bind_def,
     vyperStateTheory.return_def, vyperStateTheory.get_accounts_def,
     vyperStateTheory.check_def, vyperStateTheory.assert_def,
     vyperStateTheory.update_accounts_def] >>
  gvs[evaluation_state_component_equality]
QED

Theorem entry_transfer_degenerate:
  (tx.value = 0 \/ tx.sender = tx.target \/ tx.is_delegate) ==>
  value_transfer_ok tx accounts /\ accounts_after_transfer tx accounts = accounts
Proof
  simp[value_transfer_ok_def, accounts_after_transfer_def] >> metis_tac[]
QED

Theorem entry_transfer_balance_bounds:
  tx.value <> 0 /\ tx.sender <> tx.target /\ ~tx.is_delegate ==>
  (value_transfer_ok tx accounts <=>
    tx.value <= (lookup_account tx.sender accounts).balance /\
    (lookup_account tx.target accounts).balance + tx.value < 2 ** 256)
Proof
  simp[value_transfer_ok_def]
QED

(* One combined observation, not a per-field projection API. The saved
   snapshot rb is deliberately unconstrained by the account equality. *)
Theorem boundary_live_and_fresh:
  call_state_rel tops code am tx es ==>
  es.rollback.accounts = accounts_after_transfer tx am.accounts /\
  es.rollback.tStorage = am.tStorage /\ am.logs = [] /\
  source_deployment_rel tops am tx /\ tx_block_fields_rel tx es.txParams /\
  ?ctxt rb rest.
    es.contexts = (ctxt,rb)::rest /\
    ctxt.msgParams.static = tx.is_static /\ ctxt.jumpDest = NONE /\
    ctxt.pc = 0 /\ ctxt.stack = [] /\ ctxt.logs = [] /\
    buffer_to_list ctxt.memory = [] /\ ctxt.returnData = [] /\
    installed_code_rel tops code (account_immutables am tx.target)
      ctxt.msgParams.code /\
    ctxt.msgParams.parsed = parse_code 0 FEMPTY ctxt.msgParams.code /\
    LENGTH ctxt.msgParams.code <= 24576
Proof
  strip_tac >>
  drule call_state_rel_parsed >> strip_tac >>
  drule call_state_rel_code_length >> strip_tac >>
  fs[call_state_rel_def, frame_fresh_def, frame_tx_rel_def, world_rel_def] >>
  qpat_x_assum `es.contexts = _` (fn th => gvs[th])
QED

Theorem block_environment_bounds:
  tx_block_fields_rel tx tp ==>
  tx.block_number <> 0 /\ tx.block_number < 2 ** 255 /\
  MIN 256 tx.block_number <= LENGTH tx.block_hashes /\
  LENGTH tx.block_hashes <= 256 /\
  tp.prevRandao = n2w tx.prev_randao /\ tx.block_hashes = TAKE 256 tp.prevHashes
Proof
  simp[tx_block_fields_rel_def, loweringStateRelDefsTheory.tx_env_ok_def]
QED

Theorem boundary_pending_deletions:
  call_state_rel tops code am tx es ==>
  es.rollback.toDelete = am.pending_deletions
Proof
  simp[call_state_rel_def, frame_fresh_def, frame_tx_rel_def,
       world_rel_def] >> metis_tac[]
QED

Theorem no_genesis_or_unbounded_hash_environment:
  ~tx_env_ok (tx with block_number := 0) /\
  ~tx_env_ok (tx with block_number := 2 ** 255) /\
  (LENGTH hashes > 256 ==> ~tx_env_ok (tx with block_hashes := hashes)) /\
  (MIN 256 tx.block_number > LENGTH hashes ==>
    ~tx_env_ok (tx with block_hashes := hashes))
Proof
  simp[loweringStateRelDefsTheory.tx_env_ok_def, arithmeticTheory.MIN_DEF] >> rw[] >> decide_tac
QED

(* ===== Exact source module/layout and independent hypotheses ===== *)
Theorem deployed_main_module_exact:
  source_deployment_rel tops am tx <=>
  ALOOKUP am.sources tx.target = SOME [(NONE,tops)] /\
  (ALOOKUP am.exports tx.target = NONE \/
   ALOOKUP am.exports tx.target = SOME []) /\ layouts_agree tops am tx
Proof
  simp[source_deployment_rel_def]
QED

Theorem declared_layout_slots:
  layouts_agree
    [VariableDecl Private Storage "s" ty (SOME 7);
     VariableDecl Private Transient "t" ty (SOME 9);
     HashMapDecl Private F "m" kt (Type ty) (SOME 11)] am tx <=>
  let (sl,tl) = case ALOOKUP am.layouts tx.target of
                 NONE => ([],[]) | SOME p => p in
    ALOOKUP sl (NONE,"s") = SOME 7 /\
    ALOOKUP tl (NONE,"t") = SOME 9 /\
    ALOOKUP sl (NONE,"m") = SOME 11
Proof
  simp[layouts_agree_def] >>
  Cases_on `ALOOKUP am.layouts tx.target` >> simp[] >>
  PairCases_on `x` >> simp[]
QED

Theorem typing_and_storage_contracts:
  (source_typing_ok tops am tx <=>
    ?art cenv.
      check_contract F am.layouts tx.target [(NONE, tops)] = SOME art /\
      global_cells_typed tops art.cta_bare_globals (account_immutables am tx.target) /\
      constants_fold_module [(NONE, tops)] (account_immutables am tx.target) NONE tops FEMPTY = SOME cenv /\
      cenv SUBMAP get_source_immutables NONE (account_immutables am tx.target) /\
      machine_well_typed am /\ call_tx_well_typed tx) /\
  (call_storage_ok am tx os gs <=>
    let cx = initial_evaluation_context am.sources am.layouts tx NONE in
    let obs = source_storage_trace am tx os gs in
    let (regions, locks) = storage_trace_horizon obs in
      storage_roots_fit obs /\ regions_consistent regions /\
      storage_locks_separated regions locks /\
      storage_well_formed_on cx (initial_state am []) regions /\
      storage_trace_backends_well_formed cx regions obs)
Proof
  simp[source_typing_ok_def, call_storage_ok_def]
QED

Theorem outcome_guard_success_only:
  call_outcomes_ok am tx [] /\
  (call_outcomes_ok am tx [co with co_success := F] <=>
    LENGTH co.co_returnData < dimword(:256) /\
    accounts_runtime_well_typed co.co_accounts) /\
  (call_outcomes_ok am tx [co with co_success := T] <=>
    LENGTH co.co_returnData < dimword(:256) /\
    accounts_runtime_well_typed co.co_accounts) /\
  (call_outcomes_ok am tx (xs ++ ys) <=>
    call_outcomes_ok am tx xs /\ call_outcomes_ok am tx ys)
Proof
  simp[call_outcomes_ok_def, EVERY_APPEND]
QED

(* ===== Exact lookup/bind; no default/fallback relaxation ===== *)
Theorem valid_call_exact_arguments:
  valid_vyper_call tops tx calldata ret ==>
  tx.function_name <> "__default__" /\
  ?mut args body.
    vyperInterpreter$lookup_function NONE tx.function_name External tops =
      SOME (mut,F,args,[],ret,body) /\
    LENGTH tx.args = LENGTH args /\
    IS_SOME (bind_arguments (type_env tops) args tx.args) /\
    calldata_encodes (type_env tops) tx.function_name (MAP SND args)
      tx.args calldata
Proof
  simp[valid_vyper_call_def] >> metis_tac[]
QED

Theorem fallback_not_valid_call:
  ~valid_vyper_call tops (tx with function_name := "__default__") calldata ret
Proof
  simp[valid_vyper_call_def]
QED

Theorem invalid_entry_shapes_rejected:
  ~valid_vyper_call
    [FunctionDecl External Nonpayable F F "f" [("a",BaseT (UintT 256))] [] NoneT []]
    (empty_call_txn with function_name := "f") calldata ret /\
  ~valid_vyper_call
    [FunctionDecl External Nonpayable F F "f" [("a",BaseT (UintT 256))]
      [Literal (BaseT (UintT 256)) (IntL 1)] NoneT []]
    (empty_call_txn with <|function_name := "f"; args := [IntV 1]|>) calldata ret /\
  ~valid_vyper_call
    [FunctionDecl External Nonpayable T F "f" [] [] NoneT []]
    (empty_call_txn with function_name := "f") calldata ret /\
  ~valid_vyper_call
    [FunctionDecl External Nonpayable F F "f" [("a",BaseT (UintT 256))] [] NoneT []]
    (empty_call_txn with <|function_name := "f"; args := [BoolV T]|>) calldata ret
Proof
  simp[valid_vyper_call_def, vyperInterpreterTheory.lookup_function_def,
       empty_call_txn_def, bind_arguments_def, vyperValueTheory.evaluate_type_def,
       vyperValueOperationTheory.safe_cast_def]
QED

(* ===== Raw calldata dispatch through the source boundary ===== *)
val dispatch_entry =
  ``FunctionDecl External Nonpayable F F "f"
      [("a",BaseT (UintT 8))] [] NoneT []``
val dispatch_default =
  ``FunctionDecl External Payable F F "__default__" [] [] NoneT []``
val dispatch_selector = ``[0x31w;0x20w;0xd4w;0x34w] : word8 list``

Triviality dispatch_method_id:
  vyperABIEntries$abi_method_id FEMPTY "f" [BaseT (UintT 8)] = 0x3120d434
Proof
  CONV_TAC cv_eval
QED

Theorem calldata_dispatch_decodes_exact_head:
  calldata_dispatch [^dispatch_entry; ^dispatch_default]
    (^dispatch_selector ++ cd_example_word 255) = SOME ("f", [IntV 255])
Proof
  computeLib.RESTR_EVAL_TAC [``vyperABIEntries$abi_method_id``] >>
  simp[dispatch_method_id] >> EVAL_TAC
QED

Theorem calldata_dispatch_miss_and_short_fallback:
  calldata_dispatch [^dispatch_entry] [0w;0w;0w;0w] = NONE /\
  calldata_dispatch [^dispatch_entry; ^dispatch_default] [0w;0w;0w;0w] =
    SOME ("__default__", []) /\
  calldata_dispatch [^dispatch_entry; ^dispatch_default]
    (TAKE 3 ^dispatch_selector) = SOME ("__default__", [])
Proof
  rpt conj_tac >>
  computeLib.RESTR_EVAL_TAC [``vyperABIEntries$abi_method_id``] >>
  simp[dispatch_method_id] >> EVAL_TAC
QED

Theorem calldata_dispatch_bad_head_or_argument_rejects:
  calldata_dispatch [^dispatch_entry; ^dispatch_default]
    (^dispatch_selector ++ TAKE 31 (cd_example_word 255)) = NONE /\
  calldata_dispatch [^dispatch_entry; ^dispatch_default]
    (^dispatch_selector ++ cd_example_word 256) = NONE
Proof
  rpt conj_tac >>
  computeLib.RESTR_EVAL_TAC [``vyperABIEntries$abi_method_id``] >>
  simp[dispatch_method_id] >> EVAL_TAC
QED

(* The compiler packages the same getter that source lookup selects. *)
Theorem source_lookup_getter_supported:
  EVERY (\tops.
    vyperInterpreter$lookup_function NONE "g" External tops =
      SOME (View,F,[],[],BaseT (UintT 256),
        [Return (SOME (TopLevelName (BaseT (UintT 256)) (NONE,"g")))]) /\
    supported_program tops)
    [[VariableDecl (Public F) Storage "g" (BaseT (UintT 256)) (SOME 0);
      EventDecl "Batch" [(("values",ArrayT (BaseT (UintT 256)) (Dynamic 4)),F)]]]
Proof
  simp_tac bool_ss [listTheory.EVERY_DEF, AND_CLAUSES] >>
  conj_tac
  >- simp[vyperInterpreterTheory.lookup_function_def,
          vyperGetterTheory.variable_getter_def, is_ArrayT_def] >>
  simp[supported_program_def, supported_declaration_body_def,
       supported_internal_function_names_def, public_constant_getter_bases_def,
       constSubstTheory.module_consts_env_def] >>
  conj_tac
  >- (simp[supported_declaration_headers_def, supported_declaration_header_def,
          supportedTypesTheory.supported_storage_type_def] >>
      ntac 3 (simp[Once supportedTypesTheory.supported_nested_type_def,
                   supportedTypesTheory.supported_event_leaf_type_def,
                   supportedTypesTheory.supported_scalar_type_def,
                   supportedTypesTheory.supported_word_type_def,
                   supportedTypesTheory.supported_int_width_def])) >>
  simp[supportedNamesTheory.supported_declaration_names_def,
       supportedNamesTheory.supported_function_names_def,
       supportedNamesTheory.supported_event_names_def,
       supportedNamesTheory.supported_function_header_names_def] >>
  simp[supportedNamesTheory.supported_selectors_distinct_def,
       compileVyperTheory.classify_functions_def,
       compileVyperTheory.classify_function_def,
       compileVyperTheory.public_getters_def, compileVyperTheory.public_getter_def,
       vyperGetterTheory.variable_getter_def, is_ArrayT_def,
       constSubstTheory.module_consts_env_def, constSubstTheory.subst_consts_fn_empty,
       compileVyperTheory.build_selectors_def]
QED

(* ===== Canonical external ABI wrapping ===== *)
Theorem raw_return_is_unwrapped:
  tx_return_bytes
    [FunctionDecl External Pure F T "raw" [] []
       (BaseT (BytesT (Dynamic 8))) []]
    (tx with function_name := "raw")
    (vyperValue$BytesV [1w; 2w]) out <=>
  out = [1w; 2w]
Proof
  simp[tx_return_bytes_def, lookup_raw_return_or_F_def,
       lookup_raw_return_def, vyperValueTheory.raw_return_bytes_def] >>
  metis_tac[]
QED

Theorem no_return_is_empty:
  return_bytes tops NoneT v out <=> out = []
Proof
  simp[return_bytes_def]
QED

Theorem dynamic_return_is_wrapped:
  return_bytes tops (BaseT (StringT 16)) (StringV "a") out <=>
  out = enc (Tuple [String]) (ListV [contractABI$BytesV [97w]])
Proof
  simp[return_bytes_def, needs_external_call_wrap_def] >> EVAL_TAC
QED

Theorem multi_tuple_return_is_unwrapped:
  return_bytes tops (TupleT [BaseT (UintT 256);BaseT BoolT])
    (ArrayV (TupleV [IntV 7;BoolV T])) out <=>
  out = enc (Tuple [Uint 256;Bool]) (ListV [NumV 7;NumV 1])
Proof
  simp[return_bytes_def, needs_external_call_wrap_def]
QED

Theorem singleton_tuple_return_is_wrapped:
  return_bytes tops (TupleT [BaseT (StringT 16)])
    (ArrayV (TupleV [StringV "a"])) out <=>
  out = enc (Tuple [Tuple [String]])
    (ListV [ListV [contractABI$BytesV [97w]]])
Proof
  simp[return_bytes_def, needs_external_call_wrap_def] >> EVAL_TAC
QED

Theorem dynamic_wrapping_differs_from_unwrapped_encoding:
  enc (Tuple [String]) (ListV [contractABI$BytesV [97w]]) <>
  enc String (contractABI$BytesV [97w])
Proof
  EVAL_TAC
QED

Theorem logs_are_ordered_concrete_events:
  logs_correspond info tenv addr source_logs evm_logs <=> source_logs = evm_logs
Proof
  `log_entry_corresponds info tenv addr = $=` by
    simp[FUN_EQ_THM, log_entry_corresponds_def] >>
  simp[logs_correspond_def, LIST_REL_eq]
QED

(* ===== Dynamic strictness: exact error only ===== *)
Definition dynamic_decode_program_def:
  dynamic_decode_program = [FunctionDecl External View F F "decode" [] [] NoneT
    [Expr (TypeBuiltin (BaseT (StringT 16)) (AbiDecode F)
      (BaseT (StringT 16)) [Literal (BaseT (BytesT (Dynamic 96))) (BytesL [])])]]
End

Theorem decoding_exemption_exact:
  (unspecified_behaviour_exempt dynamic_decode_program e <=>
    e = RuntimeError "transfer_value recipient overflow") /\
  unspecified_behaviour_exempt [] (RuntimeError "transfer_value recipient overflow") /\
  ~unspecified_behaviour_exempt dynamic_decode_program (RuntimeError "abi_decode invalid") /\
  ~unspecified_behaviour_exempt dynamic_decode_program (RuntimeError "abi_decode conversion") /\
  ~unspecified_behaviour_exempt dynamic_decode_program (TypeError "abi_decode invalid")
Proof
  simp[unspecified_behaviour_exempt_def]
QED

Theorem static_decode_does_not_exempt_invalid:
  ~unspecified_behaviour_exempt
    [FunctionDecl External View F F "decode" [] [] NoneT
      [Expr (TypeBuiltin (BaseT (UintT 256)) (AbiDecode F)
        (BaseT (UintT 256)) [Literal (BaseT (BytesT (Dynamic 32))) (BytesL [])])]]
    (RuntimeError "abi_decode invalid")
Proof
  simp[unspecified_behaviour_exempt_def, occurs_abi_decode_target_def,
    declaration_abi_decode_target_def,
    supportedStmtTraverseTheory.supported_stmt_expr_exists_def,
    supportedExprTraverseTheory.supported_expr_exists_def,
    expr_abi_decode_target_root_def]
QED

Theorem source_exemption_triple:
  (source_exempt tops (INR (Error e),am,rqs) <=> unspecified_behaviour_exempt tops e) /\
  ~source_exempt tops (INL v,am,rqs) /\
  ~source_exempt tops (INR (AssertException s),am,rqs) /\
  ~source_exempt tops (INR BreakException,am,rqs) /\
  ~source_exempt tops (INR ContinueException,am,rqs) /\
  ~source_exempt tops (INR HaltException,am,rqs) /\
  ~source_exempt tops (INR (ReturnException v),am,rqs)
Proof
  simp[source_exempt_def]
QED

(* ===== Result cases: success REQUESTS, not remaining OUTCOMES ===== *)
(* At fixed empty gas observations, effects use that run's finite horizon. *)
Theorem success_requires_requests_and_effects:
  call_external (SOME (MAP SND (call_trace es))) [] am tx = (INL v,am',rqs) /\
  cx = initial_evaluation_context am'.sources am'.layouts tx NONE /\
  H = storage_trace_horizon
    (source_storage_trace am tx (MAP SND (call_trace es)) []) ==>
  (call_result_rel_at [] tops am tx es r es' <=>
    ?out. frame_outcome es r es' NONE out am'.logs /\
      tx_return_bytes tops tx v out /\
      accounts_agree H cx.txn.target am'.accounts
        (process_deletions es'.rollback.toDelete es'.rollback.accounts) /\
      transient_agree H cx.txn.target am'.tStorage es'.rollback.tStorage /\
      LIST_REL (request_agree H cx.txn.target) rqs (call_requests es))
Proof
  strip_tac >>
  gvs[call_result_rel_at_def, effects_agree_def, initial_evaluation_context_def,
      AC CONJ_ASSOC CONJ_COMM]
QED

Theorem halt_requires_empty_success_and_effects:
  call_external (SOME (MAP SND (call_trace es))) [] am tx =
    (INR HaltException,am',rqs) /\
  cx = initial_evaluation_context am'.sources am'.layouts tx NONE /\
  H = storage_trace_horizon
    (source_storage_trace am tx (MAP SND (call_trace es)) []) ==>
  (call_result_rel_at [] tops am tx es r es' <=>
    frame_outcome es r es' NONE [] am'.logs /\
      accounts_agree H cx.txn.target am'.accounts
        (process_deletions es'.rollback.toDelete es'.rollback.accounts) /\
      transient_agree H cx.txn.target am'.tStorage es'.rollback.tStorage /\
      LIST_REL (request_agree H cx.txn.target) rqs (call_requests es))
Proof
  strip_tac >>
  gvs[call_result_rel_at_def, effects_agree_def, initial_evaluation_context_def]
QED

Theorem assert_result_does_not_compare_requests:
  call_external (SOME (MAP SND (call_trace es))) [] am tx =
    (INR (AssertException s),am',rqs) ==>
  (call_result_rel_at [] tops am tx es r es' <=>
    ?exc out lgs. frame_outcome es r es' (SOME exc) out lgs /\
      ((exc = Reverted /\ frame_raises es Reverted) \/
       s = "UNREACHABLE"))
Proof
  simp[call_result_rel_at_def, exception_outcome_rel_def]
QED

Theorem error_result_only_exact_exemption_or_failure:
  call_external (SOME (MAP SND (call_trace es))) [] am tx = (INR (Error e),am',rqs) ==>
  (call_result_rel_at [] tops am tx es r es' <=>
    ?exc out lgs. frame_outcome es r es' (SOME exc) out lgs /\
                  (!d. e = RevertData d ==>
                       exc = Reverted /\ frame_raises es Reverted /\ out = d))
Proof
  simp[call_result_rel_at_def, exception_outcome_rel_def]
QED

Theorem escaped_control_is_not_related:
  (call_external (SOME (MAP SND (call_trace es))) [] am tx =
     (INR BreakException,am',rqs) ==>
     ~call_result_rel_at [] tops am tx es r es') /\
  (call_external (SOME (MAP SND (call_trace es))) [] am tx =
     (INR ContinueException,am',rqs) ==>
     ~call_result_rel_at [] tops am tx es r es') /\
  (call_external (SOME (MAP SND (call_trace es))) [] am tx =
     (INR (ReturnException v),am',rqs) ==>
     ~call_result_rel_at [] tops am tx es r es')
Proof
  simp[call_result_rel_at_def, exception_outcome_rel_def]
QED
