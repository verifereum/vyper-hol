Theory createRulesSourceCutTrialDynamic
Ancestors
  compileVyper vyperCompiler moduleLowering compileEnv vyperAST
  venomInst venomCompilerTypes list alist integer_word finite_map
  vyperCreate vyperCallOutcome vyperState vyperValue extCallOracle
  vyperStorageFootprint vyperStorageTrace
Libs finite_mapLib computeLib intReduce

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val array_ty = ``ArrayT (BaseT AddressT) (Dynamic 4)``
val args = ``[("t",BaseT AddressT); ("i",BaseT (UintT 256)); ("a",^array_ty)]``
val stmts = ``[Assert (Builtin (BaseT BoolT) (Bop NotEq)
       [Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F F [])
          [Name (BaseT AddressT) "t"; Literal (BaseT (UintT 256)) (IntL 0)] NONE;
        Subscript (BaseT AddressT) (Name ^array_ty "a") (Name (BaseT (UintT 256)) "i")])
       AssertBare]``
val witness = ``[FunctionDecl External Nonpayable F F "g" ^args [] NoneT ^stmts]``

val package = ``package_external_fn ^witness T (K global_nonreentrant_slot)
  (Nonpayable, F, F, "g", ^args, [], NoneT, ^stmts)``
val state = ``SND (compile_external_fn_bodies [^package] (initial_compile_state "__entry"))``
val blocks = ``REVERSE ((^state).cs_blocks) ++
  [<|bb_label := (^state).cs_current_bb; bb_instructions := (^state).cs_current_insts|>]``

Theorem rt_dyn_cmp_external_body_has_create:
  EXISTS (\bb. EXISTS (\i. i.inst_opcode = CREATE) bb.bb_instructions) ^blocks
Proof
  EVAL_TAC
QED

val instructions = EVAL ``MAP (\bb. (bb.bb_label, MAP
  (\i. (i.inst_opcode, i.inst_operands, i.inst_outputs)) bb.bb_instructions)) ^blocks``
val _ = save_thm ("rt_dyn_cmp_raw_body", instructions)
val _ = print_thm instructions

(* The synthetic failure adopts the live backend. Checking that backend at
   H is the obligation needed to extend validity to the two new observations. *)
Theorem soft_create_source_preserves_live_horizon:
  rq = create_outcome_request CreateCall value code ee /\
  accounts_runtime_well_typed ee.accounts /\
  valid_horizon cx st0 H ee.storage_trace /\
  storage_well_formed_on cx ee (FST H) ==>
  ?ef. create_oracle_result NONE value code F
        (ee with outcomes := SOME [failed_outcome rq]) =
          (INL (Value (AddressV 0w)), ef) /\
       ef.outcomes = SOME [] /\ ef.scopes = ee.scopes /\
       ef.accounts = ee.accounts /\ ef.tStorage = ee.tStorage /\
       ef.gas_obs = ee.gas_obs /\ ef.requests = ee.requests ++ [rq] /\
       ef.storage_trace = ee.storage_trace ++
         [StorageOutcome rq (failed_outcome rq); StorageBackend ee.accounts ee.tStorage] /\
       valid_horizon cx st0 H ef.storage_trace /\
       storage_well_formed_on cx ef (FST H)
Proof
  strip_tac >>
  qabbrev_tac `armed = ee with outcomes := SOME [failed_outcome rq]` >>
  qabbrev_tac `taken = ee with <|outcomes := SOME []; requests := ee.requests ++ [rq];
    storage_trace := ee.storage_trace ++ [StorageOutcome rq (failed_outcome rq)]|>` >>
  `rq = create_outcome_request CreateCall value code armed` by
    simp[Abbr `armed`, create_outcome_request_def] >>
  `take_create_outcome CreateCall value code armed = (INL (rq, failed_outcome rq), taken)` by
    (mp_tac (Q.INST [`st` |-> `armed`, `kind` |-> `CreateCall`, `value` |-> `value`,
         `initcode` |-> `code`, `outcome` |-> `failed_outcome rq`,
         `rest` |-> `[]`, `rq` |-> `rq`] take_create_outcome_ordinary) >>
     simp[Abbr `armed`, Abbr `taken`, failed_outcome_def, create_outcome_request_def]) >>
  qabbrev_tac `ef = taken with storage_trace := taken.storage_trace ++
      [StorageBackend ee.accounts ee.tStorage]` >>
  `adopt_call_outcome rq (failed_outcome rq) taken = (INL (),ef)` by
    (qpat_assum `rq = create_outcome_request _ _ _ ee` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[adopt_create_outcome_equation, Abbr `ef`, Abbr `taken`,
          create_outcome_request_def, failed_outcome_def, evaluation_state_component_equality]) >>
  qpat_x_assum `rq = create_outcome_request _ _ _ armed` kall_tac >>
  qpat_x_assum `rq = create_outcome_request _ _ _ ee` kall_tac >>
  `create_oracle_result NONE value code F armed = (INL (Value (AddressV 0w)), ef)` by
    (PURE_REWRITE_TAC[create_oracle_result_def] >>
     qpat_assum `take_create_outcome _ _ _ _ = _` (fn th => simp[th]) >>
     simp[failed_outcome_def]) >>
  qexists_tac `ef` >>
  qpat_x_assum `Abbrev (armed = _)`
    (fn th => PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[Abbr `ef`, Abbr `taken`] >>
  `storage_well_formed_on cx (empty_state with <|accounts := ee.accounts;
       tStorage := ee.tStorage|>) (FST H)` by
    (irule (iffRL storage_well_formed_on_backends) >> qexists_tac `ee` >> simp[]) >>
  fs[valid_horizon_def, storage_observations_ok_def,
     storage_trace_regions_def, storage_trace_locks_def, storage_roots_fit_def,
     storage_trace_backends_well_formed_def, EVERY_APPEND, MAP_APPEND, FLAT_APPEND] >>
  irule (iffRL storage_well_formed_on_backends) >> qexists_tac `ee` >> simp[]
QED
