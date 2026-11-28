Theory createRulesSourceCutTrialDynamic
Ancestors
  compileVyper vyperCompiler moduleLowering compileEnv vyperAST
  venomInst venomCompilerTypes list alist integer_word finite_map
  vyperCreate vyperCallOutcome vyperState vyperValue extCallOracle
  vyperStorageFootprint vyperStorageTrace
  exprLoweringProps loweringStateRelDefs exprSimHash venomState
  valueEncoding valueEncodingDefs valueEncodingProps memoryValueDefs words arithmetic
  bodyPtrDefs ptrDiscipline pred_set
  unitMemInv unitTransformDefs contextCodegenRel codegenRel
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

val exact_blocks = rhs (concl (EVAL blocks))
val exit_block = optionSyntax.dest_some
  (rhs (concl (EVAL ``lookup_block "@dec_dyn_exit_2" ^exact_blocks``)))
val element_load = rhs (concl (EVAL ``EL 19 (^exit_block).bb_instructions``))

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
       ef = ee with <|outcomes := SOME []; requests := ee.requests ++ [rq];
         storage_trace := ee.storage_trace ++
           [StorageOutcome rq (failed_outcome rq); StorageBackend ee.accounts ee.tStorage]|> /\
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
  simp[Abbr `ef`, Abbr `taken`] >> PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[] >>
  `storage_well_formed_on cx (empty_state with <|accounts := ee.accounts;
       tStorage := ee.tStorage|>) (FST H)` by
    (irule (iffRL storage_well_formed_on_backends) >> qexists_tac `ee` >> simp[]) >>
  fs[valid_horizon_def, storage_observations_ok_def,
     storage_trace_regions_def, storage_trace_locks_def, storage_roots_fit_def,
     storage_trace_backends_well_formed_def, EVERY_APPEND, MAP_APPEND, FLAT_APPEND] >>
  irule (iffRL storage_well_formed_on_backends) >> qexists_tac `ee` >> simp[]
QED

(* The live statement relation is the named premise at this seam. The two
   snapshots may differ outside H. Each side uses its own failed outcome. *)
Theorem soft_create_local_paired_post:
  stmt_state_rel H ctx f cenv cx ee s /\
  accounts_runtime_well_typed ee.accounts /\
  storage_well_formed_on cx ee (FST H) /\
  valid_horizon cx st0 H ee.storage_trace /\
  rq = create_outcome_request CreateCall value code ee /\
  request_agree H cx.txn.target rq rq' /\
  not_local_ptr cenv ee.scopes out ==>
  ?ef. create_oracle_result NONE value code F
         (ee with outcomes := SOME [failed_outcome rq]) = (INL (Value (AddressV 0w)), ef) /\
       stmt_state_rel H ctx f cenv cx ef
         (update_var out 0w (s with <|vs_outcomes := []; vs_requests := s.vs_requests ++ [rq'];
             vs_returndata := []; vs_inst_idx := SUC s.vs_inst_idx|>)) /\
       valid_horizon cx st0 H ef.storage_trace /\
       storage_well_formed_on cx ef (FST H) /\ ef.gas_obs = ee.gas_obs /\
       ef.scopes = ee.scopes
Proof
  strip_tac >> drule_all_then strip_assume_tac soft_create_source_preserves_live_horizon >>
  qexists_tac `ef` >> asm_rewrite_tac[] >>
  irule stmt_state_rel_update_var >> simp[] >>
  `stmt_state_rel H ctx f cenv cx ef
     (s with <|vs_outcomes := []; vs_requests := s.vs_requests ++ [rq']|>)` by
    (qpat_assum `ef = ee with <|outcomes := _; requests := _; storage_trace := _|>`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     irule stmt_state_rel_record_request >> asm_rewrite_tac[]) >>
  qabbrev_tac `post = s with <|vs_outcomes := []; vs_requests := s.vs_requests ++ [rq']|>` >>
  `s with <|vs_outcomes := []; vs_requests := s.vs_requests ++ [rq'];
     vs_returndata := []; vs_inst_idx := SUC s.vs_inst_idx|> =
   (post with vs_returndata := []) with vs_inst_idx := SUC s.vs_inst_idx` by
    simp[Abbr `post`] >>
  qpat_x_assum `ef = _` SUBST_ALL_TAC >>
  qpat_x_assum `rq = _` SUBST_ALL_TAC >>
  simp[stmt_state_rel_inst_idx, hash_returndata_state_rel]
QED

Theorem soft_create_runtime_ghost_post:
  ghost_inv_at D 0 NONE cenv cx ee G tn s /\ ef.scopes = ee.scopes /\
  cenv.ce_return_pc = NONE /\ not_local_ptr cenv ee.scopes out ==>
  ghost_inv_at D 0 NONE cenv cx ef (DRESTRICT G (COMPL {out}))
    (tn with <|t_var := tn.t_var |+ (out,{}); t_stor := {}; t_trans := {}|>)
    (update_var out 0w (s with <|vs_outcomes := []; vs_requests := s.vs_requests ++ [rq'];
        vs_returndata := []; vs_inst_idx := SUC s.vs_inst_idx|>))
Proof
  strip_tac >>
  qabbrev_tac `post = update_var out 0w (s with <|vs_outcomes := [];
     vs_requests := s.vs_requests ++ [rq']; vs_returndata := [];
     vs_inst_idx := SUC s.vs_inst_idx|>)` >>
  qabbrev_tac `tn' = tn with <|t_var := tn.t_var |+ (out,{}); t_stor := {}; t_trans := {}|>` >>
  `!p. p <> out ==> lookup_var p post = lookup_var p s` by
    simp[Abbr `post`, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  `!p k. p <> out ==>
     (ptr_covers (DRESTRICT G (COMPL {out})) tn' p post k <=> ptr_covers G tn p s k)` by
    simp[ptr_covers_def, Abbr `tn'`, op_taint_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  fs[ghost_inv_at_def, return_buf_ptr_def] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `p <> out` by metis_tac[not_local_ptr_def] >>
      qpat_x_assum `!n e p k. _ ==> _`
        (qspecl_then [`name`, `entry`, `p`, `sz`] mp_tac) >>
      simp[Abbr `tn'`, Abbr `post`, update_var_def, lookup_var_def, FLOOKUP_UPDATE]) >>
  fs[Abbr `tn'`, Abbr `post`, allocas_from_def, stor_taint_ok_at_def, update_var_def]
QED

Theorem rt_dyn_cmp_element_range_from_source_local:
  stmt_state_rel H ctx f cenv cx es s /\
  lookup_scopes "a" es.scopes = SOME entry /\
  entry.type = ArrayTV (BaseTV AddressT) (Dynamic 4) /\
  entry.value = ArrayV (DynArrayV elems) /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var p) 160) /\
  lookup_var p s = SOME addr /\
  w2n idx < w2n (mload (w2n addr) s) /\ s.vs_alloca_next < dimword (:256) ==>
  w2n (mload (w2n addr) s) = LENGTH elems /\ LENGTH elems <= 4 /\
  w2n (addr + 32w + idx * 32w) + 32 <= s.vs_alloca_next
Proof
  strip_tac >>
  fs[stmt_state_rel_def, state_rel_def] >>
  qpat_x_assum `local_ptrs_rel _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [local_ptrs_rel_def]) >>
  qpat_x_assum `!n e p k. lookup_scopes n _ = SOME e /\ _ ==> _`
    (qspecl_then [`"a"`, `entry`, `p`, `160`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  gvs[val_wf_def, memory_value_rel_def, mem_word_at_eq_mload] >>
  `LENGTH elems < dimword (:256)` by (fs[dimword_def] >> decide_tac) >>
  fs[w2n_n2w, LESS_MOD] >>
  `w2n idx * 32 < dimword (:256) /\
   w2n addr + 32 + w2n idx * 32 + 32 <= s.vs_alloca_next` by decide_tac >>
  simp[word_add_def, word_mul_def, w2n_n2w, LESS_MOD] >> decide_tac
QED

(* At the load, the suffix has to supply its executed bounds check and
   address calculation. The source local supplies the stored length and
   the allocation bound. *)
Theorem rt_dyn_cmp_element_raw_mem_ok:
  stmt_state_rel H ctx f cenv cx es s /\
  lookup_scopes "a" es.scopes = SOME entry /\
  entry.type = ArrayTV (BaseTV AddressT) (Dynamic 4) /\
  entry.value = ArrayV (DynArrayV elems) /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%13") 160) /\
  lookup_var "%13" s = SOME addr /\
  w2n idx < w2n (mload (w2n addr) s) /\
  lookup_var "%53" s = SOME (addr + 32w + idx * 32w) /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  raw_mem_ok ctx f ^element_load s
Proof
  strip_tac >>
  `w2n (addr + 32w + idx * 32w) + 32 <= s.vs_alloca_next` by
    metis_tac[rt_dyn_cmp_element_range_from_source_local] >>
  simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, dalloca_no_wrap_def,
       inst_mem_below_frontiers_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, eval_operand_def, memory_range_of_operands_def]
QED
