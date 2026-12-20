Theory firstRepeatFunction
Ancestors
  firstRepeatStmt firstRepeatStmtScope firstRepeatStmtControl
  guardedStmtActions guardedScalarRegions guardedBuiltinRegions guardedExprRegions
  exprValueFirstRepeat typedStoreLoopRegions fragFuelRuntimeBody
  exprLowering guardedExpressionRegions exprSimAccounts
  guardedLoweringRegions abiDecodeFirstRepeat abiDecoderContract externalEntryShape
  loweringFirstRepeatFragments loweringBranchFragments loweringFirstRepeatCompose
  runtimePeakMemoryCode moduleLowering loweringStateRelDefs loweringShapeDefs
  stmtLowering compileEnv context abiEncoder emitHelper emitHelperProps fragExec
  intCallPrologueShape compilerInstructionSuffix entryStateRel venomInst venomWf vyperAST pred_set finite_map list pair
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Definition scoped_lowering_region_action_def:
  scoped_lowering_region_action allowed m <=>
    (!a. cs_extends a (SND (m a))) /\
    !a. compile_state_ok a /\
        bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
        DISJOINT allowed (bound_labels a) /\
        DISJOINT allowed (compiler_labels_future a.cs_next_label) /\
        EVERY inst_shape_ok (state_insts (SND (m a))) ==>
    peak_emit_step allowed a (SND (m a)) /\
    !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks a (SND (m a)))
End

Theorem guarded_scoped_action:
  guarded_lowering_region_action m ==> scoped_lowering_region_action allowed m
Proof
  simp[scoped_lowering_region_action_def] >> strip_tac >> conj_tac
  >- fs[guarded_lowering_region_action_def] >>
  gen_tac >> strip_tac >>
  Cases_on `m a` >> rename1 `m a = (v,b)` >>
  simp[] >> conj_tac >> rpt gen_tac >>
  mp_tac (Q.INST [`z` |-> `b`, `m` |-> `m`, `v` |-> `v`, `b` |-> `b`] guarded_scoped_prefix) >>
  fs[cs_extends_refl] >> simp[peak_emit_step_def, EVERY_MEM] >> metis_tac[]
QED

(* Scratch copy of runtimePeakMemoryCode's local composition lemma. *)
(* Scratch statement also local in runtimePeakMemoryCode.peak_emit_slice_subsets. *)
Triviality scoped_peak_emit_slice_subsets:
  lo <= mid /\ mid <= hi ==>
  (allowed UNION (compiler_labels_future lo DIFF compiler_labels_future mid))
    SUBSET (allowed UNION (compiler_labels_future lo DIFF compiler_labels_future hi)) /\
  (allowed UNION (compiler_labels_future mid DIFF compiler_labels_future hi))
    SUBSET (allowed UNION (compiler_labels_future lo DIFF compiler_labels_future hi))
Proof
  strip_tac >>
  imp_res_tac compiler_labels_future_antimono >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality scratch_peak_emit_step_compose:
  peak_emit_step allowed a b /\ peak_emit_step allowed b c ==> peak_emit_step allowed a c
Proof
  simp[peak_emit_step_def] >> strip_tac >>
  drule_all compilerInstructionSuffixTheory.added_insts_append >> disch_then SUBST1_TAC >>
  drule_all peak_added_labels_append >> disch_then SUBST1_TAC >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= c.cs_next_label` by decide_tac >>
  drule_all scoped_peak_emit_slice_subsets >>
  disch_then (qspec_then `allowed` strip_assume_tac) >>
  simp[EVERY_APPEND] >>
  fs[SUBSET_DEF, EVERY_MEM] >> metis_tac[]
QED

Theorem scoped_action_prefix_bind:
  guarded_lowering_region_action m /\
  (!x a b. m a = (x,b) ==> scoped_lowering_region_action allowed (f x)) ==>
  scoped_lowering_region_action allowed (comp_bind m f)
Proof
  strip_tac >> simp[scoped_lowering_region_action_def, comp_bind_def] >>
  `!a. cs_extends a (SND (m a))` by fs[guarded_lowering_region_action_def] >>
  conj_tac
  >- (gen_tac >> Cases_on `m a` >> rename1 `m a = (x,b)` >>
      first_x_assum drule >> fs[scoped_lowering_region_action_def] >> metis_tac[cs_extends_trans, SND]) >>
  gen_tac >> Cases_on `m a` >> rename1 `m a = (x,b)` >> simp[] >> strip_tac >>
  qabbrev_tac `c = SND (f x b)` >>
  `scoped_lowering_region_action allowed (f x)` by metis_tac[] >>
  `cs_extends b c` by fs[Abbr `c`, scoped_lowering_region_action_def] >>
  `!fn. peak_emit_step {} a b /\ compile_state_ok b /\
    DISJOINT allowed (bound_labels b) /\ DISJOINT allowed (compiler_labels_future b.cs_next_label) /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (gen_tac >> mp_tac (Q.INST [`z` |-> `c`,`v` |-> `x`] guarded_scoped_prefix) >> simp[]) >>
  qpat_assum `!fn. peak_emit_step {} a b /\ _`
    (strip_assume_tac o Q.SPEC `ARB : ir_function`) >>
  `EVERY inst_shape_ok (state_insts c)` by simp[Abbr `c`] >>
  `peak_emit_step allowed b c /\
   !fn. lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
     (fn with fn_blocks := lowering_fragment_blocks b c)` by
    (qpat_assum `scoped_lowering_region_action allowed (f x)`
       (mp_tac o Q.SPEC `b` o cj 2 o PURE_REWRITE_RULE [scoped_lowering_region_action_def]) >>
     qpat_assum `Abbrev (c = _)` (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> simp[]) >>
  `peak_emit_step allowed a b` by
    (qpat_x_assum `peak_emit_step {} a b` (mp_tac o REWRITE_RULE [peak_emit_step_def]) >>
     simp[peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- metis_tac[scratch_peak_emit_step_compose] >>
  gen_tac >> irule lowering_open_regions_compose_scoped >> qexists_tac `b` >>
  fs[bound_labels_def, IN_DISJOINT] >> metis_tac[]
QED

Theorem scoped_action_prefix_ignore:
  guarded_lowering_region_action m /\ scoped_lowering_region_action allowed n ==>
  scoped_lowering_region_action allowed (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, scoped_action_prefix_bind]
QED

Theorem scoped_compile_stmts:
  peak_stmt_targets ce lc = allowed ==>
  scoped_lowering_region_action allowed (compile_stmts ce lc ty ss)
Proof
  strip_tac >> simp[scoped_lowering_region_action_def, compile_stmt_labels] >>
  gen_tac >> Cases_on `compile_stmts ce lc ty ss a` >> rename1 `compile_stmts _ _ _ _ _ = (u,b)` >>
  Cases_on `u` >> simp[] >> strip_tac >>
  drule_all (cj 2 shaped_compile_stmt_targets) >> simp[] >> strip_tac >>
  gen_tac >> drule (cj 2 compile_statement_list_regions) >> simp[]
QED

Theorem guarded_fixed_region:
  guarded_lowering_region_action (compile_fixed_region_with_id bytes)
Proof
  mp_tac (Q.INST [`a` |-> `compile_fixed_region_with_id bytes`,
    `b` |-> `emit_op ASSIGN [Lit 0w]`]
    (INST_TYPE [alpha |-> ``:num # buffer``, beta |-> ``:operand``] guarded_lowering_region_action_state)) >>
  simp[compile_fixed_region_with_id_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def, fresh_id_def, fresh_var_def, compile_state_fupdfupds,
       guarded_emit_op_void]
QED

Triviality guarded_abi_decode_load:
  opc = CALLDATALOAD \/ opc = DLOAD ==>
  guarded_lowering_region_action (compile_abi_decode_to_buf dst src opc base_op hi info)
Proof
  strip_tac >> irule lowering_copy_region_action_guarded >>
  simp[abi_decode_loop_region_actions, abi_decode_source_opcode_def, compile_abi_decode_labels]
QED

fun fn_regions thms = rpt (FIRST [
  CHANGED_TAC (simp (thms @ [LET_THM, FORALL_PROD, pairTheory.UNCURRY, fragFuelTheory.comp_bind_return,
    guarded_basic_actions, guarded_emit_inst, guarded_emit_op_void])),
  conj_tac, gen_tac,
  irule guarded_lowering_region_action_bind >> conj_tac,
  irule guarded_lowering_region_action_ignore_bind >> conj_tac,
  first_assum ACCEPT_TAC, COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Triviality guarded_arg_ptr:
  opc = CALLDATALOAD \/ opc = DLOAD ==>
  guarded_lowering_region_action (compile_abi_arg_ptr_guard opc src base_op)
Proof
  strip_tac >> gvs[] >> fn_regions [compile_abi_arg_ptr_guard_def]
QED

Triviality guarded_register_abi_arg:
  opc = CALLDATALOAD \/ opc = DLOAD ==>
  guarded_lowering_region_action (compile_register_abi_arg ce name prim dyn info bytes off opc hi adj)
Proof
  strip_tac >> gvs[] >>
  fn_regions [compile_register_abi_arg_def, guarded_arg_ptr, guarded_abi_decode_load]
QED

Theorem guarded_function_args:
  (!args ce off.
    guarded_lowering_region_action (compile_register_positional_args ce args off)) /\
  (!args ce off bytes.
    guarded_lowering_region_action (compile_register_constructor_args ce args off bytes))
Proof
  conj_tac >> Induct >> simp[compile_register_positional_args_def, compile_register_constructor_args_def] >>
  gen_tac >> PairCases_on `h` >>
  fn_regions [compile_register_positional_args_def, compile_register_constructor_args_def,
              guarded_register_abi_arg]
QED

Triviality guarded_internal_params:
  (!params idx. guarded_lowering_region_action (compile_internal_param_decls params idx)) /\
  (!params ce. guarded_lowering_region_action (materialize_internal_params ce params))
Proof
  conj_tac >> Induct >> simp[compile_internal_param_decls_def, materialize_internal_params_def] >>
  gen_tac >> PairCases_on `h` >>
  fn_regions [compile_internal_param_decls_def, materialize_internal_params_def]
QED

Theorem guarded_function_checks:
  guarded_lowering_region_action (compile_entry_checks cds pay) /\
  guarded_lowering_region_action (compile_nonreentrant_lock key tr view) /\
  guarded_lowering_region_action (compile_nonreentrant_unlock key tr view)
Proof
  fn_regions [compile_entry_checks_def, compile_nonreentrant_lock_def, compile_nonreentrant_unlock_def]
QED

Triviality scoped_stmts_optional_tail:
  peak_stmt_targets ce lc = allowed /\ guarded_lowering_region_action tail ==>
  scoped_lowering_region_action allowed
    (do compile_stmts ce lc ty stmts;
        st <- comp_get;
        if block_is_terminated st then return () else tail
     od)
Proof
  strip_tac >> simp[scoped_lowering_region_action_def, comp_ignore_bind_def,
                    comp_bind_def, comp_get_def, comp_return_def] >>
  `!a. cs_extends a (SND (compile_stmts ce lc ty stmts a))` by simp[compile_stmt_labels] >>
  `!a. cs_extends a (SND (tail a))` by fs[guarded_lowering_region_action_def] >>
  conj_tac
  >- (gen_tac >> Cases_on `compile_stmts ce lc ty stmts a` >>
      rename1 `compile_stmts _ _ _ _ _ = (u,b)` >> Cases_on `u` >> simp[] >>
      `cs_extends a b` by
        (qpat_x_assum `!a. cs_extends a (SND (compile_stmts _ _ _ _ a))` (qspec_then `a` mp_tac) >>
         simp[]) >>
      Cases_on `block_is_terminated b` >> simp[comp_return_def] >>
      irule cs_extends_trans >> qexists_tac `b` >> simp[]) >>
  gen_tac >> Cases_on `compile_stmts ce lc ty stmts a` >>
  rename1 `compile_stmts _ _ _ _ _ = (u,b)` >> Cases_on `u` >> simp[] >>
  Cases_on `block_is_terminated b` >> simp[comp_return_def] >> strip_tac
  >- (drule_all (cj 2 shaped_compile_stmt_targets) >> simp[] >> strip_tac >>
      gen_tac >> drule (cj 2 compile_statement_list_regions) >> simp[]) >>
  qabbrev_tac `c = SND (tail b)` >>
  `cs_extends b c` by simp[Abbr `c`] >>
  `EVERY inst_shape_ok (state_insts b)` by metis_tac[first_repeat_state_shape_prefix] >>
  drule_all (cj 2 shaped_compile_stmt_targets) >> simp[] >> strip_tac >>
  `compile_state_ok b /\ a.cs_next_label <= b.cs_next_label /\ cs_extends a b` by
    fs[peak_emit_step_def] >>
  `DISJOINT allowed (bound_labels b)` by metis_tac[lowering_open_regions_preserve_scope] >>
  `DISJOINT allowed (compiler_labels_future b.cs_next_label)` by
    (drule compiler_labels_future_antimono >> fs[SUBSET_DEF, IN_DISJOINT] >> metis_tac[]) >>
  `bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = []` by
    simp[lowering_open_block_live_no_successor] >>
  `peak_emit_step allowed b c /\ !fn. lowering_loop_regions
      (COMPL (compiler_labels_future b.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks b c)` by
    (`scoped_lowering_region_action allowed tail` by simp[guarded_scoped_action] >>
     qpat_assum `scoped_lowering_region_action allowed tail`
       (mp_tac o Q.SPEC `b` o cj 2 o REWRITE_RULE [scoped_lowering_region_action_def]) >>
     simp[Abbr `c`]) >>
  conj_tac >- metis_tac[scratch_peak_emit_step_compose] >>
  gen_tac >>
  `lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label) UNION allowed)
      (fn with fn_blocks := lowering_fragment_blocks a b)` by
    (drule (cj 2 compile_statement_list_regions) >> simp[]) >>
  irule lowering_open_regions_compose_scoped >> qexists_tac `b` >>
  fs[bound_labels_def, IN_DISJOINT] >> metis_tac[]
QED

Triviality scoped_action_guarded_bind:
  guarded_lowering_region_action m /\ (!x. scoped_lowering_region_action allowed (f x)) ==>
  scoped_lowering_region_action allowed (comp_bind m f)
Proof
  simp[scoped_action_prefix_bind]
QED

Triviality guarded_body_tail:
  guarded_lowering_region_action
    (do (if nr then compile_nonreentrant_unlock key tr view else return ());
        (case rt of SOME _ => emit_inst INVALID [] [] | NONE => emit_inst STOP [] [])
     od)
Proof
  fn_regions [guarded_function_checks]
QED

Theorem scoped_guarded_body:
  scoped_lowering_region_action (peak_stmt_targets ce NoLoop)
    (compile_guarded_body ce nr key tr view stmts rt)
Proof
  simp[compile_guarded_body_def] >> irule scoped_action_prefix_ignore >> conj_tac
  >- (Cases_on `nr` >> simp[guarded_function_checks, guarded_basic_actions]) >>
  irule scoped_stmts_optional_tail >> simp[guarded_body_tail]
QED

Theorem scoped_external_function_body:
  ce.ce_ctor_exit_label = NONE ==>
  scoped_lowering_region_action {}
    (compile_external_function_body ce args nr key tr view stmts rt)
Proof
  strip_tac >> simp[compile_external_function_body_def] >>
  irule scoped_action_prefix_bind >> simp[guarded_function_args] >>
  rpt strip_tac >> drule (cj 1 compile_register_positional_args_cenv) >> strip_tac >>
  rename1 `compile_register_positional_args ce args 4 _ = (env,_)` >>
  `env.ce_ctor_exit_label = NONE` by
    (qpat_assum `env = ce with ce_vars := _`
       (mp_tac o Q.AP_TERM `compile_env_ce_ctor_exit_label`) >> simp[]) >>
  mp_tac (Q.INST [`ce` |-> `env`, `stmts` |-> `stmts`] scoped_guarded_body) >>
  simp[peak_stmt_targets_def]
QED

Theorem scoped_fallback_body:
  ce.ce_ctor_exit_label = NONE ==>
  scoped_lowering_region_action {}
    (compile_fallback_body ce pay nr key tr view stmts rt)
Proof
  strip_tac >> simp[compile_fallback_body_def] >>
  irule scoped_action_prefix_ignore >> conj_tac
  >- fn_regions [] >>
  mp_tac (Q.INST [`ce` |-> `ce`,`stmts` |-> `stmts`] scoped_guarded_body) >>
  simp[peak_stmt_targets_def]
QED

Theorem scoped_common_function_body:
  ce.ce_ctor_exit_label = NONE ==>
  scoped_lowering_region_action {}
    (compile_common_function_body ce args kw nr key tr view stmts rt)
Proof
  strip_tac >>
  simp[compile_common_function_body_def, compile_external_function_body_def,
       LET_THM] >>
  match_mp_tac (SIMP_RULE (srw_ss()) [compile_external_function_body_def]
    (Q.INST [`ce` |-> `compile_register_kwarg_vars ce kw`] scoped_external_function_body)) >>
  simp[compile_register_kwarg_vars_ptrs]
QED

Theorem guarded_create_kwarg_allocas:
  !specs ce. guarded_lowering_region_action (compile_create_kwarg_allocas ce specs)
Proof
  Induct >> simp[compile_create_kwarg_allocas_def] >>
  gen_tac >> PairCases_on `h` >>
  fn_regions [compile_create_kwarg_allocas_def]
QED

Theorem guarded_init_kwargs:
  !vars ce off count hi. guarded_lowering_region_action (compile_init_kwargs ce vars off count hi)
Proof
  Induct >> simp[compile_init_kwargs_def, guarded_basic_actions] >>
  gen_tac >> PairCases_on `h` >>
  fn_regions [compile_init_kwargs_def, guarded_arg_ptr, guarded_abi_decode_load,
              lower_value_guarded_region_action, guarded_compile_expression,
              compile_store_bytestring_def, compile_bytestring_copy_len_def] >>
  irule lowering_copy_region_action_guarded >>
  simp[typed_store_loop_region_actions, typed_memory_family_labels]
QED

(* Scratch copy of runtimePeakMemoryPackage's local environment lemma. *)
Triviality guarded_internal_prologue_args:
  !params ce idx.
    guarded_lowering_region_action (compile_internal_prologue_args ce params idx)
Proof
  Induct >> simp[compile_internal_prologue_args_def, guarded_basic_actions] >>
  gen_tac >> PairCases_on `h` >> fn_regions [compile_internal_prologue_args_def, guarded_internal_params]
QED

Triviality scoped_internal_tail:
  env.ce_ctor_exit_label = NONE ==>
  scoped_lowering_region_action {}
    (do compile_stmts env NoLoop (case rt of SOME t => t | NONE => BaseT BoolT) stmts;
        st <- comp_get;
        if block_is_terminated st then return ()
        else
          do (if nr then compile_nonreentrant_unlock key tr view else return ());
             (case rt of NONE => emit_inst RET [rpc] [] | SOME _ => emit_inst INVALID [] [])
          od
     od)
Proof
  strip_tac >> irule scoped_stmts_optional_tail >>
  simp[peak_stmt_targets_def] >> fn_regions [guarded_function_checks]
QED

Theorem scoped_internal_function:
  ce.ce_ctor_exit_label = NONE ==>
  scoped_lowering_region_action {}
    (compile_internal_function ce params buf nr key tr view ctor ilen stmts rt)
Proof
  strip_tac >>
  `(\u:unit. comp_return ()) = comp_return` by
    simp[FUN_EQ_THM, oneTheory.one] >>
  simp[compile_internal_function_def, fragFuelTheory.comp_bind_return,
       comp_ignore_bind_def, comp_bind_assoc, comp_bind_comp_return] >>
  match_mp_tac scoped_action_guarded_bind >> conj_tac >- fn_regions [guarded_fixed_region] >>
  gen_tac >> BETA_TAC >> match_mp_tac scoped_action_guarded_bind >> conj_tac
  >- fn_regions [] >>
  gen_tac >> BETA_TAC >> match_mp_tac scoped_action_prefix_bind >> conj_tac
  >- simp[guarded_internal_prologue_args] >>
  rpt strip_tac >> BETA_TAC >>
  drule compile_internal_prologue_args_shape >> strip_tac >>
  match_mp_tac scoped_action_guarded_bind >> conj_tac >- simp[guarded_emit_op_void] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac scoped_action_guarded_bind >> conj_tac
  >- (Cases_on `rt` >> fn_regions [compile_alloc_buffer_def]) >>
  gen_tac >> BETA_TAC >>
  match_mp_tac scoped_action_guarded_bind >> conj_tac >- fn_regions [guarded_function_checks] >>
  gen_tac >> BETA_TAC >> simp[GSYM comp_ignore_bind_def] >>
  irule scoped_internal_tail >> simp[]
QED
