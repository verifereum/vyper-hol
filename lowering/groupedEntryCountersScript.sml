(* Counter bounds for the grouped dispatcher and its entry initializers. *)
Theory groupedEntryCounters
Ancestors
  exprLoweringProps exprLowering moduleLowering
  abiEncoder compileEnv context groupedKeywordAllocas stmtLoweringMono list pair

fun counter_steps ths =
  rpt (FIRST [
    CHANGED_TAC (simp (ths @ [ci_mono_comp_return, ci_mono_emit_op,
      ci_mono_emit_void, ci_mono_emit_inst, ci_mono_new_block, ci_mono_fresh_label])),
    ho_match_mp_tac ci_mono_bind >> conj_tac,
    ho_match_mp_tac ci_mono_ignore_bind >> conj_tac,
    gen_tac,
    IF_CASES_TAC]);

Theorem compile_init_kwargs_ci_mono:
  !vars ce off k hi st. ci_mono st (SND (compile_init_kwargs ce vars off k hi st))
Proof
  Induct >- simp[compile_init_kwargs_def, ci_mono_comp_return] >>
  qx_gen_tac `item` >> PairCases_on `item` >> rpt gen_tac >>
  simp_tac bool_ss [compile_init_kwargs_def, LET_THM] >>
  counter_steps [compile_abi_arg_ptr_guard_def, CONJUNCT1 ci_mono_compile_abi_decode,
    ci_mono_lower_value_compile_expr, ci_mono_compile_store_bytestring,
    CONJUNCT1 ci_mono_typed_memory_family]
QED

Theorem compile_entry_point_kwargs_ci_mono:
  ci_mono st (SND (compile_entry_point_kwargs ce vars off k label st))
Proof
  rewrite_tac[compile_entry_point_kwargs_def] >>
  counter_steps [compile_init_kwargs_ci_mono]
QED

Theorem compile_entry_checks_ci_mono:
  ci_mono st (SND (compile_entry_checks mincd payable st))
Proof
  rewrite_tac[compile_entry_checks_def] >> counter_steps []
QED

Theorem compile_group_entries_ci_mono:
  !entries st. ci_mono st (SND (compile_group_entries mid entries common vars off st))
Proof
  Induct >- simp[compile_group_entries_def, ci_mono_comp_return] >>
  qx_gen_tac `item` >> PairCases_on `item` >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  counter_steps [compile_selector_case_def, compile_entry_checks_ci_mono,
                 compile_entry_point_kwargs_ci_mono]
QED

Theorem compile_selector_checks_ci_mono:
  !sels st. ci_mono st (SND (compile_selector_checks mid sels st))
Proof
  Induct >- simp[compile_selector_checks_def, ci_mono_comp_return] >>
  qx_gen_tac `item` >> PairCases_on `item` >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_selector_checks_def] >>
  counter_steps [compile_selector_case_def]
QED

Theorem compile_register_positional_args_ci_mono:
  !args ce off st. ci_mono st (SND (compile_register_positional_args ce args off st))
Proof
  Induct >> simp[compile_register_positional_args_def, ci_mono_comp_return] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  Cases_on `FLOOKUP ce.ce_vars arg0` >>
  simp[Once compile_register_positional_args_def] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  counter_steps [compile_register_abi_arg_def, compile_abi_arg_ptr_guard_def,
                 ci_mono_compile_alloc_buffer, cj 1 ci_mono_compile_abi_decode]
QED

Theorem compile_nonreentrant_ci_mono[local]:
  ci_mono st (SND (compile_nonreentrant_lock key trans view st)) /\
  ci_mono st (SND (compile_nonreentrant_unlock key trans view st))
Proof
  Cases_on `trans` >> Cases_on `view` >>
  simp[compile_nonreentrant_lock_def, compile_nonreentrant_unlock_def] >>
  counter_steps []
QED

Theorem compile_guarded_body_ci_mono:
  ci_mono st (SND (compile_guarded_body ce nr key trans view stmts rt st))
Proof
  Cases_on `rt` >> simp[compile_guarded_body_def] >>
  counter_steps [compile_nonreentrant_ci_mono, cj 2 compile_stmt_ci_mono,
                 ci_mono_comp_get]
QED

Theorem compile_external_function_body_ci_mono:
  ci_mono st (SND (compile_external_function_body ce args nr key trans view stmts rt st))
Proof
  simp[compile_external_function_body_def] >>
  counter_steps [compile_register_positional_args_ci_mono, compile_guarded_body_ci_mono]
QED

Theorem compile_external_fn_body_ci_mono:
  ci_mono st (SND (compile_external_fn_body pkg st))
Proof
  PairCases_on `pkg` >> simp[compile_external_fn_body_def] >>
  irule ci_mono_ignore_bind >>
  simp[compile_entry_checks_ci_mono, compile_external_function_body_ci_mono]
QED

Theorem compile_selector_case_ci_mono:
  (!sc. ci_mono sc (SND (action sc))) ==>
  ci_mono st (SND (compile_selector_case mid sel lbl (action : unit compiler) st))
Proof
  strip_tac >> rewrite_tac[compile_selector_case_def] >> counter_steps []
QED

Theorem linear_fn_checks_ci_mono:
  !sels st. ci_mono st (SND (compile_linear_fn_checks mid sels packages st))
Proof
  Induct >- simp[compile_linear_fn_checks_def, ci_mono_comp_return] >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  Cases_on `ALOOKUP packages h1`
  >- simp[Once compile_linear_fn_checks_def, comp_ignore_bind_def, comp_bind_def,
          comp_return_def] >>
  rename1 `ALOOKUP packages h1 = SOME pkg` >> PairCases_on `pkg` >>
  simp[Once compile_linear_fn_checks_def] >>
  rpt (FIRST [CHANGED_TAC (simp[compile_selector_case_def, compile_external_fn_body_def,
    compile_entry_checks_ci_mono, compile_external_function_body_ci_mono,
    ci_mono_comp_return, ci_mono_emit_op, ci_mono_emit_inst,
    ci_mono_fresh_label, ci_mono_new_block]),
    ho_match_mp_tac ci_mono_bind >> conj_tac,
    ho_match_mp_tac ci_mono_ignore_bind >> conj_tac, gen_tac])
QED

Theorem compile_external_groups_ci_mono:
  !groups st. ci_mono st (SND (compile_external_groups mid groups st))
Proof
  Induct >- simp[compile_external_groups_def, ci_mono_comp_return] >>
  Cases
  >- (rename1 `ExternalSingle selector pkg` >> PairCases_on `selector` >>
      PairCases_on `pkg` >>
      gen_tac >> PURE_ONCE_REWRITE_TAC[compile_external_groups_def] >>
      counter_steps [compile_selector_case_def, compile_external_fn_body_def,
                     compile_entry_checks_ci_mono, compile_external_function_body_ci_mono]) >>
  gen_tac >> PURE_ONCE_REWRITE_TAC[compile_external_groups_def] >>
  counter_steps [compile_create_kwarg_allocas_mono, compile_group_entries_ci_mono]
QED
