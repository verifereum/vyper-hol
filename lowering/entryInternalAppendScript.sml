(* Internal wrappers preserve all previously emitted compiler code. *)
Theory entryInternalAppend
Ancestors
  entryCompileIntervals moduleLowering compileEnv context fragExec
  stmtLoweringMono abiDecoderAppend list loweringShapeDefs intCallCallee
  entryInternalPrologueAppend

Theorem cs_appends_internal_function_entry:
  cs_appends (compile_internal_function_entry ce params has_ret ctor imm rt)
Proof
  simp[compile_internal_function_entry_def, compile_internal_prologue_def,
       comp_ignore_bind_def] >>
  rpt (FIRST [CHANGED_TAC (simp[cs_appends_emit_helpers, cs_appends_return,
    cs_appends_internal_prologue_args, cs_appends_fixed_region,
    cs_appends_abi_alloc_buffer]),
    gen_tac, irule cs_appends_bind, conj_tac, IF_CASES_TAC]) >>
  Cases_on `rt` >> simp[cs_appends_return] >>
  IF_CASES_TAC >> simp[cs_appends_return, cs_appends_abi_alloc_buffer,
                       cs_appends_bind]
QED

Theorem cs_appends_internal_function:
  cs_appends (compile_internal_function ce params has_ret nr key tr view
    ctor imm stmts rt)
Proof
  simp[compile_internal_function_entry_factorization] >>
  irule cs_appends_bind >> simp[cs_appends_internal_function_entry] >>
  gen_tac >> simp[comp_ignore_bind_def] >>
  rpt (FIRST [CHANGED_TAC (simp[cs_appends_return, cs_appends_emit_helpers,
    cs_appends_nonreentrant, cs_appends_stmts, cs_appends_comp_get]),
    gen_tac, irule cs_appends_bind, conj_tac, IF_CASES_TAC]) >>
  Cases_on `rt` >> simp[cs_appends_return, cs_appends_emit_helpers]
QED

Theorem cs_appends_internal_fn_bodies:
  !xs. cs_appends (compile_internal_fn_bodies xs)
Proof
  Induct >> simp[compile_internal_fn_bodies_def, cs_appends_return] >>
  gen_tac >> PairCases_on `h` >> simp[compile_internal_fn_bodies_def] >>
  rpt (FIRST [CHANGED_TAC (simp[cs_appends_prims,
    cs_appends_internal_function]), gen_tac, irule cs_appends_bind,
    irule cs_appends_ignore_bind, conj_tac])
QED

Theorem cs_extends_closed_prefix:
  cs_extends a b ==>
  ?tail. REVERSE b.cs_blocks = REVERSE a.cs_blocks ++ tail
Proof
  simp[cs_extends_def] >> rpt strip_tac >> simp[REVERSE_APPEND]
QED

Theorem internal_fn_bodies_retains_prefix:
  xs <> [] /\ compile_internal_fn_bodies xs sa = ((),sz) ==>
  ?tail. all_blocks sz = all_blocks sa ++ tail
Proof
  Cases_on `xs` >- simp[] >> PairCases_on `h` >>
  simp[compile_internal_fn_bodies_def, comp_ignore_bind_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  drule (SRULE [cs_appends_def] cs_appends_internal_function) >> strip_tac >>
  drule (SRULE [cs_appends_def] cs_appends_internal_fn_bodies) >> strip_tac >>
  `cs_extends cs' sz` by metis_tac[cs_extends_trans] >>
  drule cs_extends_closed_prefix >> strip_tac >>
  gvs[new_block_def, all_blocks_def, REVERSE_APPEND] >>
  metis_tac[APPEND_ASSOC]
QED
