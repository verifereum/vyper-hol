Theory internalFunctionEntryCut
Ancestors
  intCallCallee externalEntryShape context compileEnv emitHelper stmtLowering
  venomInst vyperAST pair
Libs
  monadsyntax

Theorem internal_function_entry_cut:
  compile_internal_function ce params has_rb nr key trans view ctor ilen
    stmts rt st = ((),last) ==>
  ?ce2 pc imm after.
    compile_internal_function_entry ce params has_rb ctor ilen rt st =
      ((ce2,pc,imm),after) /\ cs_extends after last
Proof
  ONCE_REWRITE_TAC [compile_internal_function_entry_factorization] >>
  SIMP_TAC bool_ss [comp_ignore_bind_def, comp_bind_assoc] >>
  qabbrev_tac `entry = compile_internal_function_entry ce params has_rb ctor ilen rt st` >>
  PairCases_on `entry` >>
  ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, LET_THM] >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  Cases_on `(if nr then compile_nonreentrant_lock key trans view else comp_return ()) entry3` >>
  ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, LET_THM] >>
  rename1 `(if nr then _ else _) entry3 = (u,locked)` >>
  Cases_on `compile_stmts (entry0 with <|ce_imm_alloca := entry2; ce_alloca_locals := T|>)
    NoLoop (case rt of NONE => BaseT BoolT | SOME ty => ty) stmts locked` >>
  ASM_SIMP_TAC bool_ss [Once comp_bind_def, pairTheory.UNCURRY, LET_THM] >>
  rename1 `compile_stmts _ _ _ _ locked = (u2,after_body)` >>
  PURE_REWRITE_TAC [Once comp_bind_def, comp_get_def, pairTheory.UNCURRY, LET_THM] >> BETA_TAC >>
  Cases_on `(if block_is_terminated after_body then comp_return () else
      do (if nr then compile_nonreentrant_unlock key trans view else comp_return ());
         (case rt of NONE => emit_inst RET [entry1] [] | SOME _ => emit_inst INVALID [] [])
      od) after_body` >>
  ASM_SIMP_TAC bool_ss [comp_ignore_bind_def, Once comp_bind_def,
    pairTheory.UNCURRY, LET_THM, comp_return_def, pairTheory.FST, pairTheory.SND] >>
  disch_tac >> qexistsl_tac [`entry0`,`entry1`,`entry2`,`entry3`] >>
  conj_tac >- REFL_TAC >>
  `cs_extends entry3 locked` by
    (Cases_on `nr` >> fs[comp_return_def] >>
     metis_tac[compile_nonreentrant_lock_labels, pairTheory.SND, cs_extends_refl]) >>
  `cs_extends locked after_body` by
    metis_tac[CONJUNCT2 compile_stmt_labels, pairTheory.SND] >>
  `cs_extends after_body last` by
    (Cases_on `block_is_terminated after_body` >> fs[comp_return_def, cs_extends_refl] >>
     Cases_on `rt` >>
     qpat_x_assum `SND (comp_bind _ _ after_body) = last` mp_tac >>
     PURE_REWRITE_TAC [comp_bind_def, LET_THM, TypeBase.case_def_of ``:type option``] >> BETA_TAC >>
     Cases_on `(if nr then compile_nonreentrant_unlock key trans view else comp_return ()) after_body` >>
     ASM_SIMP_TAC bool_ss [pairTheory.UNCURRY, LET_THM] >> disch_tac >>
     Cases_on `nr` >> fs[comp_return_def, cs_extends_refl] >>
     metis_tac[List.nth (CONJUNCTS stmt_context_helpers_labels,5), emit_inst_labels,
       cs_extends_trans, cs_extends_refl, pairTheory.SND]) >>
  metis_tac[cs_extends_trans]
QED
