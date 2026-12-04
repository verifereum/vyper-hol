(* Source boundaries for the full AssertReason case.  No reason execution
   or compiler implementation is duplicated here. *)
Theory bodyFullAssertReasonSource
Ancestors
  stateRelProj reasonSourceProps bodyFullPreds bodySimFull bodyExprPreFacts exprSimSource stmtSimReason
  bodySim allocLimits compileVyper vyperTypeCallGraph vyperTypeCallStackSoundness
  gasOutcome gasContext stmtSimDefs supportedStmts supportedStmtTraverse
  vyperInterpreter vyperState vyperTypeSystem vyperAST list
  bodyInvCodeProps bodyInvSplit bodyInvMetadataProps exprSimHypsDefs exprBodyPreProps
  bodySingletonCallSupport compileUnit alist
  bodyFullPredsMods[qualified]

Theorem type_stmt_assert_reason:
  type_stmt env ret_ty (Assert e (AssertReason r)) =
    (if well_typed_expr env e /\ well_typed_expr env r /\
        expr_type e = BaseT BoolT /\ (?n. expr_type r = BaseT (StringT n))
     then SOME env else NONE)
Proof
  simp[Once type_stmt_def]
QED

Theorem supported_stmt_assert_reason:
  supported_stmt tops bindings (Assert e (AssertReason r)) <=>
  supported_pure_expr tops e /\ supported_assert_reason tops (AssertReason r)
Proof
  simp[Once supported_stmt_def]
QED

Theorem assert_reason_condition_bool:
  gas_admissible (eval_stmt cx (Assert e (AssertReason r))) (stmt_res_ok lctx) es /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := xs ++ tail) = (INL v, mid with gas_obs := tail)) ==>
  ?b. v = BoolV b
Proof
  strip_tac >> spose_not_then assume_tac >>
  `v <> BoolV T /\ v <> BoolV F` by metis_tac[] >>
  qpat_x_assum `gas_admissible _ _ _` mp_tac >>
  rewrite_tac[gas_admissible_def] >>
  disch_then (qspecl_then [`xs`,
    `INR (Error (TypeError "not BoolV"))`, `mid with gas_obs := []`] mp_tac) >>
  simp[stmt_res_ok_def] >>
  first_x_assum (qspec_then `[]` assume_tac) >> fs[] >>
  rewrite_tac[eval_assert_reason_bind] >>
  pure_once_rewrite_tac[bind_def] >> simp[raise_def]
QED

(* Only the actual condition trace can activate the conditional reason IH. *)
Theorem assert_reason_false_source_ready:
  (!s tv t. eval_expr cx e s = (INL tv,t) ==> body_expr_full_ok_mods mods exps cx r) /\
  expr_body_pre_mods mods cenv cx env e es /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  supported_stmt tops bindings (Assert e (AssertReason r)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e (AssertReason r)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  type_stmt env ret_ty (Assert e (AssertReason r)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertReason r)) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertReason r))) /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := xs ++ tail) =
       (INL (BoolV F), mid with gas_obs := tail)) ==>
  body_expr_full_ok_mods mods exps cx r /\
  expr_sim_inv_mods mods cenv cx env (mid with gas_obs := []) /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  supported_stmt tops bindings (Raise (RaiseReason r)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Raise (RaiseReason r)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  type_stmt env ret_ty (Raise (RaiseReason r)) = SOME env /\
  stmt_exprs_ok cenv (Raise (RaiseReason r)) /\
  call_evaluation_safe cx (int_calls_stmt (Raise (RaiseReason r)))
Proof
  strip_tac >>
  qpat_x_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
  simp[] >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := xs)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods mods cenv cx env (mid with gas_obs := [])` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx r` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[bind_def, AllCaseEqs()] >> metis_tac[]) >>
  gvs[supported_stmt_assert_reason, supported_stmt_raise_reason,
      supported_assert_reason_def, supported_raise_reason_def,
      supported_stmt_expr_exists_def, supported_assert_exists_def,
      supported_raise_exists_def, type_stmt_assert_reason, type_stmt_raise_reason,
      stmt_exprs_ok_def, alloc_limits_stmt_def, alloc_limits_assert_def,
      alloc_limits_raise_def, int_calls_stmt_def, int_calls_raise_reason_def] >>
  simp[stmt_valued_return_def] >>
  gvs[int_calls_assert_reason_def] >>
  metis_tac[call_evaluation_safe_append_right]
QED


Theorem assert_condition_source_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  supported_pure_expr support_tops e /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e reason) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  expr_sim_inv_mods mods cenv cx env es /\
  well_typed_expr env e /\
  stmt_exprs_ok cenv (Assert e reason) /\
  ~supported_expr_exists (unallocated_bare_global_root cenv env) e /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (Assert e reason)) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e reason)) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  `supported_expr support_tops e` by
    simp[supportedExprsTheory.supported_expr_def] >>
  drule_then assume_tac supportedExprTraverseTheory.supported_expr_no_evm_run >>
  drule_then assume_tac contract_inv_type_env >>
  `~supported_expr_exists (const_name_root_mods mods) e` by
    (drule_then assume_tac contract_inv_cenv_modules >>
     drule stmt_exprs_ok_module_const_name_free >>
     simp[supported_stmt_expr_exists_def]) >>
  `alloc_limits_expr cenv e` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `~is_extcode e` by metis_tac[allocLimitsPropsTheory.alloc_limits_expr_not_extcode] >>
  irule stmt_expr_body_pre_mods >>
  gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def,
      int_calls_stmt_def, EVERY_APPEND] >>
  qexists_tac `int_calls_assert_reason reason` >> simp[]
QED

Theorem assert_reason_condition_source_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt support_tops bindings (Assert e (AssertReason r)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e (AssertReason r)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Assert e (AssertReason r)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertReason r)) /\
  ~supported_expr_exists (unallocated_bare_global_root cenv env) e /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (Assert e (AssertReason r))) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertReason r))) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  irule assert_condition_source_pre_mods >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  qexistsl [`support_tops`, `AssertReason r`] >>
  fs[supported_stmt_assert_reason, type_stmt_assert_reason, AllCaseEqs()]
QED

(* Compatibility for the singleton request-prefix caller. *)
Theorem assert_reason_condition_source_pre:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt tops bindings (Assert e (AssertReason r)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e (AssertReason r)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Assert e (AssertReason r)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertReason r)) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Assert e (AssertReason r)) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (Assert e (AssertReason r))) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertReason r))) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >> irule assert_reason_condition_source_pre_mods >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >>
  fs[supported_stmt_expr_exists_def] >> first_assum ACCEPT_TAC
QED
