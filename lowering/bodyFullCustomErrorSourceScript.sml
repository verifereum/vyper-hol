(* Resolve a custom error and supply the argument simulation with its source premises. *)
Theory bodyFullCustomErrorSource
Ancestors
  bodySim bodyExprPreFacts bodySimLogArgs exprSimSource exprSimHypsDefs
  allocLimits allocLimitsProps compileEnv supportedStmts supportedExprs supportedStmtTraverse
  supportedExprTraverse vyperInterpreter vyperTypeSystem vyperTypeContract
  vyperTypeCallGraph vyperContext vyperAST list alist
  bodyStorageCases bodyFullPreds bodySimFull reasonSourceProps stmtSimDefs
  gasContext gasOutcome vyperExprNoControl vyperState stmtSimIfProps exprSimDefs
  compileVyper vyperTypeCallStackSoundness
  bodyQualifiedStmtSupport bodyCustomErrorLookup
  bodyInvCodeProps[qualified] bodyInvMetadataProps[qualified]
  constSubstCorrect[qualified]
  bodyInvSplit[qualified]
Libs
  monadsyntax

Theorem custom_error_raise_source:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt tops bindings (Raise (RaiseCustomError (CustomError id pos kw))) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Raise (RaiseCustomError (CustomError id pos kw))) ==>
     EXISTS (occurs_abi_decode_target target o SND) mods) /\
  type_stmt env ret_ty (Raise (RaiseCustomError (CustomError id pos kw))) = SOME env' /\
  stmt_exprs_ok cenv (Raise (RaiseCustomError (CustomError id pos kw))) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Raise (RaiseCustomError (CustomError id pos kw))) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (Raise (RaiseCustomError (CustomError id pos kw)))) /\
  call_evaluation_safe cx
    (int_calls_stmt (Raise (RaiseCustomError (CustomError id pos kw)))) ==>
  ?etops params args.
    args = custom_error_exprs (CustomError id pos kw) /\
    get_module_code cx (FST id) = SOME etops /\
    lookup_custom_error_args_in (SND id) etops = SOME params /\
    order_custom_error_args params (CustomError id pos kw) = SOME args /\
    cenv.ce_error_info (nsid_to_string id) = SOME params /\
    MAP expr_type args = MAP SND params /\
    custom_error_alloc_ok cenv (CustomError id pos kw) /\
    eval_stmt cx (Raise (RaiseCustomError (CustomError id pos kw))) =
      bind (eval_exprs cx args) (\vs. bind
        (lift_option (build_custom_error_data (get_tenv cx) (SND id)
          (MAP SND params) vs) "custom error encoding")
        (\data. raise (Error (RevertData data)))) /\
    !e st. MEM e args /\ expr_sim_inv_mods mods cenv cx env st ==>
      expr_body_pre_mods mods cenv cx env e st
Proof
  strip_tac >> PairCases_on `id` >> rename [ `CustomError (src,name) pos kw` ] >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_module_codes >>
  drule_then assume_tac bodyInvMetadataPropsTheory.contract_inv_type_env >>
  `custom_error_resolved mods (CustomError (src,name) pos kw)` by
    fs[stmt_exprs_ok_def] >>
  Cases_on `ALOOKUP mods src` >> fs[custom_error_resolved_def] >>
  rename1 `ALOOKUP mods src = SOME etops` >>
  Cases_on `lookup_custom_error_args_in name etops` >> fs[] >>
  rename1 `lookup_custom_error_args_in name etops = SOME params` >>
  Cases_on `order_custom_error_args params (CustomError (src,name) pos kw)` >> fs[] >>
  rename1 `order_custom_error_args params _ = SOME args` >>
  `args = custom_error_exprs (CustomError (src,name) pos kw)` by
    (qpat_x_assum `order_custom_error_args params _ = SOME _` mp_tac >>
     rw[order_custom_error_args_def, custom_error_exprs_def] >- fs[NULL_EQ] >>
     drule order_custom_error_kwargs_SOME >> fs[NULL_EQ]) >>
  `cenv.ce_error_info (nsid_to_string (src,name)) = SOME params` by
    (irule contract_inv_custom_error_info >> metis_tac[]) >>
  qpat_x_assum `args = _` SUBST_ALL_TAC >> simp[] >>
  `custom_error_alloc_ok cenv (CustomError (src,name) pos kw)` by
    fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  simp[Once evaluate_def] >>
  rpt gen_tac >> strip_tac >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, supported_raise_exists_def,
     alloc_limits_stmt_def, alloc_limits_raise_def, int_calls_stmt_def,
     int_calls_raise_reason_def, EXISTS_MEM] >>
  `alloc_limits_expr cenv e` by metis_tac[alloc_limits_exprs_mem] >>
  `~is_extcode e` by metis_tac[alloc_limits_expr_not_extcode] >>
  `supported_expr tops e` by
    (fs[Once supported_stmt_def, supported_raise_reason_def, EVERY_MEM] >>
     simp[supported_expr_def] >> metis_tac[]) >>
  `well_typed_expr env e` by
    (fs[Once type_stmt_def, AllCaseEqs(), well_typed_custom_error_def,
        constSubstCorrectTheory.frame_well_typed_exprs_every, EVERY_MEM] >>
     metis_tac[]) >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_all_then assume_tac int_calls_exprs_every_mem >>
  drule_all_then assume_tac call_evaluation_safe_exprs_mem >>
  simp[] >> rpt conj_tac
  >~ [`?calls. call_evaluation_safe _ (_ ++ calls)`] >- (qexists_tac `[]` >> simp[]) >>
  metis_tac[]
QED

Theorem eval_assert_custom_bind:
  eval_stmt cx (Assert e (AssertCustomError err)) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v. if v = BoolV T then return ()
           else if v = BoolV F then eval_stmt cx (Raise (RaiseCustomError err))
           else raise (Error (TypeError "not BoolV")))
Proof
  simp[FUN_EQ_THM, Once evaluate_def, eval_expr_switch_forced] >>
  gen_tac >> simp[bind_def] >>
  Cases_on `eval_expr cx e x` >> rename1 `_ = (raw,st)` >>
  Cases_on `raw` >> simp[] >>
  rename1 `read_result cx v st` >>
  Cases_on `read_result cx v st` >> rename1 `_ = (forced,sf)` >>
  Cases_on `forced` >> simp[] >> rpt IF_CASES_TAC >>
  simp[Once evaluate_def, bind_def]
QED

Theorem assert_custom_expr_admissible:
  gas_admissible (eval_stmt cx (Assert e (AssertCustomError err)))
    (stmt_res_ok lctx) es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  strip_tac >> pure_rewrite_tac[gas_admissible_def] >>
  rpt gen_tac >> disch_tac >>
  Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `_ = (INR ex,ee)` >>
  `no_control_exc ex` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[bind_def] >> Cases_on `eval_expr cx e (es with gas_obs := gs)` >>
     rename1 `_ = (raw,st)` >> Cases_on `raw` >> simp[] >>
     metis_tac[read_result_no_control, cj 1 eval_expr_no_control]) >>
  `eval_stmt cx (Assert e (AssertCustomError err)) (es with gas_obs := gs) =
    (INR ex,ee)` by simp[eval_assert_custom_bind, bind_def] >>
  drule_all gas_admissible_result >>
  gvs[stmt_res_ok_def, expr_res_ok_def, no_control_exc_def]
QED

Theorem assert_custom_raise_admissible:
  gas_admissible (eval_stmt cx (Assert e (AssertCustomError err)))
    (stmt_res_ok lctx) es /\
  (!tail. bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := xs ++ tail) = (INL (BoolV F),mid with gas_obs := tail)) ==>
  gas_admissible (eval_stmt cx (Raise (RaiseCustomError err)))
    (stmt_res_ok lctx) (mid with gas_obs := [])
Proof
  strip_tac >> simp[gas_admissible_def] >> rpt strip_tac >>
  qpat_x_assum `gas_admissible _ _ _` mp_tac >>
  simp[gas_admissible_def] >>
  disch_then (qspec_then `xs ++ gs` mp_tac) >>
  simp[eval_assert_custom_bind, bind_def] >> metis_tac[]
QED

Theorem type_stmt_assert_custom:
  type_stmt env ret_ty (Assert e (AssertCustomError err)) =
    (if well_typed_expr env e /\ well_typed_custom_error env err /\
        expr_type e = BaseT BoolT then SOME env else NONE)
Proof
  simp[Once type_stmt_def, CONJ_COMM]
QED

Theorem type_stmt_raise_custom[local]:
  type_stmt env ret_ty (Raise (RaiseCustomError err)) =
    (if well_typed_custom_error env err then SOME env else NONE)
Proof
  simp[Once type_stmt_def]
QED

Theorem supported_stmt_assert_custom[local]:
  supported_stmt tops bindings (Assert e (AssertCustomError err)) <=>
  supported_pure_expr tops e /\ supported_assert_reason tops (AssertCustomError err)
Proof
  simp[Once supported_stmt_def]
QED

Theorem supported_stmt_raise_custom[local]:
  supported_stmt tops bindings (Raise (RaiseCustomError err)) <=>
  supported_raise_reason tops (RaiseCustomError err)
Proof
  simp[Once supported_stmt_def]
QED

Theorem assert_custom_condition_bool:
  gas_admissible (eval_stmt cx (Assert e (AssertCustomError err))) (stmt_res_ok lctx) es /\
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
  rewrite_tac[eval_assert_custom_bind] >>
  pure_once_rewrite_tac[bind_def] >> simp[raise_def]
QED

(* The false condition trace supplies the linked invariant at the raise entry. *)
Theorem assert_custom_false_source_ready:
  expr_body_pre_mods mods cenv cx env e es /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  supported_stmt tops bindings (Assert e (AssertCustomError err)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e (AssertCustomError err)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  type_stmt env ret_ty (Assert e (AssertCustomError err)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertCustomError err)) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertCustomError err))) /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := xs ++ tail) =
       (INL (BoolV F), mid with gas_obs := tail)) ==>
expr_sim_inv_mods mods cenv cx env (mid with gas_obs := []) /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  supported_stmt tops bindings (Raise (RaiseCustomError err)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Raise (RaiseCustomError err)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  type_stmt env ret_ty (Raise (RaiseCustomError err)) = SOME env /\
  stmt_exprs_ok cenv (Raise (RaiseCustomError err)) /\
  call_evaluation_safe cx (int_calls_stmt (Raise (RaiseCustomError err)))
Proof
  strip_tac >>
  qpat_x_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
  simp[] >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := xs)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods mods cenv cx env (mid with gas_obs := [])` by
    (drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  Cases_on `err` >>
  gvs[supported_stmt_assert_custom, supported_stmt_raise_custom,
      supported_assert_reason_def, supported_raise_reason_def,
      supported_stmt_expr_exists_def, supported_assert_exists_def,
      supported_raise_exists_def, type_stmt_assert_custom, type_stmt_raise_custom,
      stmt_exprs_ok_def, alloc_limits_stmt_def, alloc_limits_assert_def,
      alloc_limits_raise_def, int_calls_stmt_def, int_calls_raise_reason_def] >>
  simp[stmt_valued_return_def] >>
  gvs[int_calls_assert_reason_def] >>
  metis_tac[call_evaluation_safe_append_right]
QED


(* The support list is independent of the active module's layout. *)
Theorem assert_custom_condition_source_pre_at_support:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt support_tops bindings (Assert e (AssertCustomError err)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e (AssertCustomError err)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Assert e (AssertCustomError err)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertCustomError err)) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Assert e (AssertCustomError err)) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (Assert e (AssertCustomError err))) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertCustomError err))) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  `supported_expr support_tops e` by
    (fs[supported_stmt_assert_custom] >> simp[supportedExprsTheory.supported_expr_def]) >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then assume_tac bodyInvMetadataPropsTheory.contract_inv_type_env >>
  `~supported_expr_exists (const_name_root_mods mods) e` by
    (drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
     drule stmt_exprs_ok_module_const_name_free >>
     simp[supported_stmt_expr_exists_def]) >>
  `alloc_limits_expr cenv e` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `~is_extcode e` by metis_tac[alloc_limits_expr_not_extcode] >>
  irule stmt_expr_body_pre_mods >>
  gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def,
      type_stmt_assert_custom, int_calls_stmt_def, EVERY_APPEND] >>
  qexists_tac `int_calls_assert_reason (AssertCustomError err)` >> simp[]
QED

Theorem assert_custom_condition_source_pre:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt tops bindings (Assert e (AssertCustomError err)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assert e (AssertCustomError err)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Assert e (AssertCustomError err)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertCustomError err)) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Assert e (AssertCustomError err)) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (Assert e (AssertCustomError err))) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertCustomError err))) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >> drule_all_then ACCEPT_TAC assert_custom_condition_source_pre_at_support
QED

Theorem eval_raise_custom_non_normal:
  eval_stmt cx (Raise (RaiseCustomError err)) es = (res,ee) ==>
  res <> INL () /\ res <> INR BreakException /\ res <> INR ContinueException
Proof
  Cases_on `err` >>
  simp[Once evaluate_def] >>
  Cases_on `get_module_code cx (FST p)` >> simp[raise_def] >>
  rename1 `get_module_code cx _ = SOME tops` >>
  Cases_on `lookup_custom_error_args_in (SND p) tops` >> simp[raise_def] >>
  rename1 `lookup_custom_error_args_in _ tops = SOME params` >>
  Cases_on `order_custom_error_args params (CustomError p l l0)` >>
  simp[raise_def, bind_def] >>
  rename1 `order_custom_error_args _ _ = SOME args` >>
  Cases_on `eval_exprs cx args es` >>
  Cases_on `q`
  >- (Cases_on `build_custom_error_data (get_tenv cx) (SND p) (MAP SND params) x` >>
      simp[bind_def, lift_option_def, raise_def, return_def] >> rpt strip_tac >> gvs[]) >>
  simp[bind_def] >> strip_tac >> gvs[] >>
  imp_res_tac (cj 2 eval_expr_no_control) >> gvs[no_control_exc_def]
QED
