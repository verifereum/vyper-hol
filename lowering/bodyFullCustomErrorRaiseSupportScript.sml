(* Resolve a custom error without tying argument support to the active owner. *)
Theory bodyFullCustomErrorRaiseSupport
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

Theorem custom_error_raise_source_at_support:
  !support_tops.
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt support_tops bindings (Raise (RaiseCustomError (CustomError id pos kw))) /\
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
    arg_types_fit (MAP expr_type args) (MAP SND params) /\
    custom_error_alloc_ok cenv (CustomError id pos kw) /\
    eval_stmt cx (Raise (RaiseCustomError (CustomError id pos kw))) =
      bind (eval_exprs cx args) (\vs. bind
        (lift_option (build_custom_error_data (get_tenv cx) (SND id)
          (MAP SND params) vs) "custom error encoding")
        (\data. raise (Error (RevertData data)))) /\
    !e st. MEM e args /\ expr_sim_inv_mods mods cenv cx env st ==>
      expr_body_pre_mods mods cenv cx env e st
Proof
  rpt gen_tac >> strip_tac >> PairCases_on `id` >> rename [ `CustomError (src,name) pos kw` ] >>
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
  `supported_expr support_tops e` by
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
