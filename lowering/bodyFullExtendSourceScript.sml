Theory bodyFullExtendSource
Ancestors
  bodyExprPreFacts bodyInvCodeProps bodyInvMetadataProps
  bodyFlatTargetIndexPreMods bodySimAugPlaceLoad targetPlaceSim
  targetPlaceLive targetPlaceSimCasesBase popTargetPre
  supportedStmtTraverse supportedExprTraverse supportedExprs supportedStmts
  allocLimits allocLimitsProps exprSimHypsDefs exprBodyPreProps bodySim bodyCallSupport
  exprLowering vyperAST vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperTypeInvariants vyperTypeSystem list

Theorem extend_typing_target:
  type_stmt env ret_ty (Extend target e) = SOME env' ==>
  ?elem cap src_ty src_cap.
    type_place_target env target = SOME (Type (ArrayT elem (Dynamic cap))) /\
    expr_type e = ArrayT src_ty (Dynamic src_cap) /\
    well_typed_expr env e /\ type_widens_to env.type_defs src_ty elem /\
    assignable_type env.type_defs elem
Proof
  simp[Once type_stmt_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem extend_main_rhs_pre:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Extend target e) /\
  type_stmt env ret_ty (Extend target e) = SOME env' /\
  stmt_exprs_ok cenv (Extend target e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Extend target e) /\
  (!ty. supported_stmt_expr_exists (expr_abi_decode_target_root ty) (Extend target e) ==>
    EXISTS (occurs_abi_decode_target ty o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Extend target e)) ==>
  !es. expr_sim_inv_mods mods cenv cx env es ==> expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >> gen_tac >> strip_tac >>
  drule_then strip_assume_tac extend_typing_target >>
  `supported_expr (main_module mods) e` by fs[Once supported_stmt_def, supported_expr_def] >>
  drule_all_then strip_assume_tac supported_expr_body_calls_mods >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `call_evaluation_safe cx (int_calls_expr e)` by
    (fs[int_calls_stmt_def] >> metis_tac[call_evaluation_safe_append_right]) >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def, alloc_limits_stmt_def] >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  simp[DE_MORGAN_THM, LEFT_AND_OVER_OR, supported_expr_exists_disj] >>
  qexists_tac `[]` >> simp[]
QED

Theorem extend_main_target_indices_pre:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Extend target e) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Extend target e) = SOME env' /\
  stmt_exprs_ok cenv (Extend target e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Extend target e) /\
  (!ty. supported_stmt_expr_exists (expr_abi_decode_target_root ty) (Extend target e) ==>
    EXISTS (occurs_abi_decode_target ty o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Extend target e)) ==>
  target_indices_pre_mods mods cenv cx env target
Proof
  strip_tac >> drule_then strip_assume_tac extend_typing_target >>
  rename1 `type_place_target env target = SOME (Type (ArrayT elem (Dynamic cap)))` >>
  drule_all_then (assume_tac o cj 1) supported_stmts_main_calls_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Extend target e))` by
    (first_assum (drule_then drule) >> simp[]) >>
  drule_then assume_tac supported_stmt_body_safe >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `alloc_limits_target cenv target /\
   ~supported_target_exists (\x. ~is_extcode x /\ ~byte_widths_expr x) target` by
    fs[stmt_exprs_ok_def, alloc_limits_stmt_def, supported_stmt_expr_exists_def] >>
  irule target_indices_pre_mods_from_flat_checks >> simp[] >>
  strip_tac >>
  qspecl_then [`target`,`Type (ArrayT elem (Dynamic cap))`]
    match_mp_tac target_indices_pre_of_body_mods >>
  fs[body_stmt_safe_def, int_calls_stmt_def, EVERY_APPEND, supported_stmt_expr_exists_def] >>
  drule_then assume_tac stmt_exprs_ok_module_const_name_free >>
  fs[supported_stmt_expr_exists_def] >>
  metis_tac[call_evaluation_safe_append_left]
QED

Theorem extend_rhs_pre_after_target:
  expr_sim_inv_mods mods cenv cx env es /\
  target_indices_pre_mods mods cenv cx env target /\
  eval_target_place cx target es = (INL p,mid) /\
  (!s. expr_sim_inv_mods mods cenv cx env s ==> expr_body_pre_mods mods cenv cx env e s) ==>
  expr_body_pre_mods mods cenv cx env e mid
Proof
  strip_tac >> first_x_assum irule >> irule aug_place_target_inv_mods >>
  goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >> simp[]
QED
