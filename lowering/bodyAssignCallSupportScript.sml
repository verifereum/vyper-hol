(* Resolve assignment calls at the support table, independently of layout ownership. *)
Theory bodyAssignCallSupport
Ancestors
  bodyExprPreFacts bodyActiveStmtCallsMods bodyStorageCases bodyLinkedCallResolution
  whitelistCheckerDecls bodyInvSplit bodyCallSupport exprSimHypsDefs compileUnit
  supportedStmts supportedExprTraverse supportedDecls vyperTypeContract vyperTypeCallGraph
  bodySim bodyInvCodeProps[qualified] bodyInvMetadataProps[qualified]
  supportedStmtTraverse allocLimits allocLimitsProps[qualified] list
  vyperTypeCallStackSoundness[qualified]

Theorem assign_stmt_calls_at_support:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\ body_const_cells_agree mods cx env es /\
  (stops <> tops ==> stops = main_module mods) /\
  supported_stmt stops bindings s /\ type_stmt env ret_ty s = SOME env' ==>
  EVERY (source_body_call_supported cx) (int_calls_stmt s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `stops = tops`
  >- (gvs[] >>
      drule_all_then (mp_tac o CONJUNCT1) active_stmt_calls_resolve_mods >>
      disch_then irule >> conj_tac >> goal_assum (drule_at Any) >> simp[]) >>
  `stops = main_module mods` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  drule_all_then (mp_tac o CONJUNCT1) supported_stmts_main_calls_mods >>
  disch_then irule >> conj_tac >> goal_assum (drule_at Any) >> simp[]
QED

Theorem assign_rhs_pre_at_support:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  (stops <> tops ==> stops = main_module mods) /\
  supported_stmt stops bindings (Assign tgt e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Assign tgt e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Assign tgt e) = SOME env' /\
  stmt_exprs_ok cenv (Assign tgt e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Assign tgt e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign tgt e)) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `well_typed_expr env e` by
    (qpat_x_assum `type_stmt _ _ (Assign _ e) = SOME _` mp_tac >>
     Cases_on `well_typed_expr env e` >>
     simp[Once vyperTypeSystemTheory.type_stmt_def]) >>
  `supported_expr stops e` by
    fs[Once supported_stmt_def, supported_assignment_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (drule_all_then mp_tac assign_stmt_calls_at_support >>
     simp[int_calls_stmt_def, EVERY_APPEND]) >>
  `call_evaluation_safe cx (int_calls_expr e)` by
    (qpat_x_assum `call_evaluation_safe _ _` mp_tac >>
     simp[int_calls_stmt_def] >>
     metis_tac[vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_right]) >>
  drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  drule_then assume_tac bodyInvMetadataPropsTheory.contract_inv_type_env >>
  `alloc_limits_expr cenv e` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  drule_then assume_tac allocLimitsPropsTheory.alloc_limits_expr_not_extcode >>
  qspecl_then [`mods`,`cenv`,`cx`,`env`,`e`,`es`,`[]`] mp_tac stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, supported_assignment_exists_def]
QED

Theorem assign_target_calls_at_support:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\ body_const_cells_agree mods cx env es /\
  (stops <> tops ==> stops = main_module mods) /\
  IS_SOME (type_place_target env t) /\ supported_target stops bindings t ==>
  ~supported_target_exists expr_evm_run_root t /\
  EVERY (source_body_call_supported cx) (int_calls_target t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `stops = tops`
  >- (gvs[] >> drule_all_then ACCEPT_TAC active_target_calls_resolve_mods) >>
  `stops = main_module mods` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  `~supported_target_exists expr_evm_run_root t /\
   EVERY (\c. FST c = NONE ==>
     IS_SOME (supported_function_decl (main_module mods) c Internal)) (int_calls_target t)` by
    (Cases_on `t` >>
     gvs[supported_target_def, supported_expr_exists_def, int_calls_expr_def] >>
     drule_then mp_tac supported_target_info_main_calls >>
     simp[supported_expr_exists_def, int_calls_expr_def]) >>
  drule_then assume_tac (cj 3 well_typed_int_calls_fn_sigs) >>
  simp[] >> irule supported_body_calls_resolve >>
  qexistsl_tac [`cenv`, `ctx`, `env`, `es`, `exps`, `mods`] >> fs[]
QED

(* Discharge the support condition when the caller uses a Boolean selector. *)
Theorem assign_support_choice:
  ((if project then main else owner) <> owner ==>
   (if project then main else owner) = main) <=> T
Proof
  Cases_on `project` >> simp[]
QED
