(* Source precondition and scope transport for the ordinary If statement. *)
Theory bodyFullIfStmtSource
Ancestors
  bodyLinkedUnqualifiedCallProps bodyLinkedCallResolution bodyInvCodeProps
  bodyExprPreFacts bodyFullPreds typedMemoryCopy allocLimitsProps
  supportedExprs vyperTypeCallGraph exprBodyPreProps supportedExprTraverse
  whitelistCheckerDecls bodyInvSplit exprSimHypsDefs list supportedStmts
  bodySim supportedStmtTraverse allocLimits bodyInvMetadataProps
  vyperTypeCallStackSoundness vyperTypeSystem exprSimSource[qualified]
  vyperTypeInvariants exprLowering exprLoweringProps supportedTypes
  vyperTyping finite_map bodyStorageCases vyperTypeEnvPreservation vyperState

Theorem if_stmt_condition_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods src tops cenv cx /\
  supported_stmt tops bindings (If e ss1 ss2) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (If e ss1 ss2) = SOME env' /\
  stmt_exprs_ok cenv (If e ss1 ss2) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (If e ss1 ss2) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (If e ss1 ss2) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (If e ss1 ss2)) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  strip_tac >>
  `supported_expr tops e` by fs[Once supported_stmt_def, supportedExprsTheory.supported_expr_def] >>
  `well_typed_expr env e` by fs[Once type_stmt_def, optionTheory.IS_SOME_EXISTS] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then assume_tac supported_expr_main_calls >>
  drule_then assume_tac (cj 1 well_typed_int_calls_fn_sigs) >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (irule supported_body_calls_resolve >> simp[] >>
     qexistsl_tac [`cenv`, `ctx`, `env`, `es`, `exps`, `mods`] >> simp[] >>
     `?art. check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art` by
       fs[body_const_cells_agree_def] >>
     `ALOOKUP mods src = SOME tops` by fs[module_body_inv_def] >>
     `linked_fn_sigs_declared mods cx env.fn_sigs` by fs[expr_sim_inv_mods_def] >>
     qpat_x_assum `EVERY (\c. FST c = NONE ==> _) _` mp_tac >>
     fs[EVERY_MEM, pairTheory.FORALL_PROD] >> strip_tac >> rpt strip_tac >>
     irule checked_linked_unqualified_call >> conj_tac
     >- (qexistsl [`src`,`tops`] >> simp[]) >>
     qexistsl [`art`,`cx`,`env.fn_sigs`] >> simp[]) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def,
     alloc_limits_stmt_def, int_calls_stmt_def] >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  simp[contract_inv_type_env, DE_MORGAN_THM, LEFT_AND_OVER_OR,
       supported_expr_exists_disj] >>
  reverse conj_tac
  >- (qexists `int_calls_stmts ss1 ++ int_calls_stmts ss2` >> simp[APPEND_ASSOC]) >>
  metis_tac[contract_inv_type_env]
QED

Theorem expr_sim_inv_mods_push_scope:
  expr_sim_inv_mods mods cenv cx env es ==>
  expr_sim_inv_mods mods cenv cx env (es with scopes := FEMPTY :: es.scopes)
Proof
  strip_tac >>
  `es with scopes := FEMPTY :: es.scopes =
   es with scopes updated_by CONS FEMPTY` by
    simp[evaluation_state_component_equality] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
  `env_consistent env cx (es with scopes updated_by CONS FEMPTY)` by
    (irule push_scope_env_consistent >> simp[]) >>
  `state_well_typed (es with scopes updated_by CONS FEMPTY)` by
    fs[state_well_typed_def, scope_well_typed_def] >>
  `popped_keys_indexed (es with scopes updated_by CONS FEMPTY).scopes` by
    fs[popped_keys_indexed_def] >>
  ASM_REWRITE_TAC [expr_sim_inv_mods_def] >> simp[]
QED
