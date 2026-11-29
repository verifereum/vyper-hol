(* The RHS is checked against the selected module, with linked call resolution. *)
Theory augAssignLinkedRhsPre
Ancestors
  bodyActiveStmtCallsMods bodyExprPreFacts bodyInvMetadataProps bodyInvCodeProps
  stmtSimAugAssignPlace exprSimHypsDefs bodyFullPreds bodySim
  supportedStmts supportedStmtTraverse supportedExprTraverse allocLimits allocLimitsProps
  vyperTypeCallStackSoundness vyperTypeCallGraph vyperTypeSystem list

Theorem augassign_linked_rhs_pre:
  (contract_inv mods exps ctx cenv cx /\
   module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt tops bindings (AugAssign ty t bop e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (AugAssign ty t bop e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' /\
  stmt_exprs_ok cenv (AugAssign ty t bop e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign ty t bop e) /\
  call_evaluation_safe cx (int_calls_stmt (AugAssign ty t bop e)) ==>
  expr_body_pre_mods mods cenv cx env e es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac (cj 1 supported_augassign_contract) >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then strip_assume_tac aug_place_typing >>
  drule_all_then (map_every assume_tac o CONJUNCTS) active_stmt_calls_resolve_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (qpat_assum `!bindings s ret env'. supported_stmt tops bindings s /\ _ ==> _`
       (qspecl_then [`bindings`, `AugAssign ty t bop e`, `ret_ty`, `env'`] mp_tac) >>
     simp[int_calls_stmt_def, EVERY_APPEND]) >>
  `call_evaluation_safe cx (int_calls_expr e)` by
    (qpat_assum `call_evaluation_safe _ _` mp_tac >>
     pure_rewrite_tac[int_calls_stmt_def] >>
     disch_then (ACCEPT_TAC o MATCH_MP call_evaluation_safe_append_right)) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `alloc_limits_expr cenv e` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `~is_extcode e` by metis_tac[alloc_limits_expr_not_extcode] >>
  qspecl_then [`mods`,`cenv`,`cx`,`env`,`e`,`es`,`[]`] mp_tac stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def]
QED
