(* Source readiness for the value snapshots of a linked Log statement. *)
Theory bodyLogLinkedArgs
Ancestors
  bodyExprPreFacts bodyInvMetadataProps bodyInvCodeProps bodyActiveStmtCallsMods
  bodyFullPreds bodySim bodyInvSplit supportedStmts supportedExprs
  supportedStmtTraverse supportedExprTraverse allocLimits allocLimitsProps
  exprSimSource exprSimHypsDefs vyperTypeSystem vyperTypeEnvExtension
  vyperTypeExprSoundness vyperTypeCallGraph vyperTypeCallStackSoundness list

Theorem log_argument_body_pre_with_support:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt tops bindings (Log id args) /\
  type_stmt env ret (Log id args) = SOME env' /\
  stmt_exprs_ok cenv (Log id args) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Log id args) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Log id args) ==>
     EXISTS (occurs_abi_decode_target target o SND) mods) /\
  EVERY (source_body_call_supported cx) (int_calls_stmt (Log id args)) /\
  call_evaluation_safe cx (int_calls_stmt (Log id args)) ==>
  !e st. MEM e args /\ expr_sim_inv_mods mods cenv cx env st ==>
    expr_body_pre_mods mods cenv cx env e st
Proof
  strip_tac >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `well_typed_exprs env args` by fs[type_log_inversion] >>
  `supported_pure_exprs tops args` by fs[Once supported_stmt_def, supported_log_def] >>
  simp[Once supported_stmt_expr_exists_def] >> rpt strip_tac >>
  `alloc_limits_exprs cenv args` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `alloc_limits_expr cenv e` by metis_tac[alloc_limits_exprs_mem] >>
  `well_typed_expr env e` by metis_tac[well_typed_exprs_member] >>
  `supported_expr tops e` by
    fs[supported_expr_def, supported_pure_exprs_every, EVERY_MEM] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  irule stmt_expr_body_pre_mods >>
  fs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, int_calls_stmt_def] >>
  `~is_extcode e` by metis_tac[alloc_limits_expr_not_extcode] >>
  simp[] >> rpt conj_tac
  >- (fs[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[])
  >- (fs[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[])
  >- (fs[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[])
  >- (fs[supported_exprs_exists_every, EXISTS_MEM] >> metis_tac[])
  >- metis_tac[int_calls_exprs_every_mem] >>
  qexists_tac `[]` >> simp[] >> metis_tac[call_evaluation_safe_exprs_mem]
QED

Theorem body_log_linked_child_pre:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  supported_stmt tops bindings (Log id args) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret (Log id args) = SOME env' /\
  stmt_exprs_ok cenv (Log id args) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Log id args) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Log id args) ==>
     EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Log id args)) ==>
  !e st. MEM e args /\ expr_sim_inv_mods mods cenv cx env st ==>
    expr_body_pre_mods mods cenv cx env e st
Proof
  strip_tac >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Log id args))` by
    (drule_all_then (mp_tac o CONJUNCT1) active_stmt_calls_resolve_mods >> metis_tac[]) >>
  match_mp_tac log_argument_body_pre_with_support >>
  asm_rewrite_tac[]
QED
