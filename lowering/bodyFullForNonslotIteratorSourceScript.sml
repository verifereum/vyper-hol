(* Source expression readiness for the linked non-slot array iterator. *)
Theory bodyFullForNonslotIteratorSource
Ancestors
  bodyExprPreFacts bodyFullForFacts bodyInvCodeProps bodyInvMetadataProps
  bodyInvSplit bodyCallSupport bodySim exprSimHypsDefs compileUnit
  supportedStmts supportedExprTraverse supportedStmtTraverse supportedProgram
  allocLimits allocLimitsProps vyperAST vyperTypeSystem vyperTypeCallGraph
  vyperTypeCallStackSoundness list

(* Iterator support need not come from the module that owns the body. *)
Theorem nonslot_iterator_expr_pre_with_support:
  contract_inv mods exps ctx c cx /\
  supported_iterator support_tops typ (Array e) n /\
  expr_type e = ArrayT typ bd /\ well_typed_iterator env typ (Array e) /\
  expr_sim_inv_mods mods c cx env es /\ stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root c env)
    (For id typ (Array e) n loop_body) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) ==>
  expr_body_pre_mods mods c cx env e es
Proof
  strip_tac >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `~expr_has_evm_run e` by
    (Cases_on `supported_expr support_tops e`
     >- drule_then ACCEPT_TAC supported_expr_no_evm_run >>
     Cases_on `e` >> gvs[supported_iterator_def, expr_has_evm_run_thm]) >>
  qpat_assum `stmt_exprs_ok c _` (strip_assume_tac o SIMP_RULE std_ss
    [stmt_exprs_ok_def, alloc_limits_stmt_def, alloc_limits_iterator_def,
     supported_stmt_expr_exists_def, supported_iterator_exists_def, DE_MORGAN_THM]) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  qspecl_then [`mods`, `c`, `cx`, `env`, `e`, `es`, `int_calls_stmts loop_body`]
    mp_tac stmt_expr_body_pre_mods >>
  gvs[well_typed_iterator_def, LEFT_AND_OVER_OR, supported_expr_exists_disj,
      supported_stmt_expr_exists_def, supported_iterator_exists_def,
      int_calls_stmt_def, int_calls_iterator_def, EVERY_APPEND]
QED

Theorem nonslot_iterator_expr_pre_main_mods:
  contract_inv mods exps ctx c cx /\
  expr_sim_inv_mods mods c cx env es /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root c env)
    (For id typ (Array e) n loop_body) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) ==>
  expr_body_pre_mods mods c cx env e es
Proof
  strip_tac >>
  drule_then (assume_tac o cj 3) type_stmt_for_projection >>
  drule_then assume_tac supported_stmt_for_projection >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (For id typ (Array e) n loop_body))` by
    (drule_all_then (mp_tac o cj 1) supported_stmts_main_calls_mods >>
     disch_then (qspecl_then [`bindings`, `For id typ (Array e) n loop_body`, `ret_ty`, `env'`] mp_tac) >>
     simp[]) >>
  drule_then strip_assume_tac type_stmt_for_array_bound >>
  drule_all_then ACCEPT_TAC nonslot_iterator_expr_pre_with_support
QED
