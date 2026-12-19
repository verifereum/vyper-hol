(* String-reason fragments at the linked statement-support boundary. *)
Theory bodyFullReasonCaseCuts
Ancestors
  bodyFullAssertReason bodyFullRaiseReason bodyExprPreFacts bodyFullPredsMods
  bodyFullShadowBodyInv bodyInvSplit bodySimFull exprSimHypsDefs supportedStmts
  supportedStmtTraverse compileUnit allocLimits gasShadow vyperTypeSystem
  vyperTypeCallGraph vyperInterpreter vyperState vyperAST list

Theorem raise_reason_frag_full_main:
  body_expr_full_ok_mods mods exps cx e /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Raise (RaiseReason e)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Raise (RaiseReason e)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Raise (RaiseReason e)) = SOME env' /\
  stmt_exprs_ok cenv (Raise (RaiseReason e)) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (Raise (RaiseReason e)) /\
  call_evaluation_safe cx (int_calls_stmt (Raise (RaiseReason e))) /\
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Raise (RaiseReason e)]) (stmt_env cenv lctx ret_ty (Raise (RaiseReason e)))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Raise (RaiseReason e))))
    (eval_stmt cx (Raise (RaiseReason e))) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Raise (RaiseReason e)))` by
    (drule_all_then (mp_tac o CONJUNCT1) supported_stmts_main_calls_mods >>
     disch_then (qspecl_then [`bindings`, `Raise (RaiseReason e)`, `ret_ty`, `env'`] mp_tac) >>
     simp[]) >>
  irule compile_raise_reason_frag_full >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> first_assum ACCEPT_TAC
QED

Theorem assert_reason_frag_full_main:
  (!s tv t. eval_expr cx e s = (INL tv,t) ==> body_expr_full_ok_mods mods exps cx se) /\
  body_expr_full_ok_mods mods exps cx e /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Assert e (AssertReason se)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Assert e (AssertReason se)) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Assert e (AssertReason se)) = SOME env' /\
  stmt_exprs_ok cenv (Assert e (AssertReason se)) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (Assert e (AssertReason se)) /\
  call_evaluation_safe cx (int_calls_stmt (Assert e (AssertReason se))) /\
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Assert e (AssertReason se)]) (stmt_env cenv lctx ret_ty (Assert e (AssertReason se)))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assert e (AssertReason se))))
    (eval_stmt cx (Assert e (AssertReason se))) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Assert e (AssertReason se)))` by
    (drule_all_then (mp_tac o CONJUNCT1) supported_stmts_main_calls_mods >>
     disch_then (qspecl_then [`bindings`, `Assert e (AssertReason se)`, `ret_ty`, `env'`] mp_tac) >>
     simp[]) >>
  irule compile_assert_reason_frag_full >>
  rpt (CHANGED_TAC (first_assum (irule_at Any))) >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
