(*
 * Raise with a reason in the full body induction (bodySimFullMain), over
 * the finite-horizon joint judgment: the reason's joint fragment, its
 * revert-data encoding and the REVERT share one origin/memory/pointer
 * witness.
 *
 * TOP-LEVEL:
 *   compile_raise_reason_frag_full -- body_raise_reason_case_full's fragment
 *)
Theory bodyFullRaiseReason
Ancestors
  bodyFullShadowBodyInv
  stateRelProj
  bodyFullRaiseReasonLiteralAction bodyFullRaiseReasonNonliteral
  bodyFullPreds bodySimFull gasShadow bodySim exprSimHypsDefs supportedStmts
  loweringPosts vyperInterpreter vyperTypeSystem vyperState vyperAST list
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified]

val _ = Parse.hide "body";

Theorem compile_raise_reason_frag_full:
  !cx e DF lo d PG tops support_tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    body_expr_full_ok_mods mods exps cx e /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt support_tops bindings (Raise (RaiseReason e)) /\
    EVERY (source_body_call_supported cx) (int_calls_stmt (Raise (RaiseReason e))) /\
    (!target. supported_stmt_expr_exists
       (expr_abi_decode_target_root target) (Raise (RaiseReason e)) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\ ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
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
  rpt gen_tac >> strip_tac >>
  Cases_on `?ml str. e = Literal (BaseT (StringT ml)) (StringL str)`
  >- (gvs[] >> irule compile_raise_reason_literal_frag_full_action >>
      asm_rewrite_tac[] >>
      qexistsl_tac [`env`, `env'`, `exps`, `mods`, `tops`] >>
      asm_rewrite_tac[]) >>
  irule compile_raise_reason_nonliteral_frag_full >>
  asm_rewrite_tac[] >> conj_tac
  >- fs[] >>
  conj_tac >- (qexistsl_tac [`bindings`, `support_tops`] >> asm_rewrite_tac[]) >>
  qexistsl_tac [`env`, `env'`, `exps`, `mods`, `tops`] >>
  asm_rewrite_tac[]
QED
