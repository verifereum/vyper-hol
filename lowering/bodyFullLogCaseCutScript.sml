(* Source-support cut for the linked Log case. *)
Theory bodyFullLogCaseCut
Ancestors
  bodyFullLog bodyLogLinkedArgs bodyFullPredsMods bodyFullPostsMods bodyFullShadowBodyInv
  bodyInvSplit bodyExprPreFacts bodyFullPreds
  bodySimFull bodySim exprSimHypsDefs
  supportedStmts supportedStmtTraverse
  compileUnit exprLowering gasShadow vyperInterpreter vyperTypeSystem
  vyperTypeCallGraph list

Theorem log_frag_full_main:
  body_exprs_full_ok_mods mods exps cx args /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (Log id args) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Log id args) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Log id args) = SOME env' /\
  stmt_exprs_ok cenv (Log id args) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Log id args) /\
  call_evaluation_safe cx (int_calls_stmt (Log id args)) /\
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [Log id args]) (stmt_env cenv lctx ret_ty (Log id args))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Log id args)))
    (eval_stmt cx (Log id args)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Log id args))` by
    (drule_all_then (mp_tac o cj 1) supported_stmts_main_calls_mods >>
     disch_then (qspecl_then [`bindings`, `Log id args`, `ret_ty`, `env'`] mp_tac) >>
     simp[]) >>
  irule compile_log_frag_full_from_arguments >>
  asm_rewrite_tac[] >> qexistsl_tac [`env`,`exps`,`mods`,`tops`] >>
  asm_rewrite_tac[] >>
  match_mp_tac (Q.INST [`ret` |-> `ret_ty`, `tops` |-> `main_module mods`]
    log_argument_body_pre_with_support) >>
  asm_rewrite_tac[]
QED
