(* Source-support cut for the linked Log case. *)
Theory bodyFullLogCaseCut
Ancestors
  bodyFullLog bodyFullPredsMods bodyFullPostsMods bodyFullShadowBodyInv
  bodyInvSplit bodyInvCodeProps bodyInvMetadataProps bodyExprPreFacts bodyFullPreds
  bodySimFull bodySim exprSimHypsDefs exprSimSource allocLimits allocLimitsProps
  supportedStmts supportedExprs supportedStmtTraverse supportedExprTraverse
  compileUnit exprLowering gasShadow vyperInterpreter vyperTypeSystem
  vyperTypeEnvExtension vyperTypeExprSoundness vyperTypeCallGraph list

(* Typing and statement-wide guards specialize to each operand.  Resolve its
   calls using main-module support and the invariant at the reached state. *)
Theorem log_argument_body_pre_main[local]:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Log id args) /\
  type_stmt env ret_ty (Log id args) = SOME env' /\
  stmt_exprs_ok cenv (Log id args) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Log id args) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Log id args) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Log id args)) ==>
  !e st. MEM e args /\ expr_sim_inv_mods mods cenv cx env st ==>
    expr_body_pre_mods mods cenv cx env e st
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `well_typed_exprs env args` by fs[type_log_inversion] >>
  `EVERY (supported_pure_expr (main_module mods)) args` by
    fs[Once supported_stmt_def, supported_log_def, supported_pure_exprs_every] >>
  `alloc_limits_exprs cenv args` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  rpt gen_tac >> strip_tac >>
  `well_typed_expr env e` by metis_tac[well_typed_exprs_member] >>
  `supported_expr (main_module mods) e` by
    fs[supported_expr_def, EVERY_MEM] >>
  drule_all_then strip_assume_tac supported_expr_body_calls_mods >>
  `alloc_limits_expr cenv e` by metis_tac[alloc_limits_exprs_mem] >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  irule (Q.INST [`calls` |-> `[]`] (SPEC_ALL stmt_expr_body_pre_mods)) >>
  fs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, int_calls_stmt_def,
     supported_exprs_exists_every, EXISTS_MEM] >>
  rpt conj_tac >> metis_tac[call_evaluation_safe_exprs_mem]
QED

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
  frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (stmt_env cenv lctx ret_ty (Log id args))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Log id args)))
    (eval_stmt cx (Log id args)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule compile_log_frag_full_from_arguments >>
  asm_rewrite_tac[] >> qexistsl_tac [`env`,`exps`,`mods`,`tops`] >>
  asm_rewrite_tac[] >>
  match_mp_tac (Q.INST [`ret_ty` |-> `ret_ty`] log_argument_body_pre_main) >>
  asm_rewrite_tac[]
QED
