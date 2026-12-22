(* Source-support cut for the linked annotated-declaration case. *)
Theory bodyFullAnnAssignCaseCut
Ancestors
  bodyFullAnnAssign bodyFullPredsMods bodyFullShadowBodyInv bodyFullPostsMods
  bodyExprPreFacts bodyInvSplit bodySimFull exprSimHypsDefs
  bodyFullAssignLocalLayout[qualified] supportedStmts supportedStmtTraverse
  compileUnit allocLimits exprLowering gasShadow vyperTypeSystem vyperTypeCallGraph
  vyperInterpreter vyperContext vyperValue

Theorem annassign_frag_full_main:
  (!tenv s'' tyv t.
     tenv = get_tenv cx /\
     lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type" s'' =
       (INL tyv,t) ==> body_expr_full_ok_mods mods exps cx e) /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (AnnAssign id typ e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (AnnAssign id typ e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  ce_locals_declared cenv env /\ locals_alloc_ok cenv env /\
  type_stmt env ret_ty (AnnAssign id typ e) = SOME env' /\
  stmt_exprs_ok cenv (AnnAssign id typ e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
     (AnnAssign id typ e) /\
  call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [AnnAssign id typ e]) (stmt_env cenv lctx ret_ty (AnnAssign id typ e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
    (eval_stmt cx (AnnAssign id typ e)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `supported_expr (main_module mods) e` by fs[supported_stmt_annassign] >>
  `well_typed_expr env e` by gvs[type_stmt_annassign, AllCaseEqs()] >>
  `~expr_has_evm_run e /\
   EVERY (source_body_call_supported cx) (int_calls_stmt (AnnAssign id typ e))` by
    (drule_all supported_expr_body_calls_mods >> simp[int_calls_stmt_def]) >>
  Cases_on `is_word_type typ`
  >- (irule body_annassign_word_full >>
      asm_rewrite_tac[] >> qexistsl_tac [`env`,`env'`,`exps`,`mods`,`tops`] >>
      asm_rewrite_tac[]) >>
  Cases_on `expr_type e = typ \/ is_bytestring_type typ \/
            has_length_word typ /\ is_empty_value_expr e`
  >- (Cases_on `lowered_value_type cenv e = expr_type e \/
                is_bytestring_type (expr_type e) /\
                is_bytestring_type (lowered_value_type cenv e) /\
                arg_type_fits (lowered_value_type cenv e) (expr_type e)`
      >- (`lowered_value_type cenv e = typ \/ is_bytestring_type typ \/
           has_length_word typ /\ is_empty_value_expr e` by metis_tac[] >>
          `0 < type_memory_bytes cenv typ` by
            (`assignable_type env.type_defs typ` by gvs[type_stmt_annassign, AllCaseEqs()] >>
             drule_all_then ACCEPT_TAC
               bodyFullAssignLocalLayoutTheory.expr_sim_inv_mods_memory_bytes_pos) >>
          irule body_annassign_memory_full >>
          asm_rewrite_tac[] >> qexistsl_tac [`env`,`env'`,`exps`,`mods`,`tops`] >>
          asm_rewrite_tac[]) >>
      irule body_annassign_widened_full >>
      asm_rewrite_tac[] >> qexistsl_tac [`env`,`env'`,`exps`,`mods`,`tops`] >>
      asm_rewrite_tac[]) >>
  irule body_annassign_other_full >>
  asm_rewrite_tac[] >> qexistsl_tac [`env`,`env'`,`exps`,`mods`,`tops`] >>
  asm_rewrite_tac[]
QED
