(* Projected AugAssign source readiness and its statement fragment. *)
Theory bodyFullAugAssignCaseCut
Ancestors
  bodyFullAugAssign bodyExprPreFacts bodyInvSplit bodyFullPredsMods
  bodyFullPostsMods bodySim bodySimFull compileUnit
  targetPlaceSim supportedStmts supportedStmtTraverse exprSimHypsDefs
  vyperTypeCallGraph vyperTypeCallStackSoundness vyperSubscriptOverlap[qualified]
  vyperTypeSystem list finite_map

Theorem augassign_frag_full_main:
  (!s'' p t' s'3' cur t'' s'4' ptv t'3'.
     eval_target_place cx t s'' = (INL p,t') /\
     read_place cx p s'3' = (INL cur,t'') /\
     place_type_value cx p s'4' = (INL ptv,t'3') ==>
     body_expr_full_ok_mods mods exps cx e) /\
  body_base_target_full_ok_mods mods exps cx t /\
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods src tops cenv cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (AugAssign ty t bop e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (AugAssign ty t bop e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' /\
  stmt_exprs_ok cenv (AugAssign ty t bop e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (AugAssign ty t bop e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
             (vyperSubscriptOverlap$accesses_stmt (AugAssign ty t bop e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (AugAssign ty t bop e)) /\
  frame_ret_ok_full_mods F mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx RetQ cenv ret_ty ==>
  stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
    cx lctx RetQ cenv
    (bodyPtrDefs$stmts_accesses cenv.ce_modules [AugAssign ty t bop e]) (stmt_env cenv lctx ret_ty (AugAssign ty t bop e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AugAssign ty t bop e)))
    (eval_stmt cx (AugAssign ty t bop e)) es
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (assume_tac o cj 1) supported_stmts_main_calls_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (AugAssign ty t bop e))` by
    (first_assum irule >> first_assum (irule_at Any) >> qexists_tac `bindings` >> simp[]) >>
  drule_all_then strip_assume_tac augassign_source_pre >>
  `src = cenv.ce_module` by fs[module_body_inv_def] >>
  pop_assum SUBST_ALL_TAC >>
  irule augassign_frag_full_pre >>
  qpat_assum `target_indices_pre_mods _ _ _ _ _` (irule_at Any) >>
  qpat_assum `type_stmt _ _ _ = _` (irule_at Any) >>
  qexistsl_tac [`tops`,`exps`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
