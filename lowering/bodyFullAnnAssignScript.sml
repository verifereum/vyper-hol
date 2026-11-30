(*
 * Annotated declaration over the finite-horizon joint judgment.
 * Stated over the finite-horizon full family (bodySimFull), one sub-shape
 * per S1 dispatch arm of bodySimStmtCases/bodySimDeclCases, so the case in
 * bodyFullCases closes by the same case split.
 *
 * TOP-LEVEL: the body_*_full sub-shape theorems below.
 *)
Theory bodyFullAnnAssign
Ancestors
  bodyActiveStmtCallsMods[qualified]
  bodyFullShadowBodyInv
  bodyFullAnnAssignWord bodyFullAnnAssignWidened bodyFullAnnAssignMemoryPost
  bodyFullAnnAssignMemory bodyFullAnnAssignOther bodyFullShared exprSimAggregateLayout typedMemoryCopy
  bodyDeclCopyMemory vyperTypeInvariants allocLimits
  bodyFullIfExpReach bodyFullHashKeccakFixed loweringPosts
  vyperTypeCallGraph supportedExprTraverse
  bodyFullPreds bodySimFull gasShadow bodySim exprSimHypsDefs supportedStmts
  bodySimDeclCases bodyExprPreFacts bodyDeclareLocalInvariant exprSimHyps exprSimSource
  bodyInvMetadataProps allocLimitsProps
  supportedStmtTraverse vyperTypeArgFits
  compileEnv exprLowering stmtLowering vyperTypeSystem vyperContext
  vyperInterpreter vyperState vyperValue vyperAST list finite_map
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified]

val _ = Parse.hide "body";

Theorem type_stmt_annassign:
  type_stmt env ret_ty (AnnAssign id typ e) =
    (if well_typed_expr env e /\ assignable_type env.type_defs typ /\
        type_widens_to env.type_defs (expr_type e) typ /\
        id NOTIN FDOM env.var_types
     then SOME (extend_local env id typ T) else NONE)
Proof
  simp[Once type_stmt_def]
QED

Theorem supported_stmt_annassign:
  supported_stmt tops bindings (AnnAssign id typ e) =
    (supported_place_type tops typ /\ supported_expr tops e)
Proof
  simp[Once supported_stmt_def]
QED

Theorem annassign_full_declared_rhs_pre:
  body_stmt_safe tops (AnnAssign id typ e) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ supported_expr tops e /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (AnnAssign id typ e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  expr_sim_inv_mods mods cenv cx env es /\ well_typed_expr env e /\
  id NOTIN FDOM env.var_types /\ FLOOKUP cenv.ce_vars id = NONE /\
  stmt_exprs_ok cenv (AnnAssign id typ e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (AnnAssign id typ e) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (AnnAssign id typ e)) /\
  call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
  declare_local cenv id typ st = (c,st1) ==>
  (contract_inv mods exps ctx c cx /\
     module_body_inv mods c.ce_module tops c cx) /\ expr_body_pre_mods mods c cx env e es
Proof
  strip_tac >>
  drule_then assume_tac bodyInvExecutionPropsTheory.contract_inv_alloca_locals >>
  `same_frame cenv c` by
    (drule_then irule declare_local_same_frame >> simp[]) >>
  `c.ce_module = cenv.ce_module /\ c.ce_module_vars = cenv.ce_module_vars` by
    (fs[same_frame_def] >> qpat_x_assum `_ = cenv` (SUBST1_TAC o SYM) >>
     simp[]) >>
  drule_all_then strip_assume_tac body_inv_same_frame_mods >>
  conj_tac >- simp[] >>
  drule_all_then assume_tac expr_sim_inv_mods_declare_local >>
  drule_all_then assume_tac annassign_declare_exprs_ok >>
  qpat_assum `contract_inv _ _ _ c _`
    (assume_tac o MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac supported_expr_no_evm_run >>
  fs[stmt_exprs_ok_def,supported_stmt_expr_exists_def,alloc_limits_stmt_def,
     int_calls_stmt_def,compileVyperTheory.stmt_valued_return_def] >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  `byte_widths_expr e` by
    (CCONTR_TAC >>
     qpat_x_assum `~supported_expr_exists (\x. ~is_extcode x /\ _) _` mp_tac >>
     simp[] >> irule supported_expr_exists_root >> simp[]) >>
  `unallocated_bare_global_root c env = unallocated_bare_global_root cenv env` by
    (simp[FUN_EQ_THM] >> Cases >> simp[unallocated_bare_global_root_def]) >>
  simp[expr_body_pre_mods_def]
QED

Theorem annassign_word_full_source:
  (!tenv s'' tyv t.
    tenv = get_tenv cx /\
    lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type" s'' =
      (INL tyv,t) ==> body_expr_full_ok_mods mods exps cx e) /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  supported_stmt tops bindings (AnnAssign id typ e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (AnnAssign id typ e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (AnnAssign id typ e) = SOME env' /\
  stmt_exprs_ok cenv (AnnAssign id typ e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (AnnAssign id typ e) /\
  EVERY (source_body_call_supported cx)
    (int_calls_stmt (AnnAssign id typ e)) /\
  call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
  is_word_type typ ==>
  well_typed_expr env e /\ expr_type e = typ /\
  id NOTIN FDOM env.var_types /\ cenv.ce_alloca_locals /\
  supported_expr tops e /\ expr_body_pre_mods mods cenv cx env e es /\
  body_expr_full_ok_mods mods exps cx e /\
  ?tyv. evaluate_type (get_tenv cx) typ = SOME tyv
Proof
  strip_tac >>
  `well_typed_expr env e /\ assignable_type env.type_defs typ /\
   expr_type e = typ /\ id NOTIN FDOM env.var_types` by
    (gvs[type_stmt_annassign, AllCaseEqs()] >>
     metis_tac[type_widens_to_word]) >>
  `supported_expr tops e` by fs[supported_stmt_annassign] >>
  `cenv.ce_alloca_locals` by
    (drule_then ACCEPT_TAC bodyInvExecutionPropsTheory.contract_inv_alloca_locals) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (drule_then assume_tac bodyInvMetadataPropsTheory.contract_inv_type_env >>
     drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
     drule_then assume_tac supportedExprTraverseTheory.supported_expr_no_evm_run >>
     `alloc_limits_expr cenv e` by
       fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
     `~is_extcode e` by
       (drule_then ACCEPT_TAC allocLimitsPropsTheory.alloc_limits_expr_not_extcode) >>
     irule stmt_expr_body_pre_mods >>
     gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, int_calls_stmt_def] >>
     qexists_tac `[]` >> simp[]) >>
  drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `?tyv. evaluate_type (get_tenv cx) typ = SOME tyv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  `body_expr_full_ok_mods mods exps cx e` by
    (first_x_assum irule >>
     qexistsl_tac [`es`, `es`, `get_tenv cx`, `tyv`] >>
     simp[lift_option_type_def, return_def]) >>
  simp[]
QED

(* Use the RHS simulation clause with the real declaration's typing facts. *)
fun annassign_rhs_sim_tac g =
  (qpat_assum `body_expr_full_ok _ _`
     (strip_assume_tac o ONCE_REWRITE_RULE [body_expr_full_ok_def]) >>
   qpat_assum `!DF lo d PG tops ctx sc f sf ce env ty es.
                 _ ==> expr_sim_full _ _ _ _ _ _ /\ expr_vv_sim_full _ _ _ _ _ _`
     (drule_all_then strip_assume_tac) >>
   simp[]) g;

(* A word local. *)

Theorem body_annassign_word_full:
  !cx id typ e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type" s'' =
       (INL tyv,t) ==>
       body_expr_full_ok_mods mods exps cx e) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AnnAssign id typ e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AnnAssign id typ e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AnnAssign id typ e) = SOME env' /\
    stmt_exprs_ok cenv (AnnAssign id typ e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AnnAssign id typ e) /\
    call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    is_word_type typ ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AnnAssign id typ e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
      (eval_stmt cx (AnnAssign id typ e)) es
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (AnnAssign id typ e))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  `FLOOKUP cenv.ce_vars id = NONE` by
    (irule declared_name_unbound >> metis_tac[]) >>
  `well_typed_expr env e /\ assignable_type env.type_defs typ /\
   expr_type e = typ /\ id NOTIN FDOM env.var_types` by
    (gvs[type_stmt_annassign, AllCaseEqs()] >>
     metis_tac[type_widens_to_word]) >>
  drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `?tyv. evaluate_type (get_tenv cx) typ = SOME tyv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  `body_expr_full_ok_mods mods exps cx e` by
    (first_x_assum irule >>
     qexistsl_tac [`es`,`es`,`get_tenv cx`,`tyv`] >>
     simp[lift_option_type_def, return_def]) >>
  `cenv.ce_alloca_locals` by metis_tac[bodyInvExecutionPropsTheory.contract_inv_alloca_locals] >>
  `supported_expr tops e` by fs[supported_stmt_annassign] >>
  `body_stmt_safe tops (AnnAssign id typ e)` by
    metis_tac[supported_stmt_body_safe] >>
  `lookup_scopes id es.scopes = NONE` by
    (fs[env_consistent_def, env_scopes_consistent_def] >>
     Cases_on `lookup_scopes id es.scopes` >> simp[] >>
     qpat_x_assum `!id entry. lookup_scopes _ _ = _ ==> _`
       (drule_then mp_tac) >> simp[FLOOKUP_DEF]) >>
  rw[stmt_frag_full_def] >>
  fs[stmt_env_def, declare_stmt_local_def, gas_shadow_stmt_def,
     comp_bind_def, comp_ignore_bind_def, comp_return_def,
     pairTheory.pair_case_thm] >>
  Cases_on `declare_local cenv id (expr_type e) sa` >>
  rename1 `declare_local _ _ _ sa = (decl_ce,r)` >>
  Cases_on `declare_local (gas_shadow_env T cenv) id (expr_type e) shadow_sa` >>
  rename1 `declare_local _ _ _ shadow_sa = (shadow_decl_ce,r')` >>
  `shadow_decl_ce = gas_shadow_env T decl_ce /\ gas_shadow_state r r'` by
    (mp_tac (Q.INST [`cenv` |-> `cenv`, `id` |-> `id`,
       `ty` |-> `expr_type e`, `sd` |-> `T`]
       (REWRITE_RULE [gasShadowCompileStmtBaseTheory.gas_shadow_compiles_env_def]
         gasShadowCompileStmtBaseTheory.gas_shadow_compiles_env_declare_local)) >>
     disch_then (qspecl_then [`sa`,`shadow_sa`] mp_tac) >> simp[]) >>
  qpat_x_assum `shadow_decl_ce = _` SUBST_ALL_TAC >>
  Cases_on `compile_stmt decl_ce lctx ret_ty (AnnAssign id (expr_type e) e) r` >>
  Cases_on `compile_stmt (gas_shadow_env T decl_ce) lctx ret_ty
              (AnnAssign id (expr_type e) (gas_shadow_expr e)) r'` >>
  gvs[] >>
  rename1 `declare_local _ _ _ sa = (rhs_ce,r)` >>
  drule_all_then strip_assume_tac annassign_full_declared_rhs_pre >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      rhs_ce cx (expr_type e) e es` by
    (qpat_assum `body_expr_full_ok_mods _ _ _ _`
      (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func ce env ty es.
                  _ ==> expr_sim_full_mods _ _ _ _ _ _ /\ expr_vv_sim_full_mods _ _ _ _ _ _`
       (drule_all_then strip_assume_tac) >>
     simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  `ctx_has_dalloca ctx ==>
    (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s)` by
    metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
  drule_all annassign_word_full_execution_sep >>
  disch_then (qspec_then `RetQ` assume_tac) >>
  drule_all gas_outcome_full_mods_return_buf_allocas >>
  disch_then (fn th => irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
    irule_at Any th) >>
  simp[] >> rpt strip_tac >> qexists_tac `ce` >> simp[] >>
  metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp]
QED

(* A memory local whose source is stored at its own layout. *)
Theorem body_annassign_memory_full:
  !cx id typ e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type" s'' =
       (INL tyv,t) ==>
       body_expr_full_ok_mods mods exps cx e) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AnnAssign id typ e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AnnAssign id typ e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AnnAssign id typ e) = SOME env' /\
    stmt_exprs_ok cenv (AnnAssign id typ e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AnnAssign id typ e) /\
    call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~is_word_type typ /\
    0 < type_memory_bytes cenv typ /\
    (lowered_value_type cenv e = typ \/ is_bytestring_type typ \/
     has_length_word typ /\ is_empty_value_expr e) /\
    (lowered_value_type cenv e = expr_type e \/
     is_bytestring_type (expr_type e) /\
     is_bytestring_type (lowered_value_type cenv e) /\
     arg_type_fits (lowered_value_type cenv e) (expr_type e)) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AnnAssign id typ e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
      (eval_stmt cx (AnnAssign id typ e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `well_typed_expr env e /\ assignable_type env.type_defs typ /\
   type_widens_to env.type_defs (expr_type e) typ /\
   id NOTIN FDOM env.var_types` by
    gvs[type_stmt_annassign, AllCaseEqs()] >>
  `FLOOKUP cenv.ce_vars id = NONE` by
    (irule declared_name_unbound >> metis_tac[]) >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `?tyv. evaluate_type (get_tenv cx) typ = SOME tyv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  `body_expr_full_ok_mods mods exps cx e` by
    (first_x_assum irule >>
     qexistsl_tac [`es`,`es`,`get_tenv cx`,`tyv`] >>
     simp[lift_option_type_def, return_def]) >>
  `supported_expr tops e` by fs[supported_stmt_annassign] >>
  `body_stmt_safe tops (AnnAssign id typ e)` by
    metis_tac[supported_stmt_body_safe] >>
  `lookup_scopes id es.scopes = NONE` by
    (fs[env_consistent_def, env_scopes_consistent_def] >>
     Cases_on `lookup_scopes id es.scopes` >> simp[] >>
     qpat_x_assum `!id entry. lookup_scopes _ _ = _ ==> _`
       (drule_then mp_tac) >> simp[FLOOKUP_DEF]) >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (AnnAssign id typ e))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (drule_then assume_tac bodyInvCodePropsTheory.contract_inv_cenv_modules >>
     drule_then assume_tac bodyInvMetadataPropsTheory.contract_inv_type_env >>
     drule_then assume_tac supported_expr_no_evm_run >>
     `alloc_limits_expr cenv e` by
       fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
     `~is_extcode e` by metis_tac[allocLimitsPropsTheory.alloc_limits_expr_not_extcode] >>
     irule (Q.INST [`calls` |-> `[]`] (SPEC_ALL stmt_expr_body_pre_mods)) >>
     gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def, int_calls_stmt_def]) >>
  irule annassign_memory_full_execution >> simp[] >>
  qexistsl_tac [`env`,`exps`,`mods`,`tops`] >> simp[] >>
  rpt gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac annassign_full_declared_rhs_pre >>
  qpat_assum `body_expr_full_ok_mods _ _ _ _`
    (mp_tac o CONJUNCT1 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `cenv_module_pins_mods mods ce` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >>
  disch_then (qspecl_then [`ty`,`es`,`e`,
    `(DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)`] assume_tac) >>
  qpat_assum `!DF lo d PG func shadow_func ty. _ /\ _`
    (qspecl_then [`DF`,`lo`,`d`,`PG`,`func`,`shadow_func`,`ty`] strip_assume_tac) >>
  fs[bodyFullPostsModsTheory.expr_sim_full_mods_widened]
QED

(* A memory local whose source is a widened aggregate. *)
Theorem body_annassign_widened_full:
  !cx id typ e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type" s'' =
       (INL tyv,t) ==>
       body_expr_full_ok_mods mods exps cx e) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AnnAssign id typ e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AnnAssign id typ e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AnnAssign id typ e) = SOME env' /\
    stmt_exprs_ok cenv (AnnAssign id typ e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AnnAssign id typ e) /\
    call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~is_word_type typ /\
    0 < type_memory_bytes cenv typ /\
    ~(lowered_value_type cenv e = expr_type e \/
     is_bytestring_type (expr_type e) /\
     is_bytestring_type (lowered_value_type cenv e) /\
     arg_type_fits (lowered_value_type cenv e) (expr_type e)) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AnnAssign id typ e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
      (eval_stmt cx (AnnAssign id typ e)) es
Proof
  rpt gen_tac >> strip_tac >>
  `well_typed_expr env e /\ assignable_type env.type_defs typ /\
   type_widens_to env.type_defs (expr_type e) typ /\
   id NOTIN FDOM env.var_types` by
    gvs[type_stmt_annassign, AllCaseEqs()] >>
  `FLOOKUP cenv.ce_vars id = NONE` by
    (irule declared_name_unbound >> metis_tac[]) >>
  drule exprBodyPrePropsTheory.expr_sim_inv_mods_env >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `?tyv. evaluate_type (get_tenv cx) typ = SOME tyv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  `body_expr_full_ok_mods mods exps cx e` by
    (first_x_assum irule >>
     qexistsl_tac [`es`,`es`,`get_tenv cx`,`tyv`] >>
     simp[lift_option_type_def, return_def]) >>
  `supported_expr tops e` by fs[supported_stmt_annassign] >>
  `body_stmt_safe tops (AnnAssign id typ e)` by
    metis_tac[supported_stmt_body_safe] >>
  drule_then assume_tac bodyInvExecutionPropsTheory.contract_inv_alloca_locals >>
  `lookup_scopes id es.scopes = NONE` by
    (fs[env_consistent_def, env_scopes_consistent_def] >>
     Cases_on `lookup_scopes id es.scopes` >> simp[] >>
     qpat_x_assum `!id entry. lookup_scopes _ _ = _ ==> _`
       (drule_then mp_tac) >> simp[FLOOKUP_DEF]) >>
  `type_memory_bytes cenv typ < 2 ** 64` by
    fs[stmt_exprs_ok_def, alloc_limits_stmt_def, type_alloc_ok_def] >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (AnnAssign id typ e))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  irule annassign_widened_full_execution >> simp[] >>
  qexistsl_tac [`env`, `exps`, `mods`, `tops`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac annassign_full_declared_rhs_pre >>
  drule_all_then strip_assume_tac declare_local_memory_types_mem >>
  simp[] >>
  qpat_assum `body_expr_full_ok_mods _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  qpat_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func ce env ty es.
               _ ==> expr_sim_full_mods _ _ _ _ _ _ /\ expr_vv_sim_full_mods _ _ _ _ _ _`
    (drule_all_then strip_assume_tac) >>
  simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  qpat_assum `~(lowered_value_type cenv e = _ \/ _)` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> metis_tac[]
QED

(* Any other declared type. *)
Theorem body_annassign_other_full:
  !cx id typ e DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env env' ret_ty lctx RetQ es.
    (!tenv s'' tyv t.
       tenv = get_tenv cx /\
       lift_option_type (evaluate_type tenv typ) "AnnAssign evaluate_type" s'' =
       (INL tyv,t) ==>
       body_expr_full_ok_mods mods exps cx e) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmt tops bindings (AnnAssign id typ e) /\
    (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (AnnAssign id typ e) ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    body_const_cells_agree mods cx env es /\
    expr_sim_inv_mods mods cenv cx env es /\
    ce_locals_declared cenv env /\
    locals_alloc_ok cenv env /\
    type_stmt env ret_ty (AnnAssign id typ e) = SOME env' /\
    stmt_exprs_ok cenv (AnnAssign id typ e) /\
    ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AnnAssign id typ e) /\
    call_evaluation_safe cx (int_calls_stmt (AnnAssign id typ e)) /\
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    ~is_word_type typ /\
    ~(expr_type e = typ \/ is_bytestring_type typ \/
      has_length_word typ /\ is_empty_value_expr e) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AnnAssign id typ e))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
      (eval_stmt cx (AnnAssign id typ e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `well_typed_expr env e /\ assignable_type env.type_defs typ /\
   type_widens_to env.type_defs (expr_type e) typ /\
   id NOTIN FDOM env.var_types` by
    gvs[type_stmt_annassign, AllCaseEqs()] >>
  `~is_bytestring_type (expr_type e)` by
    metis_tac[type_widens_from_bytestring] >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `?tyv. evaluate_type (get_tenv cx) typ = SOME tyv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  Cases_on `lowered_value_type cenv e = expr_type e`
  >- (`FLOOKUP cenv.ce_vars id = NONE` by
        (irule declared_name_unbound >> metis_tac[]) >>
      `body_expr_full_ok_mods mods exps cx e` by
        (first_x_assum irule >>
         qexistsl_tac [`es`, `es`, `get_tenv cx`, `tyv`] >>
         simp[lift_option_type_def, return_def]) >>
      `supported_expr tops e` by fs[supported_stmt_annassign] >>
      `body_stmt_safe tops (AnnAssign id typ e)` by
        metis_tac[supported_stmt_body_safe] >>
      `?stv. evaluate_type (get_tenv cx) (expr_type e) = SOME stv` by
        (`well_formed_type env.type_defs (expr_type e)` by
           (irule exprSafeOperandTheory.well_typed_expr_type_well_formed >>
            metis_tac[env_consistent_var_type_evaluates, well_formed_type_def]) >>
         metis_tac[well_formed_type_def, optionTheory.IS_SOME_EXISTS]) >>
      `lookup_scopes id es.scopes = NONE` by
        (fs[env_consistent_def, env_scopes_consistent_def] >>
         Cases_on `lookup_scopes id es.scopes` >> simp[] >>
         qpat_x_assum `!id entry. lookup_scopes _ _ = _ ==> _`
           (drule_then mp_tac) >> simp[FLOOKUP_DEF]) >>
      irule annassign_other_typed_full_execution >>
      simp[] >>
      `expr_type e <> typ /\ ~is_bytestring_type typ /\
       (~has_length_word typ \/ ~is_empty_value_expr e)` by metis_tac[] >>
      simp[] >> qexistsl_tac [`env`, `exps`, `mods`, `tops`] >>
      simp[] >> rpt gen_tac >> strip_tac >>
      `EVERY (source_body_call_supported cx)
         (int_calls_stmt (AnnAssign id typ e))` by
        (drule_all_then (mp_tac o CONJUNCT1)
           bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
         metis_tac[]) >>
      drule_all_then strip_assume_tac annassign_full_declared_rhs_pre >>
      qpat_assum `body_expr_full_ok_mods _ _ _ _`
        (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
      qpat_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func ce env ty es.
                     _ ==> expr_sim_full_mods _ _ _ _ _ _ /\ expr_vv_sim_full_mods _ _ _ _ _ _`
        (drule_all_then strip_assume_tac) >>
      `cenv_module_pins_mods mods ce` by fs[bodyInvSplitTheory.contract_inv_def] >>
      drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >>
      disch_then (qspecl_then [`ty`,`es`,`e`,
        `(DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)`] assume_tac) >>
      qpat_assum `!DF lo d PG func shadow_func ty. _ /\ _`
        (qspecl_then [`DF`,`lo`,`d`,`PG`,`func`,`shadow_func`,`ty`] strip_assume_tac) >>
      fs[bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  `0 < type_memory_bytes cenv typ` by
    (drule internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >>
     strip_tac >>
     `type_memory_bytes cenv typ = type_memory_size tyv` by metis_tac[] >>
     simp[] >> irule (cj 1 valueEncodingPropsTheory.type_memory_size_pos) >>
     metis_tac[assignable_type_slot_size_pos]) >>
  irule body_annassign_widened_full >> simp[] >>
  qexistsl_tac [`bindings`,`env`,`env'`,`exps`,`mods`,`tops`] >> simp[]
QED
