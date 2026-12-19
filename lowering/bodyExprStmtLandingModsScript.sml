(* An expression's VV endpoint is the endpoint of its expression statement. *)
Theory bodyExprStmtLandingMods
Ancestors
  bodyFullPostsMods bodyFullShared exprStmtOpenLanding gasOutcomeExprStmtMods
  gasOutcomeInitialDomainMods gasShadowCompileStmtHelpers gasShadowState
  gasShadow gasShadowCompileStmtBase stmtSimExpr stmtSimProps stmtSimDefs
  stmtLowering exprLoweringProps loweringPosts bodyMemoryDefs bodyPtrDefs
  fragExec fragFuel fragGasOriginPtr fragGasOrigin fragGasPath words
  vyperStorageTrace vyperStorageFootprint supportedStmts list
  compileEnv fragGasMode exprSimDefs

Theorem compile_expr_stmt_frag_mods:
  expr_vv_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx (expr_type e) e es ==>
  stmt_frag_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ cenv (bodyPtrDefs$stmts_accesses cenv.ce_modules [Expr e]) (stmt_env cenv lctx ty (Expr e))
    (stmt_env (gas_shadow_env T cenv) lctx ty (gas_shadow_stmt (Expr e)))
    (eval_stmt cx (Expr e)) es
Proof
  strip_tac >>
  `bodyPtrDefs$stmts_accesses cenv.ce_modules [Expr e] =
   expr_accesses cenv.ce_modules e` by
    simp[stmts_accesses_def, vyperSubscriptOverlapTheory.expr_accesses_def,
         vyperSubscriptOverlapTheory.reached_functions_def,
         vyperSubscriptOverlapTheory.accesses_stmt_def,
         vyperTypeCallGraphTheory.int_calls_stmt_def] >>
  pop_assum SUBST1_TAC >>
  rewrite_tac[stmt_frag_full_mods_def, gas_shadow_stmt_def] >>
  rpt gen_tac >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  conj_tac >- simp[evaluate_storage_trace_frame] >> simp[] >> strip_tac >>
  qpat_x_assum `stmt_env _ _ _ (Expr e) _ = _` mp_tac >>
  qpat_x_assum `stmt_env _ _ _ (Expr (gas_shadow_expr e)) _ = _` mp_tac >>
  simp[stmt_env_def, declare_stmt_local_def, compile_stmt_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  Cases_on `compile_expr cenv (expr_type e) e sa` >>
  Cases_on `compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sa` >>
  simp[] >> rpt strip_tac >> gvs[] >>
  rename1 `compile_expr _ _ e sa = (vv,sb)` >>
  rename1 `compile_expr _ _ (gas_shadow_expr e) shadow_sa = (svv,shadow_sb)` >>
  `svv = vv` by
    (mp_tac (Q.INST [`ty` |-> `expr_type e`, `sd` |-> `T`]
       (REWRITE_RULE [gas_shadow_compiles_def] gas_shadow_stmt_compile_expr_env)) >>
     disch_then (qspecl_then [`sa`, `shadow_sa`] mp_tac) >> simp[]) >>
  gvs[] >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es` by
    metis_tac[expr_stmt_admissible] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
    by fs[ret_pc_ok_def] >>
  `stmt_state_rel (storage_trace_horizon es.storage_trace) ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     simp[GSYM storage_trace_domain_def]) >>
  qpat_x_assum `expr_vv_sim_full_mods F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_vv_sim_full_mods_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`svv`,`s0`,`G0`,`tn0`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> drule_all gas_outcome_full_mods_return_buf_allocas >>
  disch_then (irule o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] gas_outcome_full_mods_expr_stmt)) >>
  rpt conj_tac
  >- (rpt strip_tac >> drule_all expr_stmt_not_hashmap >> simp[])
  >- (rpt strip_tac >> gvs[] >>
      `gas_path ctx func s0 (LENGTH marks) (OK t)` by
        metis_tac[gas_origin_ptr_path_projections, gas_origin_path_erase,
                  gas_marked_path_exec] >>
      `~t.vs_halted` by metis_tac[gas_path_normal] >>
      `cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var` by
        (qpat_assum `compile_expr cenv _ e sa = _`
           (mp_tac o MATCH_MP (cj 1 compile_expr_grows)) >> simp[]) >>
      `~block_is_terminated sb` by
        (irule gas_path_open_landing >> qexistsl_tac [`ctx`,`func`,`LENGTH marks`,`s0`,`sa`] >>
         simp[at_point_def] >> qexists_tac `t` >> simp[]) >>
      fs[vv_post_mods_def, ghost_kept_at_def, stmt_lands_def, cenv_top_ext_refl] >>
      rpt conj_tac
      >- (irule return_buf_frame_frame >> metis_tac[])
      >- (irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
          simp[locals_kept_def] >> metis_tac[locals_kept_def])
      >- (match_mp_tac (Q.INST [`H` |-> `storage_trace_horizon es.storage_trace`]
            (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame)) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- first_assum ACCEPT_TAC >>
          conj_tac >- fs[locals_kept_def] >>
          conj_tac >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >> Cases_on `res` >> fs[expr_exit_def] >>
  rename1 `expr_exit (INR exc) r` >> simp[stmt_exit_ptr_def] >>
  Cases_on `r` >> Cases_on `exc` >> gvs[expr_exit_def, halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >> gvs[expr_exit_def]
QED
