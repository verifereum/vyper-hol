(* The pure empty RHS emits no code before the target. *)
Theory s1PrefixAssignResidualEmpty
Ancestors
  s1PrefixPreds s1PrefixDefs bodyFullAssign bodyFullPreds
  assignPlacePureCode assignPlaceEmpty assignPlaceEmptyCompose immutableAssignEmpty
  exprSimAbiDecodeEntryTyping exprSimHyps exprSimHypsDefs gasShadowCompileStmtBase
  exprLoweringProps loweringPosts bodyFullShared
  gasShadowCompileStmtHelpers gasShadowState gasShadow stmtLoweringMono
  fragExec exprLowering stmtLowering targetPlaceSimDefs
  vyperTypeSystem vyperTypeArgFits vyperInterpreter vyperState option pair
  memoryLocalRhsProps vyperAST vyperValue
  exprBodyPreProps gasContext stmtSimDefs targetPlaceSimCases vyperExprNoControl
  bodySingletonStmtGuards bodySingletonCallSupport bodyInvCodeProps
  bodyInvExecutionProps bodyFullPredsMods
  bodySim bodyInvSplit supportedStmts targetPlaceSim
  targetPlaceSimCasesBase allocLimits supportedExprs

Theorem slot_aggregate_empty_read[local]:
  env.type_defs = get_tenv cx /\ well_typed_expr env e /\
  is_empty_value_expr e /\ is_slot_aggregate (expr_type e) ==>
  ?v. !es. vyperState$bind (eval_expr cx e) (\r. read_result cx r) es = (INL v,es)
Proof
  strip_tac >> Cases_on `e` >> gvs[is_empty_value_expr_def]
  >~ [`Literal ann lit`]
  >- (Cases_on `lit` >> gvs[is_empty_value_expr_def] >>
      rename1 `Literal ann (BytesL bs)` >> Cases_on `bs` >>
      gvs[is_empty_value_expr_def, well_typed_expr_def, well_typed_literal_def] >>
      Cases_on `ann` >> gvs[well_typed_literal_def, expr_type_def, is_slot_aggregate_def] >>
      rename1 `BaseT bt` >> Cases_on `bt` >>
      gvs[well_typed_literal_def, expr_type_def, is_slot_aggregate_def])
  >~ [`TypeBuiltin ann tb target args`]
  >- (Cases_on `tb` >> gvs[is_empty_value_expr_def] >>
      gvs[well_typed_expr_def, type_builtin_result_ok_def, expr_type_def,
          well_typed_type_builtin_args_def, well_formed_type_def, IS_SOME_EXISTS] >>
      rename1 `evaluate_type (get_tenv cx) _ = SOME tv` >>
      qexists_tac `default_value tv` >> gen_tac >>
      drule eval_empty_type_read >>
      disch_then (qspecl_then [`ann`,`es`] mp_tac) >> simp[bind_def]) >>
  rename1 `Builtin ann builtin args` >>
  Cases_on `builtin` >> gvs[is_empty_value_expr_def] >>
  rename1 `MakeArray et bd` >> Cases_on `et` >> gvs[is_empty_value_expr_def] >>
  Cases_on `args` >> gvs[is_empty_value_expr_def] >>
  gvs[well_typed_expr_def, well_typed_builtin_app_def, expr_type_def] >>
  Cases_on `bd` >> gvs[is_slot_aggregate_def, compatible_bound_def] >>
  gvs[well_formed_type_def, evaluate_type_def, IS_SOME_EXISTS, AllCaseEqs()] >>
  simp[Once evaluate_def, vyperContextTheory.builtin_args_length_ok_def,
       vyperContextTheory.is_self_codesize_def, type_check_def, assert_def,
       ignore_bind_def, bind_def, return_def, get_accounts_def, lift_sum_def,
       vyperContextTheory.evaluate_builtin_def] >>
  simp[Once evaluate_def, return_def, bind_def, compatible_bound_def,
       read_result_def] >>
  metis_tac[]
QED

Theorem empty_assign_suffix_ci_mono:
  (if has_length_word dty then
     compile_store_at_loc imm (FST tr) (Lit 0w) (FST (SND tr)) st
   else
     compile_store_empty_slots cenv (FST tr) dty
       (if FST (SND tr) = SOME LocTransient then TSTORE else SSTORE) st) =
    ((),sf) ==>
  ci_mono st sf
Proof
  IF_CASES_TAC >> strip_tac
  >- metis_tac[cj 2 ci_mono_stmt_helpers, SND] >>
  metis_tac[cj 1 ci_mono_store_empty_slots, SND]
QED

Theorem body_assign_residual_empty_from_target:
  !cx t e DF lo d PG tops bindings ctx shadow_ctx func shadow_func
   cenv env env' ret_ty lctx RetQ es.
  (!s pv s1 sr v s2. eval_expr cx e s = (INL pv,s1) /\
     read_result cx pv sr = (INL v,s2) ==> body_base_target_full_ok cx t) /\
  (!s pv s1 sr v s2. eval_expr cx e s = (INL pv,s1) /\
     read_result cx pv sr = (INL v,s2) ==> body_base_target_prefix_ok cx t) /\
  body_inv tops ctx cenv cx /\ shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Assign (BaseTarget t) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (Assign (BaseTarget t) e) ==> occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  type_stmt env ret_ty (Assign (BaseTarget t) e) = SOME env' /\
  stmt_exprs_ok cenv (Assign (BaseTarget t) e) /\
  call_evaluation_safe cx (int_calls_stmt (Assign (BaseTarget t) e)) /\
  is_empty_value_expr e /\
  (has_length_word (expr_type e) \/
   (is_slot_aggregate (expr_type e) /\ target_in_slot_storage cenv t)) /\
  (~immutable_root cx t \/ (?nsid. t = TopLevelNameTarget nsid)) /\
  (!st0 ty sa st shadow_sa shadow_st tr s0 G0 tn0 v.
    body_base_target_full_ok cx t /\ body_base_target_prefix_ok cx t /\
    target_indices_pre cenv cx env t /\
    type_place_target env t = SOME (Type ty) /\
    compile_get_target_ptr compile_expr cenv t sa = (tr,st) /\
    compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
      (gas_shadow_target t) shadow_sa = (tr,shadow_st) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state st shadow_st /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa st func /\ fn_has_code shadow_sa shadow_st shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sa x) /\
    gas_admissible (eval_target_place cx t) target_place_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    ghost_sites_placed ctx G0 s0 /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (bind (eval_target_place cx t) (\p. write_place cx p v))
      (es,s0,G0,tn0)) ==>
  stmt_frag_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx lctx RetQ cenv
    (stmt_env cenv lctx ret_ty (Assign (BaseTarget t) e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Assign (BaseTarget t) e)))
    (eval_stmt cx (Assign (BaseTarget t) e)) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac body_assign_empty_target_typing >>
  drule_then strip_assume_tac body_inv_main_code >>
  qpat_assum `body_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [body_inv_split_def]) >>
  `cenv.ce_module = NONE` by fs[module_body_inv_def] >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by simp[] >>
  `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\
   immutable_section_layout_mods [(NONE,tops)] cenv` by fs[contract_inv_def] >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by
    fs[expr_sim_inv_split_def] >>
  drule_all_then strip_assume_tac singleton_stmt_expr_guards >>
  `!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Assign (BaseTarget t) e) ==>
     EXISTS (occurs_abi_decode_target target o SND) [(NONE,tops)]` by simp[] >>
  `expr_body_pre_mods [(NONE,tops)] cenv cx env e es` by
    (irule body_assign_empty_target_rhs_pre >> simp[] >>
     conj_tac >- (qexistsl_tac [`ctx`,`[]`] >> simp[]) >>
     qexistsl_tac [`bindings`,`env'`,`ret_ty`,`t`,`tops`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `supported_expr tops e` by
    fs[Once supported_stmt_def, supported_assignment_def] >>
  drule_all_then strip_assume_tac supported_singleton_expr_body_calls >>
  `expr_body_pre cenv cx env e es` by
    (simp[expr_body_pre_split_def] >>
     conj_tac
     >- (qpat_assum `expr_body_pre_mods _ _ _ _ e _`
           (strip_assume_tac o REWRITE_RULE [expr_body_pre_mods_def]) >>
         rpt strip_tac >> first_x_assum drule >> simp[]) >>
     metis_tac[body_inv_singleton_abi_types]) >>
  drule_then assume_tac abi_decode_inv_type_env >>
  drule_then assume_tac expr_body_pre_type_evaluates >>
  `?dtv. evaluate_type (get_tenv cx) dty = SOME dtv` by
    (fs[type_widens_to_def, well_formed_type_def] >> metis_tac[IS_SOME_EXISTS]) >>
  Q.SUBGOAL_THEN
    `?v. !tail. vyperState$bind (eval_expr cx e) (\r. read_result cx r) (es with gas_obs := tail) =
         (INL v,es with gas_obs := tail)` (qx_choose_then `empty_val` assume_tac)
  >-
    (Cases_on `has_length_word (expr_type e)`
     >- (drule_all immutable_assign_empty_read >> metis_tac[]) >>
     `env.type_defs = get_tenv cx` by metis_tac[expr_body_pre_env_type_defs] >>
     `is_slot_aggregate (expr_type e)` by fs[] >>
     drule_all slot_aggregate_empty_read >> metis_tac[]) >>
  `body_base_target_full_ok cx t /\ body_base_target_prefix_ok cx t` by
    (qpat_assum `!tail. vyperState$bind _ _ _ = (INL empty_val,_)`
       (qspec_then `es.gas_obs` mp_tac) >>
     simp[NoAsms, bind_def, AllCaseEqs()] >> metis_tac[]) >>
  `alloc_limits_target cenv t /\
   (!i st. MEM i (target_indices t) /\ expr_sim_inv_mods [(NONE,tops)] cenv cx env st ==>
           expr_body_pre_mods [(NONE,tops)] cenv cx env i st)` by
    (irule body_assign_target_indices_pre >>
     conj_tac >- (qexists_tac `dty` >> simp[]) >>
     conj_tac >- (qexistsl_tac [`ctx`,`[]`] >> simp[]) >>
     conj_tac >- (qexists_tac `es` >> simp[]) >>
     qexistsl_tac [`bindings`,`e`,`tops`] >> simp[]) >>
  `target_indices_pre cenv cx env t` by
    (mp_tac (Q.INST [`tops` |-> `tops`, `cenv` |-> `cenv`,
                     `cx` |-> `cx`, `env` |-> `env`] target_indices_pre_mods_singleton) >>
     (impl_tac >- simp[]) >>
     disch_then (qspec_then `t` (fn th => once_rewrite_tac[GSYM th])) >>
     `!bt. alloc_limits_target cenv bt /\
       (!i st. MEM i (target_indices bt) /\ expr_sim_inv_mods [(NONE,tops)] cenv cx env st ==>
               expr_body_pre_mods [(NONE,tops)] cenv cx env i st) ==>
       target_indices_pre_mods [(NONE,tops)] cenv cx env bt` by
       (recInduct base_assignment_target_induct >>
        simp[target_indices_pre_mods_def, target_indices_def, alloc_limits_expr_def] >>
        metis_tac[]) >>
     first_x_assum irule >> simp[]) >>
  `!tail. eval_stmt cx (Assign (BaseTarget t) e) (es with gas_obs := tail) =
    vyperState$bind (eval_target_place cx t) (\p. write_place cx p empty_val)
      (es with gas_obs := tail)` by
    (gen_tac >> simp[Once evaluate_def, GSYM bind_assoc] >> simp[Once bind_def]) >>
  pure_rewrite_tac[stmt_frag_prefix_def,stmt_frag_full_pre_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `gas_admissible (eval_target_place cx t) target_place_res_ok es` by
    (pure_rewrite_tac[gas_admissible_def] >> rpt gen_tac >> strip_tac >>
     Cases_on `res` >- simp[target_place_res_ok_def] >>
     rename1 `INR ex` >>
     `no_control_exc ex` by metis_tac[eval_target_place_no_control] >>
     `stmt_res_ok lctx (INR ex)` by
       (drule gas_admissible_result >> disch_then irule >>
        qexistsl_tac [`ee`, `gs`] >> simp[bind_def]) >>
     gvs[stmt_res_ok_def, target_place_res_ok_def, no_control_exc_def]) >>
  drule_all_then strip_assume_tac assign_place_pure_empty_code >>
  qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC >>
  qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (mp_then Any mp_tac assign_place_pure_empty_code o
     REWRITE_RULE [gas_shadow_stmt_def,gas_shadow_assignment_def]) >>
  simp[] >> disch_then (qx_choosel_then [`shadow_tr`,`shadow_st`] strip_assume_tac) >>
  `gas_shadow_compiles (compile_get_target_ptr compile_expr cenv t)
      (compile_get_target_ptr compile_expr (gas_shadow_env T cenv)
         (gas_shadow_target t))` by irule gas_shadow_stmt_get_target_ptr_env >>
  drule_all_then (CONJUNCTS_THEN2 SUBST_ALL_TAC assume_tac) gas_shadow_step >>
  `ci_mono sa st /\ ci_mono shadow_sa shadow_st` by
    metis_tac[ci_mono_compile_get_target_ptr, SND] >>
  `ci_mono st sb /\ ci_mono shadow_st shadow_sb` by
    metis_tac[empty_assign_suffix_ci_mono] >>
  `fn_has_code sa st func /\ fn_has_code shadow_sa shadow_st shadow_func` by
    metis_tac[ci_mono_def, fn_has_code_split] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    fs[ret_pc_ok_def] >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cx st0
      (vyperState$bind (eval_target_place cx t) (\p. write_place cx p empty_val))
      (es,s0,G0,tn0)` by
    (qpat_assum `!st0 ty sa st shadow_sa shadow_st tr s0 G0 tn0 v.
       _ ==> gas_prefix_full _ _ _ _ _` irule >>
     simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`sa`,`shadow_sa`,`shadow_st`,`st`,`tr`] >> simp[]) >>
  qpat_x_assum `gas_prefix_full _ _ _ (vyperState$bind _ _) _` mp_tac >>
  simp[gas_prefix_full_def]
QED
