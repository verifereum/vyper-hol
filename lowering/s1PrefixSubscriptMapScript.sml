(* Request-prefix companion to bodyFullSubscriptMap. *)
Theory s1PrefixSubscriptMap
Ancestors
  s1PrefixPreds s1PrefixDefs s1PrefixSubscriptMapParts
  s1PrefixSubscriptMapSelect s1PrefixSubscriptMapCompose
  exprSimSubscriptMap exprSimMapDefs exprSimDefs exprSimHypsDefs
  placeTypingProps exprLowering vyperTypeSystem exprSimInvPlaceMapProjection

(* In the runtime branch the key expression ends before any hashing code. *)
Theorem mapping_runtime_lower_value_cut[local]:
  lower_mapping_key compile_expr cenv kt e sm = (hashed,sp) /\
  ~(is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e)) /\
  fn_has_code sm sp func ==>
  ?raw_key sk. lower_value compile_expr cenv (expr_type e) e sm = (raw_key,sk) /\
               fn_has_code sm sk func
Proof
  Cases_on `is_bytestring_type kt`
  >- (Cases_on `bytestring_literal_hash e` >> simp[lower_mapping_key_def] >>
      Cases_on `lower_value compile_expr cenv (expr_type e) e sm` >>
      simp[compileEnvTheory.comp_bind_def] >> strip_tac >>
      rename1 `compile_bytestring_hash key sk = (hashed,sp)` >>
      `cs_extends sm sk` by metis_tac[cj 2 exprLoweringPropsTheory.compile_expr_grows] >>
      `cs_extends sk sp` by
        (qspecl_then [`key`,`sk`] mp_tac exprLoweringPropsTheory.ci_mono_compile_bytestring_hash >>
         simp[exprLoweringPropsTheory.ci_mono_def]) >>
      drule_all fragExecTheory.fn_has_code_split >> simp[]) >>
  simp[lower_mapping_key_def] >> metis_tac[]
QED

fun mapping_children_prefix_tac admissible =
  irule mapping_subscript_children_prefix >>
  rpt conj_tac >> FIRST [
    first_assum ACCEPT_TAC,
    rpt gen_tac >> MATCH_ACCEPT_TAC mapping_select_no_request_outcome,
    qexists_tac admissible >>
      simp[expr_vv_res_ok_def,expr_map_res_ok_def,expr_res_ok_def],
    goal_assum (drule_at (Pat `compile_expr _ _ (gas_shadow_expr _) _ = _`)) >>
    goal_assum (drule_at (Pat `compile_expr _ _ _ _ = _`)) >>
    goal_assum (drule_at (Pat `lower_value _ _ _ (gas_shadow_expr _) _ = _`)) >>
    goal_assum (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
    goal_assum (drule_at (Pat `return_buf_frame _ _ _ _`)) >>
    goal_assum (drule_at (Pat `place_type _ _ = MapPT _ _`)) >>
    goal_assum (drule_at (Pat `body_const_cells_agree _ _ _ _`)) >>
    goal_assum (drule_at (Pat `gas_shadow_function _ _`)) >> simp[]];

val mapping_prefix_parts_tac =
  drule_all mapping_subscript_prefix_parts >>
  disch_then (qx_choosel_then [`bvv`,`sm`,`shadow_sm`,`hashed`,`sp`,`shadow_sp`]
    strip_assume_tac);

fun mapping_runtime_key_prefix_tac admissible =
  `~(is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash (gas_shadow_expr e2)))` by
    asm_rewrite_tac[gasShadowCompilePureTheory.gas_shadow_bytestring_literal_hash] >>
  qpat_assum `lower_mapping_key _ cenv _ _ sm = _`
    (mp_then (Pos hd) mp_tac mapping_runtime_lower_value_cut) >>
  disch_then (qspec_then `func` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`key`,`sk`] strip_assume_tac) >>
  qpat_assum `lower_mapping_key _ _ _ _ shadow_sm = _`
    (mp_then (Pos hd) mp_tac mapping_runtime_lower_value_cut) >>
  disch_then (qspec_then `shadow_func` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`shadow_key`,`shadow_sk`] strip_assume_tac) >>
  `gas_shadow_compiles (lower_value compile_expr cenv (expr_type e2) e2)
     (lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2)
       (gas_shadow_expr e2))` by
    irule gasShadowCompileStmtHelpersTheory.gas_shadow_stmt_lower_value_env >>
  pop_assum (qspecl_then [`sm`,`shadow_sm`] mp_tac o
    REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
  qpat_x_assum `lower_value _ _ _ (gas_shadow_expr e2) shadow_sm = _`
    (assume_tac o REWRITE_RULE [gasShadowTheory.gas_shadow_expr_type]) >>
  simp[] >> strip_tac >>
  qpat_x_assum `key = shadow_key` SUBST_ALL_TAC >>
  mapping_children_prefix_tac admissible;

val mapping_literal_base_prefix_tac =
  `?h. bytestring_literal_hash e2 = SOME h` by fs[optionTheory.IS_SOME_EXISTS] >>
  drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `kv` (assume_tac o cj 1))) >>
  `gas_admissible (eval_expr cx e1) expr_map_res_ok es` by
    (irule subscript_result_base_admissible >>
     goal_assum (drule_at (Pat `gas_admissible (eval_expr _ (Subscript _ _ _)) _ _`)) >>
     simp[expr_vv_res_ok_def,expr_map_res_ok_def]) >>
  `cenv.ce_modules = [(NONE,cx_tops cx)]` by
    metis_tac[bodySimTheory.body_inv_contract,
              bodyInvCodePropsTheory.contract_inv_cenv_modules,
              bodyInvCodePropsTheory.body_inv_main_code] >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (eval_expr cx e1) (es,s0,G0,tn0)` by
    (qpat_x_assum `expr_map_sim_prefix _ _ _ _ e1 _`
       (mp_tac o REWRITE_RULE [expr_map_sim_prefix_def,expr_map_sim_full_pre_def]) >>
     disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,
                             `bvv`,`s0`,`G0`,`tn0`] mp_tac) >>
     asm_rewrite_tac[] >> simp[]) >>
  qpat_x_assum `expr_map_sim_full _ _ _ _ e1 _`
    (mp_tac o REWRITE_RULE [bodySimFullTheory.expr_map_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,
                          `bvv`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  simp[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >> strip_tac >>
  `!raw. bind (bind (eval_expr cx e2) (read_result cx))
              (\v. select_result cx (expr_type e1) raw (ValueSubscript v)) =
          select_result cx (expr_type e1) raw (ValueSubscript kv)` by
    (simp[FUN_EQ_THM] >> rpt gen_tac >>
     once_rewrite_tac[vyperStateTheory.bind_def] >> simp[]) >>
  drule exprSimSubscriptArraySourceTheory.eval_expr_subscript_bind >>
  disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[] >>
  qmatch_assum_abbrev_tac `gas_outcome_full F _ _ _ _ _ _ baseQ baseR`;

val mapping_literal_select_prefix_tac =
  irule s1PrefixComposeTheory.gas_prefix_full_bind >>
  simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
       cj 5 s1PrefixPropsTheory.evaluate_requests_outcomes_frame,
       vyperStorageTraceTheory.storage_trace_frame_select] >>
  qexistsl_tac [`\H res ee G tn t. (?tr slot kt vt. res = INL (HashMapRef tr slot kt vt)) /\
                                   ~t.vs_halted`, `baseR`, `cx_tops cx`] >>
  simp[] >>
  conj_tac
  >- (qx_genl_tac [`marks`,`raw`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >>
      `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
        (qpat_assum `storage_trace_domain cx st0 mid.storage_trace`
           (ACCEPT_TAC o REWRITE_RULE [vyperStorageFootprintTheory.storage_trace_domain_def])) >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
        (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
      qpat_x_assum `raw = HashMapRef _ _ _ _` SUBST_ALL_TAC >>
      irule s1PrefixFrameTheory.gas_prefix_full_no_outcome >>
      simp[vyperStorageTraceTheory.storage_trace_frame_select] >>
      metis_tac[mapping_select_no_request_outcome]) >>
  conj_tac
  >- (simp[Abbr `baseR`] >> rpt gen_tac >> Cases_on `res` >> simp[expr_exit_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_post_source >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ baseQ baseR` (irule_at Any) >>
  simp[Abbr `baseQ`] >> metis_tac[];

Theorem subscript_map_map_prefix:
  !cx ann e1 e2 DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es.
  (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_full_ok cx e2) /\
  (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_prefix_ok cx e2) /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_map_pre cenv cx env (Subscript ann e1 e2) es /\
  expr_map_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e1 es /\
  expr_map_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e1 es ==>
  expr_map_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript ann e1 e2) es
Proof
  rpt gen_tac >> strip_tac >>
  drule expr_map_pre_subscript_base >> strip_tac >>
  `?kt vt. type_place_expr env e1 = SOME (HashMapT kt vt)` by fs[expr_map_pre_def] >>
  `place_map_tables_agree_on_defined cenv env` by
    (`expr_sim_inv cenv cx env es` by
       (qpat_assum `expr_map_pre _ _ _ e1 _`
          (mp_tac o REWRITE_RULE [expr_map_pre_def]) >> simp[]) >>
     drule_then ACCEPT_TAC expr_sim_inv_place_map_tables_agree_on_defined) >>
  drule_all place_type_checked_place_on_defined >> simp[value_type_place_def] >>
  strip_tac >> drule map_base_no_overlap >>
  disch_then (qspecl_then [`cenv`,`e2`,`cx`] strip_assume_tac) >>
  rewrite_tac[expr_map_sim_prefix_def,expr_map_sim_full_pre_def] >>
  rpt gen_tac >> strip_tac >>
  mapping_prefix_parts_tac >>
  Cases_on `is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2)`
  >- (mapping_literal_base_prefix_tac >> mapping_literal_select_prefix_tac) >>
  mapping_runtime_key_prefix_tac `expr_map_res_ok`
QED

Theorem subscript_map_prefix:
  !cx ann e1 e2 DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es kt vt.
  (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_full_ok cx e2) /\
  (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_prefix_ok cx e2) /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_body_pre cenv cx env (Subscript ann e1 e2) es /\
  place_type cenv e1 = MapPT kt vt /\
  expr_map_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e1 es /\
  expr_map_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e1 es ==>
  expr_vv_sim_prefix (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript ann e1 e2) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_all expr_body_pre_map_subscript_base >> strip_tac >>
  drule_all expr_map_pre_checked_type >> strip_tac >>
  drule map_base_no_overlap >>
  disch_then (qspecl_then [`cenv`,`e2`,`cx`] strip_assume_tac) >>
  rewrite_tac[expr_vv_sim_prefix_def,expr_vv_sim_full_pre_def] >>
  rpt gen_tac >> strip_tac >>
  mapping_prefix_parts_tac >>
  Cases_on `is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2)`
  >- (mapping_literal_base_prefix_tac >> mapping_literal_select_prefix_tac) >>
  mapping_runtime_key_prefix_tac `expr_vv_res_ok`
QED
