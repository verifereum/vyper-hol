Theory bodyFullSubscriptMap
Ancestors vyperTypeInvariants[qualified,ignore_grammar] bodyPtrDefs[qualified,ignore_grammar] vyperTypeSystem[qualified,ignore_grammar]
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull gasOutcomeFullCompose bodyFullTargetMappingRun
  bodyFullTargetMappingRep exprSimSubscriptMap exprSimMapDefs exprSimMapKey
  gasShadowCompile gasShadowState gasShadow exprSimHypsDefs vyperStorageTrace
  gasExemptCert vyperInterpreter vyperState vyperAST exprLoweringProps
  instIdxIndep fragGasOriginPtrLoop fragExec venomState venomExecSemantics
  bodyFullIfExpReach bodyFullHashKeccakFixed contextRawReachable bodyFullSubscriptMappingValue
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyFullSubscriptMapSource bodyFullExprModsProjection bodyFullSubscriptLinkedPre[qualified]
  bodySimFullMainWidenedFacts[qualified] bodySimStmtFacts[qualified]
  exprBodyPreProps bodyFullMappingSource[qualified]
  gasOutcomeFullBindMods gasExemptCertMods bodyFullSubscriptCapturedPlace[qualified]

(* Both selections start by simulating the mapping base. Runtime keys then
   run an index simulation; prehashed literals go directly to the slot code. *)
val mapping_shadow_type_tac =
  fs[gasShadowCompileBaseTheory.place_type_gas_shadow_env,
     gasShadowCompileBaseTheory.copies_subscript_base_gas_shadow_env,
     gasShadowCompilePureTheory.gas_shadow_place_type,
     exprLoweringTheory.copies_subscript_base_def,
     gasShadowCompilePureTheory.gas_shadow_subscript_overlap];

fun mapping_shadow_parts_tac shadow_type =
  qpat_assum `compile_expr _ _ (gas_shadow_expr (Subscript _ _ _)) _ = _`
    (mp_tac o REWRITE_RULE [gas_shadow_expr_def]) >> strip_tac >>
  shadow_type >>
  qpat_x_assum `compile_expr _ _ (Subscript _ (gas_shadow_expr _) _) _ = _`
    (mp_then (Pos hd) mp_tac compile_expr_mapping_subscript_parts) >>
  simp[] >> strip_tac >> gvs[];

Triviality mapping_key_runtime_parts:
  lower_mapping_key compile_expr cenv kt idx sm = (hashed,sp) /\
  ~(is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash idx)) ==>
  ?key sn. lower_value compile_expr cenv (expr_type idx) idx sm = (key,sn) /\
    (if is_bytestring_type kt then compile_keccak256_key key F sn
     else (key,sn)) = (hashed,sp) /\
    cs_extends sm sn /\ sm.cs_next_var <= sn.cs_next_var /\
    sm.cs_next_id <= sn.cs_next_id /\ cs_extends sn sp
Proof
  Cases_on `is_bytestring_type kt`
  >- (Cases_on `bytestring_literal_hash idx` >>
      simp[exprLoweringTheory.lower_mapping_key_def] >>
      Cases_on `lower_value compile_expr cenv (expr_type idx) idx sm` >>
      simp[compileEnvTheory.comp_bind_def] >> strip_tac >>
      rename1 `lower_value _ _ _ _ sm = (key,sn)` >>
      drule_then strip_assume_tac (cj 2 compile_expr_grows) >>
      `compile_keccak256_key key F sn = (hashed,sp)` by
        fs[exprLoweringTheory.compile_bytestring_hash_def,
           exprLoweringTheory.compile_keccak256_key_def] >>
      simp[] >>
      qspecl_then [`key`, `F`, `sn`] mp_tac ci_mono_compile_keccak256_key >>
      simp[ci_mono_def]) >>
  simp[exprLoweringTheory.lower_mapping_key_def] >>
  strip_tac >> drule_then strip_assume_tac (cj 2 compile_expr_grows) >>
  simp[compileEnvTheory.cs_extends_refl]
QED

Triviality mapping_key_extends:
  lower_mapping_key compile_expr cenv kt idx sm = (hashed,sp) ==>
  cs_extends sm sp
Proof
  strip_tac >> Cases_on `is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash idx)`
  >- (Cases_on `bytestring_literal_hash idx` >>
      gvs[exprLoweringTheory.lower_mapping_key_def, compileEnvTheory.comp_return_def,
          compileEnvTheory.cs_extends_refl]) >>
  drule_all_then strip_assume_tac mapping_key_runtime_parts >>
  metis_tac[compileEnvTheory.cs_extends_trans]
QED

fun mapping_base_tac base_admissible shadow_type index_cont =
  drule_all compile_expr_mapping_subscript_parts >> strip_tac >>
  rename1 `compile_mapping_subscript _ hashed sp = (outop,sb)` >>
  `cs_extends sa sm /\ sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by
    (drule (cj 1 compile_expr_grows) >> simp[]) >>
  `cs_extends sm sp` by (drule_then assume_tac mapping_key_extends >> simp[]) >>
  `cs_extends sp sb` by
    (mp_tac (Q.SPECL [`vv_operand bvv`, `hashed`, `sp`]
       ci_mono_compile_mapping_subscript) >> simp[ci_mono_def]) >>
  `cs_extends sm sb` by metis_tac[compileEnvTheory.cs_extends_trans] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    (drule_all fn_has_code_split >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    metis_tac[local_ptrs_reserved_next_var] >>
  `gas_admissible (eval_expr cx e1) expr_map_res_ok es` by
    base_admissible >>
  `?shadow_sm. compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1) shadow_sa =
       (bvv,shadow_sm) /\ gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (compile_expr cenv ty e1)
        (compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1))` by
       irule gasShadowCompileStmtHelpersTheory.gas_shadow_stmt_compile_expr_env >>
     pop_assum (qspecl_then [`sa`, `shadow_sa`] mp_tac o
       REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e1) shadow_sa` >> simp[]) >>
  `cs_extends shadow_sa shadow_sm /\ cs_extends shadow_sm shadow_sb` by
    (drule (cj 1 compile_expr_grows) >> strip_tac >>
     mapping_shadow_parts_tac shadow_type >>
     `cs_extends shadow_sm sp'` by
       (qpat_assum `lower_mapping_key _ _ _ _ shadow_sm = _`
          (mp_then Any mp_tac mapping_key_extends) >> simp[]) >>
     `cs_extends sp' shadow_sb` by
       (mp_tac (Q.SPECL [`vv_operand bvv`, `hashed'`, `sp'`]
          ci_mono_compile_mapping_subscript) >> simp[ci_mono_def]) >>
     metis_tac[compileEnvTheory.cs_extends_trans]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func /\ fn_has_code shadow_sm shadow_sb shadow_func` by
    (irule fn_has_code_split >> simp[]) >>
  qpat_x_assum `expr_map_sim_full _ _ _ _ e1 _`
    (mp_tac o REWRITE_RULE [expr_map_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `shadow_sm`,
                          `bvv`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> (gvs[]))) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ baseQ baseR` >>
  `eval_expr cx (Subscript ann e1 e2) =
   bind (eval_expr cx e1) (\res. bind (bind (eval_expr cx e2) (read_result cx))
     (\kv. select_result cx (expr_type e1) res (ValueSubscript kv)))` by
    (qpat_assum `~subscript_reads_base _ _ _`
      (mp_then Any mp_tac exprSimSubscriptArraySourceTheory.eval_expr_subscript_bind) >>
     simp[]) >>
  asm_rewrite_tac[] >> irule gas_outcome_full_mods_bind_all_path >>
  `!res : eval_result + exception. !r.
     (?exc. res = INR exc /\ expr_exit (INR exc : eval_result + exception) r) <=> expr_exit res r` by
    (Cases >> simp[]) >>
  simp[] >> rpt conj_tac
  >~ [`storage_trace_frame (bind _ _)`]
  >- (gen_tac >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
           cj 5 evaluate_storage_trace_frame, storage_trace_frame_read_result,
           storage_trace_frame_select])
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
      goal_assum (drule_at Any) >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[cj 5 evaluate_storage_trace_frame] >>
  qexists_tac `\H res ee G tn t. baseQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac >~ [`storage_trace_domain _ _ _`] >- index_cont >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac >- simp[Abbr `baseR`] >>
  simp[Abbr `baseQ`, Abbr `baseR`] >>
  gen_tac >> Cases >> simp[exprSimDefsTheory.expr_exit_def];

val mapping_base_source_tac =
  qx_genl_tac [`marks`, `res`, `mid`, `G1`, `tn1`, `s`] >> strip_tac >> fs[] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `baseQ (storage_trace_horizon mid.storage_trace) res mid G1 tn1 s` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> baseQ H _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[]) >>
  qpat_x_assum `baseQ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `baseQ`, NoAsms] >> disch_then strip_assume_tac >> gvs[] >>
  `~s.vs_halted /\ mid.gas_obs = []` by metis_tac[] >>
  `eval_expr cx e1 (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL (HashMapRef tr slot kt' vt),mid)` by
    (`mid with gas_obs := [] = mid` by
       (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
     qpat_assum `!tail. eval_expr _ _ (_ with gas_obs := _ ++ tail) = _`
       (qspec_then `[]` mp_tac) >>
     pure_rewrite_tac[listTheory.APPEND_NIL] >> metis_tac[]) >>
  `body_const_cells_agree mods cx env mid` by
    (`IS_SOME (type_place_expr env e1)` by simp[] >>
     irule body_const_cells_agree_expr >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid` by
    (irule (cj 1 expr_map_pre_mods_eval_result) >>
     goal_assum (drule_at (Pat `eval_expr _ _ _ = _`)) >>
     simp[]) >>
  `expr_body_pre_mods mods cenv cx env e2 mid` by
    (irule expr_subscript_pre_index_mods >> simp[] >>
     qexistsl_tac [`ann`, `es`, `e1`] >> simp[]);

fun mapping_index_sim_tac parent_res_ok =
  `bodyFullPredsMods$body_expr_full_ok_mods mods exps cx e2` by
    (qpat_assum `!s res t. _ ==> bodyFullPredsMods$body_expr_full_ok_mods _ _ _ _`
       drule >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e2) e2 mid` by
    (`bodyFullPostsMods$expr_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx (expr_type e2) e2 mid` by
       (irule (cj 1 body_expr_full_ok_mods_simulations) >>
        metis_tac[]) >>
     `bodyFullPostsMods$expr_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx (expr_type e2) e2 mid <=>
      expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx (expr_type e2) e2 mid` by
       (irule bodySimFullMainWidenedFactsTheory.expr_sim_full_mods_wide >> metis_tac[]) >>
     metis_tac[]) >>
  `gas_admissible (bind (eval_expr cx e2) (read_result cx)) expr_res_ok mid` by
    (simp[gasContextTheory.gas_admissible_def] >> rpt strip_tac >>
     Cases_on `res` >- simp[exprSimDefsTheory.expr_res_ok_def] >>
     rename1 `INR ex` >>
     qpat_x_assum `gas_admissible (bind _ _) ^parent_res_ok _` mp_tac >>
     simp[gasContextTheory.gas_admissible_def] >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
     disch_then (qspecl_then [`INR ex`, `ee`] mp_tac) >>
     gvs[vyperStateTheory.bind_def, expr_map_res_ok_def,
         exprSimDefsTheory.expr_vv_res_ok_def, exprSimDefsTheory.expr_res_ok_def]);

Triviality mapping_runtime_prefix_code:
  compile_expr cenv ty (Subscript ann obj idx) sa = (vv,sb) /\
  place_type cenv obj = MapPT kt vt /\ ~copies_subscript_base cenv obj idx /\
  compile_expr cenv ty obj sa = (bvv,sm) /\
  lower_value compile_expr cenv (expr_type idx) idx sm = (key,sn) /\
  ~(is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash idx)) /\
  fn_has_code sm sb func ==>
  fn_has_code sm sn func
Proof
  strip_tac >> drule_all compile_expr_mapping_subscript_parts >>
  disch_then (qx_choosel_then [`bv`, `sm'`, `hashed`, `sp`, `dst`] strip_assume_tac) >>
  `sm' = sm` by
    (qpat_assum `compile_expr _ _ obj _ = (bv,sm')` mp_tac >>
     qpat_assum `compile_expr _ _ obj _ = (bvv,sm)` (fn th => simp[NoAsms, th])) >>
  pop_assum SUBST_ALL_TAC >>
  drule_all mapping_key_runtime_parts >>
  disch_then (qx_choosel_then [`key'`, `sn'`] strip_assume_tac) >>
  `sn' = sn` by
    (qpat_assum `lower_value _ _ _ _ _ = (key',sn')` mp_tac >>
     qpat_assum `lower_value _ _ _ _ _ = (key,sn)` (fn th => simp[NoAsms, th])) >>
  pop_assum SUBST_ALL_TAC >>
  `cs_extends sp sb` by
    (qspecl_then [`vv_operand bv`, `hashed`, `sp`] mp_tac
       ci_mono_compile_mapping_subscript >> simp[ci_mono_def]) >>
  `cs_extends sn sb` by
    (irule compileEnvTheory.cs_extends_trans >> qexists_tac `sp` >> simp[]) >>
  qspecl_then [`sm`, `sn`, `sb`, `func`] mp_tac fn_has_code_split >> simp[]
QED

val mapping_runtime_code_tac =
  qpat_assum `lower_mapping_key _ _ _ _ sm = _`
    (mp_then (Pos hd) mp_tac mapping_key_runtime_parts) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`key`, `sn`] strip_assume_tac) >>
  `cs_extends sn sb` by
    (irule compileEnvTheory.cs_extends_trans >> qexists_tac `sp` >> simp[]) >>
  `fn_has_code sm sn func /\ fn_has_code sn sb func` by
    (irule fn_has_code_split >> simp[]) >>
  `local_ptrs_reserved cenv sn` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sm` >> simp[]);

fun mapping_runtime_shadow_code_tac shadow_type =
  `?shadow_sn. lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2)
      (gas_shadow_expr e2) shadow_sm = (key,shadow_sn) /\ gas_shadow_state sn shadow_sn` by
    (`gas_shadow_compiles (lower_value compile_expr cenv (expr_type e2) e2)
        (lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2) (gas_shadow_expr e2))` by
       irule gasShadowCompileStmtHelpersTheory.gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sm`, `shadow_sm`] mp_tac o
       REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2)
                 (gas_shadow_expr e2) shadow_sm` >> simp[]) >>
  qpat_assum `compile_expr _ _ (gas_shadow_expr (Subscript _ _ _)) _ = _`
    (assume_tac o REWRITE_RULE [gas_shadow_expr_def]) >>
  shadow_type;

val mapping_shadow_runtime_code_tac =
  irule (SRULE [gas_shadow_expr_type, gasShadowCompilePureTheory.gas_shadow_bytestring_literal_hash]
    (Q.INST [`idx` |-> `gas_shadow_expr e2`] (SPEC_ALL mapping_runtime_prefix_code))) >>
  goal_assum (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `compile_expr _ _ (Subscript _ _ _) _ = _`)) >>
  goal_assum (drule_at (Pat `compile_expr _ _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `place_type _ _ = _`)) >>
  qpat_assum `~(is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2))` mp_tac >>
  simp[];

val mapping_base_return_fresh_tac =
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono];

val mapping_run_index_tac =
  `return_buf_frame d cenv sm s` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s`, `sa`] >> simp[]) >>
  mapping_base_return_fresh_tac >>
  `!fn inst z. frag_reachable ctx func s fn inst z ==> dalloca_fmp_headroom inst z` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK s,G1,tn1)`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then assume_tac)) >>
     qpat_assum `gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK s,G1,tn1)`
       (mp_then (Pos hd) mp_tac bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e2 _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sm`, `sn`, `shadow_sm`, `shadow_sn`,
                          `key`, `s`, `G1`, `tn1`] mp_tac) >>
  (impl_tac >- (gvs[] >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ indexQ indexR`;

val mapping_shadow_index_cut_tac =
  `fn_has_code shadow_sm shadow_sn shadow_func` by mapping_shadow_runtime_code_tac >>
  qpat_x_assum `~(is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2))` kall_tac;

(* Shared with the value-selection proof on its runtime-key route. *)
fun mapping_index_shadow_tac shadow_type =
  mapping_runtime_code_tac >> mapping_runtime_shadow_code_tac shadow_type >>
  mapping_shadow_index_cut_tac >> mapping_run_index_tac;

fun mapping_index_bind_tac selection_cont =
  irule gas_outcome_full_mods_bind_all >> simp[] >> rpt conj_tac
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          cj 5 evaluate_storage_trace_frame, storage_trace_frame_read_result]
  >~ [`storage_trace_frame (select_result _ _ _ _)`]
  >- simp[storage_trace_frame_select]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> fs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee G tn t. indexQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac >- selection_cont >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ indexQ indexR` (irule_at Any) >>
  conj_tac >- simp[Abbr `indexR`, Abbr `baseR`] >>
  simp[Abbr `indexQ`, Abbr `indexR`, Abbr `baseR`] >>
  gen_tac >> Cases >> simp[exprSimDefsTheory.expr_exit_def] >>
  rpt strip_tac
  >~ [`expr_exit (INR _) _`]
  >- (qpat_assum `expr_exit (INR _) _`
        (mp_then Any MATCH_ACCEPT_TAC bodyFullTargetSubscriptTheory.expr_exit_INR_retype)) >>
  fs[exprSimDefsTheory.halt_exit_def];

val mapping_selection_intro_tac =
  qx_genl_tac [`imarks`, `ires`, `fin`, `Gi`, `tni`, `it`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `indexQ (storage_trace_horizon fin.storage_trace) ires fin Gi tni it /\
   ~it.vs_halted /\ fin.gas_obs = []` by metis_tac[] >>
  qpat_x_assum `indexQ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `indexQ`, NoAsms] >> strip_tac >> gvs[];

val mapping_selection_key_tac =
  `bind (eval_expr cx e2) (read_result cx)
     (mid with gas_obs := gas_explicit imarks s.vs_gas_readings) = (INL v,fin)` by
    (`fin with gas_obs := [] = fin` by
       (qpat_assum `fin.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
     qpat_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
     pure_rewrite_tac[listTheory.APPEND_NIL] >> metis_tac[]) >>
  `expr_body_pre_mods mods cenv cx env e2
     (mid with gas_obs := gas_explicit imarks s.vs_gas_readings)` by
    fs[expr_body_pre_mods_def] >>
  drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
  strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `?tv. evaluate_type (get_tenv cx) (expr_type e2) = SOME tv /\ value_has_type tv v` by
    (`vyperTypeExprSoundness$value_runtime_typed env (expr_type e2) v` by metis_tac[] >>
     fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >> metis_tac[]) >>
  `hashmap_key_type (expr_type e2)` by
    (drule_all arg_type_fits_hashmap_key >> simp[]) >>
  `post_value_type cenv e2 = expr_type e2` by
    (`is_word_type (expr_type e2) \/ is_bytestring_type (expr_type e2)` by
       (qpat_assum `hashmap_key_type (expr_type e2)` mp_tac >>
        qpat_assum `evaluate_type _ (expr_type e2) = SOME _` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        Cases_on `(expr_type e2)` >> simp[vyperTypeSystemTheory.hashmap_key_type_def,
          compileEnvTheory.is_word_type_def, compileEnvTheory.is_bytestring_type_def] >>
        rename1 `BaseT bt` >> Cases_on `bt` >>
        simp[vyperTypeSystemTheory.hashmap_key_type_def,
             compileEnvTheory.is_word_type_def, compileEnvTheory.is_bytestring_type_def] >>
        rename1 `BytesT bd` >> Cases_on `bd` >>
        simp[compileEnvTheory.is_word_type_def, compileEnvTheory.is_bytestring_type_def,
             vyperValueTheory.evaluate_type_def, AllCaseEqs()]) >>
     metis_tac[loweringPostsTheory.post_value_type_word,
               loweringPostsTheory.post_value_type_bytestring]) >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> _`
     (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `expr_store_bound cx (expr_type e2) v key it` by metis_tac[] >>
  drule_all mapping_fitted_index_key_input >> strip_tac;

val mapping_base_operand_fresh_tac =
  `!z. p.ptr_operand = Var z ==> not_fresh_at sm z` by
    (qpat_assum `compile_expr _ _ e1 _ = _`
       (mp_then Any mp_tac (cj 1 exprOperandVarTheory.compiler_compile_var)) >>
     simp[contextTheory.vv_operand_def]);

val mapping_suffix_tac =
  mapping_base_operand_fresh_tac >>
  `!l. p.ptr_operand <> Label l` by
    (drule_all compile_mapping_operand_not_label >> simp[contextTheory.vv_operand_def]) >>
  `eval_operand p.ptr_operand it = SOME slot /\ op_taint tni p.ptr_operand = {}` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `ghost_kept_at lo cenv mid sm G1 tn1 s Gi tni` mp_tac >>
     qpat_assum `!z. p.ptr_operand = Var z ==> not_fresh_at sm z` mp_tac >>
     qpat_assum `!l. p.ptr_operand <> Label l` mp_tac >>
     qpat_assum `eval_operand p.ptr_operand s = SOME slot` mp_tac >>
     qpat_assum `op_taint tn1 p.ptr_operand = {}` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     Cases_on `p.ptr_operand` >>
     simp[eval_operand_def, ptrDisciplineTheory.op_taint_def,
          bodyPtrDefsTheory.ghost_kept_at_def, loweringPostsTheory.expr_post_def,
          lookup_var_def] >> metis_tac[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sn x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sn x) /\
   (!x. key = Var x \/ p.ptr_operand = Var x ==> not_fresh_at sn x)` by
    (conj_tac >- metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     conj_tac >- metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     rpt strip_tac
     >- (irule exprOperandVarTheory.compile_lower_value_var >>
         qexistsl_tac [`cenv`, `e2`, `key`, `sm`, `expr_type e2`] >> simp[]) >>
     metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  `allocas_from lo it /\ lo <= it.vs_alloca_next` by
    ((qpat_assum `ghost_inv_at (DF (storage_trace_horizon _)) _ _ _ _ _ _ _ _` mp_tac >>
     simp[bodyPtrDefsTheory.ghost_inv_at_def] >> (metis_tac[bodyPtrDefsTheory.ghost_inv_at_def]))) >>
  `!H. valid_horizon cx st0 H fin.storage_trace ==>
     stmt_state_rel H ctx func cenv cx fin it /\ ghost_inv_at (DF H) lo d cenv cx fin Gi tni it` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
     simp[]) >>
  qpat_assum `compile_mapping_subscript _ _ _ = _`
    (assume_tac o REWRITE_RULE [contextTheory.vv_operand_def]) >>
  `?u Gu tnu.
    eval_operand outop u = SOME (hashmap_slot slot (encode_hashmap_key kt v)) /\
    op_taint tnu outop = {} /\ op_prov Gu outop = NONE /\
    (!x. outop = Var x ==> not_fresh_at sb x) /\
    (!x. not_fresh_at sn x ==> lookup_var x u = lookup_var x it /\
      FLOOKUP Gu x = FLOOKUP Gi x /\ op_taint tnu (Var x) = op_taint tni (Var x)) /\
    wb_frame cenv fin fin sn it u /\ pure_frame cenv func fin sn it u /\
    ghost_kept_at lo cenv fin sn Gi tni it Gu tnu /\
    u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func u /\ allocas_from lo u /\ it.vs_alloca_next <= u.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx it tni u tnu /\
    (ghost_sites_placed ctx Gi it ==> ghost_sites_placed ctx Gu u) /\
    (!H. valid_horizon cx st0 H fin.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (it,Gi,tni) [] (OK u,Gu,tnu) /\
      stmt_state_rel H ctx func cenv cx fin u /\ ghost_inv_at (DF H) lo d cenv cx fin Gu tnu u)` by
    (qspecl_then [`key`, `storage_trace_horizon fin.storage_trace`]
       ho_match_mp_tac (Q.GENL [`key`, `H0`]
         (Q.INST [`bop` |-> `p.ptr_operand`] mapping_suffix_full_run_kept)) >>
     simp[] >> first_assum ACCEPT_TAC) >>
  `ghost_sites_placed ctx Gu u` by res_tac;

val mapping_ctor_selection_tac =
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript ann e1 e2))
     cenv cx s0 tn0 it tni` by
    (irule bodyFullSubscriptCapturedPlaceTheory.subscript_ctor_immutable_kept >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript ann e1 e2))
     cenv cx s0 tn0 u tnu` by
    (irule (REWRITE_RULE [listTheory.APPEND_NIL]
       (Q.INST [`as2` |-> `[]`] bodyPtrDefsTheory.ctor_immutable_kept_append)) >>
     qexistsl_tac [`it`,`tni`] >> simp[]);

val mapping_ctor_literal_tac =
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e1)
     cenv cx s0 tn0 u tnu` by
    (irule (REWRITE_RULE [listTheory.APPEND_NIL]
       (Q.INST [`as2` |-> `[]`] bodyPtrDefsTheory.ctor_immutable_kept_append)) >>
     qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Subscript ann e1 e2))
     cenv cx s0 tn0 u tnu` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_accesses_mono >>
     goal_assum (drule_at (Pat `ctor_immutable_kept _ _ _ _ s0 tn0 u tnu`)) >>
     simp[vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperTypeCallGraphTheory.int_calls_expr_def, listTheory.MEM_FLAT, listTheory.MEM_MAP, PULL_EXISTS] >>
     metis_tac[]);

val mapping_base_wb_tac =
  `wb_frame cenv es mid sa s0 s` by
    (PURE_REWRITE_TAC [loweringPostsTheory.wb_frame_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC);

val mapping_base_entry_rel_tac =
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx es s0` by
    (`valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) es.storage_trace` by
       (qpat_assum `eval_expr cx e1 (es with gas_obs := _) = _` mp_tac >>
        qpat_assum `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
        `storage_trace_frame (eval_expr cx e1)` by simp[cj 5 evaluate_storage_trace_frame] >>
        drule_all vyperStorageFootprintTheory.valid_horizon_frame >> simp[]) >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[]);

val mapping_frames_tac =
  mapping_base_wb_tac >>
  `wb_frame cenv mid fin sm s it /\
   (~expr_has_effect e2 ==> pure_frame cenv func mid sm s it)` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
     POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def] >> metis_tac[]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes /\
   MAP FDOM es.scopes = MAP FDOM fin.scopes /\
   MAP FDOM mid.scopes = MAP FDOM fin.scopes` by
    (qpat_assum `wb_frame cenv mid fin sm s it` mp_tac >>
     qpat_assum `wb_frame cenv es mid sa s0 s` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[loweringPostsTheory.wb_frame_def, loweringPostsTheory.locals_kept_def]) >>
  mapping_base_entry_rel_tac >>
  `wb_frame cenv es fin sa s0 it /\ ghost_kept_at lo cenv es sa G0 tn0 s0 Gi tni` by
    (irule (INST_TYPE [Type.beta |-> ``:256``] mapping_suffix_frames_join) >> simp[] >>
     conj_tac >- (qexistsl_tac [`storage_trace_horizon mid.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl_tac [`G1`, `mid`, `s`, `sm`, `tn1`] >> simp[]) >>
  `sa.cs_next_var <= sn.cs_next_var /\ sa.cs_next_id <= sn.cs_next_id` by decide_tac >>
  `wb_frame cenv es fin sa s0 u /\ ghost_kept_at lo cenv es sa G0 tn0 s0 Gu tnu` by
    (irule (INST_TYPE [Type.beta |-> ``:256``] mapping_suffix_frames_join) >> simp[] >>
     conj_tac >- (qexistsl_tac [`storage_trace_horizon mid.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl_tac [`Gi`, `fin`, `it`, `sn`, `tni`] >> simp[]) >>
  `s0.vs_alloca_next <= u.vs_alloca_next` by decide_tac >>
  `return_buf_frame d cenv sa u` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s0`, `sa`] >> simp[] >>
     qpat_assum `wb_frame cenv es fin sa s0 u` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def]);

val mapping_pure_frame_tac =
  `~expr_has_effect e1 /\ ~expr_has_effect e2 ==>
     pure_frame cenv func es sa s0 u` by
    (strip_tac >>
     `pure_frame cenv func mid sm s u` by
       (irule exprSimPropsTheory.pure_frame_trans >>
        conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`fin`, `sn`, `it`] >> simp[] >>
        qpat_assum `wb_frame cenv mid fin sm s it` mp_tac >>
        qpat_assum `wb_frame cenv fin fin sn it u` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def]) >>
     irule exprSimPropsTheory.pure_frame_trans >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`mid`, `sm`, `s`] >> simp[] >>
     qpat_assum `wb_frame cenv es mid sa s0 s` mp_tac >>
     qpat_assum `wb_frame cenv mid fin sm s it` mp_tac >>
     qpat_assum `wb_frame cenv fin fin sn it u` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[loweringPostsTheory.wb_frame_def] >> metis_tac[]) >>
  `fin with gas_obs := [] = fin` by
    (qpat_assum `fin.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]);

Triviality mapping_literal_select:
  a st = (INL v,st) ==>
  bind a (\k. select_result cx typ (HashMapRef tr slot kt (HashMapT ikt ivt))
                  (ValueSubscript k)) st =
  (INL (HashMapRef tr (hashmap_slot slot (encode_hashmap_key kt v)) ikt ivt),st)
Proof
  disch_tac >> simp[vyperStateTheory.bind_def, vyperHashMapStorageTheory.select_result_hashmap_nested]
QED

val mapping_literal_compile_tac =
  qpat_x_assum `is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2)` strip_assume_tac >>
  qpat_x_assum `IS_SOME (bytestring_literal_hash e2)`
    (qx_choose_then `h` assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  `compile_mapping_subscript p.ptr_operand (Lit h) sm = (outop,sb)` by
    (qpat_x_assum `lower_mapping_key _ _ _ _ sm = _` mp_tac >>
     simp[exprLoweringTheory.lower_mapping_key_def, compileEnvTheory.comp_return_def] >>
     strip_tac >> gvs[contextTheory.vv_operand_def]);

val mapping_literal_key_tac =
  `is_bytestring_type (expr_type e2)` by
    (match_mp_tac (Q.SPECL [`expr_type e2`,`kt`]
       compileEnvTheory.arg_type_fits_bytestring_source) >> simp[]) >>
  drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `v`
    (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  (* Type the successful literal evaluation at the base endpoint to identify
     its source storage encoding; selection can still use the all-state bind. *)
  `h = encode_hashmap_key (expr_type e2) v` by
    (qpat_assum `!s. bind (eval_expr cx e2) _ s = _`
       (qspec_then `mid` assume_tac) >>
     drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
     strip_tac >>
     `env.type_defs = get_tenv cx` by
       (drule expr_sim_inv_mods_env >>
        simp[vyperTypeInvariantsTheory.env_consistent_def,
             vyperTypeInvariantsTheory.env_context_consistent_def]) >>
     qpat_assum `!x. INL v = INL x ==> _` (qspec_then `v`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [vyperTypeExprSoundnessTheory.value_runtime_typed_def])) >>
     qpat_x_assum `is_bytestring_type (expr_type e2)`
       (strip_assume_tac o REWRITE_RULE [exprSimConvertBytesTheory.bytestring_type_cases]) >>
     qpat_x_assum `(?bs. _) \/ (?str. _)` strip_assume_tac >>
     gvs[vyperValueTheory.evaluate_type_def, vyperTypingTheory.value_has_type_def,
         vyperStorageTheory.encode_hashmap_key_def, vyperMiscTheory.n2w_o_ORD_eq,
         byteTheory.word_of_bytes_be_def]) >>
  qpat_x_assum `(?bs. v = BytesV bs /\ _) \/ (?str. v = StringV str /\ _)` kall_tac;

val mapping_literal_run_tac =
  mapping_base_operand_fresh_tac >> mapping_base_return_fresh_tac >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx mid s /\
   allocas_from lo s /\ lo <= s.vs_alloca_next` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (stmt_state_rel _ _ _ _ _ _ _ /\ _) /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
     qpat_assum `ghost_inv_at _ lo d cenv cx mid G1 tn1 s`
       (strip_assume_tac o PURE_REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >>
     simp[]) >>
  `?u Gu tnu.
    eval_operand outop u = SOME (hashmap_slot slot h) /\
    op_taint tnu outop = {} /\ op_prov Gu outop = NONE /\
    (!x. not_fresh_at sm x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP Gu x = FLOOKUP G1 x /\ op_taint tnu (Var x) = op_taint tn1 (Var x)) /\
    wb_frame cenv mid mid sm s u /\ pure_frame cenv func mid sm s u /\
    ghost_kept_at lo cenv mid sm G1 tn1 s Gu tnu /\
    u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func u /\ allocas_from lo u /\ s.vs_alloca_next <= u.vs_alloca_next /\
    ctor_immutable_kept lo [] cenv cx s tn1 u tnu /\
    (ghost_sites_placed ctx G1 s ==> ghost_sites_placed ctx Gu u) /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s,G1,tn1) [] (OK u,Gu,tnu) /\
      stmt_state_rel H ctx func cenv cx mid u /\ ghost_inv_at (DF H) lo d cenv cx mid Gu tnu u)` by
    (qspecl_then [`storage_trace_horizon mid.storage_trace`] ho_match_mp_tac
       (Q.GEN `H0` (Q.INST [`key` |-> `Lit h`, `bop` |-> `p.ptr_operand`]
         bodyFullTargetMappingScratchTheory.mapping_slot_full_run_kept)) >>
     simp[eval_operand_def, ptrDisciplineTheory.op_taint_def] >>
     qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (stmt_state_rel _ _ _ _ _ _ _ /\ _) /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  `ghost_sites_placed ctx Gu u` by res_tac;

val mapping_literal_frames_tac =
  mapping_base_wb_tac >> mapping_base_entry_rel_tac >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by fs[loweringPostsTheory.locals_kept_def] >>
  `wb_frame cenv es mid sa s0 u /\ ghost_kept_at lo cenv es sa G0 tn0 s0 Gu tnu` by
    (irule (INST_TYPE [Type.beta |-> ``:256``] mapping_suffix_frames_join) >> simp[] >>
     conj_tac >- (qexistsl_tac [`storage_trace_horizon mid.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl_tac [`G1`, `mid`, `s`, `sm`, `tn1`] >> simp[]) >>
  `s0.vs_alloca_next <= u.vs_alloca_next` by decide_tac >>
  `return_buf_frame d cenv sa u` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s0`, `sa`] >> simp[] >>
     qpat_assum `wb_frame cenv es mid sa s0 u` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def]) >>
  `~expr_has_effect e1 /\ ~expr_has_effect e2 ==> pure_frame cenv func es sa s0 u` by
    (strip_tac >> irule exprSimPropsTheory.pure_frame_trans >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`mid`, `sm`, `s`] >> simp[] >>
     qpat_assum `wb_frame cenv es mid sa s0 s` mp_tac >>
     qpat_assum `wb_frame cenv mid mid sm s u` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def]) >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]);

fun mapping_map_package_tac endpoint select_tac wf_tac =
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gu`, endpoint,
    `INL (HashMapRef tr (hashmap_slot slot (encode_hashmap_key kt v)) ikt ivt)`,
    `u`, `tnu`] >>
  simp[NoAsms] >>
  conj_tac >- select_tac >>
  qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ [] (OK u,Gu,tnu) /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  wf_tac >>
  `storage_mapping_region cx tr
    (hashmap_slot slot (encode_hashmap_key kt v)) (HashMapT ikt ivt)` by
    (qpat_assum `storage_mapping_region cx tr slot (HashMapT _ _)` mp_tac >>
     qpat_assum `kt' = kt` mp_tac >> qpat_assum `vt = HashMapT ikt ivt` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[vyperStoragePlaceProvenanceTheory.storage_mapping_region_step]) >>
  qpat_assum `_ with gas_obs := [] = _` (fn gas_eq =>
    qpat_assum `p.ptr_location = slot_loc tr` (fn loc_eq =>
      simp[NoAsms, contextTheory.mk_ptr_def, contextTheory.vv_location_def, gas_eq, loc_eq])) >>
  qpat_assum `wb_frame cenv es _ sa s0 u`
    (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.wb_frame_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    first_assum (ACCEPT_TAC o MATCH_MP
      bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
  rpt conj_tac >> first_assum ACCEPT_TAC;


Theorem subscript_map_map_full:
  !cx ann e1 e2 DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es.
    (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_full_ok_mods mods exps cx e2) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_map_pre_mods mods cenv cx env (Subscript ann e1 e2) es /\
    expr_map_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e1 es ==>
    expr_map_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript ann e1 e2) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac bodyFullSubscriptLinkedPreTheory.map_subscript_base_pre_mods >>
  `?kt vt. type_place_expr env e1 = SOME (HashMapT kt vt)` by fs[expr_map_pre_mods_def] >>
  `place_map_tables_agree_on_defined cenv env` by
    fs[expr_map_pre_mods_def, expr_sim_inv_mods_def] >>
  `place_type cenv e1 = MapPT kt vt` by
    (drule_all placeTypingPropsTheory.place_type_checked_place_on_defined >>
     simp[exprLoweringTheory.value_type_place_def]) >>
  drule_all_then strip_assume_tac
    (cj 3 bodyFullMappingSourceTheory.mapping_subscript_nested_types) >>
  qpat_x_assum `vt = HashMapT _ _` SUBST_ALL_TAC >>
  `~copies_subscript_base cenv e1 e2 /\ ~subscript_reads_base cx e1 e2` by
    metis_tac[map_base_no_overlap] >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  rewrite_tac[expr_map_sim_full_def] >> rpt gen_tac >> strip_tac >>
  mapping_base_tac (metis_tac[subscript_map_base_admissible])
    (`place_type (gas_shadow_env T cenv) (gas_shadow_expr e1) = MapPT kt (HashMapT ikt ivt) /\
      ~copies_subscript_base (gas_shadow_env T cenv) (gas_shadow_expr e1) (gas_shadow_expr e2)` by
       mapping_shadow_type_tac)
    (mapping_base_source_tac >>
     Cases_on `is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2)`
     >- suspend "mapping_literal" >>
     suspend "mapping_index")
QED

Resume subscript_map_map_full[mapping_index]:
  mapping_index_sim_tac ``expr_map_res_ok`` >>
  mapping_runtime_code_tac >>
  mapping_runtime_shadow_code_tac
    (`place_type (gas_shadow_env T cenv) (gas_shadow_expr e1) = MapPT kt (HashMapT ikt ivt) /\
      ~copies_subscript_base (gas_shadow_env T cenv) (gas_shadow_expr e1) (gas_shadow_expr e2)` by
       mapping_shadow_type_tac) >>
  mapping_shadow_index_cut_tac >>
  mapping_run_index_tac >>
  mapping_index_bind_tac (suspend "mapping_selection")
QED

Resume subscript_map_map_full[mapping_selection]:
  mapping_selection_intro_tac >>
  `kt' = kt /\ vt = HashMapT ikt ivt` by
    (drule_all mapping_base_endpoint_types >> simp[]) >>
  `arg_type_fits (expr_type e2) kt /\ hashmap_key_type kt` by
    (drule_all bodyFullMappingSourceTheory.mapping_subscript_nested_types >> simp[]) >>
  mapping_selection_key_tac >>
  mapping_suffix_tac >> mapping_ctor_selection_tac >>
  mapping_frames_tac >> mapping_pure_frame_tac >>
  mapping_map_package_tac `fin`
    (simp[vyperHashMapStorageTheory.select_result_hashmap_nested])
    (qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]))
QED

Resume subscript_map_map_full[mapping_literal]:
  `kt' = kt /\ vt = HashMapT ikt ivt` by
    (drule_all mapping_base_endpoint_types >> simp[]) >>
  `arg_type_fits (expr_type e2) kt /\ hashmap_key_type kt` by
    (drule_all bodyFullMappingSourceTheory.mapping_subscript_nested_types >> simp[]) >>
  mapping_literal_compile_tac >>
  mapping_literal_key_tac >>
  mapping_literal_run_tac >> mapping_ctor_literal_tac >>
  mapping_literal_frames_tac >>
  `h = encode_hashmap_key kt v` by
    (drule_all arg_type_fits_hashmap_key >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  mapping_map_package_tac `mid`
    (gen_tac >> qpat_x_assum `kt' = kt` SUBST_ALL_TAC >>
     qpat_x_assum `vt = HashMapT ikt ivt` SUBST_ALL_TAC >>
     irule mapping_literal_select >> first_assum MATCH_ACCEPT_TAC)
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (stmt_state_rel _ _ _ _ _ _ _ /\ _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)))
QED

Finalise subscript_map_map_full

val mapping_leaf_types_tac =
  `kt' = kt /\ vt = declared_vt` by
    (drule_all mapping_base_endpoint_types >> simp[]) >>
  `arg_type_fits (expr_type e2) kt /\ hashmap_key_type kt /\ declared_vt = Type ann /\
   IS_SOME (evaluate_type env.type_defs ann)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (Subscript _ _ _) _`
       (assume_tac o MATCH_MP expr_body_pre_mods_well_typed) >>
     drule_all mapping_leaf_key_type >> simp[]);

fun mapping_leaf_source_tac endpoint select_tac =
  `?leaf_tv. evaluate_type (get_tenv cx) ann = SOME leaf_tv` by
    fs[optionTheory.IS_SOME_EXISTS] >>
  qpat_x_assum `declared_vt = Type ann` SUBST_ALL_TAC >>
  qpat_x_assum `vt = Type ann` SUBST_ALL_TAC >>
  qpat_x_assum `kt' = kt` SUBST_ALL_TAC >>
  qabbrev_tac `leaf_slot = hashmap_slot slot (encode_hashmap_key kt v)` >>
  qabbrev_tac (`leaf_trace = ` @ endpoint @
    `.storage_trace ++ [StorageRoot tr (w2n leaf_slot) leaf_tv]`) >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gu`, endpoint @ ` with storage_trace := leaf_trace`,
    `INL (PlaceR (StoragePlace tr leaf_slot leaf_tv))`, `u`, `tnu`] >>
  simp[NoAsms] >>
  conj_tac >-
    (qpat_assum `evaluate_type (get_tenv cx) ann = SOME leaf_tv`
       (mp_then Any mp_tac vyperHashMapStorageTheory.select_result_hashmap_leaf) >>
     disch_then select_tac);

fun mapping_leaf_post_tac endpoint wf_tac =
  qx_gen_tac `H` >> simp[Abbr `leaf_trace`] >> strip_tac >>
  sg (`valid_horizon cx st0 H ` @ endpoint @ `.storage_trace`) >-
    (qpat_assum (`valid_horizon cx st0 H (` @ endpoint @ `.storage_trace ++ _)`)
       (mp_then Any ACCEPT_TAC gasOutcomeFullTheory.valid_horizon_append)) >>
  qpat_assum (`!H. valid_horizon _ _ H ` @ endpoint @
    `.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`)
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  wf_tac >>
  `MEM (tr,leaf_slot,leaf_tv) (FST H) /\ regions_consistent (FST H)` by
    (qpat_assum (`valid_horizon cx st0 H (` @ endpoint @ `.storage_trace ++ _)`) mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[vyperStorageFootprintTheory.valid_horizon_def,
          vyperStorageFootprintTheory.storage_observations_ok_def,
          vyperStorageFootprintTheory.storage_trace_regions_def,
          listTheory.MAP_APPEND, listTheory.FLAT_APPEND,
          listTheory.EVERY_APPEND, wordsTheory.n2w_w2n] >>
     metis_tac[]) >>
  sg (`(` @ endpoint @ ` with <|gas_obs := []; storage_trace := ` @ endpoint @
    `.storage_trace ++ [StorageRoot tr (w2n leaf_slot) leaf_tv]|>) = ` @ endpoint @
    ` with storage_trace := ` @ endpoint @
    `.storage_trace ++ [StorageRoot tr (w2n leaf_slot) leaf_tv]`) >-
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  `slot_loc tr <> LocCode /\ slot_loc tr <> LocMemory` by
    (Cases_on `tr` >> simp[loweringPostsTheory.slot_loc_def]) >>
  `(case vv_location (LocatedValue tp p) of NONE => LocMemory | SOME loc => loc) =
     slot_loc tr` by simp[contextTheory.vv_location_def] >>
  `(mk_ptr outop (slot_loc tr)).ptr_location = slot_loc tr /\
   vv_location (LocatedValue ann (mk_ptr outop (slot_loc tr))) = SOME (slot_loc tr)` by
    simp[contextTheory.vv_location_def, contextTheory.mk_ptr_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
     first_assum (ACCEPT_TAC o MATCH_MP
       bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
  simp[vyperASTTheory.expr_type_def] >>
  match_mp_tac (Q.INST [`D` |-> `DF H`] subscript_mapping_value_place_post) >>
  qpat_assum `!H. dead_lo_ok H (DF H) lo cenv cx` (qspec_then `H` assume_tac) >>
  simp[exprLoweringPropsTheory.stmt_state_rel_storage_trace,
       bodyPtrDefsTheory.ghost_inv_at_storage_trace] >>
  conj_tac >-
    (dep_rewrite.DEP_ONCE_REWRITE_TAC [Q.INST [`st` |-> endpoint]
       vyperStorageFootprintTheory.storage_well_formed_on_backends] >> simp[]) >>
  let
    val frame_defs = [loweringPostsTheory.wb_frame_def, loweringPostsTheory.locals_kept_def]
  in
    SIMP_TAC (srw_ss()) frame_defs >>
    qpat_assum (`wb_frame cenv es ` @ endpoint @ ` sa s0 u`)
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) frame_defs)
  end;

Theorem subscript_map_full:
  !cx ann e1 e2 DF lo d PG tops ctx shadow_ctx func shadow_func cenv env ty es kt vt.
    (!s res t. eval_expr cx e1 s = (INL res,t) ==> body_expr_full_ok_mods mods exps cx e2) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Subscript ann e1 e2) es /\
    place_type cenv e1 = MapPT kt vt /\
    expr_map_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e1 es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Subscript ann e1 e2) es
Proof
  rpt gen_tac >> strip_tac >>
  `expr_map_pre_mods mods cenv cx env e1 es` by
    (irule bodyFullPredsModsTheory.expr_body_pre_mods_map_subscript_base >>
     metis_tac[]) >>
  `type_place_expr env e1 = SOME (HashMapT kt vt)` by
    (drule_all expr_map_pre_mods_checked_type >> simp[]) >>
  `~copies_subscript_base cenv e1 e2 /\ ~subscript_reads_base cx e1 e2` by
    metis_tac[map_base_no_overlap] >>
  `cenv_module_pins_mods mods cenv` by
    fs[bodyInvSplitTheory.contract_inv_def] >>
  rename1 `place_type cenv e1 = MapPT kt declared_vt` >>
  rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  mapping_base_tac
    (irule subscript_result_base_admissible >>
     qexists_tac `expr_vv_res_ok` >> simp[subscript_result_predicates_exceptions] >>
     goal_assum (drule_at Any))
    (`place_type (gas_shadow_env T cenv) (gas_shadow_expr e1) = MapPT kt declared_vt /\
      ~copies_subscript_base (gas_shadow_env T cenv) (gas_shadow_expr e1) (gas_shadow_expr e2)` by
       mapping_shadow_type_tac)
    (mapping_base_source_tac >>
     Cases_on `is_bytestring_type kt /\ IS_SOME (bytestring_literal_hash e2)`
     >- suspend "leaf_literal" >>
     suspend "leaf_index")
QED

Resume subscript_map_full[leaf_index]:
  mapping_index_sim_tac ``expr_vv_res_ok`` >>
  mapping_index_shadow_tac
    (`place_type (gas_shadow_env T cenv) (gas_shadow_expr e1) = MapPT kt declared_vt /\
      ~copies_subscript_base (gas_shadow_env T cenv) (gas_shadow_expr e1) (gas_shadow_expr e2)` by
       mapping_shadow_type_tac) >>
  mapping_index_bind_tac (suspend "leaf_selection")
QED

Resume subscript_map_full[leaf_selection]:
  mapping_selection_intro_tac >>
  mapping_leaf_types_tac >>
  mapping_selection_key_tac >>
  mapping_suffix_tac >> mapping_ctor_selection_tac >>
  mapping_frames_tac >> mapping_pure_frame_tac >>
  mapping_leaf_source_tac `fin`
    (fn th => simp[th, Abbr `leaf_trace`, Abbr `leaf_slot`,
                   vyperStateTheory.evaluation_state_fupdcanon]) >>
  mapping_leaf_post_tac `fin`
    (qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
         (qspec_then `H` mp_tac) >>
       (impl_tac >- first_assum ACCEPT_TAC) >>
       disch_then (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]))
QED

Resume subscript_map_full[leaf_literal]:
  mapping_leaf_types_tac >>
  mapping_literal_compile_tac >>
  mapping_literal_key_tac >>
  mapping_literal_run_tac >> mapping_ctor_literal_tac >>
  mapping_literal_frames_tac >>
  `h = encode_hashmap_key kt v` by
    (drule_all arg_type_fits_hashmap_key >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  mapping_leaf_source_tac `mid`
    (fn th => gen_tac >>
      qpat_assum `!s. bind (eval_expr cx e2) _ s = _` (fn key_eval =>
        PURE_ONCE_REWRITE_TAC [vyperStateTheory.bind_def] >>
        simp[NoAsms, key_eval, th, Abbr `leaf_trace`, Abbr `leaf_slot`,
             vyperStateTheory.evaluation_state_fupdcanon])) >>
  mapping_leaf_post_tac `mid`
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (stmt_state_rel _ _ _ _ _ _ _ /\ _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)))
QED

Finalise subscript_map_full
