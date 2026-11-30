(* Nonliteral RaiseReason over the joint finite-horizon judgment. *)
Theory bodyFullRaiseReasonNonliteral
Ancestors
  bodyActiveStmtCallsMods[qualified] bodySimFullMainWidenedScratch[qualified,ignore_grammar]
  gasOutcomeFullBindMods gasExemptCertMods
  vyperTypeInvariants vyperTypeExprSoundness vyperValue allocLimits arithmetic
  bodyFullShadowBodyInv bodyInvCodeProps bodyInvMetadataProps exprBodyPreProps
  stateRelProj
  bodyFullRaiseReasonContinuation bodyFullPreds bodySimFull bodyFullShared
  reasonCompilerProps reasonSourceProps gasShadowCompileStmtHelpers
  reasonResourcesPtr
  exprSimSource exprSimHypsDefs exprOperandVar aggregateEvaluatedLayout vyperEvalExprPreservesScopesDom
  gasOutcomeFullCompose gasOutcomeFull gasShadowState gasShadow
  bodyExprPreFacts bodySim supportedStmtTraverse supportedExprTraverse
  supportedStmts vyperTypeSystem exprSimHyps allocLimitsProps
  vyperTypeCallGraph compileEnv exprLoweringProps stmtLowering
  loweringPosts gasContext gasExemptCert vyperStorageTrace vyperStorageFootprint
  exprSimDefs stmtSimDefs stmtSimProps bodyPtrDefs
  vyperInterpreter vyperState vyperAST list
  bodyFullPostsMods[qualified] bodyFullPredsMods[qualified] bodyInvSplit[qualified]

val _ = Parse.hide "body";

Theorem compile_raise_reason_nonliteral_frag_full:
  !cx e DF lo d PG tops bindings ctx shadow_ctx func
   shadow_func cenv env env' ret_ty lctx RetQ es.
    body_expr_full_ok_mods mods exps cx e /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\ supported_stmt tops bindings (Raise (RaiseReason e)) /\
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
    frame_ret_ok_full_mods mods (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty /\
    (!ml str. e <> Literal (BaseT (StringT ml)) (StringL str)) ==>
    stmt_frag_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Raise (RaiseReason e)))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (Raise (RaiseReason e))))
      (eval_stmt cx (Raise (RaiseReason e))) es
Proof
  rpt gen_tac >> strip_tac >>
  `supported_string_reason tops e` by
    fs[supported_stmt_raise_reason, supported_raise_reason_def] >>
  `well_typed_expr env e` by fs[type_stmt_raise_reason] >>
  `EVERY (source_body_call_supported cx)
     (int_calls_stmt (Raise (RaiseReason e)))` by
    (drule_all_then (mp_tac o CONJUNCT1)
       bodyActiveStmtCallsModsTheory.active_stmt_calls_resolve_mods >>
     metis_tac[]) >>
  `supported_expr tops e` by
    (Cases_on `e` >>
     gvs[supported_string_reason_def, supportedExprsTheory.supported_expr_def] >>
     rename1 `Literal _ lit` >> Cases_on `lit` >>
     gvs[supported_string_reason_def, supportedExprsTheory.supported_pure_expr_def]) >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  `~supported_stmt_expr_exists (const_name_root_mods mods) (Raise (RaiseReason e))` by
    metis_tac[stmt_exprs_ok_module_const_name_free] >>
  `alloc_limits_expr cenv e` by
    fs[stmt_exprs_ok_def, allocLimitsTheory.alloc_limits_stmt_def,
       allocLimitsTheory.alloc_limits_raise_def] >>
  `~is_extcode e` by metis_tac[allocLimitsPropsTheory.alloc_limits_expr_not_extcode] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule (Q.INST [`calls` |-> `[]`] (SPEC_ALL stmt_expr_body_pre_mods)) >>
     gvs[stmt_exprs_ok_flat, supported_stmt_expr_exists_def,
         supported_raise_exists_def, int_calls_stmt_def, int_calls_raise_reason_def]) >>
  `expr_vv_sim_full_mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es` by
    (qpat_x_assum `body_expr_full_ok_mods _ _ _ _`
       (mp_tac o CONJUNCT1 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     disch_then (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,
       `ctx`,`shadow_ctx`,`func`,`shadow_func`,`cenv`,`env`,`expr_type e`,`es`] mp_tac) >>
     simp[]) >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  `expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es` by
    (drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >>
     disch_then (qspecl_then [`expr_type e`,`es`,`e`,
       `(DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)`] mp_tac) >> simp[]) >>
  pure_rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  drule compile_raise_reason_parts >> strip_tac >> gvs[] >>
  suspend "layout"
QED

Resume compile_raise_reason_nonliteral_frag_full[layout]:
  drule compile_reason_message_cases >> strip_tac >- metis_tac[] >>
  drule_all raise_reason_compiler_code >> strip_tac >>
  qpat_x_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (mp_tac o REWRITE_RULE [gas_shadow_stmt_def, gas_shadow_raise_reason_def]) >>
  disch_then (mp_then Any strip_assume_tac compile_raise_reason_parts) >>
  drule_all raise_reason_compiler_code >> strip_tac >>
  `gas_shadow_compiles (compile_reason_message cenv e)
     (compile_reason_message (gas_shadow_env T cenv) (gas_shadow_expr e))` by
    irule gas_shadow_compile_reason_message_env >>
  drule_all gas_shadow_step >> strip_tac >> gvs[] >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es` by
    metis_tac[raise_reason_raw_admissible] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    metis_tac[ret_pc_ok_def] >>
  suspend "expression"
QED

Resume compile_raise_reason_nonliteral_frag_full[expression]:
  `compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sa =
     (vv,sm')` by
    (qpat_assum `compile_reason_message _ (gas_shadow_expr _) _ = _`
       (mp_then Any mp_tac compile_reason_message_cases) >>
     strip_tac
     >- (Cases_on `e` >> gvs[gas_shadow_expr_def] >> metis_tac[]) >>
     gvs[gas_shadow_expr_type]) >>
  qpat_x_assum `expr_vv_sim_full _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_vv_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`sm'`,`vv`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  suspend "compose"
QED

Resume compile_raise_reason_nonliteral_frag_full[compose]:
  qmatch_assum_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ reasonQ reasonR` >>
  pure_rewrite_tac[eval_raise_reason_bind] >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_result >>
      qexistsl_tac [`mid`,`t`,`v`] >> RULE_ASSUM_TAC BETA_RULE >> BETA_TAC >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_result >> simp[])
  >~ [`storage_trace_frame (eval_expr _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_read_result] >> gen_tac >>
      irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_lifts,storage_trace_frame_raise]) >>
  qexists_tac `\H res ee G tn t. reasonQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`] >- suspend "normal" >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac >- simp[] >>
  simp[Abbr `reasonR`] >> rpt gen_tac >> strip_tac >>
  Cases_on `res` >- fs[expr_exit_def] >>
  `expr_exit (INR y : unit + exception) r` by
    (qpat_assum `expr_exit _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[expr_exit_INR_type]) >>
  `!ir t. r <> IntRet ir t` by
    (qpat_assum `expr_exit _ _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     rpt strip_tac >> gvs[] >>
     qpat_x_assum `expr_exit _ _` mp_tac >>
     Cases_on `y` >> simp[expr_exit_def] >>
     rename1 `Error err` >> Cases_on `err` >> simp[expr_exit_def]) >>
  fs[stmt_exit_ptr_def, halt_exit_def]
QED

Resume compile_raise_reason_nonliteral_frag_full[normal]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >>
  BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `reasonQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `res = INL tv` SUBST_ALL_TAC >>
  qexists_tac `tv` >> conj_tac >- simp[] >>
  `mid with gas_obs := [] = mid` by
    simp[evaluation_state_component_equality] >>
  `?str. read_result cx tv mid = (INL (StringV str),mid) /\
    !tail. bind (read_result cx tv)
      (\v. bind (lift_option_type (dest_StringV v) "not StringV")
        (\str. raise (AssertException str))) (mid with gas_obs := tail) =
      (INR (AssertException str) : unit + exception,mid with gas_obs := tail)` by
    (mp_tac (Q.GENL [`r`,`H`] (Q.INST [`ee` |-> `mid`] (INST_TYPE [alpha |-> ``:256``] reasonSourcePropsTheory.raise_reason_raw_string))) >>
     simp[] >> disch_then irule >>
     qexistsl_tac [`storage_trace_horizon mid.storage_trace`,`e`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all reasonSourcePropsTheory.supported_reason_string_type >>
  disch_then (qx_choose_then `cap` assume_tac) >>
  `post_value_type cenv e = expr_type e` by
    simp[post_value_type_bytestring, is_bytestring_type_def] >>
  qpat_assum `!tail. eval_expr _ _ _ = _` (qspec_then `[]` assume_tac) >>
  fs[] >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (drule eval_expr_preserves_scopes_dom >> simp[]) >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
       (INL (StringV str),mid)` by simp[bind_def] >>
  drule_all (SRULE [SF ETA_ss] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
  simp[] >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >> simp[env_consistent_def, env_context_consistent_def]) >>
  `evaluate_type (get_tenv cx) (BaseT (StringT cap)) = SOME (BaseTV (StringT cap)) /\
   value_has_type (BaseTV (StringT cap)) (StringV str)` by
    (qpat_x_assum `value_runtime_typed env (BaseT (StringT cap)) _` mp_tac >>
     simp[value_runtime_typed_def, evaluate_type_def]) >>
  suspend "encoder"
QED

Resume compile_raise_reason_nonliteral_frag_full[encoder]:
  qpat_assum `compile_expr _ _ e sa = _`
    (mp_then Any strip_assume_tac (cj 1 compile_expr_grows)) >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `type_alloc_ok cenv (BaseT (StringT cap))` by
    metis_tac[alloc_limits_expr_type_alloc_ok] >>
  `64 + type_memory_bytes cenv (BaseT (StringT cap)) < dimword(:256)` by
    metis_tac[reason_encoder_allocation_limit] >>
  `!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
     ~is_word_type (post_value_type cenv e) ==>
     type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
     type_memory_size rt < 2**64` by
    (`type_memory_bytes cenv (BaseT (StringT cap)) = type_memory_size (BaseTV (StringT cap))` by
       simp[NoAsms, type_memory_bytes_def, valueEncodingTheory.type_memory_size_def,
         vfmConstantsTheory.word_size_def] >>
     qpat_assum `type_alloc_ok cenv (BaseT (StringT cap))` mp_tac >>
     qpat_assum `post_value_type cenv e = expr_type e` (fn post =>
       qpat_assum `expr_type e = BaseT (StringT cap)` (fn expr =>
         qpat_assum `type_memory_bytes cenv (BaseT (StringT cap)) = _` (fn sz =>
           simp[NoAsms, post, expr, GSYM sz, type_alloc_ok_def,
             is_word_type_def, evaluate_type_def])))) >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    (qpat_assum `compile_expr _ _ e sa = _`
       (mp_then Any mp_tac (cj 1 compiler_compile_var)) >> simp[]) >>
  fs[] >>
  `?z Gf tnf. !H. valid_horizon cx st0 H mid.storage_trace ==>
     gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (t,G1,tn1) [] (Abort Revert_abort z,Gf,tnf)` by
    (irule (INST_TYPE [alpha |-> ``:type``] reason_nonliteral_encoder_origin_ptr) >>
     simp[] >>
     qpat_assum `compile_expr _ _ e sa = _` (irule_at Any) >>
     qpat_assum `ghost_kept_at _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     simp[] >>
     rpt (goal_assum (drule_at Any)) >>
     simp[] >>
     qexists_tac `BaseTV (StringT cap)` >> gvs[evaluate_type_def]) >>
  irule gasOutcomeFullPostModsTheory.gas_outcome_full_mods_exit >>
  conj_tac >- (qexistsl_tac [`Gf`,`mid`,`Abort Revert_abort z`,
                           `INR (AssertException str)`,`tnf`] >>
               simp[fragExecTheory.exit_result_def, stmt_exit_ptr_def, expr_exit_def, halt_exit_def,
                    createSizeExitTheory.create_size_exit_ok_def, createSizeExitTheory.oversized_create_abort_def]) >>
  simp[]
QED

Finalise compile_raise_reason_nonliteral_frag_full
