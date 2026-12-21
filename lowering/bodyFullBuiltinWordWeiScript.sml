(* Joint finite-horizon AsWeiValue simulation. *)
Theory bodyFullBuiltinWordWei
Ancestors
  bodyFullShadowBodyInv
  bodyFullBuiltinWordWeiPrefix bodyFullBuiltinWordWeiContinuation
  bodyFullPreds bodyFullSimProjection bodySimFull exprSimSource gasOutcomeFullCompose
  exprSimWordBuiltins gasShadowCompileStmtHelpers bodyInvCodeProps exprBodyPreProps
  exprLoweringProps exprSimUnopProps fragExec exprSimDefs gasExemptCert
  vyperStorageTrace vyperStorageFootprint gasStorage compileEnv vyperTypeSystem vyperContext vyperAST list
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullBindMods gasExemptCertMods bodyPtrDefs vyperSubscriptOverlap
  vyperTypeCallGraph

Theorem word_wei_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
    (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es.
       (~is_word_type (expr_type e) ==>
        !tvt. evaluate_type (get_tenv cx) (lowered_value_type cenv e) =
                SOME tvt ==>
              type_memory_size tvt = 0) /\
       expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es /\
       (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op,sb)) /\
       (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
       expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es) /\
    (?dn. bt = AsWeiValue dn) /\
    (builtin_args_length_ok bt (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
    expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a bt args) es /\
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a bt args) es
Proof
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule as_wei_value_argument_shape >> strip_tac >> gvs[] >>
  `alloc_limits_expr cenv e` by
    (irule alloc_limits_builtin_arg >>
     qexistsl_tac [`BaseT (UintT 256)`, `[e]`, `AsWeiValue dn`] >>
     gvs[exprSimHypsDefsTheory.expr_body_pre_mods_def]) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (gvs[exprSimHypsDefsTheory.expr_body_pre_mods_def, well_typed_expr_def,
         vyperTypeCallGraphTheory.int_calls_expr_def, exprSimHypsDefsTheory.byte_widths_expr_def,
         supportedExprTraverseTheory.supported_expr_exists_def,
         supportedExprTraverseTheory.supported_exprs_exists_every,
         EXISTS_MEM] >>
     imp_res_tac int_calls_exprs_every_mem >>
     gvs[supportedExprTraverseTheory.expr_has_evm_run_thm, listTheory.EXISTS_MEM] >>
     metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
               call_evaluation_safe_exprs_mem]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type e) e es` by
    (simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     qpat_x_assum `builtin_args_length_ok _ _ ==> _` mp_tac >>
     simp[builtin_args_length_ok_def,
          bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
     simp_tac bool_ss [Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
     strip_tac >> first_x_assum drule_all >> simp[]) >>
  conj_asm1_tac
  >- (rw[expr_sim_full_def] >>
      drule_all as_wei_value_lower_pair >> strip_tac >>
      drule_then strip_assume_tac (cj 2 compile_expr_grows) >>
      `cs_extends sa s1 /\ sa.cs_next_var <= s1.cs_next_var /\
       cs_extends shadow_sa sh1` by metis_tac[cj 2 compile_expr_grows] >>
      `cs_extends s1 sb /\ cs_extends sh1 shadow_sb` by
        metis_tac[straight_fresh_cs_extends, straight_fresh_as_wei_value_int] >>
      `fn_has_code sa s1 func /\ fn_has_code s1 sb func /\
       fn_has_code shadow_sa sh1 shadow_func` by metis_tac[fn_has_code_split] >>
      `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
        (rw[gasContextTheory.gas_admissible_def] >> Cases_on `res`
         >- simp[expr_res_ok_def] >>
         qpat_x_assum `gas_admissible _ _ _` mp_tac >>
         simp[gasContextTheory.gas_admissible_def, as_wei_value_source_bind] >>
         disch_then (qspec_then `gs` mp_tac) >> simp[vyperStateTheory.bind_def]) >>
      qpat_x_assum `expr_sim_full F _ _ _ _ e es`
        (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
      disch_then (qspecl_then [`st0`,`sa`,`s1`,`shadow_sa`,`sh1`,`x`,
                              `s0`,`G0`,`tn0`] mp_tac) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      strip_tac >>
      qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
      rewrite_tac[as_wei_value_source_bind] >>
      irule gas_outcome_full_mods_bind_all >> rpt conj_tac
      >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
      >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
          qexistsl_tac [`mid`, `t`, `v`] >> gvs[])
      >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
      >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
      >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
      >- (irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
      >~ [`storage_trace_frame _`]
      >- (gen_tac >> simp[storage_trace_frame_def]) >>
      qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
      conj_tac
      >~ [`storage_trace_domain _ _ _`]
      >- (rpt strip_tac >>
          `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
            fs[storage_trace_domain_def] >>
          qunabbrev_tac `childQ` >>
          qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
            (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
          (impl_tac >- simp[]) >>
          disch_then (strip_assume_tac o BETA_RULE) >> gvs[] >>
          `post_value_type cenv e = BaseT (UintT k)` by
            (qspecl_then [`cenv`, `e`] mp_tac loweringPostsTheory.post_value_type_word >>
             asm_rewrite_tac[] >> simp[is_word_type_def]) >>
          `expr_accesses cenv.ce_modules (Builtin (BaseT (UintT 256)) (AsWeiValue dn) [e]) =
            expr_accesses cenv.ce_modules e` by
            simp[expr_accesses_def, accesses_expr_def, reached_functions_def, int_calls_expr_def,
                 risky_builtin_def] >>
          simp[expr_type_def, is_word_type_def, Abbr `childR`] >>
          irule gas_outcome_full_mods_post_source >>
          irule_at Any (SRULE [GSYM LEFT_EXISTS_AND_THM, GSYM CONJ_ASSOC]
            as_wei_value_continuation_full_kept) >>
          simp[NoAsms] >> asm_rewrite_tac[] >>
          qexistsl_tac [`x`,`tops`,`tn0`,`sb`,`sa`,`s0`,`s1`,`op`,
            `mods`,`marks`,`exps`,`es`,`env`,`e`,`d`,`G0`] >>
          simp[] >> rpt conj_tac
          >- (rpt strip_tac >>
              qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
                (drule_then strip_assume_tac) >> simp[] >>
              qpat_assum `post_value_type cenv e = BaseT (UintT k)`
                (fn ety => first_assum (ACCEPT_TAC o REWRITE_RULE [ety]))) >>
          rpt strip_tac >> qexists_tac `w` >> simp[] >>
          fs[ctor_immutable_kept_def] >> first_assum ACCEPT_TAC) >>
      irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      conj_tac >- simp[] >>
      simp[Abbr `childR`] >> rpt strip_tac >>
      Cases_on `res` >> fs[expr_exit_def]) >>
  first_x_assum irule >>
  simp[expr_type_def, is_word_type_def] >> conj_tac
  >- (gen_tac >> Cases_on `compile_expr cenv ty
         (Builtin (BaseT (UintT 256)) (AsWeiValue dn) [e]) sa` >>
      drule_at Any compile_word_builtin_stack >> simp[] >> metis_tac[]) >>
  metis_tac[eval_expr_builtin_value]
QED
