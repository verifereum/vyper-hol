Theory bodySimConvertWidenedBytes
Ancestors
  bodySimConvertWidenedFacts exprSimConvertBytes exprSimConvert
  exprSimHyps exprSimHypsDefs exprLoweringProps exprOperandVar gasSummaryCompose fragExec compileEnv
  gasExemptCert gasContext fragGasMode fragGasPath

Theorem intcall_convert_bytestring_sim:
  !ctx func cenv cx env ty ann t a fid args drv es abstract.
    expr_body_pre cenv cx env
      (TypeBuiltin ann Convert t [Call a (IntCall abstract fid) args drv]) es /\
    is_bytestring_type t /\
    expr_sim ctx func cenv cx a (Call a (IntCall abstract fid) args drv) es ==>
    expr_sim ctx func cenv cx ty
      (TypeBuiltin ann Convert t [Call a (IntCall abstract fid) args drv]) es
Proof
  rpt gen_tac >> strip_tac >>
  drule expr_body_pre_convert >> strip_tac >> gvs[] >>
  rename1 `TypeBuiltin t Convert t [_]` >>
  qabbrev_tac `e1 = Call a (IntCall abstract fid) args drv` >>
  `expr_type e1 = a` by simp[Abbr `e1`, vyperASTTheory.expr_type_def] >>
  simp[exprSimDefsTheory.expr_sim_def] >> rpt gen_tac >> strip_tac >>
  `~is_word_type t` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  drule_all lower_value_convert_bytestring >> strip_tac >>
  drule (cj 2 exprLoweringPropsTheory.compile_expr_grows) >> strip_tac >>
  `is_bytestring_type (expr_type e1)` by metis_tac[valid_conversion_to_bytestring] >>
  `is_bytestring_type (lowered_value_type cenv e1)` by
    (unabbrev_all_tac >> drule ifexp_body_pre_intcall_physical >>
     metis_tac[compileEnvTheory.arg_type_fits_bytestring_source]) >>
  `cs_extends s1 sb /\ s1.cs_next_var <= sb.cs_next_var /\
   s1.cs_next_id <= sb.cs_next_id` by
    (Cases_on `type_memory_bytes cenv (lowered_value_type cenv e1) < type_memory_bytes cenv t`
     >- (gvs[] >>
         `0 < type_memory_bytes cenv (lowered_value_type cenv e1)` by
           metis_tac[valueCopyBytesTheory.bytestring_memory_bytes_positive] >>
         drule_all convert_widen_copy_parts >> strip_tac >>
         `ci_mono s1 mid` by metis_tac[ci_mono_compile_alloc_buffer, pairTheory.SND] >>
         `ci_mono mid sb` by metis_tac[ci_mono_emit_void, pairTheory.SND] >>
         gvs[ci_mono_def] >> metis_tac[cs_extends_trans]) >>
     gvs[] >> metis_tac[convert_bytestring_suffix_grows]) >>
  `fn_has_code sa s1 func /\ fn_has_code s1 sb func` by
    (irule fn_has_code_split >> simp[]) >>
  `local_ptrs_reserved cenv s1` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `!z. x = Var z ==> not_fresh_at s1 z` by
    metis_tac[exprOperandVarTheory.compile_lower_value_var] >>
  `gas_admissible (bind (eval_expr cx e1) (read_result cx)) expr_res_ok es` by
    (irule convert_operand_admissible >> metis_tac[]) >>
  qpat_x_assum `expr_sim _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [exprSimDefsTheory.expr_sim_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `s1`, `x`, `s0`] mp_tac) >>
  (impl_tac >- gvs[]) >>
  rewrite_tac[gasOutcomeTheory.gas_outcome_def] >> strip_tac
  >- (qexists_tac `marks` >> disj1_tac >>
      rewrite_tac[eval_expr_convert_action] >>
      irule gasStorageTheory.gas_bad_storage_at_bind_left >>
      simp[vyperStorageTraceTheory.storage_trace_frame_def])
  >- suspend "counted" >>
  qexists_tac `marks` >> disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ee`, `leaf`, `finish'`] >>
  irule convert_exempt_cert >> simp[]
QED

Resume intcall_convert_bytestring_sim[counted]:
  qpat_x_assum `gas_summary_at _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [gasSummaryTheory.gas_summary_at_def]) >>
  disch_then (qx_choosel_then [`res`, `es_end`, `rr`]
    (CONJUNCTS_THEN2 assume_tac mp_tac)) >>
  reverse (Cases_on `storage_trace_domain cx st0 es_end.storage_trace`)
  >- (disch_then kall_tac >> qexists_tac `marks` >> disj1_tac >>
      rewrite_tac[eval_expr_convert_action] >>
      irule gasStorageTheory.gas_bad_storage_at_bind_left >>
      conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_def] >>
      irule gasStorageTheory.gas_bad_storage_at_counted_prefix >>
      qexistsl_tac [`ctx`, `es_end`, `func`, `F`, `rr`, `res`] >>
      simp[]) >>
  `?H1. valid_horizon cx st0 H1 es_end.storage_trace` by
    (qexists_tac `storage_trace_horizon es_end.storage_trace` >>
     fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
  disch_then (DISJ_CASES_THEN (strip_assume_tac o BETA_RULE)) >>
  qexists_tac `marks` >> disj2_tac >> disj1_tac >>
  rewrite_tac[eval_expr_convert_action]
  >- suspend "normal" >>
  `expr_exit res rr` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> expr_exit _ _ /\ _`
       (qspec_then `H1` mp_tac) >> simp[]) >>
  Cases_on `res` >- gvs[exprSimDefsTheory.expr_exit_def] >>
  simp[gasSummaryTheory.gas_summary_at_def] >> qexistsl_tac [`INR y`, `es_end`, `rr`] >>
  simp[] >> irule gas_marked_exec_bind_exception >> simp[]
QED

Resume intcall_convert_bytestring_sim[normal]:
  qpat_x_assum `rr = OK _` SUBST_ALL_TAC >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> ?v. _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `!H. valid_horizon _ _ H es_end.storage_trace ==> _`
    (drule_then (qx_choose_then `v` strip_assume_tac)) >>
  qpat_x_assum `res = INL v` SUBST_ALL_TAC >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     expr_post H ctx func cenv cx e1 es sa s1 s0 (es_end with gas_obs := []) v x t'`
    by (rpt strip_tac >>
        qpat_x_assum `!H. valid_horizon _ _ H es_end.storage_trace ==> ?v'. _`
          (drule_then strip_assume_tac) >> gvs[]) >>
  `bind (eval_expr cx e1) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL v, es_end with gas_obs := [])` by
    (qpat_x_assum `gas_marked_exec _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [gasSummaryTheory.gas_marked_exec_def]) >>
     strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  `storage_trace_frame (bind (eval_expr cx e1) (read_result cx))` by
    (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es s0` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       (`valid_horizon cx st0 H
           (es with gas_obs := gas_explicit marks s0.vs_gas_readings).storage_trace`
          suffices_by simp[] >>
        irule (INST_TYPE [alpha |-> ``:value``]
                 vyperStorageFootprintTheory.valid_horizon_frame) >>
        qexistsl_tac [`bind (eval_expr cx e1) (read_result cx)`, `INL v`,
          `es_end with gas_obs := []`] >>
        asm_simp_tac (srw_ss()) []) >>
     qpat_x_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then strip_assume_tac)) >>
  suspend "typed"
QED

Resume intcall_convert_bytestring_sim[typed]:
  `expr_body_pre cenv cx env e1
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by simp[] >>
  `?tv1. evaluate_type (get_tenv cx) (expr_type e1) = SOME tv1 /\
         value_has_type tv1 v` by
    (`value_runtime_typed env (expr_type e1) v` by
       metis_tac[memory_rhs_read_annotation_typed] >>
     `env.type_defs = get_tenv cx` by
       gvs[expr_body_pre_def, expr_sim_inv_def,
           vyperTypeInvariantsTheory.env_consistent_def,
           vyperTypeInvariantsTheory.env_context_consistent_def] >>
     gvs[vyperTypeExprSoundnessTheory.value_runtime_typed_def]) >>
  `?tv2. evaluate_type (get_tenv cx) t = SOME tv2` by
    (qpat_assum `expr_body_pre _ _ _ (TypeBuiltin _ _ _ _) _`
      (mp_then Any mp_tac expr_body_pre_type_evaluates) >>
     simp[vyperASTTheory.expr_type_def, optionTheory.IS_SOME_EXISTS]) >>
  `val_footprint tv1 v <= type_memory_bytes cenv (lowered_value_type cenv e1)` by
    (unabbrev_all_tac >> irule intcall_bytestring_read_footprint >>
     metis_tac[vyperASTTheory.expr_type_def]) >>
  `MAP FDOM es.scopes = MAP FDOM es_end.scopes` by
    (`MAP FDOM (es with gas_obs := gas_explicit marks s0.vs_gas_readings).scopes =
      MAP FDOM (es_end with gas_obs := []).scopes` by
       metis_tac[exprBopSimPropsTheory.bop_value_scopes_dom] >> gvs[]) >>
  suspend "compose"
QED

Resume intcall_convert_bytestring_sim[compose]:
  `~t'.vs_halted` by
    metis_tac[gasSummaryTheory.gas_marked_exec_def, gas_marked_path_exec, gas_path_normal] >>
  `expr_res_ok (convert_result cx (expr_type e1) t v)` by
    (qpat_x_assum
       `gas_admissible (bind (eval_expr cx (TypeBuiltin _ _ _ _)) _) _ es`
       (mp_tac o REWRITE_RULE [gasContextTheory.gas_admissible_def]) >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings` mp_tac) >>
     rewrite_tac[eval_expr_convert_action] >>
     simp[vyperStateTheory.bind_def] >> disch_then irule >> simp[]) >>
  `type_memory_bytes cenv t < dimword (:256)` by
    (`~is_word_type t` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
     `alloc_limits_expr cenv (TypeBuiltin t Convert t [e1])` by
       gvs[expr_body_pre_def] >>
     gvs[allocLimitsTheory.alloc_limits_expr_def,
         allocLimitsTheory.type_alloc_ok_def, vyperASTTheory.expr_type_def] >>
     simp[wordsTheory.dimword_def] >> decide_tac) >>
  qpat_x_assum `(if _ then _ else _) = (op,sb)`
    (assume_tac o REWRITE_RULE [ASSUME ``is_bytestring_type (expr_type e1)``]) >>
  mp_tac (Q.INST [`e` |-> `TypeBuiltin t Convert t [e1]`, `ee` |-> `es_end`,
                  `s` |-> `t'`, `sm` |-> `s1`]
    convert_bytestring_continuation_summary
    |> REWRITE_RULE [vyperASTTheory.expr_type_def,
                     loweringPostsTheory.expr_has_effect_thm, listTheory.EXISTS_DEF]) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (qexists_tac `H1` >> first_assum ACCEPT_TAC >> NO_TAC) >>
      simp[]) >>
  rewrite_tac[gasSummaryTheory.gas_summary_at_def] >> strip_tac >>
  `res <> INR HaltException` by
    (qpat_assum `gas_marked_exec _ _ (\vs. (convert_result _ _ _ _,vs)) _ _ _ _ _`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [gasSummaryTheory.gas_marked_exec_def]) >>
     disch_then (qspec_then `[]` mp_tac) >>
     simp[convert_result_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  qexistsl_tac [`res`, `es_end'`, `r`] >>
  (conj_tac
   >- (irule (Q.INST [`right` |-> `[]`] gas_marked_exec_bind_normal
              |> REWRITE_RULE [listTheory.APPEND_NIL]) >>
       qexistsl_tac [`es_end`, `t'`, `v`] >> gvs[]) >>
   gvs[] >> disj2_tac >> rpt strip_tac >>
   simp[exprSimDefsTheory.halt_exit_def] >> metis_tac[])
QED

Finalise intcall_convert_bytestring_sim
