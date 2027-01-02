Theory bodyFullTypeBuiltinEmpty
Ancestors
  bodyFullPreds bodyFullOfVV bodyFullExprGeneric bodyFullAllocGeneric
  gasOutcomeFullCompose exprSimHyps exprSimSource exprSimAggregatesAllocCounted
  bodyFullEmptyCertificate bodyFullEmptyPost aggregateEvaluatedLayout
  bodyFullTypeBuiltinWords
  exprLoweringProps gasShadow vyperTypeSystem exprSimHypsDefs vyperTypeCallGraph
  vyperContext vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  bodySimFullMainWidenedFacts[qualified] bodyInvSplit[qualified]
  exprBodyPreProps[qualified] bodyFullBopRestWordSource[qualified]
  bodyEmptyMemoryLayout[qualified] gasOutcomeInitialDomainMods[qualified]
  exprSimSubscriptArrayCompose[qualified]
  allocLimits vyperTyping bodyPtrDefs vyperTypeValues vyperTypeInvariants

Theorem empty_expr_full_ok:
  !cx v11 typ es.
    (!s'' x t.
       type_check (type_builtin_args_length_ok Empty (LENGTH es))
         "TypeBuiltin args" s'' = (INL x,t) ==>
       body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (TypeBuiltin v11 Empty typ es)
Proof
  rpt gen_tac >> disch_tac >> pop_assum kall_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
       bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  rpt gen_tac >> strip_tac >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >> strip_tac >>
  `es = [] /\ v11 = typ` by
    fs[Once well_typed_expr_def, well_typed_type_builtin_args_def,
       type_builtin_result_ok_def] >>
  gvs[] >>
  drule bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
  simp[expr_type_def, optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  rename1 `evaluate_type (get_tenv cx) typ = SOME rt` >>
  rename1 `expr_body_pre_mods mods cenv cx env _ ee` >>
  `!gs. eval_expr cx (TypeBuiltin typ Empty typ []) (ee with gas_obs := gs) =
    (INL (Value (default_value rt)), ee with gas_obs := gs)` by
    (simp[Once evaluate_def, evaluate_type_builtin_def,
          bind_def, return_def, lift_option_def, lift_sum_def] >>
     simp[evaluate_def, ignore_bind_def, type_check_def,
          type_builtin_args_length_ok_def, bind_def, return_def, assert_def]) >>
  `alloc_limits_expr cenv (TypeBuiltin typ Empty typ [])` by
    fs[expr_body_pre_mods_def] >>
  drule alloc_limits_expr_type_alloc_ok >> simp[expr_type_def] >> strip_tac >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin typ Empty typ []) ee` by suspend "vv" >>
  reverse conj_tac >- suspend "linked" >> suspend "value"
QED

Resume empty_expr_full_ok[linked]:
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
  disch_then (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC
QED

Resume empty_expr_full_ok[value]:
  irule expr_sim_full_of_vv >> simp[expr_type_def] >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >> strip_tac >>
      drule_all bodyEmptyMemoryLayoutTheory.empty_buffer_layout >> strip_tac >>
      fs[type_alloc_ok_def]) >>
  simp[read_result_def, return_def, default_value_well_typed]
QED

Resume empty_expr_full_ok[vv]:
  Cases_on `is_word_type typ`
  >- (irule type_builtin_literal_vv_full >> simp[] >>
      conj_tac
      >- (`typed_val_to_w256 rt (default_value rt) = 0w` by
            metis_tac[exprSimAggregatesTheory.typed_val_to_w256_default_word] >>
          simp[compile_expr_type_builtin_dispatch,
               Once exprLoweringTheory.compile_expr_def, compileEnvTheory.comp_bind_def]) >>
      metis_tac[]) >>
  rewrite_tac[bodySimFullTheory.expr_vv_sim_full_def] >>
  rpt gen_tac >> strip_tac >>
  irule gasOutcomeInitialDomainModsTheory.gas_outcome_full_mods_initial_domain >>
  simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_x_assum `compile_expr cenv ty (TypeBuiltin typ Empty typ []) sa = _` mp_tac >>
  simp[compile_expr_type_builtin_dispatch,
       Once exprLoweringTheory.compile_expr_def,
       compileEnvTheory.comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >> strip_tac >>
  `assignable_type (get_tenv cx) typ` by
    fs[exprSimHypsDefsTheory.expr_sim_inv_mods_def, env_consistent_def,
       env_context_consistent_def, well_typed_expr_def, type_builtin_result_ok_def] >>
  drule_all assignable_type_evaluate_no_inf >> strip_tac >>
  drule_all bodyEmptyMemoryLayoutTheory.empty_buffer_layout >> strip_tac >>
  `type_memory_bytes cenv typ < dimword (:256)` by
    (fs[type_alloc_ok_def, wordsTheory.dimword_def] >> decide_tac) >>
  `stmt_state_rel (storage_trace_horizon ee.storage_trace) ctx func cenv cx ee s0` by
    metis_tac[] >>
  drule_all exprSimBufferEmptyExecTheory.compile_builtin_empty_complex_run >> strip_tac >>
  `lo <= s0.vs_alloca_next` by
    (`ghost_inv_at (DF (storage_trace_horizon ee.storage_trace)) lo d cenv cx ee G0 tn0 s0` by metis_tac[] >>
     fs[bodyPtrDefsTheory.ghost_inv_at_def]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee s0 /\
    ghost_inv_at (DF H) lo d cenv cx ee G0 tn0 s0` by metis_tac[] >>
  drule_all empty_buffer_origin_full_kept >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gf`, `ee`, `INL (Value (default_value rt))`,
    `t with vs_inst_idx := LENGTH sb.cs_current_insts`, `tnf`] >>
  simp[] >> suspend "post"
QED

Resume empty_expr_full_ok[post]:
  qx_gen_tac `H` >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx ee s0 /\
   storage_well_formed_on cx ee (FST H)` by metis_tac[] >>
  drule_all empty_memory_full_post >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp] >>
  simp[exprLoweringTheory.lowered_value_type_def, expr_type_def,
       contextTheory.base_ptr_def, contextTheory.vv_location_def,
       exprSimSubscriptArrayComposeTheory.vv_post_final_gas] >>
  conj_tac
  >- (qpat_x_assum `!D base explicit. _` irule >>
      `ghost_inv_at (DF H) lo d cenv cx ee G0 tn0 s0` by metis_tac[] >>
      fs[bodyPtrDefsTheory.ghost_inv_at_def]) >>
  conj_tac
  >- (qpat_x_assum `vv_store_bound _ _ _ ee _ _ _` mp_tac >>
      simp[exprSimMemDefsTheory.vv_store_bound_def, contextTheory.base_ptr_def,
           venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
           read_result_def, return_def]) >>
  `ghost_inv_at (DF H) lo d cenv cx ee Gf tnf
      (t with vs_inst_idx := LENGTH sb.cs_current_insts)` by metis_tac[] >>
  conj_tac
  >- (qpat_x_assum `ghost_inv_at (DF H) lo d cenv cx ee Gf tnf _` mp_tac >>
      pure_rewrite_tac[bodyPtrDefsTheory.ghost_inv_at_def] >>
      simp[NoAsms] >> strip_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_x_assum `ptr_vv_ok _ _ _ _ ee _ _ _` mp_tac >>
      simp[bodyPtrDefsTheory.ptr_vv_ok_def, contextTheory.base_ptr_def,
           read_result_def, return_def]) >>
  reverse conj_tac
  >- (conj_tac >- metis_tac[] >>
      simp[ctor_immutable_kept_def] >> rpt strip_tac
      >- (`lo <= w2n (w:bytes32)` by
            (qpat_assum `ghost_inv_at (DF H) lo d cenv cx ee Gf tnf _`
               (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >>
             simp[ptrDisciplineTheory.allocas_from_def] >> strip_tac >>
             first_x_assum drule >> simp[]) >>
          qpat_assum `!a len. _ ==> mem_bytes_at _ _ _ = _` irule >>
          decide_tac) >>
      qpat_assum `!i. i < s0.vs_alloca_next /\ i IN tnf.t_mem ==> _` irule >>
      simp[] >> decide_tac) >>
  strip_tac >>
  simp[loweringPostsTheory.vv_own_def, loweringPostsTheory.vv_widened_local_def,
       allocLimitsTheory.base_from_widened_ifexp_def, vyperTypeSystemTheory.expr_writes_ok_def,
       read_result_def, return_def,
       venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def] >>
  rename1 `eval_operand buf.buf_operand t = SOME alloc_word` >>
  rename1 `lookup_var p t = SOME origin_word` >>
  `origin_word = alloc_word` by fs[venomStateTheory.eval_operand_def] >>
  disj1_tac >>
  qexistsl_tac [`sa.cs_next_id`, `w2n alloc_word`, `type_memory_bytes cenv typ`] >>
  simp[] >> conj_tac
  >- (`val_footprint rt (default_value rt) <= type_memory_size rt` by
        (irule exprSimPropsTheory.val_footprint_le >>
         `ptr_mem_ok cx typ (default_value rt) buf.buf_operand Gf tnf t` by
           (qpat_assum `ptr_vv_ok _ _ _ _ ee _ _ _` mp_tac >>
            simp[NoAsms, bodyPtrDefsTheory.ptr_vv_ok_def,
                 contextTheory.base_ptr_def, read_result_def, return_def]) >>
         qpat_assum `ptr_mem_ok _ _ _ _ _ _ _`
           (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_mem_ok_def]) >>
         disch_then (qspecl_then [`rt`, `alloc_word`] mp_tac) >>
         simp[] >> strip_tac >>
         `val_in_memory rt (default_value rt) (w2n alloc_word) t.vs_memory` by
           simp[bodyPtrDefsTheory.mem_agree_outside_def] >>
         metis_tac[valueEncodingProofsTheory.val_in_memory_default_val_wf]) >>
      decide_tac) >>
  rpt strip_tac >>
  `local_region cenv ee.scopes s0 n lb lsz` by
    (drule_all exprSimCopyTheory.copy_buffer_local_region_frame >>
     disch_then (qspecl_then [`ee.scopes`, `n`, `lb`, `lsz`] mp_tac) >> simp[]) >>
  qpat_assum `!name b len. local_region _ _ s0 _ _ _ ==> _` drule >> simp[]
QED
Finalise empty_expr_full_ok
