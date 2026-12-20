(* Uint2Str's actual suffix and ghost updates do not depend on the horizon.
   The constructor fixed region still needs the ghost_inv_at clauses;
   the old lo=0 pointer result does not certify this successful joint prefix. *)
Theory bodyFullBuiltinUint2Str
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodyFullSimProjection bodySimFull bodyFullOfVV bodyFullAllocaFresh
  bodyFullGhostFrame bodyFullUnwrapRun bodyFullShared bodyMemoryDefs
  bodyFullBuiltinUint2StrSuffix bodyFullBuiltinUint2StrRun
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  exprSimUint2Str bodyMemBiUint2StrBlocks bodyPtrBytestringBuiltinsUintArithmetic
  gasOutcomeFullCompose gasOutcomeFull fragGasOriginPtrLoop fragGasSeqPtr
  bodyPtrDefs exprSimHypsDefs exprSimSource exprLoweringProps exprLowering
  gasExemptCert gasShadowCompileStmtHelpers gasShadowState gasShadow
  vyperStorageTrace vyperStorageFootprint vyperEvalExprPreservesScopesDom
  exprSimHash exprSimWordArgs exprSimProps exprSimHyps loweringPosts
  loweringStateRelDefs ptrDiscipline compileEnv fragExec
  vyperInterpreter vyperState vyperValue vyperContext vyperAST list words
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  allocLimits valueEncoding gasOutcomeFullBindMods vyperTyping arithmetic
  bodyFullWordNotSource exprBodyPreProps bodySimStmtFacts bodyFullBopOperandEntry
  bodyGhostSiteFragment compilerInstructionSuffix ctorCallFreeRules ctorCallFreeMemory loweringShapeDefs
Libs
  horizonTypeLib

val _ = Parse.hide "body";

Theorem uint2str_builtin_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty ann n args es.
    (builtin_args_length_ok (Uint2Str n) (LENGTH args) ==>
     body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin ann (Uint2Str n) args) es ==>
    expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin ann (Uint2Str n) args) es /\
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin ann (Uint2Str n) args) es
Proof
  rpt gen_tac >> strip_tac >>
  `well_typed_expr env (Builtin ann (Uint2Str n) args)` by
    metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed] >>
  drule uint2str_expr_types >> strip_tac >> gvs[] >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin (BaseT (StringT n)) (Uint2Str n) [e]) es` suffices_by
    (strip_tac >> simp[] >> irule expr_sim_full_of_vv >>
     `32 + 32 * word_size n < 2 ** 64` by
       fs[expr_body_pre_mods_def, alloc_limits_expr_def, type_alloc_ok_def,
          expr_type_def, is_word_type_def, type_memory_bytes_def,
          vfmConstantsTheory.word_size_def] >>
     `!tenv. evaluate_type tenv (BaseT (StringT n)) = SOME (BaseTV (StringT n))` by
       (simp[evaluate_type_def, type_slot_size_def, dimword_def,
             vfmConstantsTheory.word_size_def] >>
        fs[vfmConstantsTheory.word_size_def] >> Omega.OMEGA_TAC) >>
     fs[expr_type_def, type_memory_bytes_def, is_word_type_def,
        valueEncodingTheory.type_memory_size_def, vfmConstantsTheory.word_size_def] >>
     rpt gen_tac >> strip_tac >>
     `expr_body_pre_mods mods cenv cx env (Builtin (BaseT (StringT n))
        (Uint2Str n) [e]) (es with gas_obs := gs)` by
       fs[expr_body_pre_mods_def] >>
     `bind (eval_expr cx (Builtin (BaseT (StringT n)) (Uint2Str n) [e]))
        (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
       simp[bind_def] >>
     drule_all (CONV_RULE (DEPTH_CONV ETA_CONV) bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
     simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def, expr_type_def]) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
     conj_tac >- metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_inv] >>
     qexistsl_tac [`BaseT (StringT n)`, `[e]`, `Uint2Str n`, `es`] >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    (qpat_x_assum `builtin_args_length_ok _ _ ==> _` mp_tac >>
     simp[builtin_args_length_ok_def, bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e es` by
    (simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     qpat_x_assum `body_expr_full_ok_mods _ _ _ e` mp_tac >>
     simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
     strip_tac >> metis_tac[]) >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_word >> simp[is_word_type_def]) >>
  rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule uint2str_compile_cut >>
  disch_then (qx_choose_then `op` (qx_choose_then `sm` strip_assume_tac)) >>
  `?sx ss.
     lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e)
       shadow_sa = (sx,ss) /\
     as_ptr_val (BaseT (StringT n)) LocMemory
       (compile_uint2str sx n (type_memory_bytes cenv (BaseT (StringT n))) ss) =
         (vv,shadow_sb)` by
    (qpat_x_assum `compile_expr _ _ (gas_shadow_expr (Builtin _ _ _)) _ = _` mp_tac >>
     simp[gas_shadow_expr_def, gas_shadow_builtin_def] >>
     disch_then (mp_tac o MATCH_MP uint2str_compile_cut) >> simp[]) >>
  `sx = op /\ gas_shadow_state sm ss` by
    (qpat_x_assum `gas_shadow_state sb shadow_sb` kall_tac >>
     drule (REWRITE_RULE[gas_shadow_compiles_def] gas_shadow_stmt_lower_value_env) >>
     disch_then (qspecl_then [`ty`, `T`, `e`, `cenv`] mp_tac) >> simp[]) >>
  qpat_x_assum `sx = op` SUBST_ALL_TAC >>
  `cs_extends sm sb /\ cs_extends ss shadow_sb` by
    (mp_tac (Q.INST [`x` |-> `op`, `ann` |-> `BaseT (StringT n)`,
      `N` |-> `type_memory_bytes cenv (BaseT (StringT n))`] uint2str_code_appends) >>
     simp[cs_appends_def] >> metis_tac[]) >>
  `cs_extends sa sm /\ cs_extends shadow_sa ss` by
    metis_tac[cj 2 compile_expr_grows] >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by
    metis_tac[cj 2 compile_expr_grows] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa ss shadow_func` by metis_tac[fn_has_code_split] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible] >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e es`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `ss`, `op`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  suspend "compose"
QED

Resume uint2str_builtin_sim_full[compose]:
  `eval_expr cx (Builtin (BaseT (StringT n)) (Uint2Str n) [e]) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v mid. ((case builtin_result cx mid.accounts (BaseT (StringT n))
        (Uint2Str n) [expr_type e] [v] of
          INL r => INL (Value r) | INR ex => INR ex),mid))` by
    (irule eval_expr_unary_builtin_action >>
     simp[precompile_builtin_def, builtin_args_length_ok_def,
       is_self_codesize_def]) >>
  pop_assum SUBST1_TAC >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all >> rpt conj_tac
  >- simp[storage_trace_frame_def]
  >~ [`storage_trace_frame (bind _ _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`, `t`, `v`] >> gvs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee G' tn' t. childQ H res ee G' tn' t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      conj_tac >- simp[] >> simp[Abbr `childR`] >> rpt strip_tac >>
      Cases_on `res` >>
      gvs[exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def,
          stmtSimPropsTheory.expr_exit_INR_type]) >>
  qx_genl_tac [`marks`, `res`, `mid`, `G1`, `tn1`, `t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    gvs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> childQ H res mid G1 tn1 t /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [Abbr `childQ`] >> strip_tac >>
  disj1_tac >> goal_assum (drule_at Any) >> simp[] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx e es sa sm s0 mid v op t /\
    alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (post_value_type cenv e) v op G1 tn1 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> childQ H res mid G1 tn1 t /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> BETA_TAC >> strip_tac >> gvs[]) >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  suspend "suffix"
QED

Resume uint2str_builtin_sim_full[suffix]:
  `bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    (qpat_assum `!tail. bind (eval_expr cx e) _ _ = _` (qspec_then `[]` mp_tac) >>
     qpat_assum `res = INL v` mp_tac >>
     qpat_assum `mid with gas_obs := [] = mid` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[] >> metis_tac[]) >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  `?X. v = IntV (&X) /\ X < dimword(:256) /\ LENGTH (num_to_dec_string X) <= n` by
    (drule_all bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value >>
     simp[is_word_type_def, evaluate_type_def] >>
     Cases_on `v` >> simp[value_has_type_def] >> strip_tac >>
     qexists_tac `Num i` >> simp[] >> conj_tac
     >- (rewrite_tac[dimword_def] >>
         irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** k` >>
         simp[EXP_BASE_LE_MONO]) >>
     metis_tac[vyperTypeBuiltinsTheory.uint2str_width_bound,
               arithmeticTheory.LESS_EQ_TRANS]) >>
  qpat_x_assum `v = IntV _` SUBST_ALL_TAC >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  `?observations. mid.storage_trace = es.storage_trace ++ observations` by
    (drule_all storage_trace_frame_prefix >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >> pop_assum mp_tac >>
     qpat_assum `mid.storage_trace = es.storage_trace ++ observations` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rw[] >> metis_tac[valid_horizon_append]) >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `(!r len. cenv.ce_return_buf = SOME (PtrVar (Var r) len) ==> not_fresh_at sm r) /\
   (!r len. cenv.ce_return_pc = SOME (PtrVar (Var r) len) ==> not_fresh_at sm r)` by
    (conj_tac >> rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `op_prov G1 op = NONE /\ op_taint tn1 op = {}` by fs[ptr_val_ok_def, is_word_type_def] >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx)
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = _`
       (mp_then Any mp_tac (CONV_RULE (DEPTH_CONV ETA_CONV)
         forced_eval_expr_preserves_scopes_dom)) >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `func`, `ee` |-> `mid`, `s` |-> `t`, `G` |-> `G1`, `tn` |-> `tn1`,
    `H0` |-> `storage_trace_horizon mid.storage_trace`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    (SPEC_ALL (at_horizon_named "H0"
      (at_horizon_named "H" uint2str_suffix_joint_full)))) >>
  impl_tac >- suspend "suffix_entry" >>
  disch_then (qx_choose_then `u` (qx_choose_then `HG` (qx_choose_then `tm` strip_assume_tac))) >>
  `ghost_sites_placed ctx HG u` by
    (`alloca_inv t` by
       (qpat_assum `expr_post _ _ _ _ _ e _ _ _ _ _ _ _ t`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o
           MATCH_MP exprSimWordArgsTheory.expr_post_state)) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
       (rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
        qpat_assum `as_ptr_val _ _ (compile_uint2str _ _ _ sm) = (vv,sb)` mp_tac >>
        Cases_on `compile_uint2str op n (type_memory_bytes cenv (BaseT (StringT n))) sm` >>
        simp[NoAsms, exprBopLoweringTheory.as_ptr_val_pair] >> strip_tac >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts sm)`, `st` |-> `sm`, `v` |-> `op`,
          `nd` |-> `n`, `sz` |-> `type_memory_bytes cenv (BaseT (StringT n))`]
          opcode_every_uint2str) >>
        gvs[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ (t,G1,tn1) [] (OK u,HG,tm) /\ _`
       (drule_then (fn post =>
         let
           val path = CONJUNCT1 post
           val rule = REWRITE_RULE [GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment
           val tail = PART_MATCH (fst o dest_imp) rule (concl path)
         in
           mp_tac (MP (Q.INST [`sa` |-> `sm`, `sb` |-> `sb`,
             `mods` |-> `mods`, `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path)
         end)) >>
     asm_rewrite_tac[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
        gas_origin_ptr_path F _ (t,G1,tn1) [] (OK u,HG,tm) /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     simp[] >> strip_tac >>
     `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx mid u` by
       fs[vv_post_def] >>
     metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp]) >>
  `ctor_immutable_kept lo
       (expr_accesses cenv.ce_modules (Builtin (BaseT (StringT n)) (Uint2Str n) [e]))
       cenv cx s0 tn0 u tm` by
    (`expr_accesses cenv.ce_modules (Builtin (BaseT (StringT n)) (Uint2Str n) [e]) =
        expr_accesses cenv.ce_modules e` by
       simp[vyperSubscriptOverlapTheory.expr_accesses_def,
         vyperSubscriptOverlapTheory.accesses_expr_def,
         vyperSubscriptOverlapTheory.risky_builtin_def,
         vyperSubscriptOverlapTheory.reached_functions_def,
         vyperTypeCallGraphTheory.int_calls_expr_def] >>
     simp[] >>
     irule (SRULE [APPEND_NIL] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
     qexistsl_tac [`t`, `tn1`] >> simp[]) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`HG`, `mid`, `INL (Value (StringV (num_to_dec_string X)))`, `u`, `tm`] >>
  simp[uint2str_source_result] >>
  rpt strip_tac >> simp[expr_type_def, lowered_value_type_def, post_value_type_def] >>
  Cases_on `vv` >>
  gvs[contextTheory.vv_location_def, contextTheory.vv_operand_def,
      expr_type_def, is_bytestring_type_def] >>
  rpt conj_tac >> simp[] >> decide_tac
QED

Resume uint2str_builtin_sim_full[suffix_entry]:
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx es s0` by
    metis_tac[] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    expr_post H ctx func cenv cx e es sa sm s0 mid (IntV (&X)) op t /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by metis_tac[] >>
  `!aid b len. FLOOKUP s0.vs_allocas aid = SOME (b,len) /\
      aid < sa.cs_next_id ==> b+len <= t.vs_alloca_next` by
    (drule stateRelProjTheory.stmt_state_rel_local_ptrs_alloca >>
     simp[venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
     rpt strip_tac >> first_x_assum drule >> decide_tac) >>
  `!name b len. local_region cenv es.scopes s0 name b len ==> b+len <= t.vs_alloca_next` by
    (rpt strip_tac >>
     drule_all (at_horizon_named "H" body_local_region_frontier) >> decide_tac) >>
  simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise uint2str_builtin_sim_full
