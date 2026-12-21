Theory bodyFullTypeBuiltinExtract32
Ancestors
  bodyFullShadowBodyInv
  haltExitProj
  typeBuiltinPrereqs
  bodyFullBuiltinWordPowCompose[qualified,ignore_grammar]
  bodyFullIfExpReach[qualified,ignore_grammar] bodyFullHashKeccakFixed[qualified,ignore_grammar]
  bodyFullPreds bodyFullSimProjection bodyFullOfVV bodyFullExprGeneric bodyFullAllocGeneric
  bodyFullExtract32Prepare bodyFullExtract32Suffix bodyFullExtract32SuffixExit
  bodyFullExtract32JoinFrame bodyPtrTypeBuiltinsSavedOperand wordArgsPtr
  gasShadowCompile gasShadowCompileStmtHelpers exprOperandVar exprLoweringProps stmtSimProps
  gasOutcomeFullCompose exprSimHyps exprSimSource exprSimExtract32Source
  vyperContext vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  bodySimFullMainWidenedFacts[qualified] bodyFullPostsMods[qualified]
  exprSimExtract32ReadyFacts bodyFullBopRestWordSource[qualified]
  bodyFullWordNotSource[qualified] gasOutcomeFullBindMods[qualified]
  bodyTypeBuiltinAbiMods[qualified] bodyFullExprModsProjection[qualified]
  bodyFullValueBindExitPath[qualified] bodyAugGuardedPrefixMods[qualified]
  bodyFullConvertDynamicSource[qualified] bodyCreateOperandReplay[qualified]
  bodyFullTargetDefs[qualified] bodyPtrPrecompileBuiltinsGhost[qualified]
  bodySlicePayloadFrameMods[qualified] logValueFramePtr[qualified]
Libs
  horizonTypeLib

(* The typing contract excludes fixed-byte sources and signed offsets.
   Both simulation proofs use this boundary without narrowing the expression case. *)
Theorem extract32_full_pre_shape:
  expr_body_pre_mods mods cenv cx env (TypeBuiltin ann Extract32 t args) es ==>
  ?src off m k bt.
    args = [src;off] /\
    expr_type src = BaseT (BytesT (Dynamic m)) /\
    expr_type off = BaseT (UintT k) /\
    t = BaseT bt /\ extract32_result_base_ok bt /\ ann = t
Proof
  strip_tac >> drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  simp[vyperTypeSystemTheory.well_typed_expr_def,
       vyperTypeSystemTheory.well_typed_type_builtin_args_def,
       vyperTypeSystemTheory.type_builtin_result_ok_def,
       vyperTypeSystemTheory.is_uint_type_def] >>
  strip_tac >> Cases_on `args` >> gvs[] >>
  rename1 `LENGTH rest = 1` >> Cases_on `rest` >> gvs[] >>
  rename1 `LENGTH tail = 0` >> Cases_on `tail` >> gvs[] >> metis_tac[]
QED

Theorem extract32_vv_full[local]:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env (TypeBuiltin ann Extract32 ret [src;off]) es /\
  body_exprs_full_ok_mods mods exps cx [src;off] ==>
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin ann Extract32 ret [src;off]) es
Proof
  strip_tac >> drule extract32_full_pre_shape >> strip_tac >> gvs[] >>
  simp[bodySimFullTheory.expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule extract32_compile_equations >> strip_tac >> gvs[] >>
  qpat_assum `expr_type src = _`
    (fn th => drule_all (REWRITE_RULE [th] extract32_compile_cuts)) >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env src es` by
    (irule bodyTypeBuiltinAbiModsTheory.type_builtin_body_arg_pre_mods >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (TypeBuiltin _ _ _ _) _` (irule_at Any) >>
     simp[] >> metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_inv]) >>
  `body_expr_full_ok_mods mods exps cx src` by
    fs[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type src) src es` by
    (rewrite_tac[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     drule_all bodyFullExprModsProjectionTheory.body_expr_full_ok_mods_simulations >> simp[]) >>
  `gas_admissible (bind (eval_expr cx src) (read_result cx)) expr_res_ok es` by
    (drule (REWRITE_RULE [ETA_AX] extract32_vv_first_admissible) >> simp[]) >>
  `?shadow_s1. lower_value compile_expr (gas_shadow_env T cenv) (expr_type src)
      (gas_shadow_expr src) shadow_sa = (src_op,shadow_s1) /\
      gas_shadow_state s1 shadow_s1` by
    (`gas_shadow_compiles
        (lower_value compile_expr cenv (expr_type src) src)
        (lower_value compile_expr (gas_shadow_env T cenv) (expr_type src)
          (gas_shadow_expr src))` by irule gas_shadow_stmt_lower_value_env >>
     pop_assum (mp_tac o REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
     disch_then (qspecl_then [`sa`, `shadow_sa`] mp_tac) >> simp[] >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv)
       (BaseT (BytesT (Dynamic m))) (gas_shadow_expr src) shadow_sa` >> simp[]) >>
  `fn_has_code shadow_sa shadow_s1 shadow_func` by
    (qpat_x_assum `compile_expr _ _ (gas_shadow_expr _) _ = _` mp_tac >>
     simp[gasShadowTheory.gas_shadow_expr_def] >>
     strip_tac >> drule extract32_compile_equations >> strip_tac >>
     gvs[] >>
     `expr_type (gas_shadow_expr src) = BaseT (BytesT (Dynamic m))` by simp[] >>
     qpat_assum `expr_type (gas_shadow_expr src) = _`
       (fn th => drule_all (REWRITE_RULE [th]
         (Q.INST [`src` |-> `gas_shadow_expr src`] extract32_compile_cuts))) >> simp[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ src _`
    (mp_tac o REWRITE_RULE [bodySimFullTheory.expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `s1`, `shadow_sa`, `shadow_s1`,
    `src_op`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ srcQ srcR` >>
  rewrite_tac[eval_expr_extract32_vv_bind, ETA_AX] >>
  irule bodyFullValueBindExitPathTheory.gas_outcome_full_mods_bind_value_exit_path >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ srcQ srcR` (irule_at Any) >>
  simp[Abbr `srcR`,
       vyperStorageTraceTheory.storage_trace_frame_bind_all,
       vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_read_result,
       vyperStorageTraceTheory.storage_trace_frame_lifts,
       vyperStorageTraceTheory.storage_trace_frame_return] >>
  conj_tac >- suspend "source_continuation" >>
  conj_tac >- (simp[Abbr `srcQ`] >> metis_tac[]) >>
  suspend "source_exit"
QED

Resume extract32_vv_full[source_exit]:
  qx_genl_tac [`H`,`res`,`ee`,`r`] >> Cases_on `res` >>
  simp[stmtSimPropsTheory.expr_exit_INR_type,
       haltExitProjTheory.halt_exit_INR_type]
QED

Resume extract32_vv_full[source_continuation]:
  qx_genl_tac [`marks`,`v`,`mid`,`G1`,`tn1`,`s`] >> strip_tac >> BETA_TAC >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
  `!fn inst z. frag_reachable ctx func s fn inst z ==> dalloca_fmp_headroom inst z` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK s,G1,tn1)`
       (drule_then assume_tac) >>
     drule bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
     simp[] >> metis_tac[]) >>
  `srcQ (storage_trace_horizon mid.storage_trace) (INL v) mid G1 tn1 s` by
    (first_assum irule >> simp[]) >>
  pop_assum mp_tac >> simp[Abbr `srcQ`, NoAsms] >> strip_tac >>
  RULE_ASSUM_TAC BETA_RULE >>
  `bind (eval_expr cx src) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    (`mid with gas_obs := [] = mid` by
       (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
     qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
       (mp_tac o REWRITE_RULE [listTheory.APPEND_NIL, ETA_AX] o Q.SPEC `[]`) >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `evaluate_type (get_tenv cx) (expr_type src) = SOME (BaseTV (BytesT (Dynamic m)))` by
    (drule bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
     simp[vyperValueTheory.evaluate_type_def]) >>
  `?bs. v = BytesV bs /\ LENGTH bs <= m` by
    (drule_all bodyFullConvertDynamicSourceTheory.convert_operand_mods_read_typed >>
     Cases_on `v` >> simp[vyperTypingTheory.value_has_type_def]) >>
  qpat_x_assum `v = BytesV _` SUBST_ALL_TAC >>
  `sa.cs_next_var <= s1.cs_next_var` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv s1` by metis_tac[local_ptrs_reserved_next_var] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at s1 x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at s1 x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `post_value_type cenv src = expr_type src` by
    simp[loweringPostsTheory.post_value_type_bytestring, compileEnvTheory.is_bytestring_type_def] >>
  `alloca_inv s` by
    (drule exprSimWordArgsTheory.expr_post_state >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >> simp[]) >>
  `expr_store_bound cx (expr_type src) (BytesV bs) src_op s` by
    (qpat_assum `expr_store_bound _ (post_value_type cenv src) _ _ _` mp_tac >>
     qpat_assum `post_value_type cenv src = _` (fn th => pure_rewrite_tac[th]) >>
     simp[]) >>
  drule_all typeBuiltinPrereqsTheory.extract32_source_post_alloca_bound >> strip_tac >>
  `?sv. src_op = Var sv` by
    (qpat_assum `ptr_val_ok _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `post_value_type cenv src = _` (fn th => pure_rewrite_tac[th]) >>
     simp[bodyPtrDefsTheory.ptr_val_ok_def, bodyPtrDefsTheory.ptr_mem_ok_def,
          compileEnvTheory.is_word_type_def, loweringPostsTheory.val_footprint_def] >>
     metis_tac[]) >>
  qpat_x_assum `src_op = Var _` SUBST_ALL_TAC >>
  rename1 `compile_bytestring_src (Var sv) s1 = _` >>
  `not_fresh_at s1 sv` by metis_tac[compile_lower_value_var] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx src es sa s1 s0 mid (BytesV bs) (Var sv) s /\
    expr_store_bound cx (expr_type src) (BytesV bs) (Var sv) s /\
    ptr_val_ok cx (expr_type src) (BytesV bs) (Var sv) G1 tn1 s /\
    ptr_buf_ok cenv src (Var sv) G1 s /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 s /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> ?v. _ /\ expr_post _ _ _ _ _ _ _ _ _ _ ee v _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     qpat_assum `post_value_type cenv src = _` (fn th => pure_rewrite_tac[th]) >>
     simp[compileEnvTheory.is_word_type_def] >> strip_tac >> simp[]) >>
  drule_all (Q.INST
    [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `PG` |-> `PG`]
    extract32_prepare_full) >>
  disch_then (qspecl_then [`shadow_ctx`,`PG`] strip_assume_tac) >>
  irule bodyAugGuardedPrefixModsTheory.augassign_zero_prefix_guarded_mods >>
  simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
       vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_read_result,
       vyperStorageTraceTheory.storage_trace_frame_lifts,
       vyperStorageTraceTheory.storage_trace_frame_return] >>
  qexistsl_tac [`G2`,`u`,`tn2`] >>
  conj_tac >- metis_tac[] >>
  suspend "offset_entry"
QED

Resume extract32_vv_full[offset_entry]:
  `expr_sim_inv_mods mods cenv cx env mid` by
    (`expr_body_pre_mods mods cenv cx env src
        (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by
       simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
     drule_all (REWRITE_RULE [ETA_AX] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env off mid` by
    (irule bodyTypeBuiltinAbiModsTheory.type_builtin_body_arg_pre_mods >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (TypeBuiltin _ _ _ _) _` (irule_at Any) >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx off` by
    (qpat_x_assum `body_exprs_full_ok_mods mods exps cx [src;off]` mp_tac >>
     simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >> strip_tac >>
     `body_exprs_full_ok_mods mods exps cx [off]` suffices_by
        simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
     first_x_assum irule >>
     qpat_assum `bind (eval_expr cx src) _ _ = (INL _,mid)` mp_tac >>
     simp[NoAsms, vyperStateTheory.bind_def, AllCaseEqs()] >> metis_tac[]) >>
  `body_const_cells_agree mods cx env mid` by
    (irule body_const_cells_agree_expr_read >>
     qpat_assum `bind (eval_expr cx src) _ _ = (INL _,mid)` (irule_at Any) >>
     simp[] >> metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_well_typed]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty off mid` by
    (rewrite_tac[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     qpat_assum `expr_body_pre_mods _ _ _ _ off mid`
       (mp_then Any mp_tac bodyFullExprModsProjectionTheory.body_expr_full_ok_mods_simulations) >>
     simp[] >> metis_tac[]) >>
  `gas_admissible (bind (eval_expr cx off) (read_result cx)) expr_res_ok mid` by
    (irule bodyCreateOperandReplayTheory.expr_body_pre_mods_gas_admissible >>
     goal_assum (drule_at Any)) >>
  `?shadow_s2. compile_bytestring_src (Var sv) shadow_s1 = ((len,data),shadow_s2) /\
      gas_shadow_state s2 shadow_s2` by
    (mp_tac (Q.INST [`src_ptr` |-> `Var sv`] gasShadowCompileBuiltinBytesTheory.gas_shadow_compiles_bytestring_src) >>
     simp[gasShadowStateTheory.gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`s1`,`shadow_s1`] mp_tac) >> simp[] >>
     Cases_on `compile_bytestring_src (Var sv) shadow_s1` >> gvs[]) >>
  `?shadow_s3. lower_value compile_expr (gas_shadow_env T cenv) ty
      (gas_shadow_expr off) shadow_s2 = (off_op,shadow_s3) /\
      gas_shadow_state s3 shadow_s3` by
    (`gas_shadow_compiles
        (lower_value compile_expr cenv ty off)
        (lower_value compile_expr (gas_shadow_env T cenv) ty
          (gas_shadow_expr off))` by irule gas_shadow_stmt_lower_value_env >>
     pop_assum (mp_tac o REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >>
     disch_then (qspecl_then [`s2`, `shadow_s2`] mp_tac) >> simp[] >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) ty
       (gas_shadow_expr off) shadow_s2` >> simp[]) >>
  `fn_has_code shadow_s2 shadow_s3 shadow_func` by
    (qpat_x_assum `compile_expr _ _ (gas_shadow_expr _) _ = _` mp_tac >>
     simp[gasShadowTheory.gas_shadow_expr_def] >>
     strip_tac >> drule extract32_compile_equations >> strip_tac >> gvs[] >>
     `expr_type (gas_shadow_expr src) = BaseT (BytesT (Dynamic m))` by simp[] >>
     qpat_assum `expr_type (gas_shadow_expr src) = _`
       (fn th => drule_all (REWRITE_RULE [th]
         (Q.INST [`src` |-> `gas_shadow_expr src`] extract32_compile_cuts))) >> simp[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ off _`
    (mp_tac o REWRITE_RULE [bodySimFullTheory.expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`s2`,`s3`,`shadow_s2`,`shadow_s3`,
    `off_op`,`u`,`G2`,`tn2`] mp_tac) >>
  impl_tac >- suspend "offset_inputs" >>
  strip_tac >> suspend "offset_continuation"
QED

Resume extract32_vv_full[offset_inputs]:
  `sa.cs_next_var <= s2.cs_next_var` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv s2` by metis_tac[local_ptrs_reserved_next_var] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at s2 x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at s2 x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid u /\
     storage_well_formed_on cx mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx mid G2 tn2 u` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ [] _ /\ _`
       (drule_then strip_assume_tac) >> fs[loweringPostsTheory.expr_post_def]) >>
  `return_buf_frame d cenv s2 u` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[] >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ [] _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
     fs[loweringPostsTheory.expr_post_def]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ [] _ /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
  `ghost_sites_placed ctx G2 u` by
    (`cs_extends s1 s2` by fs[ci_mono_def] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s1 s2)` by
       (rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts s1)`, `st` |-> `s1`, `src` |-> `Var sv`]
          ctorCallFreeMemoryTheory.opcode_every_bytestring_src) >>
        simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
     qpat_assum `gas_origin_ptr_path F _ (s,G1,tn1) [] (OK u,G2,tn2)` (fn path =>
       let
         val rule = REWRITE_RULE [GSYM AND_IMP_INTRO]
           bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment
         val tail = PART_MATCH (fst o dest_imp) rule (concl path)
       in
         mp_tac (MP (Q.INST [`sa` |-> `s1`, `sb` |-> `s2`,
           `mods` |-> `mods`, `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path)
       end) >>
     asm_rewrite_tac[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `expr_post _ _ _ _ _ src es sa s2 s0 mid _ _ u`
       (mp_tac o MATCH_MP exprSimWordArgsTheory.expr_post_state) >>
     metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp]) >>
  `!fn inst z. frag_reachable ctx func u fn inst z ==> dalloca_fmp_headroom inst z` by
    (qpat_assum `gas_origin_ptr_path F _ (s,G1,tn1) [] (OK u,G2,tn2)`
       (mp_then Any mp_tac bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
     simp[] >> metis_tac[]) >>
  `~u.vs_halted` by
    (qpat_assum `gas_origin_ptr_path F _ (s,G1,tn1) [] _` mp_tac >>
     metis_tac[fragGasOriginPtrTheory.gas_origin_ptr_path_projections,
                fragGasSeqPtrTheory.gas_path_ptr_ok_not_halted]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume extract32_vv_full[offset_continuation]:
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ offQ offR` >>
  irule bodyFullValueBindExitPathTheory.gas_outcome_full_mods_bind_value_exit_path >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ offQ offR` (irule_at Any) >>
  simp[Abbr `offR`,
       vyperStorageTraceTheory.storage_trace_frame_bind_all,
       vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_read_result,
       vyperStorageTraceTheory.storage_trace_frame_lifts,
       vyperStorageTraceTheory.storage_trace_frame_return] >>
  conj_tac >- suspend "suffix_entry" >>
  conj_tac >- (simp[Abbr `offQ`] >> metis_tac[]) >>
  qx_genl_tac [`H`,`res`,`ee`,`r`] >> Cases_on `res` >>
  simp[stmtSimPropsTheory.expr_exit_INR_type,
       haltExitProjTheory.halt_exit_INR_type]
QED

Resume extract32_vv_full[suffix_entry]:
  qx_genl_tac [`marks'`,`v`,`ee`,`G3`,`tn3`,`t`] >> strip_tac >> BETA_TAC >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `offQ (storage_trace_horizon ee.storage_trace) (INL v) ee G3 tn3 t` by
    (first_assum irule >> simp[]) >>
  pop_assum mp_tac >> simp[Abbr `offQ`, NoAsms] >> strip_tac >>
  RULE_ASSUM_TAC BETA_RULE >>
  `bind (eval_expr cx off) (read_result cx)
     (mid with gas_obs := gas_explicit marks' u.vs_gas_readings) = (INL v,ee)` by
    (`ee with gas_obs := [] = ee` by
       (qpat_assum `ee.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
     qpat_assum `!tail. bind (eval_expr cx off) _ _ = _`
       (mp_tac o REWRITE_RULE [listTheory.APPEND_NIL, ETA_AX] o Q.SPEC `[]`) >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `evaluate_type (get_tenv cx) (expr_type off) = SOME (BaseTV (UintT k))` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ off mid`
       (mp_tac o MATCH_MP bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates) >>
     simp[vyperValueTheory.evaluate_type_def, AllCaseEqs()]) >>
  `value_has_type (BaseTV (UintT k)) v` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ off mid`
       (mp_then Any irule bodyFullConvertDynamicSourceTheory.convert_operand_mods_read_typed) >>
     qpat_assum `bind (eval_expr cx off) _ _ = (INL v,ee)` (irule_at Any) >>
     simp[]) >>
  `k <= 256` by
    (qpat_x_assum `evaluate_type _ (expr_type off) = SOME _` mp_tac >>
     simp[vyperValueTheory.evaluate_type_def, AllCaseEqs()]) >>
  `?i. v = IntV i /\ 0 <= i /\ Num i < dimword (:256)` by
    (qpat_x_assum `value_has_type (BaseTV (UintT k)) v` mp_tac >>
     Cases_on `v` >> simp[NoAsms, vyperTypingTheory.value_has_type_def] >>
     strip_tac >>
     irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists `2 ** k` >>
     simp[wordsTheory.dimword_def]) >>
  qpat_x_assum `v = IntV _` SUBST_ALL_TAC >>
  rename1 `bind (eval_expr cx off) _ _ = (INL (IntV i),ee)` >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       valid_horizon cx st0 H mid.storage_trace` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H
       (mid with gas_obs := gas_explicit marks' u.vs_gas_readings).storage_trace` suffices_by simp[] >>
     irule (INST_TYPE [alpha |-> ``:value``] vyperStorageFootprintTheory.valid_horizon_frame) >>
     qexistsl_tac [`bind (eval_expr cx off) (read_result cx)`,`INL (IntV i)`,`ee`] >>
     simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `expr_post (storage_trace_horizon ee.storage_trace) ctx func cenv cx
     src es sa s2 s0 mid (BytesV bs) (Var sv) u` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> valid_horizon _ _ H mid.storage_trace`
       (drule_then assume_tac) >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ [] _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  qpat_assum `expr_post (storage_trace_horizon ee.storage_trace) _ _ _ _ off _ _ _ _ _ _ _ _`
    (mk_asm "offset_post") >>
  suspend "suffix_memory"
QED

Resume extract32_vv_full[suffix_memory]:
  `log_arg_clear cenv cx (expr_type src) (BytesV bs)` by
    (simp[] >> irule bodySlicePayloadFrameModsTheory.slice_log_arg_clear_base_mods >>
     goal_assum (drule_at Any)) >>
  `~is_word_type (expr_type src) /\ is_word_type (expr_type off)` by
    simp[compileEnvTheory.is_word_type_def] >>
  `expr_val_rel cx (expr_type src) (BytesV bs) (Var sv) u /\
   expr_val_at cenv cx (expr_type src) sa s2 mid (BytesV bs) (Var sv) u` by
    (qpat_assum `expr_post _ _ _ _ _ src es sa s2 s0 mid _ _ u`
       (mp_tac o REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
     qpat_assum `post_value_type cenv src = _` (fn th => pure_rewrite_tac[th]) >>
     simp[] >> strip_tac >> simp[]) >>
  `wb_frame cenv mid ee s2 u t` by
    (asm "offset_post" (mp_tac o MATCH_MP exprSimWordArgsTheory.expr_post_frame) >> simp[]) >>
  `ghost_kept cenv mid s2 G2 tn2 u G3 tn3` by
    (qpat_assum `ghost_kept_at lo cenv mid s2 _ _ _ _ _`
       (fn th => POP_ASSUM_LIST (K (mp_tac th))) >>
     simp[bodyPtrDefsTheory.ghost_kept_def, bodyPtrDefsTheory.ghost_kept_at_def] >>
     metis_tac[]) >>
  `ptr_val_ok cx (expr_type src) (BytesV bs) (Var sv) G2 tn2 u` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ [] _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `expr_val_rel cx (expr_type src) (BytesV bs) (Var sv) t` by
    (irule stmtSimLogArgsTheory.log_argument_value_kept >>
     qpat_assum `wb_frame cenv mid ee s2 u t` (irule_at Any) >>
     qpat_assum `expr_val_at cenv cx (expr_type src) sa s2 mid _ _ u` (irule_at Any) >> simp[]) >>
  `ptr_mem_ok cx (expr_type src) (BytesV bs) (Var sv) G3 tn3 t` by
    (`ptr_val_ok cx (expr_type src) (BytesV bs) (Var sv) G3 tn3 t` by
       (irule logValueFramePtrTheory.log_argument_ptr_val_kept >>
        qpat_assum `ghost_kept cenv mid s2 G2 tn2 u G3 tn3` (irule_at Any) >>
        qpat_assum `wb_frame cenv mid ee s2 u t` (irule_at Any) >>
        qpat_assum `expr_val_at cenv cx (expr_type src) sa s2 mid _ _ u` (irule_at Any) >> simp[]) >>
     pop_assum (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def]) >> simp[]) >>
  suspend "suffix_reads"
QED

Resume extract32_vv_full[suffix_reads]:
  qpat_x_assum `len = Var len'` SUBST_ALL_TAC >>
  qpat_x_assum `data = Var data'` SUBST_ALL_TAC >>
  `p + 32 + LENGTH bs < dimword (:256)` by
    (qpat_assum `expr_post _ _ _ _ _ src es sa s2 s0 mid _ _ u`
       (mp_then Any mp_tac exprSimExtract32PostTheory.extract32_source_post_view) >>
     simp[] >> strip_tac >>
     rename1 `p = q MOD dimword (:256)` >>
     `q < dimword (:256)` by decide_tac >>
     `p = q` by simp[arithmeticTheory.LESS_MOD] >> decide_tac) >>
  `!x w. not_fresh_at s2 x /\ eval_operand (Var x) u = SOME w ==>
         eval_operand (Var x) t = SOME w` by
    (rpt strip_tac >>
     asm "offset_post" (mp_then Any mp_tac exprSimExtract32PostTheory.extract32_post_operand_kept) >>
     disch_then (qspecl_then [`Var x`,`w`] mp_tac) >> simp[]) >>
  `eval_operand (Var sv) t = SOME (n2w p) /\
   eval_operand (Var len') t = SOME (n2w (LENGTH bs)) /\
   eval_operand (Var data') t = SOME (n2w (p+32))` by simp[] >>
  `val_in_memory (BaseTV (BytesT (Dynamic m))) (BytesV bs) p t.vs_memory` by
    (drule_all exprSimHashBoundaryTheory.expr_val_rel_memory >>
     `p < dimword (:256)` by decide_tac >>
     simp[wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  `op_prov G3 (Var len') = NONE /\ op_taint tn3 (Var len') = {}` by
    (qpat_assum `ghost_kept_at lo cenv mid s2 _ _ _ _ _`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
     disch_then (qspec_then `len'` mp_tac) >>
     qpat_x_assum `op_prov G2 (Var len') = NONE` mp_tac >>
     simp[ptrDisciplineTheory.op_prov_def]) >>
  `!span. 0 < LENGTH bs /\ span <= LENGTH bs ==> ptr_covers G3 tn3 data' t span` by
    (rpt strip_tac >> irule bodyPtrPrecompileBuiltinsGhostTheory.ghost_kept_ptr_covers >>
     qpat_assum `ghost_kept cenv mid s2 G2 tn2 u G3 tn3` (irule_at Any) >>
     qpat_assum `eval_operand (Var data') u = _` (irule_at Any) >> simp[]) >>
  `post_value_type cenv off = expr_type off` by
    simp[loweringPostsTheory.post_value_type_word] >>
  `expr_val_rel cx (expr_type off) (IntV i) off_op t` by
    (asm "offset_post" (mp_tac o REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
     qpat_assum `post_value_type cenv off = _` (fn th => pure_rewrite_tac[th]) >>
     simp[] >> strip_tac >> simp[]) >>
  `eval_operand off_op t = SOME (n2w (Num i))` by
    (`~(i < 0)` by intLib.ARITH_TAC >>
     drule_all exprBopSimPropsTheory.expr_val_rel_typed >>
     simp[valueEncodingTheory.typed_val_to_w256_def, valueEncodingTheory.val_to_w256_def,
          integer_wordTheory.i2w_def, integerTheory.INT_NOT_LT]) >>
  `op_prov G3 off_op = NONE /\ op_taint tn3 off_op = {}` by
    (qpat_assum `ptr_val_ok cx (post_value_type cenv off) _ _ G3 tn3 t` mp_tac >>
     qpat_assum `post_value_type cenv off = _` (fn th => pure_rewrite_tac[th]) >>
     simp[bodyPtrDefsTheory.ptr_val_ok_def, compileEnvTheory.is_word_type_def]) >>
  suspend "suffix_apply"
QED

Resume extract32_vv_full[suffix_apply]:
  `cs_extends s2 s3 /\ s2.cs_next_var <= s3.cs_next_var /\
   s2.cs_next_id <= s3.cs_next_id /\
   (!z. off_op = Var z ==> not_fresh_at s3 z) /\ (!l. off_op <> Label l)` by
    (irule bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape >>
     qpat_assum `lower_value _ _ _ off s2 = _` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ off mid` (irule_at Any) >> simp[]) >>
  `evaluate_type (get_tenv cx) (BaseT bt) = SOME (BaseTV bt)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (TypeBuiltin _ _ _ _) es`
       (mp_tac o MATCH_MP bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates) >>
     simp[vyperASTTheory.expr_type_def, optionTheory.IS_SOME_EXISTS] >>
     strip_tac >> drule valueLoadPropsTheory.evaluate_type_base_identity >> simp[]) >>
  `(case bt of UintT k => k <= 256 | IntT k => 0 < k /\ k <= 256 |
      BytesT (Fixed k) => k <= 32 | _ => T)` by
    (qpat_x_assum `evaluate_type (get_tenv cx) (BaseT bt) = SOME (BaseTV bt)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `bt` >>
     simp[vyperValueTheory.evaluate_type_def] >> rpt CASE_TAC >> gvs[] >> decide_tac) >>
  `is_word_type (BaseT bt)` by metis_tac[extract32_ready_result_word] >>
  qpat_assum `expr_type src = _` (fn th => once_rewrite_tac[GSYM th]) >>
  qpat_assum `expr_type off = _` (fn th => once_rewrite_tac[GSYM th]) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  irule_at Any (REWRITE_RULE [GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def]
    (Q.INST [`mods` |-> `[(NONE,cx_tops cx)]`]
      bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules)) >>
  irule_at Any extract32_lift_sum_value_exit_full >>
  irule_at Any (Q.INST [`srcop` |-> `Var sv`] extract32_suffix_full) >>
  qpat_assum `compile_clamp_basetype _ _ _ = _` (irule_at Any) >>
  qpat_assum `compile_extract32_load _ _ _ _ = _` (irule_at Any) >>
  asm_simp_tac bool_ss [] >> simp[NoAsms] >>
  qexistsl_tac [`tn0`, `sv`, `sa`, `s0`, `p`, `es`, `d`, `cenv`, `G0`] >>
  simp[] >>
  suspend "suffix_conditions"
QED

Resume extract32_vv_full[suffix_conditions]:
  `ci_mono sa s2` by
    (irule ci_mono_trans >> qexists_tac `s1` >> simp[]) >>
  `sa.cs_next_var <= s2.cs_next_var /\ sa.cs_next_id <= s2.cs_next_id` by
    (qpat_x_assum `ci_mono sa s2` mp_tac >> simp[ci_mono_def]) >>
  `sa.cs_next_var <= s3.cs_next_var` by decide_tac >>
  `local_ptrs_reserved cenv s3` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  simp[] >>
  conj_tac >- (rpt strip_tac >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  conj_tac >-
    (qpat_x_assum `ptr_mem_ok cx (expr_type src) _ _ G3 tn3 t` mp_tac >> simp[]) >>
  conj_tac >-
    (qpat_x_assum `ghost_inv_at (DF (storage_trace_horizon ee.storage_trace)) _ _ _ _ ee _ _ t`
       (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_inv_at_def]) >> simp[]) >>
  conj_tac >- metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  conj_tac >- metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  conj_tac >-
    (asm "offset_post" (mp_tac o MATCH_MP exprSimWordArgsTheory.expr_post_state) >>
     disch_then (mp_tac o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) >> simp[]) >>
  reverse conj_tac >-
    (simp[vyperASTTheory.expr_type_def,contextTheory.vv_location_def] >> rpt strip_tac >>
     qexists_tac `tv` >> simp[] >>
     conj_tac
     >- (qpat_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [loweringPostsTheory.vv_post_def]) >>
         qpat_assum `stmt_state_rel H ctx func cenv cx ee' t'`
           (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
     `ctor_immutable_kept lo (expr_accesses cenv.ce_modules src) cenv cx s0 tn0 u tn2` by
       (qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules src) cenv cx s0 tn0 s tn1` mp_tac >>
        simp_tac bool_ss [bodyPtrDefsTheory.ctor_immutable_kept_def] >>
        qpat_assum `u.vs_memory = s.vs_memory` (rewrite_tac o single) >>
        qpat_assum `tn2.t_mem = tn1.t_mem` (rewrite_tac o single) >> simp[]) >>
     irule bodyPtrDefsTheory.ctor_immutable_kept_accesses_mono >>
     qexists_tac `expr_accesses cenv.ce_modules src ++ expr_accesses cenv.ce_modules off` >>
     reverse conj_tac
     >- (qpat_assum `ctor_immutable_kept lo [] cenv cx t tn3 t' tn'` (fn suffix =>
           qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules src) cenv cx s0 tn0 u tn2` (fn head =>
             qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules off) cenv cx u tn2 t tn3` (fn offset =>
               ACCEPT_TAC (REWRITE_RULE [listTheory.APPEND_NIL] (MATCH_MP bodyPtrDefsTheory.ctor_immutable_kept_append
                 (CONJ (MATCH_MP bodyPtrDefsTheory.ctor_immutable_kept_append (CONJ head offset)) suffix))))))) >>
     simp[NoAsms, vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperTypeCallGraphTheory.int_calls_expr_def,
          listTheory.MEM_nub, listTheory.MEM_FLAT, listTheory.MEM_MAP, listTheory.MAP_APPEND, listTheory.FLAT_APPEND] >>
     metis_tac[]) >>
  suspend "suffix_join"
QED

Resume extract32_vv_full[suffix_join]:
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> ?v. _ /\ expr_post _ _ _ _ _ off _ _ _ _ _ _ _ _ /\ _`
    (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> valid_horizon _ _ H mid.storage_trace`
    (drule_then assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ [] _ /\ _`
    (drule_then strip_assume_tac) >>
  conj_tac >-
    (qpat_assum `expr_post H _ _ _ _ off _ _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP exprSimWordArgsTheory.expr_post_state) >> simp[]) >>
  conj_tac >-
    (qpat_assum `expr_post H _ _ _ _ off _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [loweringPostsTheory.expr_post_def]) >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx src) _ _ = (INL _,mid)`
       (mp_tac o MATCH_MP (REWRITE_RULE [ETA_AX]
         exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom)) >> simp[]) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (`valid_horizon cx st0 H
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings).storage_trace` suffices_by simp[] >>
     irule (INST_TYPE [alpha |-> ``:value``] vyperStorageFootprintTheory.valid_horizon_frame) >>
     qexistsl_tac [`bind (eval_expr cx src) (read_result cx)`,`INL (BytesV bs)`,`mid`] >>
     simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv es ee sa s0 t` by
    (irule (INST_TYPE [alpha |-> ``:256``] extract32_join_wb_frame) >>
     qpat_assum `expr_post H _ _ _ _ src _ _ _ _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_post H _ _ _ _ off _ _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  simp[] >>
  conj_tac >-
    (strip_tac >> irule (SIMP_RULE (srw_ss()) [loweringPostsTheory.expr_has_effect_thm]
       (INST_TYPE [alpha |-> ``:256``] extract32_join_pure_frame)) >>
     qpat_assum `expr_post H _ _ _ _ src _ _ _ _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_post H _ _ _ _ off _ _ _ _ _ _ _ _` (irule_at Any) >> simp[]) >>
  irule (horizonTypeLib.at_horizon_named "H" wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
  qpat_assum `stmt_state_rel H _ _ _ _ es s0` (irule_at Any) >>
  qpat_assum `ghost_kept_at lo cenv mid s2 G2 tn2 u G3 tn3` (irule_at Any) >>
  qpat_assum `expr_post H _ _ _ _ src _ _ _ _ _ _ _ _`
    (irule_at Any o MATCH_MP exprSimWordArgsTheory.expr_post_frame) >> simp[]
QED

Finalise extract32_vv_full[local]

Theorem extract32_expr_full_ok:
  !cx v11 typ es.
    (!s'' x t.
       type_check (type_builtin_args_length_ok Extract32 (LENGTH es))
         "TypeBuiltin args" s'' = (INL x,t) ==>
       body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (TypeBuiltin v11 Extract32 typ es)
Proof
  rpt gen_tac >> strip_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  qx_genl_tac [`DF`,`lo`,`d`,`PG`,`src_id`,`tops`,`ctx`,`shadow_ctx`,
    `func`,`shadow_func`,`cenv`,`env`,`ty`,`st`] >> strip_tac >>
  drule extract32_full_pre_shape >> strip_tac >> gvs[] >>
  `body_exprs_full_ok_mods mods exps cx [src;off]` by
    (first_x_assum irule >>
     simp[vyperStateTheory.type_check_def,
          vyperContextTheory.type_builtin_args_length_ok_def,
          vyperStateTheory.assert_def, vyperStateTheory.return_def]) >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by
    fs[bodyInvSplitTheory.module_body_inv_def] >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx ty (TypeBuiltin (BaseT bt) Extract32 (BaseT bt) [src;off]) st` by
    (irule extract32_vv_full >> rpt (first_assum (irule_at Any))) >>
  reverse conj_tac
  >- (drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >> simp[]) >>
  simp[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  qabbrev_tac `e = TypeBuiltin (BaseT bt) Extract32 (BaseT bt) [src;off]` >>
  `expr_type e = BaseT bt` by simp[Abbr `e`, vyperASTTheory.expr_type_def] >>
  `evaluate_type (get_tenv cx) (BaseT bt) = SOME (BaseTV bt)` by
    (drule bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
     Cases_on `bt` >> simp[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
     Cases_on `b` >> simp[vyperValueTheory.evaluate_type_def, AllCaseEqs()]) >>
  `is_word_type (BaseT bt)` by metis_tac[extract32_ready_result_word] >>
  `is_word_type (expr_type e)` by simp[] >>
  `post_value_type cenv e = BaseT bt` by simp[loweringPostsTheory.post_value_type_word] >>
  `!gs tv ee v. eval_expr cx e (st with gas_obs := gs) = (INL tv,ee) /\
      read_result cx tv ee = (INL v,ee) ==> value_has_type (BaseTV bt) v` by
    (rpt strip_tac >>
     `bind (eval_expr cx e) (read_result cx) (st with gas_obs := gs) = (INL v,ee)` by
       simp[vyperStateTheory.bind_def] >>
     drule_all bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value >> simp[]) >>
  rewrite_tac[bodySimFullTheory.expr_sim_full_def] >> rpt strip_tac >>
  qpat_assum `expr_vv_sim_full F _ _ _ _ _ _`
    (mp_then (Pat `expr_vv_sim_full _ _ _ _ _ _ _`) mp_tac
      (Q.INST [`rty` |-> `BaseTV bt`] (SPEC_ALL expr_sim_full_of_vv_with_unwrap_owner))) >>
  disch_then (qspecl_then
    [`bt`,`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED
