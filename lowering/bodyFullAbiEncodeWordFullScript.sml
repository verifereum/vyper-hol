Theory bodyFullAbiEncodeWordFull
Ancestors
  bodySimFull bodyFullAbiEncodeAllocOrigin
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  bodyFullAbiEncodeStore bodyFullAbiEncodeUniformTranslation
  bodyFullAbiEncodeWordPack bodyGhostSiteFragment ctorCallFreeABI[qualified]
  exprSimAbiEncodeBytesOwnership exprSimAbiEncodeCapacity bodyFullAbiEncodeResultResources
  bodyFullAbiEncodeSetupTail bodyFullAbiEncodeFinish gasShadowCompile
  exprSimSource exprSimHyps gasExemptCert valueEncodingDefs vyperTypeABI freshWrites gasShadowCompileStmtHelpers
  exprSimAbiEncodeNonwordCase exprSimAbiEncodeRuntimeInputs exprSimAbiEncodePrefixWindow
  vyperTypeArgFits entryDecodeProps exprOperandVar exprReasonOperand exprSimWordArgs bodyPtrDefs
  gasOutcomeFullCompose gasShadowCompilePure gasShadowState exprLowering compileEnv vyperContext vyperState
  exprLoweringProps exprBopSimProps exprBopLowering abiBuiltinAllocation abiBuiltinEncodeWord
  emitHelper vyperAST list loweringPosts abiBuiltinEncodeSource exprSimProps fragExec
  bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  bodyTypeBuiltinAbiMods exprBodyPreProps bodyCopyReadPhysicalTypeMods
  bodyFullBopOperandEntry bodyFullWordNotSource abiEncodeEndpointMetadata
  haltExitProj gasOutcomeFullBindMods[qualified] gasExemptCertMods[qualified]
  abiEncoderWindowJoint[qualified] ghostObservationPtr[qualified]
  externalReturnEncoderSites[qualified] arithmetic[qualified] finite_map[qualified]
  pred_set[qualified] words[qualified]

Theorem abi_encode_word_vv_full_from_packaging:
  (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode F mid) ty [e]) es /\
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    ce cx (expr_type e) e es /\ is_word_type (expr_type e)
  ==> expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    ce cx cty (TypeBuiltin ann (AbiEncode F mid) ty [e]) es
Proof
  strip_tac >> rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  `expr_body_pre_mods mods ce cx env e es` by
    (irule type_builtin_body_arg_pre_mods >>
     conj_tac >- metis_tac[expr_body_pre_mods_inv] >>
     qexistsl_tac [`ann`,`[e]`,`es`,`AbiEncode F mid`,`ty`] >> simp[]) >>
  `expr_sim_inv_mods mods ce cx env es` by metis_tac[expr_body_pre_mods_inv] >>
  `well_typed_expr env e` by metis_tac[expr_body_pre_mods_well_typed] >>
  Cases_on `lower_value compile_expr ce (expr_type e) e sa` >>
  rename1 `lower_value _ _ _ e sa = (op,sm)` >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    metis_tac[copy_lowered_fits_mods] >>
  `lowered_value_type ce e = expr_type e` by
    metis_tac[arg_type_fits_prim_word, membership_element_word_boundary] >>
  `abi_size_bound ce.ce_struct_fields (expr_type e) = 32` by
    metis_tac[abi_encode_word_size_bound] >>
  `reason_uniform_shape compile_expr ce (expr_type e) e` by
    (irule compile_expr_reason_uniform >> qexists_tac `env` >> simp[] >>
     qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [exprSimHypsDefsTheory.expr_sim_inv_mods_def]) >>
     first_assum ACCEPT_TAC) >>
  `?loc. reason_result_shape (expr_type e) loc (FST (compile_expr ce (expr_type e) e sa))` by
    (qpat_assum `reason_uniform_shape _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [reason_uniform_shape_def]) >>
     qexists_tac `loc` >> Cases_on `compile_expr ce (expr_type e) e sa` >>
     metis_tac[pairTheory.FST]) >>
  drule_all compile_abi_encode_word_direct >> strip_tac >>
  qabbrev_tac `meth = OPTION_MAP bytes_method_id_word mid` >>
  qabbrev_tac `encode = \dst. comp_ignore_bind
    (emit_void MSTORE [dst;op]) (comp_return (Lit 32w))` >>
  Cases_on `lower_abi_encode meth 32 encode sm` >>
  rename1 `lower_abi_encode meth 32 encode sm = (out,final)` >>
  `compile_expr ce cty (TypeBuiltin ann (AbiEncode F mid) ty [e]) sa =
    (LocatedValue ann (mk_ptr out LocMemory),final)` by
    fs[Abbr `meth`, Abbr `encode`, as_ptr_val_def] >>
  `ci_mono sm final` by
    (mp_tac (Q.INST [`encode` |-> `encode`, `mid` |-> `meth`, `st` |-> `sm`,
       `maxlen` |-> `32`] ci_mono_lower_abi_encode) >>
     simp[Abbr `encode`, ci_mono_ignore_bind, ci_mono_emit_void, ci_mono_comp_return]) >>
  `cs_extends sa sm /\ sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by
    metis_tac[ci_mono_lower_value_compile_expr, ci_mono_def, pairTheory.SND] >>
  `sb = final` by
    (qpat_assum `compile_expr ce cty (TypeBuiltin ann _ _ _) sa = (vv,sb)` mp_tac >>
     qpat_assum `compile_expr ce cty (TypeBuiltin ann _ _ _) sa =
        (LocatedValue ann (mk_ptr out LocMemory),final)`
       (fn th => simp_tac (srw_ss()) [th])) >>
  qpat_x_assum `sb = final` SUBST_ALL_TAC >>
  `fn_has_code sa sm func /\ fn_has_code sm final func` by
    (match_mp_tac (Q.SPECL [`sa`,`sm`,`final`,`func`] fn_has_code_split) >>
     qpat_assum `ci_mono sm final` (strip_assume_tac o PURE_REWRITE_RULE [ci_mono_def]) >>
     asm_rewrite_tac[]) >>
  suspend "shadow_child"
QED

Resume abi_encode_word_vv_full_from_packaging[shadow_child]:
  Cases_on `lower_value compile_expr (gas_shadow_env T ce) (expr_type e)
             (gas_shadow_expr e) shadow_sa` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (shop,shadow_sm)` >>
  `shop = op /\ gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (lower_value compile_expr ce (expr_type e) e)
        (lower_value compile_expr (gas_shadow_env T ce) (expr_type e) (gas_shadow_expr e))`
       by irule gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sa`, `shadow_sa`] mp_tac o
                REWRITE_RULE [gas_shadow_compiles_def]) >> simp[]) >>
  qpat_x_assum `shop = op` SUBST_ALL_TAC >>
  `FST (compile_expr ce (expr_type e) e sa) =
   FST (compile_expr (gas_shadow_env T ce) (expr_type e) (gas_shadow_expr e) shadow_sa)` by
    (`gas_shadow_compiles (compile_expr ce (expr_type e) e)
        (compile_expr (gas_shadow_env T ce) (expr_type e) (gas_shadow_expr e))`
       by irule gas_shadow_stmt_compile_expr_env >>
     pop_assum (qspecl_then [`sa`, `shadow_sa`] mp_tac o
                REWRITE_RULE [gas_shadow_compiles_def]) >> simp[]) >>
  `reason_result_shape (expr_type e) loc
      (FST (compile_expr (gas_shadow_env T ce) (expr_type e) (gas_shadow_expr e) shadow_sa))` by
    (qpat_assum `FST (compile_expr ce (expr_type e) e sa) = _` (fn th =>
       rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `compile_expr (gas_shadow_env T ce) cty
      (gas_shadow_expr (TypeBuiltin ann (AbiEncode F mid) ty [e])) shadow_sa =
      as_ptr_val ann LocMemory (lower_abi_encode meth 32 encode shadow_sm)` by
    (drule_all (SIMP_RULE (srw_ss())
       [gasShadowTheory.gas_shadow_expr_type, gas_shadow_lowered_value_type]
       (Q.INST [`ce` |-> `gas_shadow_env T ce`, `e` |-> `gas_shadow_expr e`]
         compile_abi_encode_word_direct)) >>
     disch_then (fn th => simp_tac (srw_ss())
       [th, gasShadowTheory.gas_shadow_expr_def, Abbr `meth`, Abbr `encode`]) >>
     asm_rewrite_tac[]) >>
  `shadow_sb = SND (lower_abi_encode meth 32 encode shadow_sm)` by
    (qpat_x_assum `compile_expr _ cty (gas_shadow_expr (TypeBuiltin _ _ _ _)) shadow_sa =
        as_ptr_val _ _ _` (fn eq =>
       qpat_assum `compile_expr _ cty (gas_shadow_expr (TypeBuiltin _ _ _ _)) shadow_sa = (_,shadow_sb)`
         (mp_tac o PURE_REWRITE_RULE [eq])) >>
     Cases_on `lower_abi_encode meth 32 encode shadow_sm` >>
     simp_tac (srw_ss()) [as_ptr_val_def]) >>
  `cs_extends shadow_sa shadow_sm` by metis_tac[cj 2 compile_expr_grows] >>
  `cs_extends shadow_sm shadow_sb` by
    (qpat_assum `shadow_sb = _` SUBST1_TAC >>
     irule (cj 1 (iffLR ci_mono_def)) >>
     irule ci_mono_lower_abi_encode >>
     simp[Abbr `encode`, ci_mono_ignore_bind, ci_mono_emit_void, ci_mono_comp_return]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func` by
    (mp_tac (Q.SPECL [`shadow_sa`,`shadow_sm`,`shadow_sb`,`shadow_func`]
       fn_has_code_split) >> asm_rewrite_tac[] >>
     disch_then (ACCEPT_TAC o cj 1)) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[expr_body_pre_mods_value_admissible] >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  simp[expr_sim_full_def] >> disch_then drule_all >>
  simp[] >> strip_tac >>
  suspend "bind_word"
QED

Resume abi_encode_word_vv_full_from_packaging[bind_word]:
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  simp[exprSimAbiEncodeNonwordCaseTheory.eval_expr_singleton_type_builtin_action,
       type_builtin_args_length_ok_def] >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >> BETA_TAC >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
       cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_read_result]
  >~ [`storage_trace_frame _`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_def] >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\
    ~t.vs_halted /\ ee.gas_obs = []` >> conj_tac
  >- suspend "word_continuation" >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt gen_tac >> Cases_on `res` >> simp[Abbr `childR`] >>
  POP_ASSUM_LIST (K all_tac) >>
  metis_tac[stmtSimPropsTheory.expr_exit_INR_type, halt_exit_INR_type]
QED

Resume abi_encode_word_vv_full_from_packaging[word_continuation]:
  qx_genl_tac [`marks`,`res`,`ee`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _ /\ _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qunabbrev_tac `childQ` >> disch_then (strip_assume_tac o BETA_RULE) >> gvs[] >>
  `ee with gas_obs := [] = ee` by
    (qpat_assum `ee.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  qpat_assum `!tail. bind _ _ _ = _`
    (qspec_then `[]` (fn th =>
      qpat_assum `ee with gas_obs := [] = ee`
        (fn eq => assume_tac (REWRITE_RULE [listTheory.APPEND_NIL,eq] th)))) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func ce cx es s0` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     expr_post H ctx func ce cx e es sa sm s0 ee v op t /\
     ghost_inv_at (DF H) lo d ce cx ee G1 tn1 t /\
     ptr_val_ok cx (post_value_type ce e) v op G1 tn1 t /\
     ghost_kept_at lo ce es sa G0 tn0 s0 G1 tn1` by
    (rpt strip_tac >> simp[] >>
     qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _ /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  drule_all expr_body_pre_mods_word_value >>
  disch_then (qx_choose_then `rt` strip_assume_tac) >>
  `?av. vyper_to_abi (get_tenv cx) (expr_type e) v = SOME av` by
    metis_tac[cj 1 vyper_to_abi_total] >>
  drule_all vyper_to_abi_word_enc >> strip_tac >>
  qabbrev_tac `ct = vyper_to_abi_type (get_tenv cx) (expr_type e)` >>
  qabbrev_tac `rv = av` >>
  `enc ct rv = word_to_bytes (typed_val_to_w256 rt v) T` by fs[Abbr `ct`, Abbr `rv`] >>
  `LENGTH (enc ct rv) = 32` by simp[] >>
  `expr_post (storage_trace_horizon ee.storage_trace) ctx func ce cx e es sa sm s0 ee v op t /\
   ghost_inv_at (DF (storage_trace_horizon ee.storage_trace)) lo d ce cx ee G1 tn1 t` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==>
        expr_post H ctx func ce cx e es sa sm s0 ee v op t /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> asm_rewrite_tac[]) >>
  `post_value_type ce e = expr_type e` by
    (match_mp_tac post_value_type_word >> first_assum ACCEPT_TAC) >>
  `eval_operand op t = SOME (typed_val_to_w256 rt v) /\ op_taint tn1 op = {}` by
    (fs[expr_post_def, ptr_val_ok_def] >>
     match_mp_tac (Q.SPECL [`cx`,`expr_type e`,`rt`,`v`,`op`,`t`]
       expr_val_rel_typed) >> asm_rewrite_tac[]) >>
  `(~expr_has_effect e ==> pure_frame ce func es sa s0 t)` by fs[expr_post_def] >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) es.storage_trace` by
    (drule_at (Pat `f st = _`) vyperStorageFootprintTheory.valid_horizon_frame >>
     simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `stmt_state_rel (storage_trace_horizon ee.storage_trace) ctx func ce cx es s0 /\
   stmt_state_rel (storage_trace_horizon ee.storage_trace) ctx func ce cx ee t /\
   wb_frame ce es ee sa s0 t` by
    (drule expr_post_frame >> fs[expr_post_def] >> metis_tac[]) >>
  `local_ptrs_reserved ce sm` by
    metis_tac[local_ptrs_reserved_next_var] >>
  `(!x. op = Var x ==> not_fresh_at sm x) /\
   (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x. lo <> 0 /\ ce.ce_imm_alloca = SOME (Var x) ==> not_fresh_at sm x)` by
    metis_tac[compile_lower_value_var, not_fresh_at_mono, local_ptrs_reserved_imm_base] >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  suspend "word_pack"
QED

Resume abi_encode_word_vv_full_from_packaging[word_pack]:
  qunabbrev_tac `encode` >>
  drule_all abi_encode_word_pack_origin >>
  disch_then (qspecl_then [`d`,`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choose_then `p` (qx_choose_then `dst` (qx_choose_then `packed`
      (qx_choose_then `Gp` (qx_choose_then `tnp` strip_assume_tac)))) o
      BETA_RULE o PURE_REWRITE_RULE [LET_THM])) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm final)` by
    (qpat_assum `lower_abi_encode _ 32 _ sm = (out,final)` (SUBST1_TAC o
       SYM o SIMP_RULE (srw_ss()) [] o
       AP_TERM ``SND:operand # compile_state -> compile_state``) >>
     rewrite_tac[loweringShapeDefsTheory.added_insts_def,
                 GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
     irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> PARAM`,
       `encode` |-> `\dst. comp_ignore_bind (emit_void MSTORE [dst;op]) (comp_return (Lit 32w))`]
       ctorCallFreeABITheory.outcomes_free_lower_abi_encode)) >>
     simp[] >> conj_tac
     >- (rpt strip_tac >>
         irule ctorCallFreeRulesTheory.every_state_insts_ignore_bind_suffix >>
         simp[ctorCallFreeRulesTheory.opcode_every_emit_void_suffix,
              ctorCallFreeRulesTheory.every_state_insts_return_suffix]) >>
     simp[ctorCallFreeRulesTheory.state_inst_suffix_def, DROP_LENGTH_NIL]) >>
  `ghost_sites_placed ctx Gp packed` by
    (`alloca_inv t` by
       (qpat_assum `stmt_state_rel (storage_trace_horizon _) ctx func ce cx ee t`
          (ACCEPT_TAC o cj 2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)) >>
     qpat_assum `!D. gas_origin_ptr_path F _ (t,G1,tn1) [] (OK packed,Gp,tnp)`
       (qspec_then `DF (storage_trace_horizon ee.storage_trace)` (fn path =>
         qpat_assum `contract_inv mods exps ctx ce cx` (fn inv =>
           mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
             (Q.INST [`sa` |-> `sm`, `sb` |-> `final`]
               ghost_sites_placed_compiled_fragment)) path) inv)))) >>
     fs[ci_mono_def]) >>
  qunabbrev_tac `meth` >>
  `sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx)` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [exprSimHypsDefsTheory.expr_sim_inv_mods_def]) >>
     first_assum ACCEPT_TAC) >>
  `vyper_abi_size_bound (get_tenv cx) (expr_type e) = 32` by
    metis_tac[abi_encode_evaluated_metadata] >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env,
      vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `?N. expr_type (TypeBuiltin ann (AbiEncode F mid) ty [e]) =
          BaseT (BytesT (Dynamic N)) /\
        ty = TupleT [expr_type e] /\
        LENGTH (abi_encode_method_id_bytes mid ++ enc ct rv) <= N` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (TypeBuiltin _ _ _ _) _`
       (mp_tac o MATCH_MP expr_body_pre_mods_well_typed) >>
     simp[Once vyperTypeSystemTheory.well_typed_expr_def,
          vyperTypeSystemTheory.type_builtin_result_ok_def,
          vyperTypeSystemTheory.abi_encode_size_ok_def,
          vyperTypeSystemTheory.abi_encode_method_id_size_def,
          LENGTH_APPEND, arithmeticTheory.ADD_COMM] >>
     strip_tac >> gvs[expr_type_def]) >>
  rename1 `expr_type (TypeBuiltin ann (AbiEncode F mid) ty [e]) = BaseT (BytesT (Dynamic N))` >>
  `evaluate_type_builtin cx (AbiEncode F mid) ty [expr_type e] [v] =
    INL (BytesV (abi_encode_method_id_bytes mid ++ enc ct rv))` by
    (qpat_assum `enc ct rv = _` (fn th => simp[evaluate_type_builtin_def,
      vyperABITheory.needs_external_call_wrap_def,
      vyperABITheory.evaluate_abi_encode_bytes_def,th])) >>
  suspend "word_resources"
QED

Resume abi_encode_word_vv_full_from_packaging[word_resources]:
  `well_typed_type_builtin_args (AbiEncode F mid) ty [expr_type e]` by
    (qpat_assum `expr_body_pre_mods mods ce cx env (TypeBuiltin ann _ _ _) es`
       (mp_tac o MATCH_MP expr_body_pre_mods_well_typed) >>
     simp[NoAsms, Once vyperTypeSystemTheory.well_typed_expr_def]) >>
  qabbrev_tac `k = case OPTION_MAP bytes_method_id_word mid of NONE => 0 | SOME _ => 4` >>
  qabbrev_tac `cap = 32 + 32 * word_size (32 + k)` >>
  `LENGTH (abi_encode_method_id_bytes mid) = k` by
    (Cases_on `mid` >> fs[Abbr `k`, abi_encode_method_id_bytes_def,
       vyperTypeSystemTheory.well_typed_type_builtin_args_def]) >>
  `type_memory_bytes ce (lowered_value_type ce (TypeBuiltin ann (AbiEncode F mid) ty [e])) = cap` by
    (Cases_on `mid` >>
     qpat_assum `lowered_value_type ce e = expr_type e` (fn layout =>
       qpat_assum `abi_size_bound _ (expr_type e) = 32` (fn bound =>
         simp[Once lowered_value_type_def, Abbr `cap`, Abbr `k`, type_memory_bytes_def,
              vfmConstantsTheory.word_size_def,layout,bound]))) >>
  `val_store_size (BaseTV (BytesT (Dynamic N)))
     (BytesV (abi_encode_method_id_bytes mid ++ enc ct rv)) = cap` by
    (qunabbrev_tac `cap` >>
     simp_tac (srw_ss()) [exprSimPropsTheory.val_store_size_def, LENGTH_APPEND] >>
     qpat_assum `LENGTH (enc ct rv) = 32` (fn len =>
       qpat_assum `LENGTH (abi_encode_method_id_bytes mid) = k` (fn sel =>
         rewrite_tac[len,sel,Q.SPECL [`k`,`32`] arithmeticTheory.ADD_COMM]))) >>
  `p < dimword (:256)` by decide_tac >>
  `w2n (n2w p : bytes32) = p` by simp[wordsTheory.w2n_n2w] >>
  `!mem. mem_agree_outside tnp.t_mem packed.vs_memory mem ==>
      val_in_memory (BaseTV (BytesT (Dynamic N)))
        (BytesV (abi_encode_method_id_bytes mid ++ enc ct rv)) p mem` by
    (rpt strip_tac >>
     qpat_assum `!mem. mem_agree_outside tnp.t_mem packed.vs_memory mem ==> _`
       (qspec_then `mem` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     irule (SRULE [GSYM valueEncodingPropsTheory.mem_word_at_eq_mload]
       (Q.INST [`actual` |-> `packed with vs_memory := mem`]
         abi_encode_tuple_result_memory)) >>
     conj_tac
     >- (qexists `OPTION_MAP bytes_method_id_word mid` >>
         qunabbrev_tac `k` >>
         qpat_assum `LENGTH (enc ct rv) = 32` (fn th => rewrite_tac[th]) >>
         rpt conj_tac >> first_assum ACCEPT_TAC)
     >> qexistsl [`F`,`ty`,`[expr_type e]`] >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `payload = abi_encode_method_id_bytes mid ++ enc ct rv` >>
  `vv_store_bound cx (post_value_type ce (TypeBuiltin ann (AbiEncode F mid) ty [e]))
      (lowered_value_type ce (TypeBuiltin ann (AbiEncode F mid) ty [e])) ee
      (Value (BytesV payload)) (LocatedValue ann (mk_ptr (Var dst) LocMemory)) packed /\
   ptr_vv_ok cx (post_value_type ce (TypeBuiltin ann (AbiEncode F mid) ty [e]))
      (Value (BytesV payload)) (LocatedValue ann (mk_ptr (Var dst) LocMemory)) ee Gp tnp packed /\
   ptr_buf_ok ce (TypeBuiltin ann (AbiEncode F mid) ty [e]) (Var dst) Gp packed` by
    (irule abi_encode_bytes_full_resources >>
     qexistsl [`N`,`cap`,`n2w p`] >> simp[] >>
     qpat_assum `out = Var dst` (fn eq =>
       qpat_assum `eval_operand out packed = SOME _`
         (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  suspend "word_outcome"
QED

Resume abi_encode_word_vv_full_from_packaging[word_outcome]:
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl [`Gp`,`ee`,`INL (Value (BytesV payload))`,`packed`,`tnp`] >>
  simp[] >> qx_gen_tac `H` >> strip_tac >>
  `stmt_state_rel H ctx func ce cx ee t /\
   storage_well_formed_on cx ee (FST H) /\
   ghost_inv_at (DF H) lo d ce cx ee G1 tn1 t` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==>
        expr_post _ _ _ _ _ _ _ _ _ _ ee _ _ t /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `expr_post H ctx func ce cx e es sa sm s0 ee v op t`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
     asm_rewrite_tac[]) >>
  `ghost_inv_at (DF H) lo d ce cx ee Gp tnp packed` by
    (qpat_assum `!H D. _ ==> ghost_inv_at D lo d ce cx ee Gp tnp packed`
       (qspecl_then [`H`,`DF H`] irule) >> simp[]) >>
  `stmt_state_rel H ctx func ce cx ee packed` by
    (qpat_assum `!H. stmt_state_rel _ _ _ _ _ ee t ==> _`
       (qspec_then `H` irule) >> first_assum ACCEPT_TAC) >>
  `s0.vs_alloca_next <= packed.vs_alloca_next` by decide_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp packed` by
    (qpat_assum `stmt_state_rel H ctx func ce cx ee packed`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  `ctor_immutable_kept lo
     (expr_accesses ce.ce_modules (TypeBuiltin ann (AbiEncode F mid) ty [e]))
     ce cx s0 tn0 packed tnp` by
    (qpat_assum `ctor_immutable_kept lo [] ce cx t tn1 packed tnp`
       (fn suffix =>
         qpat_assum `ctor_immutable_kept lo (expr_accesses ce.ce_modules e) ce cx s0 tn0 t tn1`
           (fn child =>
             mp_tac (MATCH_MP ctor_immutable_kept_append (CONJ child suffix)))) >>
     simp[NoAsms, vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperTypeCallGraphTheory.int_calls_expr_def]) >>
  reverse conj_tac
  >- (qpat_assum `ty = TupleT [expr_type e]` SUBST_ALL_TAC >>
      qpat_assum `expr_type (TypeBuiltin _ _ _ _) = BaseT _`
        (fn eq =>
          qpat_assum `vv_store_bound _ _ _ _ _ _ packed`
            (assume_tac o REWRITE_RULE [post_value_type_def, eq, contextTheory.mk_ptr_def]) >>
          qpat_assum `ptr_vv_ok _ _ _ _ _ Gp tnp packed`
            (assume_tac o REWRITE_RULE [post_value_type_def, eq, contextTheory.mk_ptr_def])) >>
      simp[contextTheory.mk_ptr_def, contextTheory.vv_location_def, is_bytestring_type_def]) >>
  `32+LENGTH payload <= cap` by
    (simp[Abbr `payload`, Abbr `cap`] >>
     once_rewrite_tac[Q.SPECL [`k`,`32`] arithmeticTheory.ADD_COMM] >>
     ACCEPT_TAC (Q.SPEC `32+k` exprSimPropsTheory.le_word_size_mul)) >>
  `ann = BaseT (BytesT (Dynamic N))` by
    (qpat_assum `expr_type (TypeBuiltin _ _ _ _) = BaseT _` mp_tac >>
     rewrite_tac[expr_type_def]) >>
  irule (REWRITE_RULE [expr_type_def] (Q.INST
    [`e` |-> `TypeBuiltin ann (AbiEncode F mid) (TupleT [expr_type e]) [e]`,
     `result` |-> `Value (BytesV payload)`] abi_encode_bytes_vv_post)) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >~ [`read_result _ _ _ = _`]
  >- simp[read_result_def, return_def]
  >~ [`~expr_has_effect _ ==> pure_frame _ _ _ _ _ _`]
  >- (rewrite_tac[expr_has_effect_thm, listTheory.EXISTS_DEF] >> strip_tac >>
      qpat_assum `pure_frame ce func es sa s0 t ==> _` irule >>
      first_assum irule >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`N`,`sm.cs_next_id`,`p`,`cap`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (qpat_assum `out = Var dst` (fn eq =>
       qpat_assum `eval_operand out packed = SOME _`
         (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  qpat_assum `!mem. _ ==> val_in_memory _ _ _ _` irule >>
  simp[mem_agree_outside_def]
QED

Finalise abi_encode_word_vv_full_from_packaging
