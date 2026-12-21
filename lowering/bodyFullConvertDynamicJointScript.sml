Theory bodyFullConvertDynamicJoint
Ancestors
  bodyGhostSiteFragment[qualified] bodyFullShadowBodyInv bodyFullConvertDynamicSource bodyFullExprModsProjection
  bodySimFullMainWidenedFacts[qualified] bodyFullBopRestWordSource[qualified]
  bodyInvCodeProps[qualified] bodyCreateOperandReplay[qualified]
  gasOutcomeFullBindMods[qualified] gasExemptCertMods[qualified]
  bodyCopyReadPhysicalTypeMods[qualified] stateRelProj[qualified]
  haltExitProj typeBuiltinPrereqs
  bodyFullPreds bodyFullSimProjection bodySimFull exprLowering bodyFullOfVV bodyFullExprGeneric
  bodyFullPathHistory exprSafeOperand bodyPtrSignedConvertSourceTyping
  valueCopyBytes bodyPtrMakeArrayBytesTransport bodyPtrTypeBuiltinsBytesWordInputs
  bodyFullConvertBytesWordSuffix bodyFullConvertDynamicEmpty
  bodyFullConvertScalarSuffix bodyFullConvertScalarFrame bodyFullConvertEndpointPosts
  bodyFullConvertSignedClamp bodyFullConvertSignedLoader bodyFullConvertSignedOrigin
  exprSimConvertFromBytes exprSimConvert exprSimHyps exprSimSource
  gasShadowCompile gasShadowState exprLoweringProps compileEnv
  vyperContext vyperInterpreter vyperState vyperAST vyperFiniteStoragePreservation
  bodyFullHashKeccakFixed[qualified,ignore_grammar] stateFrame[qualified,ignore_grammar]
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]

Theorem dynamic_buffer_resources[local]:
  expr_post H ctx func cenv cx e es sa sm s0 mid v x t /\
  ~is_word_type (expr_type e) /\ ptr_buf_ok cenv e x G t /\
  evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv /\
  type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size tv /\
  64 <= type_memory_size tv /\
  (!rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
     eval_operand x t = SOME w ==>
     type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= t.vs_alloca_next) ==>
  alloca_inv t /\ ?z a b sz. x = Var z /\ lookup_var z t = SOME a /\
    FLOOKUP G z = SOME (b,sz) /\ b <= w2n a /\
    w2n a + type_memory_size tv <= b+sz /\ w2n a+64 <= t.vs_alloca_next
Proof
  strip_tac >>
  `alloca_inv t /\ ?a. eval_operand x t = SOME a` by
    gvs[loweringPostsTheory.expr_post_def, stmt_state_rel_def,
        loweringPostsTheory.expr_val_rel_def] >>
  `w2n a+64 <= t.vs_alloca_next` by
    (first_x_assum (qspecl_then [`tv`,`a`] mp_tac) >> simp[] >> decide_tac) >>
  gvs[bodyPtrDefsTheory.ptr_buf_ok_def, venomStateTheory.eval_operand_def] >>
  metis_tac[]
QED

Theorem dynamic_buffer_representation[local]:
  ptr_val_ok cx sty v (Var z) G tn s /\ ~is_word_type sty /\
  is_bytestring_type sty /\ is_bytestring_type lty /\
  evaluate_type (get_tenv cx) sty = SOME tv /\
  evaluate_type (get_tenv cx) lty = SOME ltv /\
  value_has_type ltv v /\ lookup_var z s = SOME a ==>
  !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory ltv v (w2n a) mem
Proof
  strip_tac >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    val_in_memory tv v (w2n a) mem` by
    (gvs[bodyPtrDefsTheory.ptr_val_ok_def, bodyPtrDefsTheory.ptr_mem_ok_def,
      venomStateTheory.eval_operand_def] >> metis_tac[]) >>
  rpt strip_tac >> irule bytestring_val_in_memory_transfer >> metis_tac[]
QED


Theorem dynamic_source_window[local]:
  is_bytestring_type sty /\ evaluate_type tenv sty = SOME tv /\
  ((?bs. v = BytesV bs /\ n = LENGTH bs) \/
   (?str. v = StringV str /\ n = LENGTH str)) /\
  (!mem. mem_agree_outside dirty s.vs_memory mem ==>
     val_in_memory tv v (w2n a) mem) ==>
  mload (w2n a) s = n2w n /\
  (!i. w2n a <= i /\ i < w2n a + 32 + n ==> i NOTIN dirty)
Proof
  strip_tac >>
  `mload (w2n a) s = n2w n /\
   (!i. w2n a <= i /\ i < w2n a + 32 ==> i NOTIN dirty) /\
   (!i. w2n a + 32 <= i /\ i < w2n a + 32 + n ==> i NOTIN dirty)` by
    metis_tac[robust_bytestring_source_live] >>
  conj_tac >- simp[] >> rpt strip_tac >>
  Cases_on `i < w2n a + 32` >> metis_tac[arithmeticTheory.NOT_LESS]
QED


Theorem convert_dynamic_vv_sim_full:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env (TypeBuiltin ann Convert dst [e]) es /\
  body_expr_full_ok_mods mods exps cx e /\ is_bytestring_type (expr_type e) /\
  ~is_bytestring_type dst ==>
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin ann Convert dst [e]) es
Proof
  strip_tac >>
  drule convert_body_pre_mods_operand >> strip_tac >> gvs[] >>
  `is_word_type ann /\ (!n. ann <> FlagT n)` by
    (drule_all dynamic_scalar_type >> simp[]) >>
  `?bt. ann = BaseT bt` by (Cases_on `ann` >> gvs[is_word_type_def]) >>
  gvs[] >>
  `~is_bytestring_type (BaseT bt)` by metis_tac[is_word_type_not_bytestring] >>
  simp[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_expr cenv ty (TypeBuiltin _ _ _ _) sa = _` mp_tac >>
  Cases_on `lower_value compile_expr cenv (expr_type e) e sa` >>
  rename1 `lower_value compile_expr cenv (expr_type e) e sa = (x,sm)` >>
  simp[compile_convert_nonbytestring_shape] >>
  strip_tac >>
  `?shadow_sm. lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
      (gas_shadow_expr e) shadow_sa = (x,shadow_sm) /\
      gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (lower_value compile_expr cenv (expr_type e) e)
       (lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
         (gas_shadow_expr e))` by
       irule gasShadowCompileStmtHelpersTheory.gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o
                REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e) shadow_sa` >> simp[]) >>
  `cs_extends sa sm /\ cs_extends shadow_sa shadow_sm` by
    metis_tac[compile_expr_grows] >>
  qpat_x_assum `compile_expr _ _ (gas_shadow_expr _) _ = _` mp_tac >>
  simp[gasShadowTheory.gas_shadow_expr_def] >>
  simp[compile_convert_nonbytestring_shape] >>
  strip_tac >>
  `cs_extends sm sb /\ cs_extends shadow_sm shadow_sb` by
    (Cases_on `lowered_value_type cenv e = BaseT (BytesT (Dynamic 0)) \/
               lowered_value_type cenv e = BaseT (StringT 0)` >>
     gvs[exprBopLoweringTheory.as_stack_val_pair] >>
     metis_tac[cj 1 externalEntryShapeTheory.compile_type_convert_labels,
       pairTheory.SND, compileEnvTheory.cs_extends_refl]) >>
  `fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type e) e es` by
    (`expr_vv_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
       cenv cx (expr_type e) e es` by
       (irule (cj 2 body_expr_full_ok_mods_simulations) >>
        qexistsl_tac [`env`,`exps`,`mods`,`cenv.ce_module`,`tops`] >> simp[]) >>
     drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
     disch_then (once_rewrite_tac o single o GSYM o SPEC_ALL) >> first_assum ACCEPT_TAC) >>
  `!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
        ~is_word_type (post_value_type cenv e) ==>
        type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
        type_memory_size rt < 2**64` by
    (simp[] >> rpt strip_tac >>
     drule_all (SIMP_RULE (srw_ss()) [] convert_operand_mods_copy_ok) >> simp[]) >>
  qpat_assum `expr_body_pre_mods _ _ _ _ e _`
    (mp_tac o MATCH_MP bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates) >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  rename1 `evaluate_type (get_tenv cx) (expr_type e) = SOME rty` >>
  `!gs tv ee v. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) /\
      read_result cx tv ee = (INL v,ee) ==> value_has_type rty v` by
    (rpt gen_tac >> strip_tac >>
     `bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
       simp[vyperStateTheory.bind_def] >>
     metis_tac[convert_operand_mods_read_typed]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[bodyCreateOperandReplayTheory.expr_body_pre_mods_gas_admissible] >>
  mp_tac (Q.INST [`ty` |-> `expr_type e`]
    (SPEC_ALL bodyFullOfVVTheory.expr_sim_full_of_vv_with_unwrap_owner)) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  disch_then (qspecl_then
    [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`x`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s`
       ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  `eval_expr cx (TypeBuiltin (BaseT bt) Convert (BaseT bt) [e]) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v ee. (sum_CASE (convert_result cx (expr_type e) (BaseT bt) v)
         (\w. INL (Value w)) INR, ee))` by
    (simp[FUN_EQ_THM] >> gen_tac >>
     simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, return_def, raise_def, type_builtin_args_length_ok_def] >>
     simp[Once evaluate_def, bind_def, return_def] >>
     Cases_on `eval_expr cx e x'` >> rename1 `_ = (raw,ee)` >>
     Cases_on `raw` >> simp[] >> rename1 `_ = (INL tv,ee)` >>
     Cases_on `read_result cx tv ee` >> rename1 `_ = (res,fin)` >>
     Cases_on `res` >> simp[] >> rename1 `_ = (INL val,fin)` >>
     simp[Once evaluate_def, bind_def, return_def, lift_sum_def,
       convert_result_def, evaluate_type_builtin_def] >>
     Cases_on `evaluate_convert_from (get_tenv cx) (expr_type e) val (BaseT bt)` >>
     simp[return_def, raise_def]) >>
  pop_assum SUBST1_TAC >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >>
  rpt conj_tac
  >- simp[vyperStorageTraceTheory.storage_trace_frame_def]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`,`t`,`v`] >>
      qpat_x_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
      BETA_TAC >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
       vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_read_result] >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\
    ~t.vs_halted /\ ee.gas_obs = []` >> conj_tac
  >- suspend "continuation" >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt gen_tac >> Cases_on `res` >> simp[Abbr `childR`] >>
  POP_ASSUM_LIST (K all_tac) >>
  metis_tac[stmtSimPropsTheory.expr_exit_INR_type, halt_exit_INR_type]
QED

Resume convert_dynamic_vv_sim_full[continuation]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >> fs[] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `childQ (storage_trace_horizon mid.storage_trace) res mid G1 tn1 t /\
    ~t.vs_halted /\ mid.gas_obs = []` by metis_tac[] >>
  qpat_x_assum `childQ _ _ _ _ _ _` mp_tac >>
  simp[Abbr `childQ`, NoAsms] >> strip_tac >> gvs[] >>
  `bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    (qpat_x_assum `!tail. _` (qspec_then `[]` mp_tac) >> simp[] >>
     `mid with gas_obs := [] = mid` by
       (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e
    (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       storage_well_formed_on cx mid (FST H)` by
    (gen_tac >> disch_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       (qpat_assum `bind _ _ _ = (INL v,mid)` mp_tac >>
        qpat_assum `valid_horizon cx st0 H mid.storage_trace` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
        drule_at (Pat `f st = _`) vyperStorageFootprintTheory.valid_horizon_frame >>
        simp[vyperStorageTraceTheory.storage_trace_frame_bind,
          vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
     `storage_well_formed_on cx es (FST H)` by
       (qpat_assum `!H. valid_horizon _ _ _ es.storage_trace ==> _`
          (qspec_then `H` mp_tac) >> simp[]) >>
     irule dynamic_read_storage_well_formed >>
     conj_tac >- (qexists_tac `st0` >> simp[]) >>
     qexistsl_tac [`cenv`,`e`,`env`,`mods`,
       `es with gas_obs := gas_explicit marks s0.vs_gas_readings`,`v`] >>
     simp[] >>
     qpat_assum `storage_well_formed_on cx es (FST H)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[vyperStorageFootprintTheory.storage_well_formed_on_def] >>
     strip_tac >> rpt gen_tac >>
     `get_storage cx (es with gas_obs := gas_explicit marks s0.vs_gas_readings) b =
      get_storage cx es b` by
       (Cases_on `b` >> simp[vyperStorageBackendTheory.get_storage_def]) >>
     simp[]) >>
  `~is_word_type (expr_type e)` by
    metis_tac[eventTopicValuePropsTheory.bytestring_type_not_word] >>
  `is_bytestring_type (lowered_value_type cenv e)` by
    metis_tac[convert_operand_mods_lowered_bytestring] >>
  `?tv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv /\
        value_has_type tv v /\ type_memory_bytes cenv (lowered_value_type cenv e) =
        type_memory_size tv` by
    (drule_at (Pat `bind _ _ _ = _`)
       bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_gas_obs_mods >>
     disch_then (qspecl_then [`mods`,`env`,`cenv`] mp_tac) >>
     simp[] >> strip_tac >> qexists_tac `rt` >> simp[]) >>
  rename1 `evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tv` >>
  `value_has_type rty v` by
    (drule_at (Pat `bind _ _ _ = _`) convert_operand_mods_read_typed >> simp[] >>
     disch_then irule >> goal_assum (drule_at Any)) >>
  `expr_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
     e es sa sm s0 mid v x t` by metis_tac[] >>
  drule_then assume_tac exprSimWordArgsTheory.expr_post_state >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (drule bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >> simp[]) >>
  Cases_on `lowered_value_type cenv e = BaseT (BytesT (Dynamic 0)) \/
    lowered_value_type cenv e = BaseT (StringT 0)`
  >- suspend "zero" >>
  `64 <= type_memory_bytes cenv (lowered_value_type cenv e)` by
    (irule bodyPtrSignedConvertLayoutTheory.bytestring_nonzero_capacity >> fs[]) >>
  drule dynamic_buffer_resources >>
  disch_then (qspecl_then [`tv`,`G1`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >> strip_tac >>
  qpat_x_assum `x = Var _` SUBST_ALL_TAC >>
  rename1 `lookup_var z t = SOME a` >>
  `?out. compile_type_convert (Var z) (mk_convert_op (expr_type e) (BaseT bt)) sm =
     (out,sb) /\ vv = StackValue (BaseT bt) out` by
    (fs[exprBopLoweringTheory.as_stack_val_pair] >> metis_tac[pairTheory.PAIR]) >>
  `not_fresh_at sm z` by metis_tac[exprOperandVarTheory.compile_lower_value_var] >>
  `fn_has_code sm sb func /\ local_ptrs_reserved cenv sm` by
    (conj_tac
     >- (qspecl_then [`sa`,`sm`,`sb`,`func`] mp_tac
           fragExecTheory.fn_has_code_split >> simp[]) >>
     irule local_ptrs_reserved_next_var >> qexists_tac `sa` >>
     simp[] >> metis_tac[compile_expr_grows]) >>
  `!mem. mem_agree_outside tn1.t_mem t.vs_memory mem ==>
     val_in_memory tv v (w2n a) mem` by
    (rpt strip_tac >> irule dynamic_buffer_representation >> metis_tac[]) >>
  `ptr_covers G1 tn1 z t (type_memory_size tv)` by
    (gvs[bodyPtrDefsTheory.ptr_covers_def, bodyPtrDefsTheory.ptr_val_ok_def] >>
     metis_tac[]) >>
  Q.SUBGOAL_THEN
    `?n. n <= 32 /\ ((?bs. v = BytesV bs /\ n = LENGTH bs) \/
      (?str. v = StringV str /\ n = LENGTH str))`
    (qx_choose_then `n` (CONJUNCTS_THEN assume_tac))
  >- (drule_all bytes_word_source_length >> strip_tac >> metis_tac[]) >>
  `mload (w2n a) t = n2w n /\
   (!i. w2n a <= i /\ i < w2n a+32+n ==> i NOTIN tn1.t_mem)` by
    (irule dynamic_source_window >>
     qexistsl_tac [`lowered_value_type cenv e`,`get_tenv cx`,`tv`,`v`] >>
     simp[] >> metis_tac[]) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by
    (qpat_assum `!H. valid_horizon _ _ _ _ ==> _ /\ ghost_inv_at _ _ _ _ _ _ _ _ _` (qspec_then
       `storage_trace_horizon mid.storage_trace` mp_tac) >>
     simp[bodyPtrDefsTheory.ghost_inv_at_def, NoAsms] >>
     disch_then (fn th => mp_tac th) >>
     (impl_tac >- simp[]) >> rpt strip_tac >> simp[]) >>
  `t.vs_alloca_next < dimword(:256)` by
    (drule stateRelProjTheory.stmt_state_rel_alloca_room >>
     metis_tac[exprLoweringPropsTheory.alloca_room_next_lt]) >>
  `w2n a + 64 <= dimword(:256)` by decide_tac >>
  `well_formed_type (get_tenv cx) (BaseT bt)` by
    (qpat_x_assum `well_formed_type env.type_defs _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `bt` >>
     simp[vyperTypeSystemTheory.well_formed_type_def,
          vyperValueTheory.evaluate_type_def]) >>
  `val_in_memory rty v (w2n a) t.vs_memory` by
    (gvs[bodyPtrDefsTheory.ptr_val_ok_def, bodyPtrDefsTheory.ptr_mem_ok_def,
       venomStateTheory.eval_operand_def] >>
     metis_tac[bodyPtrDefsTheory.mem_agree_outside_def]) >>
  `64 <= type_memory_size tv` by metis_tac[] >>
  Cases_on `(?k. bt = IntT k) \/ bt = DecimalT`
  >- (Q.SUBGOAL_THEN `(?k. BaseT bt = BaseT (IntT k)) \/ BaseT bt = BaseT DecimalT` assume_tac
      >- metis_tac[] >>
      drule_all signed_convert_origin_path >>
      disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
      strip_tac >> suspend "unsigned") >>
  Q.SUBGOAL_THEN
    `BaseT bt = BaseT BoolT \/ (?k. BaseT bt = BaseT (UintT k)) \/
     BaseT bt = BaseT AddressT \/ (?k. BaseT bt = BaseT (BytesT (Fixed k)))`
    assume_tac
  >- (drule_all bodyPtrTypeBuiltinsBytesWordTypesTheory.bytestring_scalar_type_partition_cases >>
      qpat_x_assum `~((?k. bt = IntT k) \/ bt = DecimalT)` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> simp[] >> metis_tac[]) >>
  Cases_on `v = BytesV [] \/ v = StringV []`
  >- (drule_all bytes_word_empty_convert_origin_path >>
      disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
      strip_tac >> suspend "unsigned") >>
  `v <> BytesV [] /\ v <> StringV []` by
    (qpat_x_assum `~(v = BytesV [] \/ v = StringV [])` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  drule_all bytes_word_convert_origin_path >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
  strip_tac >> suspend "unsigned"
QED

Resume convert_dynamic_vv_sim_full[unsigned]:
  markerLib.RESUME_TAC >> (
  Cases_on `convert_result cx (expr_type e) (BaseT bt) v`
  >- (rename1 `convert_result _ _ _ _ = INL vout` >>
      qpat_x_assum `!vout'. INL vout = INL vout' ==> _`
        (qspec_then `vout` mp_tac) >>
      rewrite_tac[] >> strip_tac >>
      `ghost_sites_placed ctx Gf t'` by
        (qpat_assum `compile_type_convert (Var z) (mk_convert_op (expr_type e) (BaseT bt)) sm = (out,sb)`
           (assume_tac o MATCH_MP type_convert_no_param) >>
         qpat_assum `!D. gas_origin_ptr_path F _ (t,G1,tn1) [] (OK t',Gf,tnf)`
           (qspec_then `DF (storage_trace_horizon mid.storage_trace)` (fn path =>
              let
                val rule = REWRITE_RULE [GSYM AND_IMP_INTRO]
                  bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment
                val tail = PART_MATCH (fst o dest_imp) rule (concl path)
              in
                mp_tac (MP (Q.INST [`sa` |-> `sm`, `sb` |-> `sb`,
                  `mods` |-> `mods`, `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path)
              end)) >>
         asm_rewrite_tac[]) >>
      irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >>
      conj_tac >- (qexistsl_tac [`Gf`,`mid`,`INL (Value vout)`,`t'`,`tnf`] >>
        simp[] >> gen_tac >> disch_tac >>
        `mid with gas_obs := [] = mid` by
          (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
        pop_assum SUBST1_TAC >>
        `alloca_history func t'` by
          (irule body_full_path_alloca_history >> metis_tac[]) >>
        `!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at sm z` by
          (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
           qexists_tac `sa` >> simp[] >>
           qpat_assum `lower_value _ _ _ _ sa = (_,sm)` mp_tac >>
           POP_ASSUM_LIST (K all_tac) >> metis_tac[compile_expr_grows]) >>
        `!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at sm z` by
          (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
           qexists_tac `sa` >> simp[] >>
           qpat_assum `lower_value _ _ _ _ sa = (_,sm)` mp_tac >>
           POP_ASSUM_LIST (K all_tac) >> metis_tac[compile_expr_grows]) >>
        `sa.cs_next_var <= sm.cs_next_var` by
          (qpat_assum `lower_value _ _ _ _ sa = (_,sm)` mp_tac >>
           POP_ASSUM_LIST (K all_tac) >> metis_tac[compile_expr_grows]) >>
        `storage_well_formed_on cx mid (FST H)` by
          (qpat_assum `!H. _ ==> storage_well_formed_on _ _ _`
             (qspec_then `H` mp_tac) >> simp[]) >>
        qpat_assum `!H. _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
          (qspec_then `H` mp_tac) >>
        (impl_tac >- simp[]) >> disch_then strip_assume_tac >>
        `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
          (`t' = (t with vs_inst_idx := t'.vs_inst_idx) with vs_vars := t'.vs_vars` by
             metis_tac[stateFrameTheory.state_frame_eq_reconstruct] >>
           qpat_x_assum `t' = (t with vs_inst_idx := _) with vs_vars := _` SUBST1_TAC >>
           qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp t` mp_tac >>
           POP_ASSUM_LIST (K all_tac) >>
           simp[ptrDisciplineTheory.allocas_below_fmp_def] >> metis_tac[]) >>
        `t'.vs_memory = t.vs_memory` by
          (`t' = (t with vs_inst_idx := t'.vs_inst_idx) with vs_vars := t'.vs_vars` by
             metis_tac[stateFrameTheory.state_frame_eq_reconstruct] >>
           pop_assum (fn th => once_rewrite_tac[th]) >> simp[]) >>
        `ctor_immutable_kept lo
          (expr_accesses cenv.ce_modules (TypeBuiltin (BaseT bt) Convert (BaseT bt) [e]))
          cenv cx s0 tn0 t' tnf` by
          (fs[bodyPtrDefsTheory.ctor_immutable_kept_def,
              vyperSubscriptOverlapTheory.expr_accesses_def,
              vyperSubscriptOverlapTheory.accesses_expr_def,
              vyperSubscriptOverlapTheory.reached_functions_def,
              vyperTypeCallGraphTheory.int_calls_expr_def] >>
           first_assum ACCEPT_TAC) >>
        drule_all dynamic_endpoint_vv_posts >>
        disch_then (qspecl_then
          [`lowered_value_type cenv (TypeBuiltin (BaseT bt) Convert (BaseT bt) [e])`] mp_tac) >>
        simp[contextTheory.vv_location_def, expr_type_def]) >> simp[]) >>
  qpat_x_assum `!exc. INR y = INR exc ==> _` (qspec_then `y` mp_tac) >>
  simp[] >> strip_tac >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  conj_tac >- (qexistsl_tac [`Gf`,`mid`,`Abort Revert_abort t'`,`INR y`,`tnf`] >>
  simp[fragExecTheory.exit_result_def, exprSimDefsTheory.expr_exit_def,
       halt_exit_not_halt, createSizeExitTheory.create_size_exit_ok_non_exhalt]) >> simp[])
QED

Resume convert_dynamic_vv_sim_full[zero]:
  `v = BytesV [] \/ v = StringV []` by
    (qpat_x_assum `lowered_value_type cenv e = _ \/ _` mp_tac >> strip_tac >>
     gvs[vyperValueTheory.evaluate_type_def] >> Cases_on `v` >>
     gvs[vyperTypingTheory.value_has_type_def]) >>

  `?vout dtv. convert_result cx (expr_type e) (BaseT bt) v = INL vout /\
     evaluate_type (get_tenv cx) (BaseT bt) = SOME dtv /\
     typed_val_to_w256 dtv vout = 0w` by
    (irule dynamic_empty_scalar_convert >>
     conj_tac >- simp[] >> conj_tac
     >- (qexistsl_tac [`expr_type e`,`rty`,`v`] >> simp[]) >>
     qexists_tac `env.type_defs` >> simp[]) >>
  gvs[] >> (
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >>
  conj_tac >- (qexistsl_tac [`G1`,`mid`,`INL (Value vout)`,`t`,`tn1`] >>
    simp[] >> gen_tac >> disch_tac >>
    `mid with gas_obs := [] = mid` by
      (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
    pop_assum SUBST1_TAC >>
    qpat_assum `!H. _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
      (qspec_then `H` mp_tac) >>
    (impl_tac >- simp[]) >> disch_then strip_assume_tac >>
    simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules,
      exprSimMemDefsTheory.vv_store_bound_stack_word, contextTheory.vv_location_def,
      expr_type_def] >>
    conj_tac
    >- (irule dynamic_word_vv_post >> simp[] >>
        irule zero_convert_child_post >> metis_tac[]) >>
    fs[bodyPtrDefsTheory.ptr_vv_ok_def, read_result_def, return_def,
      bodyPtrDefsTheory.ptr_val_ok_def, venomStateTheory.eval_operand_def,
      ptrDisciplineTheory.op_taint_def, ptrDisciplineTheory.op_prov_def,
      loweringPostsTheory.expr_val_rel_def,
      vyperSubscriptOverlapTheory.expr_accesses_def,
      vyperSubscriptOverlapTheory.accesses_expr_def,
      vyperSubscriptOverlapTheory.reached_functions_def,
      vyperTypeCallGraphTheory.int_calls_expr_def] >>
    first_assum ACCEPT_TAC) >> simp[])
QED

Finalise convert_dynamic_vv_sim_full
