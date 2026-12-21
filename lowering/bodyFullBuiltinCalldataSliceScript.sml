(* The calldata slice uses its scalar child's joint execution. *)
Theory bodyFullBuiltinCalldataSlice
Ancestors exprSimDefs[qualified,ignore_grammar]
  bodyFullBuiltinBytestringCalldataCase bodyFullBuiltinBytestringCalldataRun
  bodyFullBuiltinBytestringCalldataAbort bodyCalldataSliceSource
  gasOutcomeFullBindMods gasExemptCertMods createSizeExit
  bodyPtrBytestringBuiltinsExternalSlice bodyFullPreds bodySimFull stateRelProj
  bodyFullHashKeccakFixed bodyGhostSiteFragment[qualified]
  ctorCallFreeRules[qualified] ctorCallFreeMemory[qualified] loweringShapeDefs[qualified]
  bodyPtrBytestringBuiltinsWindowGhost wordArgsPtr ptrDiscipline localPtrsProps
  reasonCodeResourcesPtr bodyPtrAttributeFields
  valueEncodingDefs vyperValue vyperTypeInvariants exprSimProps exprSimMemDefs
  vyperEvalExprPreservesScopesDom
  bodyFullOfVV bodyFullExprGeneric exprSimCalldataSlice exprSimSource exprSimHyps exprSimHypsDefs exprSimHash
  exprSimUnopComposeProps gasOutcomeFullCompose gasOutcomeFull gasExemptCert
  gasShadowCompileStmtHelpers gasShadowState gasShadow
  exprLowering exprLoweringProps exprSimWordArgs compileEnv context fragExec
  vyperStorageTrace vyperStorageFootprint loweringPosts bodyPtrDefs loweringStateRelDefs
  venomInst venomState
  vyperInterpreter vyperState vyperAST vyperContext list words arithmetic
  bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified]
Libs
  pairLib

Theorem calldata_slice_vv_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty ann n args es.
    (builtin_args_length_ok (CalldataSlice n) (LENGTH args) ==>
      body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin ann (CalldataSlice n) args) es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin ann (CalldataSlice n) args) es
Proof
  rpt gen_tac >> strip_tac >>
  drule_all calldata_slice_body_operand_full >>
  disch_then (qspecl_then [`shadow_func`,`lo`,`func`,`d`,`PG`,`DF`]
    strip_assume_tac) >> gvs[] >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_word >> simp[is_word_type_def]) >>
  rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  `?x sm out.
    lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    compile_slice_calldata x (Lit (n2w n))
      (type_memory_bytes cenv (BaseT (BytesT (Dynamic m)))) sm = (out,sb) /\
    vv = LocatedValue (BaseT (BytesT (Dynamic m))) (mk_ptr out LocMemory)` by
    (qpat_x_assum `compile_expr _ _ (Builtin _ (CalldataSlice n) _) sa = _` mp_tac >>
     simp[compile_calldata_slice_parts] >>
     Cases_on `lower_value compile_expr cenv (expr_type e) e sa` >>
     rename1 `lower_value compile_expr cenv (expr_type e) e sa = (x,sm)` >>
     Cases_on `compile_slice_calldata x (Lit (n2w n))
       (type_memory_bytes cenv (BaseT (BytesT (Dynamic m)))) sm` >>
     gvs[as_ptr_val_def,comp_return_def]) >>
  qpat_x_assum `vv = _` SUBST_ALL_TAC >>
  `gas_shadow_compiles (lower_value compile_expr cenv (expr_type e) e)
     (lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e))` by irule gas_shadow_stmt_lower_value_env >>
  `?ss. lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
     (gas_shadow_expr e) shadow_sa = (x,ss) /\ gas_shadow_state sm ss` by
    (qpat_x_assum `gas_shadow_compiles _ _` (fn th =>
       qpat_assum `gas_shadow_state sa shadow_sa`
         (mp_then Any mp_tac (REWRITE_RULE[gas_shadow_compiles_def] th))) >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e) shadow_sa` >> simp[] >> metis_tac[]) >>
  `compile_slice_calldata x (Lit (n2w n))
      (type_memory_bytes cenv (BaseT (BytesT (Dynamic m)))) ss = (out,shadow_sb)` by
    (qpat_x_assum `compile_expr _ _ (gas_shadow_expr (Builtin _ _ _)) _ = _` mp_tac >>
     simp[gas_shadow_expr_def,gas_shadow_builtin_def,compile_calldata_slice_parts] >>
     Cases_on `compile_slice_calldata x (Lit (n2w n))
       (type_memory_bytes cenv (BaseT (BytesT (Dynamic m)))) ss` >>
     gvs[as_ptr_val_def,comp_return_def,contextTheory.mk_ptr_def]) >>
  `cs_extends sm sb` by
    (qpat_assum `compile_slice_calldata _ _ _ sm = _`
       (mp_then Any strip_assume_tac compile_slice_calldata_stages) >>
     metis_tac[cs_extends_trans]) >>
  `cs_extends ss shadow_sb` by
    (qpat_assum `compile_slice_calldata _ _ _ ss = _`
       (mp_then Any strip_assume_tac compile_slice_calldata_stages) >>
     metis_tac[cs_extends_trans]) >>
  `cs_extends sa sm /\ cs_extends shadow_sa ss` by
    metis_tac[cj 2 compile_expr_grows] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa ss shadow_func` by
    metis_tac[fn_has_code_split] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (drule_then ACCEPT_TAC linked_forced_expr_admissible) >>
  `lower_value compile_expr cenv (BaseT (UintT 256)) e sa = (x,sm)` by
    (qpat_assum `expr_type e = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `lower_value compile_expr (gas_shadow_env T cenv) (BaseT (UintT 256))
     (gas_shadow_expr e) shadow_sa = (x,ss)` by
    (qpat_assum `expr_type e = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e es`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`ss`,`x`,`s0`,`G0`,`tn0`]
    mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  `eval_expr cx (Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e]) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v mid. ((case builtin_result cx mid.accounts (BaseT (BytesT (Dynamic m)))
                    (CalldataSlice n) [expr_type e] [v] of
                  INL r => INL (Value r) | INR ex => INR ex),mid))` by
    (irule eval_expr_unary_builtin_action >>
     simp[precompile_builtin_def,builtin_args_length_ok_def,
       is_self_codesize_def]) >>
  pop_assum SUBST1_TAC >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all >> rpt conj_tac
  >- simp[storage_trace_frame_def]
  >~ [`storage_trace_frame (bind _ _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame,storage_trace_frame_read_result])
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qexistsl_tac [`mid`,`t`,`v`] >> gvs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `\H res ee G' tn' t. childQ H res ee G' tn' t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      conj_tac >- simp[] >>
      simp[Abbr `childR`] >> rpt strip_tac >> Cases_on `res` >>
      gvs[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def,
          stmtSimPropsTheory.expr_exit_INR_type]) >>
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by gvs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> childQ H res mid G1 tn1 t /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [Abbr `childQ`] >> strip_tac >>
  disj1_tac >> goal_assum (drule_at Any) >> simp[] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx e es sa sm s0 mid v x t /\
    expr_store_bound cx (expr_type e) v x t /\
    alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (post_value_type cenv e) v x G1 tn1 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> childQ H res mid G1 tn1 t /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> BETA_TAC >> strip_tac >> gvs[]) >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ e es` kall_tac >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` kall_tac >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  `bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    (qpat_assum `!tail. bind (eval_expr cx e) _ _ = _`
       (qspec_then `[]` mp_tac) >>
     qpat_assum `res = INL v` mp_tac >>
     qpat_assum `mid with gas_obs := [] = mid` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rw[]) >>
  `value_has_type (BaseTV (UintT 256)) v` by
    (drule_all linked_forced_expr_type_sound >>
     simp[evaluate_type_def]) >>
  `?a. v = IntV (&a) /\ a < 2 ** 256` by
    (Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
     `?m. i = &m` by (qexists_tac `Num i` >> intLib.COOPER_TAC) >> gvs[]) >>
  qpat_x_assum `v = IntV _` SUBST_ALL_TAC >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    metis_tac[linked_word_lower_value_fresh] >>
  `eval_operand x t = SOME (n2w a)` by
    (drule expr_post_word_operand >>
     simp[evaluate_type_def,is_word_type_def,
          loweringSliceTheory.word_value_def,
          valueEncodingTheory.val_to_w256_def,integer_wordTheory.i2w_pos]) >>
  `op_prov G1 x = NONE /\ op_taint tn1 x = {}` by
    fs[ptr_val_ok_def] >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx mid t /\
   storage_well_formed_on cx mid (FST (storage_trace_horizon mid.storage_trace))` by
    fs[expr_post_def] >>
  `ctx_has_dalloca ctx ==>
    t.vs_alloca_next + pending_alloca_size func t <= w2n t.vs_initial_fmp` by
    (drule stateRelProjTheory.stmt_state_rel_fmp_room >>
     simp[fmp_room_def] >> decide_tac) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `context_well_typed cx` by fs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by
    (qpat_assum `lower_value compile_expr cenv (expr_type e) e sa = _`
       (mp_then Any strip_assume_tac (cj 2 compile_expr_grows)) >> simp[]) >>
  `!z. not_fresh_at sa z ==> not_fresh_at sm z` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    (qpat_assum `local_ptrs_reserved cenv sa` mp_tac >>
     qpat_assum `!z. not_fresh_at sa z ==> _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[local_ptrs_reserved_def] >> metis_tac[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sm x)` by
    (conj_tac >> rpt strip_tac >>
     qpat_assum `!z. not_fresh_at sa z ==> _` irule >> simp[]) >>
  `type_memory_bytes cenv (BaseT (BytesT (Dynamic m))) = 32+32*word_size m` by
    simp_tac bool_ss [type_memory_bytes_def,vfmConstantsTheory.word_size_def,
      arithmeticTheory.MULT_COMM] >>
  `32+32*word_size m < 2 ** 64` by
    (qpat_assum `type_memory_bytes cenv (BaseT (BytesT (Dynamic m))) = _`
       (once_rewrite_tac o single o SYM) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[expr_body_pre_mods_def,allocLimitsTheory.alloc_limits_expr_def,
          allocLimitsTheory.type_alloc_ok_def,is_word_type_def]) >>
  `n <= 32*word_size m` by
    (irule LESS_EQ_TRANS >> qexists_tac `m` >>
     simp[valueTypingMemoryPropsTheory.word_size_capacity]) >>
  `word_size n <= word_size m` by
    (irule word_size_monotone >> simp[]) >>
  `32+32*word_size m < dimword (:256)` by
    (qpat_assum `32+32*word_size m < 2 ** 64` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[dimword_def] >> decide_tac) >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame,storage_trace_frame_read_result]) >>
  `?observations. mid.storage_trace = es.storage_trace ++ observations` by
    (drule_all storage_trace_frame_prefix >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >> pop_assum mp_tac >>
     qpat_assum `mid.storage_trace = es.storage_trace ++ observations` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rw[] >>
     metis_tac[valid_horizon_append]) >>
  Cases_on `a+n < dimword (:256) /\ a+n <= LENGTH cx.txn.calldata`
  >- suspend "success" >>
  `alloca_inv t /\ t.vs_call_ctx.cc_calldata = cx.txn.calldata` by
    (drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
     drule_then assume_tac stmt_state_rel_state_rel >>
     drule_then mp_tac state_rel_call_ctx_rel >>
     simp[call_ctx_rel_def]) >>
  `LENGTH t.vs_call_ctx.cc_calldata < dimword (:256)` by
    fs[context_well_typed_def,dimword_def] >>
  `dimword (:256) <= a+n \/ LENGTH cx.txn.calldata < a+n` by decide_tac >>
  `dimword (:256) <= a+n \/ LENGTH t.vs_call_ctx.cc_calldata < a+n` by
    simp[] >>
  mp_tac (Q.INST [`start` |-> `x`,`sa` |-> `sm`,`s` |-> `t`,
    `G` |-> `G1`,`tn` |-> `tn1`,`N` |-> `32+32*word_size m`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    bytestring_calldata_full_abort) >>
  (impl_tac >- (fs[dimword_def,context_well_typed_def] >> decide_tac)) >>
  disch_then (qx_choose_then `u` (qx_choose_then `HG`
    (qx_choose_then `tm` assume_tac))) >>
  `?errstr. builtin_result cx mid.accounts (BaseT (BytesT (Dynamic m)))
      (CalldataSlice n) [BaseT (UintT 256)] [IntV (&a)] =
      INR (Error (RuntimeError errstr))` by
    (Cases_on `2 ** 256 <= a+n`
     >- (qexists_tac `"calldata slice overflow"` >>
         simp[builtin_result_def,vyperContextTheory.evaluate_builtin_def,
           evaluate_calldata_slice_uint]) >>
     qexists_tac `"evaluate_slice range"` >>
     simp[builtin_result_def,vyperContextTheory.evaluate_builtin_def,
       evaluate_calldata_slice_uint] >> gvs[dimword_def] >> decide_tac) >>
  irule (Q.INST [`r` |-> `Abort Revert_abort u`,
    `res` |-> `INR (Error (RuntimeError errstr))`,`ee` |-> `mid`,
    `G'` |-> `HG`,`tn'` |-> `tm`] gas_outcome_full_mods_exit) >>
  simp[exit_result_def,exprSimDefsTheory.expr_exit_def,
       exprSimDefsTheory.halt_exit_def] >>
  qexistsl_tac [`HG`,`errstr`,`mid`,`tm`,`u`] >>
  simp[exprSimDefsTheory.halt_exit_def]
QED

Resume calldata_slice_vv_sim_full[success]:
  mp_tac (bytestring_calldata_full_run_resources |>
    Q.INST_TYPE [`:'a` |-> `:256`, `:'b` |-> `:256`] |>
    Q.INST [`start` |-> `x`,`sa` |-> `sm`,`es` |-> `mid`,
      `s` |-> `t`,`G` |-> `G1`,`tn` |-> `tn1`,
      `H0` |-> `storage_trace_horizon mid.storage_trace`,
      `N` |-> `32+32*word_size m`,
      `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]) >>
  (impl_tac >- (fs[dimword_def] >> decide_tac)) >>
  disch_then (qx_choose_then `p` (qx_choose_then `w` (qx_choose_then `z`
    (qx_choose_then `HG` (qx_choose_then `tm` strip_assume_tac))))) >>
  qpat_x_assum `out = Var p` SUBST_ALL_TAC >>
  `val_in_memory (BaseTV (BytesT (Dynamic m)))
    (BytesV (TAKE n (DROP a cx.txn.calldata))) (w2n w) z.vs_memory` by
    fs[valueEncodingDefsTheory.val_in_memory_def] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    ghost_inv_at (DF H) lo d cenv cx mid HG tm z` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     `stmt_state_rel H ctx func cenv cx mid t` by fs[expr_post_def] >>
     `local_ptrs_rel func cenv mid.scopes t` by
       (drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >> simp[]) >>
     `stor_taint_ok_at (DF H) tn1 t` by fs[ghost_inv_at_def] >>
     `stor_taint_ok_at (DF H) tm z` by fs[stor_taint_ok_at_def] >>
     irule ghost_inv_at_local_window_transport >> simp[] >>
     qexistsl_tac [`G1`,`mid`,`func`,`t`,`sm`,`tn1`] >> simp[] >>
     rpt strip_tac >> first_x_assum drule_all >> simp[]) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`HG`,`mid`,
    `INL (Value (BytesV (TAKE n (DROP a cx.txn.calldata))))`,`z`,`tm`] >>
  simp[builtin_result_def,vyperContextTheory.evaluate_builtin_def,
       evaluate_calldata_slice_uint,GSYM dimword_def] >>
  conj_tac
  >- (qpat_assum `a+n < dimword (:256) /\ a+n <= LENGTH cx.txn.calldata`
        (mp_tac o CONJUNCT1) >> simp[NoAsms, dimword_def, GSYM NOT_LESS]) >>
  qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
    expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx mid t /\
   storage_well_formed_on cx mid (FST H)` by fs[expr_post_def] >>
  `stmt_state_rel H ctx func cenv cx mid z` by
    (qpat_assum `!H'. stmt_state_rel H' ctx func cenv cx mid t ==> _`
      (qspec_then `H` match_mp_tac) >> first_assum ACCEPT_TAC) >>
  `local_ptrs_rel func cenv mid.scopes z` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx mid z`
      (mp_tac o MATCH_MP stmt_state_rel_local_ptrs_alloca) >> simp[]) >>
  qpat_assum `compile_slice_calldata _ _ _ sm = _`
    (mp_then Any strip_assume_tac slice_calldata_shape) >>
  qabbrev_tac `ai = mk_inst (sm.cs_next_id+7) ALLOCA
    [Lit (n2w (32+32*word_size m))]
    [STRING #"%" (toString (sm.cs_next_var+6))]` >>
  `MEM ai (fn_insts func)` by
    (qpat_assum `fn_has_code sm sb func`
       (strip_assume_tac o REWRITE_RULE[fn_has_code_def]) >>
     rename1 `lookup_block sb.cs_current_bb func.fn_blocks = SOME code` >>
     qspecl_then [`sb.cs_current_bb`,`func`,`code`,`ai`]
       match_mp_tac lookup_block_fn_insts >> simp[] >>
     qpat_assum `isPREFIX sb.cs_current_insts code.bb_instructions`
       (strip_assume_tac o REWRITE_RULE[rich_listTheory.IS_PREFIX_APPEND]) >>
     fs[Abbr `ai`,MEM_APPEND] >> metis_tac[]) >>
  `alloca_inv z` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx mid z`
      (mp_tac o MATCH_MP stmt_state_rel_local_ptrs_alloca) >> simp[]) >>
  `!nm lb len. local_region cenv mid.scopes z nm lb len ==>
    regions_disjoint (w2n w) (32+32*word_size m) lb len` by
    (rpt strip_tac >>
     qspecl_then [`func`,`cenv`,`mid.scopes`,`z`,`ai`,
       `STRING #"%" (toString (sm.cs_next_var+6))`,`w2n w`,
       `32+32*word_size m`,`nm`,`lb`,`len`]
       match_mp_tac local_ptrs_rel_alloca_disjoint >>
     simp[Abbr `ai`,mk_inst_def] >>
     irule local_ptrs_reserved_fresh >> qexists_tac `sm` >> simp[]) >>
  `vv_post H ctx func cenv cx
     (Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e])
     mid sm sb t mid (Value (BytesV (TAKE n (DROP a cx.txn.calldata))))
     (LocatedValue (BaseT (BytesT (Dynamic m)))
       (mk_ptr (Var p) LocMemory)) z` by
    (`z = z with vs_inst_idx := z.vs_inst_idx` by
       simp[venom_state_component_equality] >>
     pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
     irule (SIMP_RULE (srw_ss()) [expr_type_def]
       (Q.SPECL [`func`,`cenv`,`cx`,
         `Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e]`]
         slice_calldata_vv_post)) >>
     simp[expr_type_def,mk_ptr_def,eval_operand_def] >>
     conj_tac
     >- (rpt strip_tac >> first_x_assum irule >>
         qexists_tac `aid` >> simp[]) >>
     qexists_tac `sm.cs_next_id+7` >> simp[] >>
     rpt strip_tac >>
     qpat_assum `local_region cenv mid.scopes z nm lb len` mp_tac >>
     qpat_assum `!nm lb len. local_region cenv mid.scopes z nm lb len ==> _`
       (qspecl_then [`nm`,`lb`,`len`] mp_tac) >>
     POP_ASSUM_LIST (K all_tac) >>
     rewrite_tac[Q.SPECL [`32*word_size m`,`32`] ADD_COMM] >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx)
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = _`
       (mp_then Any mp_tac (CONV_RULE (DEPTH_CONV ETA_CONV)
         forced_eval_expr_preserves_scopes_dom)) >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- metis_tac[]) >> simp[]) >>
  `wb_frame cenv es mid sa s0 t` by
    (qpat_assum `expr_post H _ _ _ _ e es sa sm s0 mid _ x t`
      (mp_then Any ACCEPT_TAC expr_post_frame)) >>
  `(~expr_has_effect
      (Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e]) ==>
    pure_frame cenv func es sa s0 t)` by
    (simp[expr_has_effect_thm] >> strip_tac >>
     qpat_assum `expr_post H _ _ _ _ e es sa sm s0 mid _ x t`
       (mp_then Any mp_tac expr_post_pure_frame) >> simp[]) >>
  conj_tac
  >- (irule vv_post_prefix_frame >>
      qpat_assum `vv_post H _ _ _ _ _ mid sm _ t mid _ _ z` (irule_at Any) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `LENGTH (TAKE n (DROP a cx.txn.calldata)) = n` by simp[LENGTH_TAKE_EQ] >>
  `val_wf (BaseTV (BytesT (Dynamic m)))
    (BytesV (TAKE n (DROP a cx.txn.calldata)))` by
    (simp[val_wf_def,valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  `val_store_size (BaseTV (BytesT (Dynamic m)))
     (BytesV (TAKE n (DROP a cx.txn.calldata))) = 32+32*word_size n` by
    simp[val_store_size_def] >>
  `evaluate_type (get_tenv cx) (BaseT (BytesT (Dynamic m))) =
     SOME (BaseTV (BytesT (Dynamic m)))` by
    (qpat_assum `32+32*word_size m < dimword(:256)` mp_tac >>
     qpat_assum `m < _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[evaluate_type_def,type_slot_size_def,dimword_def] >> decide_tac) >>
  `ptr_mem_ok cx (BaseT (BytesT (Dynamic m)))
    (BytesV (TAKE n (DROP a cx.txn.calldata))) (Var p) HG tm z` by
    (irule clean_memory_representation_ptr >>
     qexistsl_tac [`w`,`32+32*word_size m`,`BaseTV (BytesT (Dynamic m))`] >>
     simp[val_footprint_def] >> rpt strip_tac >>
     qpat_assum `!i. w2n w <= i /\ i < w2n w+32+n ==> _` irule >> simp[]) >>
  `ptr_vv_ok cx (BaseT (BytesT (Dynamic m)))
    (Value (BytesV (TAKE n (DROP a cx.txn.calldata))))
    (LocatedValue (BaseT (BytesT (Dynamic m))) (mk_ptr (Var p) LocMemory))
    mid HG tm z` by
    (irule ptr_vv_ok_memory >>
     simp[mk_ptr_def,read_result_def,return_def] >>
     qpat_assum `ptr_covers HG tm p z _`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[ptr_covers_def])) >>
  `ptr_buf_ok cenv
    (Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e]) (Var p) HG z` by
    (qpat_assum `ptr_covers HG tm p z _` mp_tac >>
     qpat_assum `type_memory_bytes cenv (BaseT (BytesT (Dynamic m))) = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     rw[ptr_covers_def,ptr_buf_ok_def,eval_operand_def,
        lowered_value_type_def,expr_type_def] >> gvs[] >>
     qexistsl_tac [`b`,`sz'`] >> simp[] >> decide_tac) >>
  `vv_store_bound cx (BaseT (BytesT (Dynamic m))) (BaseT (BytesT (Dynamic m)))
    mid (Value (BytesV (TAKE n (DROP a cx.txn.calldata))))
    (LocatedValue (BaseT (BytesT (Dynamic m))) (mk_ptr (Var p) LocMemory)) z` by
    (qpat_assum `evaluate_type (get_tenv cx) (BaseT (BytesT (Dynamic m))) = _` mp_tac >>
     qpat_assum `w2n w+(32+32*word_size m) <= z.vs_alloca_next` mp_tac >>
     qpat_assum `lookup_var p z = SOME w` mp_tac >>
     qpat_assum `LENGTH (TAKE n (DROP a cx.txn.calldata)) = n` mp_tac >>
     qpat_assum `word_size n <= word_size m` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     rw[vv_store_bound_def,mk_ptr_def,read_result_def,return_def,
        eval_operand_def,val_store_size_def,
        valueEncodingTheory.type_memory_size_def] >> decide_tac) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 HG tm` by
    (irule (Q.INST_TYPE [`:'b` |-> `:256`] ghost_kept_at_wb_trans) >>
     qpat_assum `ghost_kept_at lo cenv mid sm G1 tn1 t HG tm` (irule_at Any) >>
     qpat_assum `stmt_state_rel H ctx func cenv cx es s0` (irule_at Any) >>
     qpat_assum `wb_frame cenv es mid sa s0 t` (irule_at Any) >>
     simp[]) >>
  `ctor_immutable_kept lo [] cenv cx t tn1 z tm` by
    (simp[ctor_immutable_kept_def] >> rpt strip_tac >>
     qpat_assum `mem_bytes_at 0 lo z.vs_memory = _`
       (mp_tac o CONJUNCT1 o
         MATCH_MP valueEncodingProofsTheory.mem_bytes_at_agree_window o SYM) >>
     simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo
    (expr_accesses cenv.ce_modules
      (Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e]))
    cenv cx s0 tn0 z tm` by
    (simp[vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperSubscriptOverlapTheory.risky_builtin_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperTypeCallGraphTheory.int_calls_expr_def] >>
     qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) _ _ _ _ _ _`
       (fn th => qpat_assum `ctor_immutable_kept lo [] _ _ _ _ _ _`
         (mp_tac o MATCH_MP ctor_immutable_kept_append o CONJ th)) >>
     simp[vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.reached_functions_def]) >>
  `ghost_sites_placed ctx HG z` by
    (`alloca_inv t` by
       (qpat_assum `stmt_state_rel H ctx func cenv cx mid t`
          (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
       (rewrite_tac[loweringShapeDefsTheory.added_insts_def,
                    GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
        mp_tac (Q.INST [`P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts sm)`, `s` |-> `sm`,
          `a` |-> `x`, `b` |-> `Lit (n2w n)`,
          `sz` |-> `type_memory_bytes cenv (BaseT (BytesT (Dynamic m)))`]
          ctorCallFreeMemoryTheory.outcomes_free_compile_slice_calldata) >>
        simp[ctorCallFreeRulesTheory.state_inst_suffix_def,rich_listTheory.DROP_LENGTH_NIL]) >>
     qpat_assum `!D. gas_origin_ptr_path F _ (t,G1,tn1) [] (OK z,HG,tm)`
       (qspec_then `DF H` (fn path =>
          let
            val rule = REWRITE_RULE [GSYM AND_IMP_INTRO]
              bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment
            val tail = PART_MATCH (fst o dest_imp) rule (concl path)
          in
            mp_tac (MP (Q.INST [`sa` |-> `sm`, `sb` |-> `sb`,
              `mods` |-> `mods`, `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path)
          end)) >>
     simp[]) >>
  fs[expr_type_def,post_value_type_def,lowered_value_type_def,mk_ptr_def,
     vv_location_def,is_bytestring_type_def] >>
  drule_then ACCEPT_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp
QED

Finalise calldata_slice_vv_sim_full

Theorem calldata_slice_expr_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty ann n args es.
    (builtin_args_length_ok (CalldataSlice n) (LENGTH args) ==>
      body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin ann (CalldataSlice n) args) es ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin ann (CalldataSlice n) args) es
Proof
  rpt gen_tac >> strip_tac >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin ann (CalldataSlice n) args) es` by
    (irule calldata_slice_vv_sim_full >> simp[] >>
     qexistsl_tac [`env`,`exps`,`mods`,`tops`] >> simp[]) >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  disch_then (strip_assume_tac o MATCH_MP calldata_slice_typing) >> gvs[] >>
  qabbrev_tac `slice = Builtin (BaseT (BytesT (Dynamic m))) (CalldataSlice n) [e]` >>
  `alloc_limits_expr cenv slice` by fs[expr_body_pre_mods_def] >>
  `type_memory_bytes cenv (BaseT (BytesT (Dynamic m))) =
       32 + 32 * word_size m` by
    simp_tac bool_ss [type_memory_bytes_def,vfmConstantsTheory.word_size_def,MULT_COMM] >>
  `32 + 32 * word_size m < 2 ** 64` by
    (drule alloc_limits_expr_type_alloc_ok >>
     simp[Abbr `slice`,expr_type_def,allocLimitsTheory.type_alloc_ok_def,is_word_type_def]) >>
  `expr_type slice = BaseT (BytesT (Dynamic m))` by simp[Abbr `slice`,expr_type_def] >>
  `post_value_type cenv slice = BaseT (BytesT (Dynamic m))` by simp[Abbr `slice`,expr_type_def] >>
  `evaluate_type (get_tenv cx) (BaseT (BytesT (Dynamic m))) =
       SOME (BaseTV (BytesT (Dynamic m)))` by
    (simp[evaluate_type_def,type_slot_size_def,dimword_def] >>
     qpat_assum `32 + 32 * word_size m < 2 ** 64` mp_tac >>
     simp[NoAsms] >> decide_tac) >>
  `!rt. evaluate_type (get_tenv cx) (post_value_type cenv slice) = SOME rt /\
        ~is_word_type (post_value_type cenv slice) ==>
        type_memory_bytes cenv (post_value_type cenv slice) = type_memory_size rt /\
        type_memory_size rt < 2 ** 64` by
    (simp[valueEncodingTheory.type_memory_size_def] >>
     qpat_assum `32 + 32 * word_size m < 2 ** 64` mp_tac >>
     simp[NoAsms] >> decide_tac) >>
  `!gs tv ee v. eval_expr cx slice (es with gas_obs := gs) = (INL tv,ee) /\
      read_result cx tv ee = (INL v,ee) ==>
      value_has_type (BaseTV (BytesT (Dynamic m))) v` by
    (rpt gen_tac >> strip_tac >>
     `bind (eval_expr cx slice) (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
       simp[bind_def] >>
     drule_all linked_forced_expr_type_sound >> simp[]) >>
  `evaluate_type (get_tenv cx) (post_value_type cenv slice) =
       SOME (BaseTV (BytesT (Dynamic m)))` by simp[] >>
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule_at (Pat `expr_vv_sim_full _ _ _ _ _ _ _`) expr_sim_full_of_vv_with_unwrap_owner >>
  disch_then (qspec_then `BaseTV (BytesT (Dynamic m))`
    (qspecl_then [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`] mp_tac)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED
