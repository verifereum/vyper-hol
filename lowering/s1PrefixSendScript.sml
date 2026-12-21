(* Request-prefix companion to bodyFullSend. *)
Theory s1PrefixSend
Ancestors
  s1PrefixPreds bodyFullSend s1PrefixDefs s1PrefixWordArgs bodyFullWordArgs
  s1PrefixSendArgTypes s1PrefixSendCallTail s1PrefixOfVV s1PrefixCompose
  bodyFullHashKeccakFixed fragGasOriginPtrExec exprBodyPreProps exprSimSend
  gasShadow gasShadowState fragExec compileEnv list vyperState
  vyperStorageTrace vyperStorageFootprint s1PrefixProps exprSimWordArgs
  exprSimPrecompiles exprSimDefs bodyPtrDefs venomState vyperValue
  bodyInvCodeProps bodyFullSendSource gasOutcomeFull
  bodyFullPredsMods[qualified] contractInvContextProps[qualified]
  exprLoweringProps loweringShapeDefs bodyFullAllocaFresh bodyAppendLocalSource[qualified]

Theorem send_expr_sim_prefix:
  !DF lo d ctx shadow_ctx PG func shadow_func tops cenv cx env ty ann
   has_gas args dflt es.
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_body_pre cenv cx env (Call ann (Send has_gas) args dflt) es /\
  body_exprs_full_ok cx args /\
  body_exprs_prefix_ok cx args ==>
  expr_sim_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Call ann (Send has_gas) args dflt) es
Proof
  rpt gen_tac >> strip_tac >>
  drule send_pre_types >> strip_tac >> gvs[] >>
  drule expr_body_pre_static_facts >> strip_tac >>
  `!e ee. MEM e args /\ expr_sim_inv cenv cx env ee ==>
       expr_body_pre cenv cx env e ee /\ is_word_type (expr_type e)` by
    (rpt strip_tac >- metis_tac[expr_body_pre_send_arg] >> fs[EVERY_MEM]) >>
  drule_all body_inv_expr_body_pre_mods >> strip_tac >>
  `!e ee. MEM e args /\ expr_sim_inv_mods [(NONE,tops)] cenv cx env ee ==>
       expr_body_pre_mods [(NONE,tops)] cenv cx env e ee /\ is_word_type (expr_type e)` by
    metis_tac[send_full_member_pre] >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  `wb_args_shape cenv expr_type args` by
    (rewrite_tac[wb_args_shape_def] >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!e ee. MEM e args /\ expr_sim_inv_mods _ _ _ _ ee ==> _`
       (qspecl_then [`e`,`es`] mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     drule_all_then ACCEPT_TAC bodyAppendLocalSourceTheory.expr_body_pre_mods_lower_value_word_shape) >>
  drule (iffLR bodySimTheory.body_inv_split_def) >> strip_tac >>
  drule (iffLR bodySimTheory.cenv_module_pins_split_def) >> strip_tac >>
  drule contract_inv_cenv_modules >> strip_tac >>
  drule contractInvContextPropsTheory.contract_inv_singleton_source_modules >> strip_tac >>
  `body_exprs_full_ok_mods [(NONE,tops)] [] cx args` by
    simp[bodyFullPredsModsTheory.body_expr_full_ok_mods_singleton] >>
  drule (iffLR bodyFullShadowBodyInvTheory.shadow_body_inv_split_def) >> strip_tac >>
  rewrite_tac[expr_sim_prefix_def, expr_sim_full_pre_def] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_assum `lower_value _ _ _ (Call _ _ _ _) _ = _`
    (strip_assume_tac o MATCH_MP lower_value_send) >>
  qpat_assum `lower_value _ _ _ (gas_shadow_expr _) _ = _`
    (strip_assume_tac o MATCH_MP lower_value_send o REWRITE_RULE [gas_shadow_expr_def]) >>
  qpat_assum `compile_expr _ _ (Call _ _ args _) sa = _`
    (mp_then Any mp_tac compile_expr_send) >>
  simp[] >> strip_tac >>
  `MAP expr_type (MAP gas_shadow_expr args) = MAP expr_type args` by
    simp[MAP_MAP_o, combinTheory.o_DEF, ETA_AX] >>
  qpat_assum `compile_expr _ _ (Call _ _ (MAP _ _) _) shadow_sa = _`
    (mp_then Any mp_tac compile_expr_send) >>
  simp[] >> strip_tac >>
  rename1 `lower_word_args _ _ (MAP gas_shadow_expr args) shadow_sa = (_,shadow_sm)` >>
  `gas_shadow_compiles (lower_word_args cenv expr_type args)
     (lower_word_args (gas_shadow_env T cenv) expr_type (MAP gas_shadow_expr args))` by
    simp[gas_shadow_compiles_lower_word_args] >>
  qpat_x_assum `gas_shadow_compiles _ _`
    (qspecl_then [`sa`,`shadow_sa`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
  simp[] >> strip_tac >>
  `cs_extends sa sm /\ cs_extends shadow_sa shadow_sm` by
    (conj_tac >> irule (cj 1 (REWRITE_RULE [exprLoweringPropsTheory.ci_mono_def]
                              ci_mono_lower_word_args)) >> metis_tac[]) >>
  `cs_extends sm sb /\ cs_extends shadow_sm shadow_sb` by
    metis_tac[compile_send_mono, ci_mono_def] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\
   fn_has_code shadow_sa shadow_sm shadow_func` by metis_tac[fn_has_code_split] >>
  qpat_assum `compile_send addr_op val_op gas_op sm = ((),sb)`
    (qx_choosel_then [`arg_buf`,`sm1`,`ret_buf`,`sm2`,`success`,`call_end`]
      strip_assume_tac o MATCH_MP compile_send_buffer_tail) >>
  `ci_mono sa sm` by metis_tac[ci_mono_lower_word_args] >>
  `ci_mono sm sm1 /\ ci_mono sm1 sm2` by
    metis_tac[ci_mono_compile_alloc_buffer, pairTheory.SND] >>
  `cs_extends sm2 sb` by (drule_all send_tail_shape >> simp[]) >>
  fs[ci_mono_def] >>
  `fn_has_code sm sm1 func /\ fn_has_code sm1 sm2 func /\ fn_has_code sm2 sb func` by
    metis_tac[fn_has_code_mid, cs_extends_trans, cs_extends_refl] >>
  suspend "operands"
QED

Resume send_expr_sim_prefix[operands]:
  (* Argument requests use the list prefix; the full list post is only
     needed when the source reaches the Send continuation. *)
  `bind (eval_expr cx (Call NoneT (Send has_gas) args dflt)) (read_result cx) =
   bind (eval_exprs cx args) (\vs. bind (eval_send cx has_gas vs) (read_result cx))` by
    (pure_rewrite_tac[FUN_EQ_THM] >> gen_tac >>
     Cases_on `bind (eval_expr cx (Call NoneT (Send has_gas) args dflt))
       (read_result cx) x` >>
     drule_all (CONV_RULE (DEPTH_CONV ETA_CONV) eval_expr_send_cases) >>
     strip_tac >> gvs[bind_def]) >>
  pop_assum (pure_rewrite_tac o single) >>
  `lower_word_args (gas_shadow_env T cenv) expr_type (MAP gas_shadow_expr args) shadow_sa =
     (addr_op::val_op::(if has_gas then [gas_op] else []),shadow_sm)` by metis_tac[] >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 (eval_exprs cx args) (es,s0,G0,tn0)` by
    (irule lower_word_args_by_type_prefix >>
     qpat_assum `lower_word_args _ _ args sa = _` (irule_at Any) >>
     qpat_assum `gas_shadow_state sm shadow_sm` (irule_at Any) >>
     qpat_assum `gas_shadow_state sa shadow_sa` (irule_at Any) >>
     qpat_assum `body_inv _ _ _ _` (irule_at Any) >>
     qpat_assum `body_const_cells_agree _ _ _ _` (irule_at Any) >>
     qpat_assum `gas_shadow_function _ _` (irule_at Any) >>
     qpat_assum `return_buf_frame _ _ _ _` (irule_at Any) >>
     simp[] >> rpt strip_tac >> fs[EVERY_MEM] >> metis_tac[]) >>
  irule gas_prefix_full_bind_replay >>
  (* The operand simulation is linked, but the replay uses singleton gas. *)
  qpat_assum `cenv.ce_modules = [(NONE,tops)]` (fn pin =>
    qpat_assum `lower_word_args cenv _ args sa = _`
      (mp_then Any (irule_at Any o REWRITE_RULE [pin, GSYM gas_outcome_full_singleton_def])
        lower_word_args_by_type_sim_full)) >>
  qpat_assum `gas_shadow_state sm shadow_sm` (irule_at Any) >>
  qpat_assum `gas_shadow_state sa shadow_sa` (irule_at Any) >>
  qpat_assum `body_const_cells_agree _ _ _ _` (irule_at Any) >>
  qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
  qpat_assum `gas_shadow_function _ _` (irule_at Any) >>
  qpat_assum `return_buf_frame _ _ _ _` (irule_at Any) >>
  simp[evaluate_storage_trace_frame, evaluate_requests_outcomes_frame,
       storage_trace_frame_bind_all, storage_trace_frame_send, storage_trace_frame_read_result] >>
  qexists `tops` >> simp[] >>
  conj_tac >- (rpt strip_tac >> fs[EVERY_MEM]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac
  >- (rpt gen_tac >> rename1 `_ ==> ISR res` >> Cases_on `res` >> simp[wb_args_exit_def]) >>
  suspend "call"
QED

Resume send_expr_sim_prefix[call]:
  qx_genl_tac [`marks`,`vs`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  `LIST_REL (\e v. ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
                       value_has_type tv v) args vs` by
    (irule send_eval_args_typed >>
     qpat_assum `expr_body_pre _ _ _ (Call _ _ _ _) _` (irule_at Any) >>
     qpat_assum `!tail. eval_exprs _ _ _ = _` (qspec_then `[]` (irule_at Any))) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid t /\ storage_well_formed_on cx mid (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (strip_assume_tac o PURE_REWRITE_RULE [typed_args_post_def]) >>
     simp[]) >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  pure_rewrite_tac[typed_args_post_def] >> strip_tac >>
  `~t.vs_halted` by
    (drule gas_origin_ptr_path_exec >> simp[exit_result_def]) >>
  `local_ptrs_reserved cenv sm /\ local_ptrs_reserved cenv sm1` by
    metis_tac[local_ptrs_reserved_next_var] >>
  `(!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==>
      not_fresh_at sm p /\ not_fresh_at sm1 p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==>
      not_fresh_at sm p /\ not_fresh_at sm1 p)` by
    metis_tac[not_fresh_at_mono] >>
  `?H. valid_horizon cx st0 H mid.storage_trace` by
    (qexists `storage_trace_horizon mid.storage_trace` >> simp[]) >>
  mp_tac (Q.INST [`n` |-> `0`, `a` |-> `sm`, `b` |-> `sm1`, `s` |-> `t`,
     `es` |-> `mid`, `G` |-> `G1`, `tn` |-> `tn1`, `buf` |-> `arg_buf`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] alloc_buffer_full_path) >>
  impl_tac >- (simp[] >> qexists `storage_trace_horizon mid.storage_trace` >> simp[]) >>
  disch_then (qx_choosel_then [`ap`,`arg_off`,`t1`,`Ga`,`tna`,`alloc1`] strip_assume_tac) >>
  mp_tac (Q.INST [`n` |-> `0`, `a` |-> `sm1`, `b` |-> `sm2`, `s` |-> `t1`,
     `es` |-> `mid`, `G` |-> `Ga`, `tn` |-> `tna`, `buf` |-> `ret_buf`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] alloc_buffer_full_path) >>
  impl_tac >- (simp[] >> qexists `storage_trace_horizon mid.storage_trace` >> simp[]) >>
  disch_then (qx_choosel_then [`rp`,`ret_off`,`t2`,`Gb`,`tnb`,`alloc2`] strip_assume_tac) >>
  `eval_operand ret_buf.buf_operand t2 = SOME ret_off /\ op_taint tnb ret_buf.buf_operand = {} /\
   eval_operand arg_buf.buf_operand t1 = SOME arg_off /\ op_taint tna arg_buf.buf_operand = {}` by
    fs[ptr_covers_def] >>
  suspend "allocated_call"
QED

Resume send_expr_sim_prefix[allocated_call]:
  `!operand. (!p. operand = Var p ==> not_fresh_at sm p) ==>
     eval_operand operand t2 = eval_operand operand t /\ op_taint tnb operand = op_taint tn1 operand` by
    (rpt strip_tac >>
     `!p. operand = Var p ==> not_fresh_at sm1 p` by
       (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
        qexists `sm` >> simp[]) >>
     qpat_assum `!a. _ ==> eval_operand a t2 = eval_operand a t1 /\ _`
       (qspec_then `operand` (drule_then strip_assume_tac)) >>
     qpat_assum `!a. _ ==> eval_operand a t1 = eval_operand a t /\ _`
       (qspec_then `operand` (drule_then strip_assume_tac)) >> simp[]) >>
  `eval_operand arg_buf.buf_operand t2 = SOME arg_off /\ op_taint tnb arg_buf.buf_operand = {}` by
    (qpat_assum `!a. _ ==> eval_operand a t2 = eval_operand a t1 /\ _`
       (qspec_then `arg_buf.buf_operand` mp_tac) >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> stmt_state_rel _ _ _ _ _ _ t2 /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
  `allocas_from lo t2` by fs[ghost_inv_at_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t2` by
    (drule stmt_state_rel_allocas_below_fmp >> simp[]) >>
  `lookup_var ap t2 = SOME arg_off` by
    (qpat_assum `arg_buf.buf_operand = Var ap` (fn arg =>
     qpat_assum `eval_operand arg_buf.buf_operand t2 = SOME arg_off`
       (ACCEPT_TAC o REWRITE_RULE [arg, eval_operand_def]))) >>
  drule_all lower_word_args_shape_ready >> strip_tac >>
  `LENGTH vs = (if has_gas then 3 else 2)` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `LENGTH args = LENGTH vs` kall_tac >>
  rewrite_tac[gas_prefix_full_bind_read_result] >>
  Cases_on `has_gas` >>
  qpat_x_assum `LENGTH args = _` mp_tac >>
  qpat_x_assum `LENGTH vs = _` mp_tac >>
  simp[LENGTH_EQ_NUM_compute] >> strip_tac >> strip_tac >>
  gvs[cj 1 evaluate_type_def] >>
  irule gas_prefix_full_zero_prefix_guarded >>
  simp[storage_trace_frame_send] >>
  qexistsl [`Ga`,`t1`,`tna`] >> simp[] >>
  irule gas_prefix_full_zero_prefix_guarded >>
  simp[storage_trace_frame_send] >>
  qexistsl [`Gb`,`t2`,`tnb`] >> simp[] >>
  irule send_call_tail_prefix >>
  qpat_assum `emit_op CALL _ sm2 = _` (irule_at Any) >>
  qpat_assum `emit_void ASSERT _ _ = _` (irule_at Any) >>
  simp[vyperInterpreterTheory.ext_call_kwarg_def, eval_operand_def,
       address_typed_dest, uint256_typed_dest, ptrDisciplineTheory.op_taint_def] >>
  qexistsl_tac [`d`,`cenv`] >> simp[]
QED

Finalise send_expr_sim_prefix

Theorem send_expr_vv_sim_prefix:
  !DF lo d ctx shadow_ctx PG func shadow_func tops cenv cx env ty ann
   has_gas args dflt es.
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_body_pre cenv cx env (Call ann (Send has_gas) args dflt) es /\
  body_exprs_full_ok cx args /\
  body_exprs_prefix_ok cx args ==>
  expr_vv_sim_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Call ann (Send has_gas) args dflt) es
Proof
  rpt gen_tac >> strip_tac >> irule expr_vv_sim_stack_prefix >>
  rpt conj_tac
  >~ [`!sa. ?t op sb. compile_expr cenv ty
        (Call ann (Send has_gas) args dflt) sa = (StackValue t op,sb)`]
  >- (gen_tac >>
      Cases_on `compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa` >>
      drule compile_expr_send_stack >> simp[])
  >~ [`expr_sim_prefix _ _ _ _ _ _`]
  >- (irule send_expr_sim_prefix >> metis_tac[]) >>
  metis_tac[eval_expr_send_value]
QED

Theorem body_send_case_prefix:
  !cx v12 has_gas es v13.
  (!s'' x t.
       type_check (LENGTH es = if has_gas then 3 else 2) "Send args" s'' =
       (INL x,t) ==>
       body_exprs_full_ok cx es) /\
  (!s'' x t.
       type_check (LENGTH es = if has_gas then 3 else 2) "Send args" s'' =
       (INL x,t) ==>
       body_exprs_prefix_ok cx es) ==>
  body_expr_prefix_ok cx (Call v12 (Send has_gas) es v13)
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[body_expr_prefix_ok_def] >>
  reverse conj_tac >- simp[] >> rpt gen_tac >> strip_tac >>
  drule send_pre_types >> strip_tac >>
  `?x t. type_check (LENGTH es = if has_gas then 3 else 2)
       "Send args" ARB = (INL x,t)` by
    simp[vyperStateTheory.type_check_def, vyperStateTheory.check_def,
         vyperStateTheory.assert_def, vyperStateTheory.return_def] >>
  `body_exprs_full_ok cx es /\ body_exprs_prefix_ok cx es` by metis_tac[] >>
  conj_tac
  >- (irule send_expr_sim_prefix >> metis_tac[]) >>
  irule send_expr_vv_sim_prefix >> metis_tac[]
QED
