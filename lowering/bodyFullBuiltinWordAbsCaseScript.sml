(* Abs in the joint expression induction. *)
Theory bodyFullBuiltinWordAbsCase
Ancestors
  bodyFullShadowBodyInv bodyFullSimProjection
  exprSimAbsSource
  bodyFullBuiltinWordAbs bodyFullShared bodyFullPreds bodySimFull
  gasOutcomeFullCompose gasOutcomeFullStmts exprSimWordBuiltins
  exprSimUnopProps exprSimUnopComposeProps exprSimSource
  gasShadowCompileStmtHelpers allocaHistoryFragment
  fragExecMem fragGasSeqPtr instIdxIndep freshWrites
  exprSimHypsDefs vyperTypeSystem vyperTyping vyperValue vyperContext
  vyperValueOperation valueEncoding
  exprLowering exprLoweringProps compileEnv venomExecSemantics venomState
  venomInst list rich_list finite_map
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified] bodyAnnAssignRhsTypingMods[qualified] bodyMemBopRestWordPath[qualified] bodyFullPostsMods[qualified] bodyFullWordNotSource exprBodyPreProps gasOutcomeFullBindMods gasExemptCertMods

Theorem abs_continuation_full:
  expr_type e = BaseT (IntT 256) /\
  expr_body_pre_mods mods cenv cx env e es /\
  compile_builtin_abs x s1 = (op,sb) /\
  (!z. x = Var z ==> not_fresh_at s1 z) /\
  cs_extends sa s1 /\ sa.cs_next_var <= s1.cs_next_var /\
  fn_has_code s1 sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at sa z) /\
  (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at sa z) /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
     (res,mid with gas_obs := tail)) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  ghost_sites_placed ctx G1 t /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    ?v. res = INL v /\ expr_post H ctx func cenv cx e es sa s1 s0 mid v x t /\
      expr_store_bound cx (expr_type e) v x t /\
      t.vs_current_bb = s1.cs_current_bb /\
      t.vs_inst_idx = LENGTH s1.cs_current_insts /\ alloca_history func t /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
      s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
      ptr_val_ok cx (expr_type e) v x G1 tn1 t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 t tn1 /\
      ~t.vs_halted) ==>
  ?v. res = INL v /\
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
      (\es. (unop_result cx (BaseT (IntT 256)) Abs [expr_type e] v es,es))
      (mid,t,G1,tn1)
      (\H res ee G tn t.
        ?v. res = INL v /\
          expr_post H ctx func cenv cx (Builtin (BaseT (IntT 256)) Abs [e])
            es sa sb s0 ee v op t /\
          expr_store_bound cx (BaseT (IntT 256)) v op t /\
          t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
          alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
          ghost_sites_placed ctx G t /\
          s0.vs_alloca_next <= t.vs_alloca_next /\
          ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
          ptr_val_ok cx (BaseT (IntT 256)) v op G tn t /\
          ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
          ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 t tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
    mid.storage_trace` by
    gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qexists_tac `v` >> asm_rewrite_tac[] >>
  qpat_x_assum `res = INL v` SUBST_ALL_TAC >>
  `value_has_type (BaseTV (IntT 256)) v` by
    (irule bodyAnnAssignRhsTypingModsTheory.annassign_rhs_read_type_mods >>
     qpat_assum `!tail. bind _ _ _ = _`
       (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
     qpat_assum `bind _ _ _ = _` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ _ _` (irule_at Any) >>
     simp[vyperValueTheory.evaluate_type_def]) >>
  `post_value_type cenv e = BaseT (IntT 256)` by
    metis_tac[loweringPostsTheory.post_value_type_word] >>
  `eval_operand x t = SOME (typed_val_to_w256 (BaseTV (IntT 256)) v) /\
   alloca_inv t` by
    (qpat_assum `expr_post _ ctx func cenv cx e es sa s1 s0 mid v x t`
       (strip_assume_tac o REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
     reverse conj_tac
     >- (drule bodyMemBopRestWordPathTheory.rest_word_state_alloca_inv >> simp[]) >>
     qpat_x_assum `expr_val_rel _ _ _ _ _` mp_tac >>
     simp[loweringPostsTheory.expr_val_rel_def,is_word_type_def,
          vyperValueTheory.evaluate_type_def]) >>
  `op_taint tn1 x = {} /\ op_prov G1 x = NONE /\ allocas_from lo t` by
    gvs[bodyPtrDefsTheory.ptr_val_ok_def, bodyPtrDefsTheory.ghost_inv_at_def] >>
  `sb.cs_current_bb = s1.cs_current_bb /\
   sb.cs_current_insts = s1.cs_current_insts ++ emitted_insts s1 sb /\
   writes_fresh s1 (emitted_insts s1 sb)` by
    (mp_tac (Q.SPEC `x` straight_fresh_abs) >>
     simp[straight_fresh_def] >> metis_tac[]) >>
  `?bb. lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts s1 sb) (DROP t.vs_inst_idx bb.bb_instructions)` by
    (gvs[fragExecTheory.fn_has_code_def] >>
     qpat_x_assum `isPREFIX (_ ++ _) _` mp_tac >>
     rewrite_tac[IS_PREFIX_APPEND] >> strip_tac >>
     qpat_x_assum `bb.bb_instructions = _` SUBST1_TAC >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, exprLoweringPropsTheory.DROP_PREFIX] >>
     qexists_tac `l` >> rewrite_tac[]) >>
  `local_ptrs_reserved cenv s1 /\
   (!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at s1 z) /\
   (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at s1 z)` by
    (conj_tac >- metis_tac[local_ptrs_reserved_next_var] >>
     conj_tac >> rpt gen_tac >> strip_tac >>
     `not_fresh_at sa z` by metis_tac[] >>
     gvs[loweringStateRelDefsTheory.not_fresh_at_def]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >> gvs[]) >>
  mp_tac (Q.INST [`cx` |-> `cx`, `tys` |-> `[expr_type e]`, `es` |-> `mid`,
    `v` |-> `v`] word_abs_typed_source) >> asm_rewrite_tac[] >>
  Cases_on `typed_val_to_w256 (BaseTV (IntT 256)) v = INT_MINw` >>
  simp[] >> strip_tac
  >- (`(ctx_has_dalloca ctx ==> allocas_below_fmp t)` by simp[] >>
      `eval_operand x t = SOME INT_MINw` by metis_tac[] >>
      drule_all abs_suffix_abort_nonfresh_full >>
      disch_then (qspecl_then [`explicit`, `PG`]
        (qx_choose_then `u` strip_assume_tac)) >>
      irule gas_outcome_full_mods_exit >> reverse conj_tac >- simp[] >>
      qexistsl_tac [`G'`, `mid`,
        `Abort Revert_abort (u with vs_inst_idx := t.vs_inst_idx + 5)`,
        `INR (Error (RuntimeError m))`, `tn'`] >>
      simp[unop_result_gas_obs, fragExecTheory.exit_result_def,
        exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def]) >>
  drule_all word_abs_actual_run >> strip_tac >>
  `?u. run_inst_seq (emitted_insts s1 sb) t = OK u /\
    eval_operand op u = SOME (typed_val_to_w256 (BaseTV (IntT 256)) v')` by
    metis_tac[] >>
  `mid.scopes = mid.scopes` by simp[] >>
  drule_all (Q.INST [`es` |-> `mid`, `es'` |-> `mid`] abs_suffix_success_full) >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  drule_all run_inst_seq_writes_fresh >> strip_tac >>
  `alloca_history func z` by
    (qpat_x_assum `isPREFIX _ _` mp_tac >>
     rewrite_tac[IS_PREFIX_APPEND] >> strip_tac >>
     `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts s1 sb)` by
       (drule abs_suffix_opcodes >> strip_tac >>
        `EVERY (\opc. ~is_terminator opc)
          (MAP (\i. i.inst_opcode) (emitted_insts s1 sb))` by
          simp[is_terminator_def] >> gvs[EVERY_MAP]) >>
     drule_all alloca_history_run_inst_seq >> simp[]) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`, `mid`, `INL v'`, `z`, `tn'`] >>
  simp[unop_result_gas_obs] >> qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?v. _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_x_assum `INL v = INL _` (SUBST_ALL_TAC o SYM o SRULE [sumTheory.INL_11]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >> simp[] >>
  `stmt_state_rel H ctx func cenv cx mid t` by fs[loweringPostsTheory.expr_post_def] >>
  `stmt_state_rel H ctx func cenv cx mid u` by
    (qpat_assum `u = t with vs_vars := _` SUBST1_TAC >>
     irule exprSimPropsTheory.stmt_state_rel_vars_frame >> simp[] >>
     gvs[loweringStateRelDefsTheory.local_ptrs_reserved_def, lookup_var_def] >>
     metis_tac[]) >>
  `u.vs_allocas = t.vs_allocas /\ u.vs_memory = t.vs_memory` by
    (qpat_assum `u = t with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  conj_tac
  >- (irule expr_post_unop >>
      simp[is_word_type_def, exprLoweringPropsTheory.stmt_state_rel_inst_idx,
        exprSimWordArgsTheory.stmt_state_rel_gas_obs,
        loweringPostsTheory.expr_val_rel_def, vyperValueTheory.evaluate_type_def,
        eval_operand_def, lookup_var_def] >>
      qexistsl_tac [`s1`, `t`, `v`, `x`] >> simp[] >>
      `expr_post H ctx func cenv cx e es sa s1 s0 (mid with gas_obs := []) v x t =
       expr_post H ctx func cenv cx e es sa s1 s0 mid v x t` by
        (`storage_well_formed_on cx (mid with gas_obs := []) (FST H) <=>
          storage_well_formed_on cx mid (FST H)` by
          (irule vyperStorageFootprintTheory.storage_well_formed_on_backends >> simp[]) >>
         qpat_x_assum `storage_well_formed_on _ (_ with gas_obs := _) _ <=> _`
           (fn th => POP_ASSUM_LIST (K all_tac) >> assume_tac th) >>
         simp[loweringPostsTheory.expr_post_def, loweringPostsTheory.expr_val_at_def,
           loweringPostsTheory.expr_val_own_def, exprLoweringPropsTheory.stmt_state_rel_def,
           loweringStateRelDefsTheory.state_rel_gas_obs,
           loweringPostsTheory.locals_kept_def]) >> simp[]) >>
  `ghost_inv_at (DF H) lo d cenv cx (mid with gas_obs := []) G' tn' z` by
    (qpat_assum `ghost_inv_at _ _ _ _ _ mid G' tn' z`
       (fn th => POP_ASSUM_LIST (K all_tac) >> mp_tac th) >>
     simp[bodyPtrDefsTheory.ghost_inv_at_def] >> strip_tac >> simp[]) >>
  `u.vs_current_bb = t.vs_current_bb /\ u.vs_alloca_next = t.vs_alloca_next` by
    (qpat_assum `u = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (qpat_assum `u = t with vs_vars := _`
       (fn th => once_rewrite_tac[th]) >>
     fs[ptrDisciplineTheory.allocas_below_fmp_def] >> metis_tac[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 z tn'` by
    (qpat_assum `z.vs_memory = t.vs_memory` (fn mem =>
       qpat_assum `tn'.t_mem = tn1.t_mem` (fn taint =>
         PURE_REWRITE_TAC [bodyPtrDefsTheory.ctor_immutable_kept_def, mem, taint])) >>
     first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [bodyPtrDefsTheory.ctor_immutable_kept_def])) >>
  `ghost_sites_placed ctx G' z` by
    (qpat_assum `ghost_sites_placed ctx G1 t ==> ghost_sites_placed ctx G' z`
      (drule_then ACCEPT_TAC)) >>
  `ghost_sites_placed ctx G' u` by
    (qpat_assum `ghost_sites_placed ctx G' z` mp_tac >>
     qpat_assum `z = _` SUBST1_TAC >> simp[]) >>
  `z.vs_current_bb = s1.cs_current_bb /\ s0.vs_alloca_next <= z.vs_alloca_next` by
    (qpat_assum `z = _` SUBST1_TAC >> simp[]) >>
  simp[is_word_type_def, exprSimMemDefsTheory.expr_store_bound_word,
       bodyPtrDefsTheory.ptr_val_ok_def] >>
  `!n. not_fresh_at sa n ==> not_fresh_at s1 n` by
    metis_tac[not_fresh_at_mono] >>
  qpat_x_assum `ghost_kept_at _ _ _ _ _ _ _ G1 tn1` mp_tac >>
  simp[bodyPtrDefsTheory.ghost_kept_at_def] >> metis_tac[]
QED

Theorem word_abs_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
    (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es.
       (~is_word_type (expr_type e) ==>
        !tvt. evaluate_type (get_tenv cx) (lowered_value_type cenv e) =
                SOME tvt ==> type_memory_size tvt = 0) /\
       expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es /\
       (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op,sb)) /\
       (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
       expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es) /\
    bt = Abs /\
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
  `a = BaseT (IntT 256) /\
   MAP expr_type args = [BaseT (IntT 256)]` by
    (drule expr_body_pre_mods_well_typed >>
     simp[well_typed_expr_def, well_typed_builtin_app_def]) >>
  Cases_on `args` >> gvs[] >>
  rename1 `expr_body_pre_mods _ _ _ _ (Builtin _ Abs [e]) _` >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule expr_body_pre_mods_builtin_arg >>
     conj_tac >- metis_tac[expr_body_pre_mods_inv] >>
     qexistsl_tac [`BaseT (IntT 256)`, `[e]`, `Abs`, `es`] >> simp[]) >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  `body_expr_full_ok_mods mods exps cx e` by
    fs[builtin_args_length_ok_def, bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es` by
    (qpat_x_assum `body_expr_full_ok_mods _ _ _ _` mp_tac >>
     simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
          bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     strip_tac >>
     qpat_assum `!DF lo d PG src tops ctx shctx fnc shfn ce en ty st. _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,
          `shadow_ctx`,`func`,`shadow_func`,`cenv`,`env`,`ty`,`es`] mp_tac) >>
     simp[]) >>
  conj_asm1_tac >- suspend "forced" >>
  first_x_assum (irule o SPEC_ALL) >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def] >>
  conj_tac >- metis_tac[compile_not_abs_stack] >>
  metis_tac[eval_expr_builtin_value]
QED

Resume word_abs_sim_full[forced]:
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule lower_value_abs >> strip_tac >>
  rename1 `compile_builtin_abs x s1 = (op,sb)` >>
  Cases_on `lower_value compile_expr (gas_shadow_env T cenv)
              ty (gas_shadow_expr e) shadow_sa` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (shadow_x,shadow_s1)` >>
  `shadow_x = x /\ gas_shadow_state s1 shadow_s1` by
    (`gas_shadow_compiles (lower_value compile_expr cenv ty e)
        (lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e))` by
       irule gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o
                REWRITE_RULE [gasShadowStateTheory.gas_shadow_compiles_def]) >> simp[]) >>
  qpat_x_assum `shadow_x = x` SUBST_ALL_TAC >>
  drule_all expr_body_pre_mods_lower_value_word_shape >> strip_tac >>
  `cs_extends s1 sb /\ s1.cs_next_var <= sb.cs_next_var` by
    (qpat_assum `compile_builtin_abs _ _ = _`
       (mp_then Any mp_tac straight_fresh_cs_extends) >>
     simp[CONV_RULE (DEPTH_CONV ETA_CONV) straight_fresh_abs]) >>
  `fn_has_code sa s1 func /\ fn_has_code s1 sb func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `fn_has_code shadow_sa shadow_s1 shadow_func` by
    (qpat_assum `lower_value _ _ _ (gas_shadow_expr (Builtin _ Abs _)) _ = _`
       (mp_tac o SIMP_RULE (srw_ss()) [gasShadowTheory.gas_shadow_expr_def,
          gasShadowTheory.gas_shadow_builtin_def]) >>
     disch_then (mp_then Any mp_tac lower_value_abs) >> strip_tac >>
     gvs[] >>
     qpat_assum `compile_builtin_abs _ _ = (_,shadow_sb)`
       (mp_then Any mp_tac straight_fresh_cs_extends) >>
     simp[CONV_RULE (DEPTH_CONV ETA_CONV) straight_fresh_abs] >>
     strip_tac >>
     qpat_assum `lower_value _ _ _ _ shadow_sa = _`
       (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
     metis_tac[fragExecTheory.fn_has_code_split]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (irule unop_operand_admissible >>
     qexistsl_tac [`BaseT (IntT 256)`, `Abs`] >>
     simp[builtin_args_length_ok_def, vyperInterpreterTheory.precompile_builtin_def,
          vyperContextTheory.is_self_codesize_def]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `s1`, `shadow_sa`, `shadow_s1`,
                           `x`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  suspend "bind"
QED

Resume word_abs_sim_full[bind]:
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  simp[eval_expr_unop_action, vyperASTTheory.expr_type_def,
       loweringPostsTheory.post_value_type_word, is_word_type_def] >>
  irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
          vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]
  >~ [`storage_trace_frame _`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_def, unop_result_def] >>
  qexists_tac `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (qunabbrev_tac `childR` >>
      irule gas_outcome_full_mods_post_source >>
      first_assum (irule_at Any) >> simp[exprSimDefsTheory.expr_exit_def] >>
      rpt strip_tac >> Cases_on `res` >> gvs[exprSimDefsTheory.expr_exit_def]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> disj1_tac >>
  qunabbrev_tac `childR` >>
  `ghost_sites_placed ctx G1 t` by
    (`valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
        mid.storage_trace` by
       gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o CONJUNCT1) >>
     simp[Abbr `childQ`] >> metis_tac[]) >>
  `expr_accesses cenv.ce_modules (Builtin (BaseT (IntT 256)) Abs [e]) =
   expr_accesses cenv.ce_modules e` by
    simp[vyperSubscriptOverlapTheory.expr_accesses_def,
         vyperSubscriptOverlapTheory.reached_functions_def,
         vyperSubscriptOverlapTheory.accesses_expr_def,
         vyperSubscriptOverlapTheory.risky_builtin_def,
         vyperTypeCallGraphTheory.int_calls_expr_def] >>
  pop_assum (rewrite_tac o single) >>
  qpat_assum `expr_type e = BaseT (IntT 256)`
    (fn ty_eq => irule (SIMP_RULE (srw_ss())
       [ty_eq, vyperASTTheory.expr_type_def, is_word_type_def]
       (Q.INST [`e` |-> `e`] abs_continuation_full))) >>
  simp[Abbr `childQ`, NoAsms] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- (qexists_tac `marks` >> asm_rewrite_tac[])
  >- (qexistsl_tac [`s1`, `x`] >>
      gvs[loweringPostsTheory.post_value_type_word] >> metis_tac[]) >>
  qexistsl_tac [`env`, `mods`] >> asm_rewrite_tac[]
QED

Finalise word_abs_sim_full
