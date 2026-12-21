(* The two argument reads share their actual compiler and execution cuts.
   Only the continuation at two successful reads needs the EC arithmetic tail. *)
Theory bodyFullBuiltinECArithCompose
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull exprSimECArith
  bodyFullIfExpReach[qualified,ignore_grammar]
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  gasOutcomeFullCompose gasShadowCompile gasShadowCompileStmtHelpers
  exprSimHypsDefs exprLowering loweringPosts vyperAST list
  vyperStorageTrace exprSimHyps exprSimSource
  bodyFullBuiltinECArithStaging bodyFullBuiltinECArithPermitted
  bodyFullBuiltinECArithEmpty bodyFullOfVV exprSimWordArgs
  bodyGhostSiteFragment gasOutcomeFullPostPathMods
  ctorCallFreeExpr[qualified] ctorCallFreeRules[qualified] compilerInstructionSuffix[qualified]
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified] bodyFullTargetDefs[ignore_grammar,qualified] bodyFullBopOperandEntry[qualified] bodyFullValueBindExitPath[qualified] bodyLiteralWordOperandPre[qualified] exprSimAbiDecodeCompose[qualified]

(* Both operand reads use their actual compiler cuts. After two successful
   reads, the supplied tail establishes the builtin's value post. *)
Theorem ec_arith_vv_from_tail_full:
  (!bt a e1 e2 cx tops ctx cenv env es ty sa vv sb shadow_sa shadow_sb
    x s1 y s2 shadow_s1 shadow_s2 res shadow_ctx func shadow_func DF lo
    d PG s0 st0 G0 tn0 marks1 v1 es1 t1 G1 tn1 marks2 v2 es2 t2 G2 tn2.
    (bt = ECAdd \/ bt = ECMul) /\
    a = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
    expr_type e1 = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
    expr_type e2 = (if bt = ECAdd then a else BaseT (UintT 256)) /\
    body_exprs_full_ok_mods mods exps cx [e1;e2] /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt [e1;e2]) es /\
    compile_expr cenv ty (Builtin a bt [e1;e2]) sa = (vv,sb) /\
    compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr (Builtin a bt [e1;e2])) shadow_sa =
      (vv,shadow_sb) /\
    lower_value compile_expr cenv (expr_type e1) e1 sa = (x,s1) /\
    lower_value compile_expr cenv (expr_type e2) e2 s1 = (y,s2) /\
    lower_value compile_expr (gas_shadow_env T cenv) (expr_type e1) (gas_shadow_expr e1) shadow_sa =
      (x,shadow_s1) /\
    lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2) (gas_shadow_expr e2) shadow_s1 =
      (y,shadow_s2) /\
    (if bt = ECAdd then compile_ecadd_points x y s2
     else compile_ecmul_point x y s2) = (res,sb) /\
    vv = FST (as_stack_val a (res,sb)) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state s1 shadow_s1 /\
    gas_shadow_state s2 shadow_s2 /\ gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    gas_admissible (eval_expr cx (Builtin a bt [e1;e2])) expr_vv_res_ok es /\
    ghost_sites_placed ctx G0 s0 /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!tail. bind (eval_expr cx e1) (read_result cx)
        (es with gas_obs := gas_explicit marks1 s0.vs_gas_readings ++ tail) =
        (INL v1,es1 with gas_obs := tail)) /\
    storage_trace_domain cx st0 es1.storage_trace /\
    ~t1.vs_halted /\ es1.gas_obs = [] /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
      expr_post H ctx func cenv cx e1 es sa s1 s0 es1 v1 x t1 /\
      expr_store_bound cx (post_value_type cenv e1) v1 x t1 /\
      t1.vs_current_bb = s1.cs_current_bb /\
      t1.vs_inst_idx = LENGTH s1.cs_current_insts /\
      ghost_sites_placed ctx G1 t1 /\
      alloca_history func t1 /\ s0.vs_alloca_next <= t1.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx es1 G1 tn1 t1 /\
      ptr_val_ok cx (post_value_type cenv e1) v1 x G1 tn1 t1 /\
      (~is_word_type (post_value_type cenv e1) ==> ptr_buf_ok cenv e1 x G1 t1) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1) /\
    (!tail. bind (eval_expr cx e2) (read_result cx)
        (es1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ tail) =
        (INL v2,es2 with gas_obs := tail)) /\
    storage_trace_domain cx st0 es2.storage_trace /\
    ~t2.vs_halted /\ es2.gas_obs = [] /\
    (!H. valid_horizon cx st0 H es2.storage_trace ==>
      expr_post H ctx func cenv cx e2 es1 s1 s2 t1 es2 v2 y t2 /\
      expr_store_bound cx (post_value_type cenv e2) v2 y t2 /\
      t2.vs_current_bb = s2.cs_current_bb /\
      t2.vs_inst_idx = LENGTH s2.cs_current_insts /\
      ghost_sites_placed ctx G2 t2 /\
      alloca_history func t2 /\ t1.vs_alloca_next <= t2.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx es2 G2 tn2 t2 /\
      ptr_val_ok cx (post_value_type cenv e2) v2 y G2 tn2 t2 /\
      (~is_word_type (post_value_type cenv e2) ==> ptr_buf_ok cenv e2 y G2 t2) /\
      ghost_kept_at lo cenv es1 s1 G1 tn1 t1 G2 tn2) ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0
      (ec_source_tail cx a bt [expr_type e1;expr_type e2] [v1;v2])
      (es2,t2,G2,tn2)
      (\H rr ee G tn t. ?tv. rr = INL tv /\
        vv_post H ctx func cenv cx (Builtin a bt [e1;e2]) es sa sb s0 ee tv vv t /\
        vv_store_bound cx (post_value_type cenv (Builtin a bt [e1;e2]))
          (lowered_value_type cenv (Builtin a bt [e1;e2])) ee tv vv t /\
        t.vs_current_bb = sb.cs_current_bb /\
        t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        ghost_sites_placed ctx G t /\
        alloca_history func t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
        s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_vv_ok cx (post_value_type cenv (Builtin a bt [e1;e2])) tv vv ee G tn t /\
        (!v. tv = Value v /\ ~is_word_type (post_value_type cenv (Builtin a bt [e1;e2])) /\
          ~is_bytestring_type (post_value_type cenv (Builtin a bt [e1;e2])) ==>
          vv_own cenv cx (post_value_type cenv (Builtin a bt [e1;e2])) sa sb ee tv vv t /\
          (!ty' p. vv = LocatedValue ty' p ==> p.ptr_location = LocMemory)) /\
        (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          ?val. read_result cx tv ee = (INL val,ee) /\
            !rt w. evaluate_type (get_tenv cx) (post_value_type cenv (Builtin a bt [e1;e2])) = SOME rt /\
              eval_operand (vv_operand vv) t = SOME w ==>
              w2n w + type_memory_size rt <= lo /\
              (!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==>
                val_in_memory rt val (w2n w) mem)) /\
        (!ty' op. vv = StackValue ty' op /\
          ~is_word_type (post_value_type cenv (Builtin a bt [e1;e2])) ==>
          ptr_buf_ok cenv (Builtin a bt [e1;e2]) op G t) /\
        (!ty' p. vv = LocatedValue ty' p /\ p.ptr_location = LocMemory ==>
          ptr_buf_ok cenv (Builtin a bt [e1;e2]) p.ptr_operand G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo [] cenv cx t2 tn2 t tn)
      (\H rr ee gt r. expr_exit rr r /\ halt_exit H cx ee rr r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
    (bt = ECAdd \/ bt = ECMul) /\
    (builtin_args_length_ok bt (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin a bt args) es
Proof
  disch_then (mk_asm "tail") >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH args = 2 /\ a = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
   EL 0 (MAP expr_type args) = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
   EL 1 (MAP expr_type args) = (if bt = ECAdd then a else BaseT (UintT 256))` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     Cases_on `bt = ECAdd` >> gvs[] >>
     simp[Once vyperTypeSystemTheory.well_typed_expr_def,
          vyperTypeSystemTheory.well_typed_builtin_app_def] >>
     Cases_on `args` >> simp[] >> rename1 `HD (MAP expr_type rest) = _` >>
     Cases_on `rest` >> simp[]) >>
  `?e1 e2. args = [e1;e2]` by
    (Cases_on `args` >> gvs[] >> rename1 `LENGTH rest = 1` >>
     Cases_on `rest` >> gvs[]) >>
  `body_exprs_full_ok_mods mods exps cx [e1;e2]` by
    (qpat_assum `builtin_args_length_ok _ _ ==> _` mp_tac >>
     Cases_on `bt = ECAdd` >> gvs[vyperContextTheory.builtin_args_length_ok_def]) >>
  qpat_x_assum `args = _` SUBST_ALL_TAC >>
  qpat_x_assum `EL 0 (MAP _ _) = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `EL 1 (MAP _ _) = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?x y s1 s2 res.
    lower_value compile_expr cenv (expr_type e1) e1 sa = (x,s1) /\
    lower_value compile_expr cenv (expr_type e2) e2 s1 = (y,s2) /\
    (if bt = ECAdd then compile_ecadd_points x y s2
     else compile_ecmul_point x y s2) = (res,sb) /\
    vv = FST (as_stack_val a (res,sb))` by
    (qpat_assum `compile_expr cenv ty (Builtin _ bt _) sa = _` mp_tac >>
     qpat_assum `expr_type e2 = _` mp_tac >>
     qpat_assum `bt = ECAdd \/ bt = ECMul` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     rpt strip_tac >> gvs[] >> metis_tac[compile_ec_operands]) >>
  suspend "shadow_cuts"
QED

Resume ec_arith_vv_from_tail_full[shadow_cuts]:
  Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e1)
      (gas_shadow_expr e1) shadow_sa` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e1) shadow_sa = (shadow_x,shadow_s1)` >>
  `shadow_x = x /\ gas_shadow_state s1 shadow_s1` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e1 sa = (x,s1)` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e1) shadow_sa = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `shadow_x = x` SUBST_ALL_TAC >>
  Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2)
      (gas_shadow_expr e2) shadow_s1` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e2) shadow_s1 = (shadow_y,shadow_s2)` >>
  `shadow_y = y /\ gas_shadow_state s2 shadow_s2` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e2 s1 = (y,s2)` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e2) shadow_s1 = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `shadow_y = y` SUBST_ALL_TAC >>
  `?shadow_res. (if bt = ECAdd then compile_ecadd_points x y shadow_s2
       else compile_ecmul_point x y shadow_s2) = (shadow_res,shadow_sb)` by
    (asm_x "tail" kall_tac >>
     qpat_assum `compile_expr _ _ (gas_shadow_expr _) _ = _`
       (assume_tac o REWRITE_RULE [gasShadowTheory.gas_shadow_expr_def,listTheory.MAP]) >>
     Cases_on `bt = ECAdd`
     >- (gvs[gasShadowTheory.gas_shadow_builtin_def] >>
         qpat_assum `compile_expr _ _ (Builtin _ ECAdd _) shadow_sa = _`
           (mp_then Any mp_tac (CONJUNCT2 compile_ec_operands)) >>
         simp[gasShadowTheory.gas_shadow_expr_type] >> metis_tac[]) >>
     gvs[gasShadowTheory.gas_shadow_builtin_def] >>
     qpat_assum `compile_expr _ _ (Builtin _ ECMul _) shadow_sa = _`
       (mp_then Any mp_tac (CONJUNCT1 compile_ec_operands)) >>
     simp[gasShadowTheory.gas_shadow_expr_type] >> metis_tac[]) >>
  suspend "code_cuts"
QED

Resume ec_arith_vv_from_tail_full[code_cuts]:
  qpat_assum `lower_value _ _ _ e1 sa = _`
    (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
  qpat_assum `lower_value _ _ _ e2 s1 = _`
    (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
  qpat_assum `lower_value _ _ _ (gas_shadow_expr e1) shadow_sa = _`
    (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
  qpat_assum `lower_value _ _ _ (gas_shadow_expr e2) shadow_s1 = _`
    (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
  `cs_extends s2 sb /\ cs_extends shadow_s2 shadow_sb` by
    (asm_x "tail" kall_tac >> Cases_on `bt = ECAdd` >> gvs[] >>
     metis_tac[externalEntryShapeTheory.compile_ecadd_points_labels,
               externalEntryShapeTheory.compile_ecmul_point_labels, pairTheory.SND]) >>
  `cs_extends s1 sb` by
    (irule compileEnvTheory.cs_extends_trans >> qexists `s2` >> simp[]) >>
  `cs_extends shadow_s1 shadow_sb` by
    (irule compileEnvTheory.cs_extends_trans >> qexists `shadow_s2` >> simp[]) >>
  `fn_has_code sa s1 func /\ fn_has_code s1 sb func` by
    (irule fragExecTheory.fn_has_code_split >> simp[]) >>
  `fn_has_code s1 s2 func /\ fn_has_code s2 sb func` by
    (irule fragExecTheory.fn_has_code_split >> simp[]) >>
  `fn_has_code shadow_sa shadow_s1 shadow_func /\
   fn_has_code shadow_s1 shadow_sb shadow_func` by
    (irule fragExecTheory.fn_has_code_split >> simp[]) >>
  `fn_has_code shadow_s1 shadow_s2 shadow_func /\
   fn_has_code shadow_s2 shadow_sb shadow_func` by
    (irule fragExecTheory.fn_has_code_split >> simp[]) >>
  suspend "head"
QED

Resume ec_arith_vv_from_tail_full[head]:
  `expr_body_pre_mods mods cenv cx env e1 es /\
   !mid. expr_sim_inv_mods mods cenv cx env mid ==>
         expr_body_pre_mods mods cenv cx env e2 mid` by
    (conj_tac >- (irule bodyLiteralWordOperandPreTheory.expr_body_pre_mods_builtin_arg >>
      qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _` (irule_at Any) >>
      simp[] >> conj_tac
      >- (drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >> simp[]) >>
      Cases_on `bt = ECAdd` >> gvs[]) >>
     rpt strip_tac >> irule bodyLiteralWordOperandPreTheory.expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _` (irule_at Any) >>
     simp[] >> Cases_on `bt = ECAdd` >> gvs[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e1) e1 es` by
    (irule bodyFullBopOperandEntryTheory.bop_operand_sim_full_mods >>
     qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ e1 _` (irule_at Any) >>
     qexists `exps` >> fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  `gas_admissible (bind (eval_expr cx e1) (read_result cx)) expr_res_ok es` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e1 _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sa`,`s1`,`shadow_sa`,`shadow_s1`,`x`,
     `s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >> strip_tac >>
  drule ec_eval_bind >> disch_then (fn th => rewrite_tac[th]) >>
  irule bodyFullValueBindExitPathTheory.gas_outcome_full_mods_bind_value_exit_path >>
  rpt conj_tac
  >~ [`storage_trace_frame (bind (eval_expr cx e1) _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[cj 5 evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`!v. storage_trace_frame (_ v)`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[ec_source_tail_storage_frame] >> irule storage_trace_frame_bind_all >>
      simp[cj 5 evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e1) _) _ _ _` (irule_at Any) >>
  conj_tac
  >- (qx_genl_tac [`marks`,`v1`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?v. _)`
        (assume_tac o SIMP_RULE (srw_ss()) []) >>
      suspend "second_entry") >>
  conj_tac
  >- (rpt gen_tac >> BETA_TAC >>
      disch_then (qx_choose_then `v` strip_assume_tac) >> qexists `v` >> simp[]) >>
  qx_genl_tac [`H`,`rr`,`ee`,`gt`,`r`] >> BETA_TAC >> Cases_on `rr` >>
  simp[exprSimDefsTheory.expr_exit_INL, exprSimDefsTheory.halt_exit_def, NoAsms] >>
  rpt strip_tac >> irule exprSimHashTheory.expr_exit_INR_cast >> simp[]
QED

Resume ec_arith_vv_from_tail_full[second_entry]:
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  `bind (eval_expr cx e1) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v1,mid)` by
    (qpat_assum `!tail. bind (eval_expr cx e1) _ _ = (INL v1,mid with gas_obs := tail)`
       (qspec_then `[]` mp_tac) >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th =>
       pure_rewrite_tac[listTheory.APPEND_NIL, th]) >>
     DISCH_THEN ACCEPT_TAC) >>
  drule_all (REWRITE_RULE [exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs]
    bodyFullBopOperandEntryTheory.bop_second_operand_source_mods) >> strip_tac >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e2) e2 mid` by
    (irule bodyFullBopOperandEntryTheory.bop_operand_sim_full_mods >>
     qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ e2 mid` (irule_at Any) >>
     qexists `exps` >> simp[]) >>
  `gas_admissible (bind (eval_expr cx e2) (read_result cx)) expr_res_ok mid` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ e1 _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
  `return_buf_frame d cenv s1 t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qpat_assum `return_buf_frame _ _ sa _` (irule_at Any) >>
     drule exprSimWordArgsTheory.expr_post_frame >> simp[loweringPostsTheory.wb_frame_def]) >>
  `local_ptrs_reserved cenv s1` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists `sa` >> simp[]) >>
  `(!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at s1 z) /\
   (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at s1 z)` by
    (conj_tac >> rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists `sa` >> simp[]) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `contract_inv mods exps ctx cenv cx` mp_tac >>
     qpat_assum `MEM func ctx.ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods]) >>
  `!fn inst v. frag_reachable ctx func t fn inst v ==> dalloca_fmp_headroom inst v` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
     qpat_assum `!bb. MEM bb func.fn_blocks ==> _` mp_tac >>
     qpat_assum `!fn inst v. frag_reachable ctx func s0 fn inst v ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid t /\
       storage_well_formed_on cx mid (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ e1 _ _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> fs[loweringPostsTheory.expr_post_def]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e2 _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`s1`,`s2`,`shadow_s1`,`shadow_s2`,`y`,
     `t`,`G1`,`tn1`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  suspend "tail_bind"
QED

Resume ec_arith_vv_from_tail_full[tail_bind]:
  irule bodyFullValueBindExitPathTheory.gas_outcome_full_mods_bind_value_exit_path >>
  rpt conj_tac
  >~ [`storage_trace_frame (bind (eval_expr cx e2) _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[cj 5 evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`!v. storage_trace_frame (_ v)`]
  >- simp[ec_source_tail_storage_frame] >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx e2) _) _ _ _` (irule_at Any) >>
  conj_tac
  >- (qx_genl_tac [`marks2`,`v2`,`fin`,`G2`,`tn2`,`u`] >> BETA_TAC >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H fin.storage_trace ==> (?v. _)`
        (assume_tac o SIMP_RULE (srw_ss()) []) >>
      suspend "apply_tail") >>
  conj_tac
  >- (rpt gen_tac >> BETA_TAC >>
      disch_then (qx_choose_then `v` strip_assume_tac) >> qexists `v` >> simp[]) >>
  qx_genl_tac [`H`,`rr`,`ee`,`gt`,`r`] >> BETA_TAC >> Cases_on `rr` >>
  simp[exprSimDefsTheory.expr_exit_INL, exprSimDefsTheory.halt_exit_def, NoAsms] >>
  rpt strip_tac >> irule exprSimHashTheory.expr_exit_INR_cast >> simp[]
QED

Resume ec_arith_vv_from_tail_full[apply_tail]:
  qpat_x_assum `a = ArrayT _ _` SUBST_ALL_TAC >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  asm "tail" (irule_at Any) >> asm_x "tail" kall_tac >>
  qpat_assum `compile_expr cenv ty (Builtin _ _ _) sa = _` (irule_at Any) >>
  qpat_assum `compile_expr _ _ _ shadow_sa = _` (irule_at Any) >>
  qpat_assum `lower_value _ _ _ e1 sa = _` (irule_at Any) >>
  qpat_assum `lower_value _ _ _ e2 s1 = _` (irule_at Any) >>
  qpat_assum `lower_value _ _ _ (gas_shadow_expr e1) shadow_sa = _` (irule_at Any) >>
  qpat_assum `lower_value _ _ _ (gas_shadow_expr e2) shadow_s1 = _` (irule_at Any) >>
  simp[] >>
  qexistsl_tac [`tops`, `tn1`, `tn0`, `t`, `shadow_func`, `s0`,
                `marks2`, `marks`, `mid`, `es`, `env`, `d`, `G1`, `G0`] >>
  simp[] >> rpt conj_tac
  >~ [`!H. valid_horizon _ _ H fin.storage_trace ==> _`]
  >- (rpt strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ e2 _ _ _ _ _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >> qexists_tac `tv` >> asm_rewrite_tac[] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!v. tv = Value v /\ _ ==> vv_own _ _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `v` mp_tac) >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H fin.storage_trace ==> expr_post H _ _ _ _ e2 _ _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  simp[exprLoweringTheory.as_stack_val_def, contextTheory.vv_location_def] >>
  irule bodyPtrDefsTheory.ctor_immutable_kept_accesses_mono >>
  qexists_tac `expr_accesses cenv.ce_modules e1 ++ expr_accesses cenv.ce_modules e2` >>
  reverse conj_tac
  >- (qpat_assum `ctor_immutable_kept lo [] cenv cx u tn2 _ _` (fn suffix =>
        qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e1) cenv cx s0 tn0 t tn1` (fn head =>
          qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e2) cenv cx t tn1 u tn2` (fn mid =>
            ACCEPT_TAC (REWRITE_RULE [APPEND_NIL] (MATCH_MP bodyPtrDefsTheory.ctor_immutable_kept_append
              (CONJ (MATCH_MP bodyPtrDefsTheory.ctor_immutable_kept_append (CONJ head mid)) suffix))))))) >>
  simp[NoAsms, vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.reached_functions_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,
       vyperTypeCallGraphTheory.int_calls_expr_def,
       MEM_nub, MEM_FLAT, MEM_MAP, MAP_APPEND, FLAT_APPEND] >>
  metis_tac[]
QED

Finalise ec_arith_vv_from_tail_full

Theorem ec_arith_builtin_vv_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
    (bt = ECAdd \/ bt = ECMul) /\
    (builtin_args_length_ok bt (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin a bt args) es
Proof
  match_mp_tac ec_arith_vv_from_tail_full >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL ec_arith_staged_cut) >>
  (impl_tac >-
    (rpt conj_tac >> asm_rewrite_tac[] >>
     qx_gen_tac `H` >>
     disch_then (fn horizon =>
       first_assum (strip_assume_tac o C MATCH_MP horizon)) >>
     asm_rewrite_tac[])) >>
  strip_tac >>
  (* Only the exemption classifier depends on the module list in this outcome;
     the existing suffix theorems use its singleton form. *)
  irule bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules >>
  qexists_tac `[(NONE,cx_tops cx)]` >>
  rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (`valid_horizon cx st0 (storage_trace_horizon es2.storage_trace) es2.storage_trace` by
       fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
     qpat_assum `!H. valid_horizon _ _ H _ ==>
       gas_origin_ptr_path F _ (t2,G2,tn2) [] (OK u,Gu,tnu) /\ _`
       (qspec_then `storage_trace_horizon es2.storage_trace`
         (drule_then strip_assume_tac)) >>
     qpat_assum `stmt_state_rel _ ctx func cenv cx es2 u`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  Cases_on `u.vs_outcomes = []`
  >- (`gas_explicit [F] t2.vs_gas_readings = []` by
        (Cases_on `t2.vs_gas_readings` >> simp[gasSummaryTheory.gas_explicit_cons]) >>
      `w2n (64w:256 word) = 64` by
        simp[wordsTheory.dimword_def, fcpLib.INDEX_CONV ``dimindex(:256)``] >>
      qpat_assum `w2n (64w:256 word) = 64` (fn width =>
        qpat_assum `w2n wo + w2n (64w:256 word) <= _`
          (assume_tac o PURE_REWRITE_RULE [width])) >>
      MATCH_MP_TAC (Q.INST
        [`tops` |-> `cx_tops cx`, `tys` |-> `[expr_type e1; expr_type e2]`,
         `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `rest` |-> `[ai]`]
        ec_arith_empty_tail_full) >>
      simp[] >> gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==>
        gas_origin_ptr_path F _ (t2,G2,tn2) [] _ /\ _`
        (drule_then strip_assume_tac) >>
      qpat_assum `w2n (64w:256 word) = 64` (fn width =>
        qpat_assum `ptr_covers Gu tnu dst u (w2n (64w:256 word))`
          (assume_tac o PURE_REWRITE_RULE [width])) >>
      qpat_assum `an = _` (fn width =>
        qpat_assum `ptr_covers Gu tnu src u (w2n an)`
          (assume_tac o PURE_REWRITE_RULE [width])) >>
      simp[]) >>
  `vv = StackValue a (Var dst)` by
    simp[exprLoweringTheory.as_stack_val_def] >>
  `sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= s2.cs_next_var /\
   sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= s2.cs_next_id` by
    (qpat_assum `lower_value _ _ _ e1 sa = _`
       (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
     qpat_assum `lower_value _ _ _ e2 s1 = _`
       (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
     simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM es1.scopes` by
    (qpat_assum `!tail. bind (eval_expr cx e1) _ _ = _`
       (qspec_then `[]` (mp_then Any mp_tac
         (CONV_RULE (DEPTH_CONV ETA_CONV) forced_eval_expr_preserves_scopes_dom))) >> simp[]) >>
  `MAP FDOM es1.scopes = MAP FDOM es2.scopes` by
    (qpat_assum `!tail. bind (eval_expr cx e2) _ _ = _`
       (qspec_then `[]` (mp_then Any mp_tac
         (CONV_RULE (DEPTH_CONV ETA_CONV) forced_eval_expr_preserves_scopes_dom))) >> simp[]) >>
  `?obs1. es1.storage_trace = es.storage_trace ++ obs1` by
    (qpat_assum `!tail. bind (eval_expr cx e1) _ _ = _`
       (qspec_then `[]` (mp_then (Pos last) mp_tac storage_trace_frame_prefix)) >>
     simp[storage_trace_frame_bind_all, storage_trace_frame_read_result,
          cj 5 evaluate_storage_trace_frame]) >>
  `?obs2. es2.storage_trace = es1.storage_trace ++ obs2` by
    (qpat_assum `!tail. bind (eval_expr cx e2) _ _ = _`
       (qspec_then `[]` (mp_then (Pos last) mp_tac storage_trace_frame_prefix)) >>
     simp[storage_trace_frame_bind_all, storage_trace_frame_read_result,
          cj 5 evaluate_storage_trace_frame]) >>
  `!H. valid_horizon cx st0 H es2.storage_trace ==>
    valid_horizon cx st0 H es1.storage_trace /\ valid_horizon cx st0 H es.storage_trace` by
    gvs[vyperStorageFootprintTheory.valid_horizon_def] >>
  rename1 `context$compile_alloc_buffer 64 out_alloc = (ob,sm)` >>
  mp_tac (SPEC_ALL ec_arith_permitted_tail_full) >>
  simp[] >>
  (impl_tac >- (conj_tac
    >- (gen_tac >> strip_tac >>
        qpat_assum `!H. valid_horizon _ _ H _ ==>
          gas_origin_ptr_path F _ (t2,G2,tn2) [] _ /\ _`
          (qspec_then `H` mp_tac) >> simp[] >> strip_tac >> simp[] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
    conj_tac
    >- (gen_tac >> strip_tac >>
        qpat_assum `!H. valid_horizon _ _ H _ ==>
          expr_post H _ _ _ _ e1 _ _ _ _ _ _ _ _ /\ _`
          (qspec_then `H` mp_tac) >> simp[] >> strip_tac >> simp[]) >>
    gen_tac >> strip_tac >>
    qpat_assum `!H. valid_horizon _ _ H _ ==>
      expr_post H _ _ _ _ e2 _ _ _ _ _ _ _ _ /\ _`
      (qspec_then `H` mp_tac) >> simp[] >> strip_tac >> simp[])) >>
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es2.storage_trace) es2.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H es2.storage_trace ==>
       gas_origin_ptr_path F _ (t2,G2,tn2) [] (OK u,Gu,tnu) /\ _`
    (drule_then strip_assume_tac) >>
  `cs_extends sa s2 /\ cs_extends s2 sb` by
    (qpat_assum `lower_value _ _ _ e1 sa = _`
       (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
     qpat_assum `lower_value _ _ _ e2 s1 = _`
       (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
     conj_tac
     >- (irule compileEnvTheory.cs_extends_trans >> qexists_tac `s1` >> simp[]) >>
     qpat_assum `(if bt = ECAdd then compile_ecadd_points x y s2 else _) = _` mp_tac >>
     Cases_on `bt = ECAdd` >> simp[] >>
     metis_tac[externalEntryShapeTheory.compile_ecadd_points_labels,
               externalEntryShapeTheory.compile_ecmul_point_labels, pairTheory.SND]) >>
  `fn_has_code s2 sb func` by
    (mp_tac (Q.SPECL [`sa`,`s2`,`sb`,`func`] fragExecTheory.fn_has_code_split) >>
     asm_rewrite_tac[] >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s2 sb)` by
    (`added_insts sa sa = []` by simp[loweringShapeDefsTheory.added_insts_def, DROP_LENGTH_NIL] >>
     mp_tac (Q.INST [`prefix_len` |-> `LENGTH (state_insts sa)`, `st` |-> `sa`,
      `ce` |-> `cenv`, `ty` |-> `ty`, `e` |-> `Builtin a bt [e1;e2]`]
      ctorCallFreeExprTheory.compile_expr_no_param_suffix) >>
     qpat_assum `compile_expr cenv ty (Builtin _ bt [e1;e2]) sa = _`
       (fn eq => simp[eq, ctorCallFreeRulesTheory.state_inst_suffix_def,
         GSYM loweringShapeDefsTheory.added_insts_def, DROP_LENGTH_NIL]) >>
     mp_tac (Q.INST [`a` |-> `sa`, `b` |-> `s2`, `c` |-> `sb`]
       compilerInstructionSuffixTheory.added_insts_append) >>
     asm_rewrite_tac[] >>
     simp[EVERY_MEM, venomInstTheory.is_param_opcode_iff] >>
     metis_tac[]) >>
  rewrite_tac[gasOutcomeFullTheory.gas_outcome_full_singleton_def] >>
  irule gas_outcome_full_mods_post_path >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ _ _`
    (irule_at Any o REWRITE_RULE [gasOutcomeFullTheory.gas_outcome_full_singleton_def]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> qexists_tac `tv` >> asm_rewrite_tac[] >>
  conj_tac
  >- (`t2.vs_current_bb = s2.cs_current_bb /\
           t2.vs_inst_idx = LENGTH s2.cs_current_insts /\
           ghost_sites_placed ctx G2 t2 /\ alloca_inv t2` by
            (qpat_assum `!H. valid_horizon _ _ H es2.storage_trace ==>
                expr_post H _ _ _ _ e2 _ _ _ _ _ _ _ _ /\ _`
               (drule_then strip_assume_tac) >>
             asm_rewrite_tac[] >>
             qpat_assum `expr_post _ ctx func cenv cx e2 es1 s1 s2 t1 es2 v2 y t2`
               (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o
                MATCH_MP exprSimWordArgsTheory.expr_post_state)) >>
          qpat_assum `gas_origin_ptr_path F _ (t2,G2,tn2) _ (OK t,_,_)` (fn path =>
            qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
              qpat_assum `cs_extends s2 sb`
                (mp_then (Pat `cs_extends _ _`) mp_tac
                  (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
                    ghost_sites_placed_compiled_fragment) path) inv)))) >>
          asm_rewrite_tac[]) >>
  qpat_assum `ctor_immutable_kept lo [] cenv cx t2 tn2 u tnu` (fn prefix =>
    qpat_assum `ctor_immutable_kept lo [] cenv cx u tnu _ _` (fn suffix =>
      ACCEPT_TAC (REWRITE_RULE [APPEND_NIL] (MATCH_MP bodyPtrDefsTheory.ctor_immutable_kept_append
        (CONJ prefix suffix)))))
QED

Theorem ec_arith_builtin_sim_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
    (bt = ECAdd \/ bt = ECMul) /\
    (builtin_args_length_ok bt (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin a bt args) es /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin a bt args) es
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx ty (Builtin a bt args) es` by
    (irule ec_arith_builtin_vv_sim_full >> simp[] >> metis_tac[]) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  `a = ArrayT (BaseT (UintT 256)) (Fixed 2)` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     Cases_on `bt = ECAdd` >>
     gvs[vyperTypeSystemTheory.well_typed_expr_def,
         vyperTypeSystemTheory.well_typed_builtin_app_def]) >>
  qpat_x_assum `a = _` SUBST_ALL_TAC >>
  MATCH_MP_TAC (Q.INST
    [`rty` |-> `ArrayTV (BaseTV (UintT 256)) (Fixed 2)`]
    (SPEC_ALL expr_sim_full_of_vv)) >>
  simp[vyperASTTheory.expr_type_def, vyperValueTheory.evaluate_type_def,
       vyperValueTheory.type_slot_size_def, wordsTheory.dimword_def,
       compileEnvTheory.type_memory_bytes_def, valueEncodingTheory.type_memory_size_def] >>
  rpt strip_tac >>
  qabbrev_tac `e = Builtin (ArrayT (BaseT (UintT 256)) (Fixed 2)) bt args` >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := gs)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ e es` mp_tac >>
     pure_rewrite_tac[expr_body_pre_mods_def, expr_sim_inv_mods_gas_obs] >>
     simp[]) >>
  `bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
    simp[vyperStateTheory.bind_def] >>
  drule_all (REWRITE_RULE [ETA_THM] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
  simp[vyperTypeExprSoundnessTheory.value_runtime_typed_def, Abbr `e`,
       vyperASTTheory.expr_type_def, vyperValueTheory.evaluate_type_def]
QED
