(* Request-prefix companion to bodyFullRaiseCustomError. *)
Theory s1PrefixRaiseCustomError
Ancestors
  bodySingletonStmtGuards[qualified]
  s1PrefixPreds bodyFullRaiseCustomError s1PrefixDefs s1PrefixOfVV
  bodyFullCustomErrorSource bodyFullCustomErrorLayout gasShadow s1PrefixExtCallPosList
  stmtSimDefs loweringPosts vyperState list pair

Theorem compile_raise_custom_frag_prefix:
  !cx err DF lo d PG tops bindings ctx shadow_ctx func shadow_func cenv env
    env' ret_ty lctx RetQ es.
  (!id pos kw error_tops params args.
       err = CustomError id pos kw /\
       get_module_code cx (FST id) = SOME error_tops /\
       lookup_custom_error_args_in (SND id) error_tops = SOME params /\
       order_custom_error_args params err = SOME args ==>
       body_exprs_full_ok cx args) /\
  (!id pos kw error_tops params args.
       err = CustomError id pos kw /\
       get_module_code cx (FST id) = SOME error_tops /\
       lookup_custom_error_args_in (SND id) error_tops = SOME params /\
       order_custom_error_args params err = SOME args ==>
       body_exprs_prefix_ok cx args) /\
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (Raise (RaiseCustomError err)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
       (Raise (RaiseCustomError err)) ==> occurs_abi_decode_target target tops) /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_sim_inv cenv cx env es /\
  ce_locals_declared cenv env /\
  locals_alloc_ok cenv env /\
  type_stmt env ret_ty (Raise (RaiseCustomError err)) = SOME env' /\
  stmt_exprs_ok cenv (Raise (RaiseCustomError err)) /\
  call_evaluation_safe cx (int_calls_stmt (Raise (RaiseCustomError err))) /\
  frame_ret_ok_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx RetQ cenv ret_ty ==>
  stmt_frag_prefix (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (Raise (RaiseCustomError err)))
      (stmt_env (gas_shadow_env T cenv) lctx ret_ty
        (gas_shadow_stmt (Raise (RaiseCustomError err))))
      (eval_stmt cx (Raise (RaiseCustomError err))) es
Proof
  rpt gen_tac >> strip_tac >> Cases_on `err` >> rename1 `CustomError id pos kw` >>
  drule_all_then strip_assume_tac bodySingletonStmtGuardsTheory.singleton_stmt_expr_guards >>
  drule_then strip_assume_tac bodyInvCodePropsTheory.body_inv_main_code >>
  drule_then assume_tac bodySimTheory.body_inv_contract >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by
    fs[bodySimTheory.body_inv_split_def, bodyInvSplitTheory.module_body_inv_def] >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`] custom_error_raise_source) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`etops`,`params`,`args`] strip_assume_tac) >>
  `body_exprs_full_ok cx args /\ body_exprs_prefix_ok cx args` by metis_tac[] >>
  `!e st. MEM e args /\ expr_sim_inv cenv cx env st ==> expr_body_pre cenv cx env e st` by
    (rpt gen_tac >> strip_tac >>
     `expr_sim_inv_mods [(NONE,tops)] cenv cx env st` by
       (qpat_assum `expr_sim_inv _ _ _ st` mp_tac >>
        qpat_assum `cx_tops cx = tops` (fn th =>
          simp_tac bool_ss [exprSimHypsDefsTheory.expr_sim_inv_split_def, th])) >>
     `expr_body_pre_mods [(NONE,tops)] cenv cx env e st` by
       (qpat_assum `!e st. MEM e args /\ _ ==> expr_body_pre_mods _ _ _ _ e st`
          irule >> simp[]) >>
     drule_then assume_tac bodyInvCodePropsTheory.contract_inv_module_codes >>
     qpat_assum `expr_body_pre_mods _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE[exprSimHypsDefsTheory.expr_body_pre_mods_def]) >>
     simp[exprSimHypsDefsTheory.expr_body_pre_split_def,
          vyperContextTheory.type_env_all_modules_def, vyperContextTheory.type_env_def] >>
     fs[EVERY_MEM, pairTheory.FORALL_PROD, bodyCallSupportTheory.source_body_call_supported_def,
        vyperContextTheory.type_env_all_modules_def, finite_mapTheory.FUNION_FEMPTY_2] >>
     rpt strip_tac >> res_tac >> gvs[alistTheory.ALOOKUP_def]) >>
  pure_rewrite_tac[stmt_frag_prefix_def, stmt_frag_full_pre_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (assume_tac o PURE_REWRITE_RULE[gas_shadow_stmt_def, gas_shadow_raise_reason_def]) >>
  drule_all (GEN_ALL (Q.INST [`tys` |-> `MAP (lowered_value_type ce) args`]
    compile_raise_custom_layout_full |> SIMP_RULE bool_ss [])) >>
  disch_then (qx_choosel_then [`saved`,`se`,`te`,`buf`,`sm`,`ss`]
    strip_assume_tac) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    metis_tac[ret_pc_ok_def] >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cx st0 (eval_exprs cx args) (es,s0,G0,tn0)` suffices_by
    (qpat_assum `eval_stmt cx (Raise _) = _` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     qmatch_goalsub_abbrev_tac `gas_prefix_full _ _ _ (bind (eval_exprs cx args) next) _` >>
     `!qe. SND (eval_exprs cx args qe) = SND (bind (eval_exprs cx args) next qe)` by
       (gen_tac >> Cases_on `eval_exprs cx args qe` >>
        rename1 `eval_exprs cx args qe = (ans,mid)` >>
        Cases_on `ans` >> simp[Abbr `next`, bind_def, lift_option_def, return_def, raise_def] >>
        qmatch_goalsub_rename_tac `build_custom_error_data _ _ _ values` >>
        Cases_on `build_custom_error_data (get_tenv cx) (SND id) (MAP SND params) values` >>
        simp[raise_def, return_def]) >>
     drule gas_prefix_full_state_cong >> simp[]) >>
  irule extcall_request_positional_packing_prefix >>
  simp[] >>
  conj_tac >- metis_tac[] >>
  map_every qexists_tac [`cenv`,`d`,`env`,`[]`,`sa`,`se`,`shadow_func`,
                         `shadow_sa`,`te`,`saved`,`tops`] >>
  fs[MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss]
QED
