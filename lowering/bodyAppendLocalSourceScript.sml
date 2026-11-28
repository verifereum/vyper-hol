(* Linked source typing for an append to a local word array. *)
Theory bodyAppendLocalSource
Ancestors
  bodyLinkedUnqualifiedCallProps bodyLinkedCallResolution bodyInvCodeProps
  bodyExprPreFacts bodyFullPreds bodyAppendStorageFacts
  typedMemoryCopy allocLimitsProps supportedExprs vyperTypeCallGraph
  exprBodyPreProps exprWordOperand bodyStorageCases supportedExprTraverse
  whitelistCheckerDecls bodyInvSplit exprSimHypsDefs list supportedStmts
  bodySim supportedStmtTraverse allocLimits bodyInvMetadataProps
  vyperTypeCallStackSoundness vyperTypeSystem exprSimSource[qualified]
  vyperTypeInvariants exprLowering exprLoweringProps supportedTypes
  vyperTyping finite_map

Theorem append_local_word_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods src tops cenv cx /\
  supported_stmt tops bindings (Append (NameTarget id) e) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Append (NameTarget id) e) = SOME env' /\
  stmt_exprs_ok cenv (Append (NameTarget id) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (NameTarget id) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (Append (NameTarget id) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append (NameTarget id) e)) /\
  is_word_type (expr_type e) ==>
  expr_body_pre_mods mods cenv cx env e es /\
  ?cap. FLOOKUP env.var_types id = SOME (ArrayT (expr_type e) (Dynamic cap))
Proof
  strip_tac >> drule_then strip_assume_tac append_typing_target >>
  `supported_expr tops e` by
    fs[Once supported_stmt_def, supportedExprsTheory.supported_expr_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_then assume_tac supported_expr_main_calls >>
  drule_then assume_tac (cj 1 well_typed_int_calls_fn_sigs) >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (irule supported_body_calls_resolve >> simp[] >>
     qexistsl_tac [`cenv`, `ctx`, `env`, `es`, `exps`, `mods`] >> simp[] >>
     `?art. check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art` by
       fs[body_const_cells_agree_def] >>
     `ALOOKUP mods src = SOME tops` by fs[module_body_inv_def] >>
     `linked_fn_sigs_declared mods cx env.fn_sigs` by fs[expr_sim_inv_mods_def] >>
     qpat_x_assum `EVERY (\c. FST c = NONE ==> _) _` mp_tac >>
     fs[EVERY_MEM, pairTheory.FORALL_PROD] >> strip_tac >> rpt strip_tac >>
     irule checked_linked_unqualified_call >> conj_tac
     >- (qexistsl [`src`,`tops`] >> simp[]) >>
     qexistsl [`art`,`cx`,`env.fn_sigs`] >> simp[]) >>
  conj_tac
  >- (drule_then assume_tac contract_inv_cenv_modules >>
      irule stmt_expr_body_pre_mods >>
      fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def,
         alloc_limits_stmt_def, int_calls_stmt_def] >>
      drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
      drule_then assume_tac alloc_limits_expr_not_extcode >>
      simp[contract_inv_type_env, DE_MORGAN_THM, LEFT_AND_OVER_OR,
           supported_expr_exists_disj] >>
      reverse conj_tac
      >- (qexists `[]` >> metis_tac[call_evaluation_safe_append_right, APPEND_NIL]) >>
      metis_tac[contract_inv_type_env]) >>
  `elem = expr_type e` by metis_tac[return_source_word_widens_eq] >>
  gvs[Once well_typed_expr_def, AllCaseEqs()]
QED

Theorem expr_body_pre_mods_lower_value_word_shape:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
  sa.cs_next_id <= sb.cs_next_id /\
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >> strip_tac >>
  `env_consistent env cx es` by metis_tac[expr_body_pre_mods_inv, expr_sim_inv_mods_env] >>
  `env.type_defs = get_tenv cx` by
    fs[env_consistent_def, env_context_consistent_def] >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t` by
    (simp[well_formed_type_def] >>
     metis_tac[exprSimSourceTheory.env_consistent_var_type_evaluates]) >>
  metis_tac[lower_value_word_shape]
QED

Theorem expr_sim_inv_mods_update_gas_obs:
  expr_sim_inv_mods mods cenv cx env (es with gas_obs := gs) <=>
  expr_sim_inv_mods mods cenv cx env es
Proof
  simp_tac (srw_ss()) [expr_sim_inv_mods_def]
QED
