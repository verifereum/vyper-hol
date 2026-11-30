(* Linked source preconditions for the two stages of a nested append. *)
Theory bodyAppendNestedSource
Ancestors
  bodyAppendResolvedPre bodyActiveStmtCallsMods bodyInvCodeProps
  bodyInvMetadataProps bodyStorageCases bodyExprPreFacts
  targetPlaceLive popTargetPre supportedStmtTraverse allocLimitsProps
  vyperTypeCallStackSoundness exprBodyPreProps bodySimAugPlaceLoad
  allocLimits supportedExprTraverse supportedExprs targetPlaceSim vyperTypeSystem
  vyperTypeCallGraph bodySim exprSimHypsDefs supportedStmts bodyAppendStorageFacts
  finite_map list bodyFullPreds vyperSubscriptOverlap supportedTargets
  vyperTypeEnv vyperTypeInvariants bodyFullTargetRoots targetPlaceSimCasesBase
  bodyCallSupport vyperExprEffects


Theorem append_nested_source_pre:
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods cenv.ce_module tops cenv cx /\
  supported_stmt tops bindings (Append t e) /\
  expr_sim_inv_mods mods cenv cx env es /\ body_const_cells_agree mods cx env es /\
  type_stmt env ret_ty (Append t e) = SOME env' /\
  type_place_target env t = SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append t e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (Append t e) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
             (vyperSubscriptOverlap$accesses_stmt (Append t e)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target) (Append t e) ==>
    EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append t e)) ==>
  target_pre_mods mods cenv cx env t es /\
  (!mid. expr_sim_inv_mods mods cenv cx env mid ==>
    expr_body_pre_mods mods cenv cx env e mid) /\
  type_widens_to env.type_defs (expr_type e) elem
Proof
  strip_tac >> drule_then strip_assume_tac append_typing_target >> gvs[] >>
  drule_all_then (assume_tac o cj 1) active_stmt_calls_resolve_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (Append t e))` by
    (qpat_assum `!bindings s ret env'. _` drule_all >> simp[]) >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac supported_stmt_body_safe >>
  conj_tac >- suspend "target" >> suspend "rhs"
QED

Resume append_nested_source_pre[rhs]:
  gen_tac >> strip_tac >> irule stmt_expr_body_pre_mods >>
  `supported_expr tops e` by
    fs[Once supported_stmt_def, supportedExprsTheory.supported_expr_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def,
     alloc_limits_stmt_def, int_calls_stmt_def] >>
  drule_then assume_tac (cj 1 alloc_limits_expr_exists) >>
  drule_then assume_tac alloc_limits_expr_not_extcode >>
  simp[DE_MORGAN_THM, LEFT_AND_OVER_OR, supported_expr_exists_disj] >>
  qexists `[]` >> simp[] >> metis_tac[call_evaluation_safe_append_right]
QED

Resume append_nested_source_pre[target]:
  `~immutable_root cx t` by
    (strip_tac >>
     `IS_SOME (type_place_target env t)` by simp[] >>
     drule_all_then strip_assume_tac typed_immutable_target_root >>
     `!bt. target_root bt = TopLevelNameTarget (src,id) ==>
          MEM (WriteAcc (StateRef (src,id))) (accesses_target bt)` by
       (recInduct base_assignment_target_induct >>
        simp[target_root_def,accesses_expr_def,MEM_APPEND]) >>
     `IS_SOME (FLOOKUP cenv.ce_module_vars (src,id))` by
       (qpat_assum `!key. MEM _ (accesses_stmt _) /\ _ ==> _`
          (qspec_then `(src,id)` irule) >>
        simp[accesses_stmt_def] >> metis_tac[]) >>
     `?off. FLOOKUP cenv.ce_module_vars (src,id) = SOME (ImmutableLoc off)` by
       (fs[expr_sim_inv_mods_def] >> metis_tac[]) >>
     fs[stmt_exprs_ok_def,alloc_limits_stmt_def,target_in_immutables_root] >>
     metis_tac[]) >>
  simp[target_pre_mods_def] >>
  `alloc_limits_target cenv t` by fs[stmt_exprs_ok_def,alloc_limits_stmt_def] >>
  `byte_widths_target t` by
    (`~supported_target_exists (\e. ~is_extcode e /\ ~byte_widths_expr e) t` by
       (fs[stmt_exprs_ok_def,supported_stmt_expr_exists_def,supported_expr_exists_disj,
           LEFT_AND_OVER_OR,DE_MORGAN_THM]) >>
     qpat_assum `alloc_limits_target cenv t` mp_tac >>
     qpat_assum `~supported_target_exists (\e. ~is_extcode e /\ ~byte_widths_expr e) t` mp_tac >>
     POP_ASSUM_LIST kall_tac >> qid_spec_tac `t` >>
     recInduct base_assignment_target_induct >>
     simp[byte_widths_expr_def,alloc_limits_expr_def,supported_expr_exists_def] >>
     rpt strip_tac >> CCONTR_TAC >>
     qpat_x_assum `~supported_expr_exists _ e` mp_tac >> simp[] >>
     irule supported_expr_exists_root >> metis_tac[alloc_limits_expr_not_extcode]) >>
  `!ix st. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env st ==>
       expr_body_pre_mods mods cenv cx env ix st` by
    (qspecl_then [`t`,`Type (ArrayT elem (Dynamic cap))`,`mods`,`cenv`,`cx`,`env`]
       match_mp_tac target_indices_pre_of_body_mods >>
     fs[body_stmt_safe_def,int_calls_stmt_def,EVERY_APPEND,supported_stmt_expr_exists_def] >>
     drule_then assume_tac stmt_exprs_ok_module_const_name_free >>
     fs[supported_stmt_expr_exists_def] >>
     metis_tac[call_evaluation_safe_append_left]) >>
  qpat_assum `alloc_limits_target cenv t` mp_tac >>
  qpat_assum `!ix st. MEM ix (target_indices t) /\ _ ==> _` mp_tac >>
  POP_ASSUM_LIST kall_tac >> qid_spec_tac `t` >>
  recInduct base_assignment_target_induct >>
  simp[target_indices_pre_mods_def,target_indices_def,alloc_limits_expr_def] >>
  metis_tac[]
QED

Finalise append_nested_source_pre
