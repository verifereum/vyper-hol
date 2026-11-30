(* The linked source preconditions for an augmented assignment. *)
Theory augAssignFullLinkedSource
Ancestors
  bodyActiveStmtCallsMods bodyExprPreFacts exprBodyPreProps exprSimHypsDefs
  bodyInvCodeProps bodyInvMetadataProps popTargetPre targetPlaceSim targetPlaceLive
  entryStatementTargetSupport stmtSimAugAssignPlace stmtSimAugAssign
  bodyStorageMetadata vyperTypeCallStackSoundness vyperTypeCallGraph
  supportedStmtTraverse supportedExprTraverse supportedStmts supportedExprs
  allocLimits allocLimitsProps vyperTypeInvariants vyperContext
  stmtLowering vyperTypeSystem vyperTypeValues list

Theorem augassign_full_linked_source_pre:
  contract_inv mods exps ctx cenv cx /\ module_body_inv mods cenv.ce_module tops cenv cx /\
  supported_stmt tops bindings (AugAssign ty t bop e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (AugAssign ty t bop e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\ expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' /\
  stmt_exprs_ok cenv (AugAssign ty t bop e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env) (AugAssign ty t bop e) /\
  ~supported_stmt_expr_exists (const_name_root_mods mods) (AugAssign ty t bop e) /\
  call_evaluation_safe cx (int_calls_stmt (AugAssign ty t bop e)) ==>
  target_indices_pre_mods mods cenv cx env t /\
  (!ix s. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env s ==>
          expr_body_pre_mods mods cenv cx env ix s) /\
  (!s. expr_sim_inv_mods mods cenv cx env s ==> expr_body_pre_mods mods cenv cx env e s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all active_stmt_calls_resolve_mods >> strip_tac >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (AugAssign ty t bop e))` by
    (first_assum (drule_then drule) >> simp[]) >>
  drule_then assume_tac supported_stmt_body_safe >>
  `type_place_target env t = SOME (Type ty) /\ well_typed_expr env e` by
    (drule aug_place_typing >> simp[]) >>
  drule_then assume_tac contract_inv_type_env >>
  fs[body_stmt_safe_def,stmt_exprs_ok_flat,alloc_limits_stmt_def,
     supported_stmt_expr_exists_def,int_calls_stmt_def,EVERY_APPEND] >>
  `call_evaluation_safe cx (int_calls_target t) /\
   call_evaluation_safe cx (int_calls_expr e)` by
    metis_tac[call_evaluation_safe_append_left,call_evaluation_safe_append_right] >>
  `byte_widths_target t` by
    (qpat_assum `alloc_limits_target cenv t` mp_tac >>
     qpat_assum `~supported_target_exists (\e. ~is_extcode e /\ _) t` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     qid_spec_tac `t` >> recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
     simp[byte_widths_expr_def,alloc_limits_expr_def,supported_expr_exists_def] >>
     rpt strip_tac >> CCONTR_TAC >>
     qpat_x_assum `~supported_expr_exists _ _` mp_tac >> simp[] >>
     irule supported_expr_exists_root >>
     metis_tac[alloc_limits_expr_not_extcode]) >>
  `!ix s. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env s ==>
          expr_body_pre_mods mods cenv cx env ix s` by
    (rpt strip_tac >> irule popTargetPreTheory.target_indices_pre_of_body_mods >>
     simp[] >> qexistsl_tac [`t`,`Type ty`] >> simp[]) >>
  `target_indices_pre_mods mods cenv cx env t` by
    (qpat_assum `alloc_limits_target cenv t` mp_tac >>
     qpat_assum `!ix s. MEM ix (target_indices t) /\ _ ==> _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> qid_spec_tac `t` >>
     recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
     simp[target_indices_pre_mods_def,target_indices_def,alloc_limits_expr_def] >>
     metis_tac[]) >>
  simp[] >> gen_tac >> strip_tac >>
  irule stmt_expr_body_pre_mods >>
  simp[expr_has_evm_run_def] >>
  rpt conj_tac
  >- metis_tac[alloc_limits_expr_not_extcode]
  >> qexists_tac `[]` >> simp[]
QED
