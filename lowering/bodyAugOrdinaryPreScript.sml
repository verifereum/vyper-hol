(* Linked source preconditions for ordinary augmented assignment. *)
Theory bodyAugOrdinaryPre
Ancestors
  bodyActiveStmtCallsMods bodyExprPreFacts bodyInvModuleProps bodyFullPreds
  bodyInvCodeProps bodyInvMetadataProps
  stmtSimAugAssignPlace stmtSimAugAssignPlaceMemory bodySimAugPlaceLoad
  popTargetPre externalBodyWidths logArgumentTypeEval
  vyperTypeEnv vyperTypeCallGraph vyperTypeCallStackSoundness
  supportedStmtTraverse supportedExprTraverse supportedExprs targetPlaceSim
  exprBodyPreProps exprSimHypsDefs allocLimits allocLimitsProps vyperAST list

Theorem augassign_ordinary_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  supported_stmt tops bindings (AugAssign ty bt bop e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (AugAssign ty bt bop e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (AugAssign ty bt bop e) = SOME env' /\
  stmt_exprs_ok cenv (AugAssign ty bt bop e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
      (AugAssign ty bt bop e) /\
  call_evaluation_safe cx (int_calls_stmt (AugAssign ty bt bop e)) /\
  ~immutable_root cx bt ==>
  target_pre_mods mods cenv cx env bt es /\
  (!st. expr_sim_inv_mods mods cenv cx env st ==>
        expr_body_pre_mods mods cenv cx env e st)
Proof
  strip_tac >>
  drule_then (fn th => assume_tac (cj 1 th) >> assume_tac (cj 2 th)) aug_place_typing >>
  drule_then assume_tac contract_inv_cenv_modules >>
  drule_then assume_tac contract_inv_type_env >>
  drule_then assume_tac supported_stmt_body_safe >>
  `EVERY (source_body_call_supported cx) (int_calls_stmt (AugAssign ty bt bop e))` by
    (drule_all active_stmt_calls_resolve_mods >> metis_tac[]) >>
  fs[stmt_exprs_ok_flat, body_stmt_safe_def, supported_stmt_expr_exists_def,
     const_name_root_mods_def, supported_target_exists_indices,
     expr_has_evm_run_def, alloc_limits_stmt_def, int_calls_stmt_def] >>
  `call_evaluation_safe cx (int_calls_target bt) /\
   call_evaluation_safe cx (int_calls_expr e)` by
    metis_tac[call_evaluation_safe_append_left,call_evaluation_safe_append_right] >>
  conj_tac
  >- (simp[target_pre_mods_def] >>
      `byte_widths_target bt` by
        (qpat_assum `EVERY ($~ o supported_expr_exists (\x. ~is_extcode x /\ _)) (target_indices bt)` mp_tac >>
         qpat_assum `alloc_limits_target cenv bt` mp_tac >>
         rpt (pop_assum kall_tac) >> qid_spec_tac `bt` >>
         recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
         simp[byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
              target_indices_def] >>
         rpt strip_tac >> CCONTR_TAC >>
         qpat_x_assum `~supported_expr_exists _ _` mp_tac >> simp[] >>
         irule supported_expr_exists_root >> metis_tac[alloc_limits_expr_not_extcode]) >>
      `!k st. MEM k (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env st ==>
             expr_body_pre_mods mods cenv cx env k st` by
        (mp_tac (Q.SPECL [`bt`,`Type ty`,`mods`,`cenv`,`cx`,`env`]
           target_indices_pre_of_body_mods) >>
         fs[supported_target_exists_indices, const_name_root_mods_def] >>
         metis_tac[]) >>
      pop_assum mp_tac >> qpat_assum `alloc_limits_target cenv bt` mp_tac >>
      rpt (pop_assum kall_tac) >> qid_spec_tac `bt` >>
      recInduct targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
      simp[target_indices_pre_mods_def, target_indices_def, alloc_limits_expr_def] >>
      metis_tac[]) >>
  qx_gen_tac `st` >> disch_tac >>
  mp_tac (Q.SPECL [`mods`,`cenv`,`cx`,`env`,`e`,`st`,`[]`] stmt_expr_body_pre_mods) >>
  simp[expr_has_evm_run_def] >> metis_tac[alloc_limits_expr_not_extcode]
QED
