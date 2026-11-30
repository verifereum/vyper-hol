(* Linked source inputs for the local aggregate append cut. *)
Theory bodyAppendLocalCopySource
Ancestors
  bodyAppendLocalSource bodyActiveStmtCallsMods bodyInvCodeProps
  bodyInvMetadataProps bodyAppendStorageFacts bodyExprPreFacts
  bodySim supportedStmtTraverse allocLimits allocLimitsProps
  vyperTypeCallStackSoundness supportedExprs supportedExprTraverse
  supportedStmts vyperTypeCallGraph vyperTypeSystem exprSimHypsDefs list

Theorem append_local_copy_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods src tops cenv cx /\
  supported_stmt tops bindings (Append (NameTarget id) e) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Append (NameTarget id) e) = SOME env' /\
  type_place_target env (NameTarget id) = SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append (NameTarget id) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (NameTarget id) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (Append (NameTarget id) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append (NameTarget id) e)) ==>
  expr_body_pre_mods mods cenv cx env e es /\
  FLOOKUP env.var_types id = SOME (ArrayT elem (Dynamic cap)) /\
  type_widens_to env.type_defs (expr_type e) elem
Proof
  strip_tac >> drule_then strip_assume_tac append_typing_target >> gvs[] >>
  `supported_expr tops e` by
    fs[Once supported_stmt_def, supportedExprsTheory.supported_expr_def] >>
  drule_then assume_tac supported_expr_no_evm_run >>
  drule_all_then (assume_tac o cj 1) active_stmt_calls_resolve_mods >>
  `EVERY (source_body_call_supported cx) (int_calls_expr e)` by
    (qpat_assum `!bindings s ret env'. _` drule_all >> simp[int_calls_stmt_def]) >>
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
  gvs[Once well_typed_expr_def, AllCaseEqs()]
QED

Theorem append_local_copy_element_bound:
  expr_sim_inv_mods mods cenv cx env es /\ locals_alloc_ok cenv env /\
  FLOOKUP env.var_types id = SOME (ArrayT elem (Dynamic cap)) /\
  evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME arr /\
  evaluate_type (get_tenv cx) elem = SOME tv ==>
  type_memory_bytes cenv elem = type_memory_size tv /\
  type_memory_bytes cenv elem < 2 ** 64
Proof
  strip_tac >>
  `!ty t. evaluate_type (get_tenv cx) ty = SOME t ==>
           type_memory_bytes cenv ty = type_memory_size t` by
    (rpt strip_tac >> irule typedMemoryCopyTheory.typed_copy_memory_size >>
     qexists_tac `get_tenv cx` >> fs[expr_sim_inv_mods_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `type_memory_size arr < 2 ** 64` by
    (fs[locals_alloc_ok_def] >>
     qpat_assum `!id ty. FLOOKUP env.var_types id = SOME ty ==> _` drule >>
     qpat_assum `!ty t. evaluate_type _ ty = SOME t ==> _`
       (qspecl_then [`ArrayT elem (Dynamic cap)`,`arr`] (drule_then SUBST1_TAC)) >> simp[]) >>
  `arr = ArrayTV tv (Dynamic cap) /\ 0 < cap` by
    gvs[Once vyperValueTheory.evaluate_type_def, LET_THM, AllCaseEqs()] >>
  qpat_assum `!ty t. evaluate_type _ ty = SOME t ==> _`
    (qspecl_then [`elem`,`tv`] (drule_then SUBST1_TAC)) >>
  simp[] >>
  `type_memory_size tv <= cap * type_memory_size tv` by
    (Cases_on `cap` >> gvs[arithmeticTheory.MULT_CLAUSES]) >>
  qpat_x_assum `type_memory_size arr < _` mp_tac >>
  simp[valueEncodingTheory.type_memory_size_def] >> decide_tac
QED
