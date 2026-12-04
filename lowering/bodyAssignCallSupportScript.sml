(* Resolve assignment calls at the support table, independently of layout ownership. *)
Theory bodyAssignCallSupport
Ancestors
  bodyExprPreFacts bodyActiveStmtCallsMods bodyStorageCases bodyLinkedCallResolution
  whitelistCheckerDecls bodyInvSplit bodyCallSupport exprSimHypsDefs compileUnit
  supportedStmts supportedExprTraverse supportedDecls vyperTypeContract vyperTypeCallGraph

Theorem assign_stmt_calls_at_support:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\ body_const_cells_agree mods cx env es /\
  (stops <> tops ==> stops = main_module mods) /\
  supported_stmt stops bindings s /\ type_stmt env ret_ty s = SOME env' ==>
  EVERY (source_body_call_supported cx) (int_calls_stmt s)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `stops = tops`
  >- (gvs[] >>
      drule_all_then (mp_tac o CONJUNCT1) active_stmt_calls_resolve_mods >>
      disch_then irule >> conj_tac >> goal_assum (drule_at Any) >> simp[]) >>
  `stops = main_module mods` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  drule_all_then (mp_tac o CONJUNCT1) supported_stmts_main_calls_mods >>
  disch_then irule >> conj_tac >> goal_assum (drule_at Any) >> simp[]
QED

Theorem assign_target_calls_at_support:
  contract_inv mods exps ctx cenv cx /\
  module_body_inv mods cenv.ce_module tops cenv cx /\
  expr_sim_inv_mods mods cenv cx env es /\ body_const_cells_agree mods cx env es /\
  (stops <> tops ==> stops = main_module mods) /\
  IS_SOME (type_place_target env t) /\ supported_target stops bindings t ==>
  ~supported_target_exists expr_evm_run_root t /\
  EVERY (source_body_call_supported cx) (int_calls_target t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `stops = tops`
  >- (gvs[] >> drule_all_then ACCEPT_TAC active_target_calls_resolve_mods) >>
  `stops = main_module mods` by fs[] >>
  pop_assum SUBST_ALL_TAC >>
  `~supported_target_exists expr_evm_run_root t /\
   EVERY (\c. FST c = NONE ==>
     IS_SOME (supported_function_decl (main_module mods) c Internal)) (int_calls_target t)` by
    (Cases_on `t` >>
     gvs[supported_target_def, supported_expr_exists_def, int_calls_expr_def] >>
     drule_then mp_tac supported_target_info_main_calls >>
     simp[supported_expr_exists_def, int_calls_expr_def]) >>
  drule_then assume_tac (cj 3 well_typed_int_calls_fn_sigs) >>
  simp[] >> irule supported_body_calls_resolve >>
  qexistsl_tac [`cenv`, `ctx`, `env`, `es`, `exps`, `mods`] >> fs[]
QED

(* Discharge the support condition when the caller uses a Boolean selector. *)
Theorem assign_support_choice:
  ((if project then main else owner) <> owner ==>
   (if project then main else owner) = main) <=> T
Proof
  Cases_on `project` >> simp[]
QED
