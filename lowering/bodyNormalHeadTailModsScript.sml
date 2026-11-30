Theory bodyNormalHeadTailMods
Ancestors
  bodyExprPreFacts bodyFullPredsMods bodyFullPostsMods bodyInvExecutionProps
  constSubstCorrect vyperConstantFoldReplay vyperTypeContractStaticMaps
  vyperTypeEnvExtension vyperTypeEvalSoundness vyperTypeInvariants
  vyperEvalOutcomeSuffix vyperCallOutcomeStorage exprOracleStorageInterfaces
  vyperTypeCallStackSoundness vyperSubscriptOverlap alist finite_map placeTypingProps
  vyperState vyperAST vyperTypeContract vyperTypeExprSoundness exprSimHypsDefs
  vyperTypeSystem stmtLowering stmtSimProps allocLimits bodySim compileEnv
  supportedStmts supportedStmtTraverse vyperTypeCallGraph

(* Source and local-table invariants after normal completion of a head statement. *)

Theorem normal_stmt_local_tables[local]:
  type_stmt env ret_ty s = SOME env1 /\ stmt_env cenv lctx ret_ty s sa = (c,sm) /\
  cenv.ce_alloca_locals /\
  (!id ty. FLOOKUP env.var_types id = SOME ty ==>
      ?p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)) /\
  (!id ty. FLOOKUP env.var_types id = SOME ty ==> cenv.ce_var_type id = SOME ty) ==>
  (!id ty. FLOOKUP env1.var_types id = SOME ty ==>
      ?p sz. FLOOKUP c.ce_vars id = SOME (PtrVar (Var p) sz)) /\
  (!id ty. FLOOKUP env1.var_types id = SOME ty ==> c.ce_var_type id = SOME ty)
Proof
  strip_tac >> drule_then strip_assume_tac stmt_env_declare >>
  Cases_on `?id typ e. s = AnnAssign id typ e`
  >- (gvs[type_stmt_def, declare_stmt_local_def] >>
      drule_all_then strip_assume_tac declare_local_ptr >>
      drule_then assume_tac stmt_env_var_type >> gvs[decl_var_type_def] >>
      conj_tac >> rpt gen_tac >> rename1 `FLOOKUP _ n = SOME ty ==> _` >>
      Cases_on `n = id` >>
      simp[extend_local_def, FLOOKUP_UPDATE, combinTheory.C_THM,
           combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  drule_all_then assume_tac declare_stmt_local_other >>
  drule_all_then assume_tac type_stmt_other >> gvs[]
QED

Theorem normal_stmt_runtime_mods[local]:
  type_stmt env ret_ty s = SOME env1 /\
  call_evaluation_safe cx (int_calls_stmt s) /\
  eval_stmt cx s es = (INL (),es1) /\
  env_consistent env cx es /\ state_well_typed es /\
  accounts_well_typed es.accounts /\ context_well_typed cx /\
  functions_well_typed cx /\ popped_keys_indexed es.scopes /\
  outcomes_accounts_typed es.outcomes /\ IS_SOME es.outcomes ==>
  env_consistent env1 cx es1 /\ state_well_typed es1 /\
  accounts_well_typed es1.accounts /\ popped_keys_indexed es1.scopes /\
  outcomes_accounts_typed es1.outcomes /\ IS_SOME es1.outcomes
Proof
  strip_tac >> drule_all_then strip_assume_tac (cj 1 eval_scc_type_sound_mutual) >>
  fs[] >>
  `popped_keys_indexed es1.scopes` by
    (irule (cj 1 eval_stmts_popped_keys_indexed) >>
     goal_assum (drule_at (Pat `eval_stmt _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `type_stmt _ _ _ = _`)) >>
     simp[runtime_consistent_def]) >>
  drule_then assume_tac (cj 1 eval_outcome_suffix_mutual) >>
  `outcomes_accounts_typed es1.outcomes` by
    (rw[outcomes_accounts_typed_def] >>
     drule_then irule outcome_suffix_EVERY >>
     gvs[outcomes_accounts_typed_def]) >>
  drule_all_then assume_tac outcome_suffix_IS_SOME >> simp[]
QED

Theorem expr_sim_inv_mods_normal_stmt:
  expr_sim_inv_mods mods cenv cx env es /\
  same_frame cenv c /\ cenv.ce_alloca_locals /\
  type_stmt env ret_ty s = SOME env1 /\ call_evaluation_safe cx (int_calls_stmt s) /\
  eval_stmt cx s es = (INL (),es1) /\ stmt_env cenv lctx ret_ty s sa = (c,sm) ==>
  expr_sim_inv_mods mods c cx env1 es1
Proof
  simp[expr_sim_inv_mods_def] >> strip_tac >>
  drule_all_then strip_assume_tac normal_stmt_runtime_mods >>
  drule_all_then strip_assume_tac normal_stmt_local_tables >>
  drule_then strip_assume_tac type_stmt_env_preserved_static >>
  fs[same_frame_def] >>
  qpat_assum `_ = cenv`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [compile_env_component_equality]) >>
  drule_all_then (fn th => simp[th]) place_map_tables_agree_on_defined_cong >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
