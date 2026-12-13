(* Body inputs shared by local, subscript and attribute Append simulations. *)
Theory bodyAppendResolvedPre
Ancestors
  bodyInvExecutionProps bodyInvCodeProps bodyAppendStorageAdapter
  bodySingletonCallSupport bodyFlatTargetIndexPreMods[qualified,ignore_grammar]
  stmtExprAllocationPreProps compileUnit alist
  bodyAugPlaceTarget bodySimAugPlaceLoad bodyAppendStorageFacts bodyExprPreFacts bodyStorageCases
  bodySim exprSimHypsDefs targetPlaceSim targetPlaceLive gasContext
  supportedTypes supportedStmts supportedTargets supportedExprs supportedExprTraverse
  supportedStmtTraverse allocLimits allocLimitsProps exprLowering
  vyperTypeSystem vyperTypeCallGraph vyperTypeCallStackSoundness
  vyperExprEffects vyperAST list popTargetPre vyperTypeEnv vyperTypeInvariants
  compileEnv finite_map typedMemoryCopy bodyFullTargetRoots[qualified]

Theorem append_target_indices_pure:
  !bt. ~supported_target_exists (\e. ~pure_expr e) bt ==>
    EVERY pure_expr (target_indices bt)
Proof
  `(!e:expr. T) /\
   !bt. ~supported_target_exists (\e. ~pure_expr e) bt ==>
     EVERY pure_expr (target_indices bt)` suffices_by simp[] >>
  ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >>
  simp[supported_expr_exists_def, target_indices_def, EVERY_APPEND] >>
  rpt strip_tac >> spose_not_then assume_tac >>
  `supported_expr_exists (\e. ~pure_expr e) e` by
    (irule supported_expr_exists_root >> simp[]) >> gvs[]
QED

Theorem body_append_typed_pre:
  body_inv tops ctx cenv cx /\
  supported_stmt tops bindings (Append bt e) /\
  ~(?id. bt = TopLevelNameTarget id) /\
  expr_sim_inv cenv cx env es /\
  type_stmt env ret_ty (Append bt e) = SOME env' /\
  stmt_exprs_ok cenv (Append bt e) /\
  call_evaluation_safe cx (int_calls_stmt (Append bt e)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append bt e) ==> occurs_abi_decode_target target tops) ==>
  expr_sim_inv cenv cx env es /\
  target_indices_pre cenv cx env bt /\
  (immutable_root cx bt ==>
    ?owner id off. target_root bt = TopLevelNameTarget (owner,id) /\
      cenv.ce_is_ctor /\ cx.in_deploy /\
      FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off)) /\
  expr_body_pre cenv cx env e es /\
  ?elem cap. type_place_target env bt =
    SOME (Type (ArrayT elem (Dynamic cap))) /\
    type_widens_to env.type_defs (expr_type e) elem
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac append_typing_target >>
  `supported_expr tops e` by
    fs[Once supported_stmt_def, supportedExprsTheory.supported_expr_def] >>
  drule_all_then strip_assume_tac bodySingletonCallSupportTheory.supported_singleton_expr_body_calls >>
  drule_then assume_tac supported_stmt_body_safe >>
  drule_all body_inv_stmt_const_name_free >>
  simp[supported_stmt_expr_exists_def] >> strip_tac >>
  drule_then strip_assume_tac body_inv_main_support >>
  `!target. is_dynamic (vyper_to_abi_type (get_tenv cx) target) ==>
     is_dynamic (vyper_to_abi_type (type_env tops) target)` by
    metis_tac[body_inv_singleton_abi_types] >>
  drule_then strip_assume_tac body_inv_main_code >>
  rpt conj_tac
  >~ [`target_indices_pre _ _ _ _`] >- suspend "target"
  >~ [`immutable_root _ _ ==> _`] >- suspend "root"
  >~ [`expr_body_pre _ _ _ _ _`] >- suspend "rhs" >>
  metis_tac[]
QED

Resume body_append_typed_pre[target]:
  `alloc_limits_target cenv bt` by fs[stmt_exprs_ok_def, alloc_limits_stmt_def] >>
  `byte_widths_target bt` by
    (irule bodyFlatTargetIndexPreModsTheory.target_widths_from_flat_checks >>
     conj_tac
     >- fs[stmt_exprs_ok_def, supported_stmt_expr_exists_def] >>
     goal_assum (drule_at Any)) >>
  qpat_assum `body_stmt_safe _ _` (strip_assume_tac o
    SIMP_RULE std_ss [body_stmt_safe_def, supported_stmt_expr_exists_def,
      int_calls_stmt_def, EVERY_APPEND, DE_MORGAN_THM]) >>
  `IS_SOME (type_place_target env bt)` by simp[] >>
  drule_all_then assume_tac body_inv_typed_target_calls_main >>
  irule target_indices_pre_of_body >>
  simp[] >> conj_tac
  >- fs[supported_stmt_expr_exists_def] >>
  fs[int_calls_stmt_def, EVERY_MEM] >> metis_tac[call_evaluation_safe_append_left]
QED

Resume body_append_typed_pre[root]:
  strip_tac >>
  `contract_inv [(NONE,tops)] [] ctx cenv cx /\
   module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by
    metis_tac[body_inv_contract, body_inv_module, body_inv_module_locations] >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx env es` by fs[expr_sim_inv_split_def] >>
  `IS_SOME (type_place_target env bt)` by simp[] >>
  drule_all_then strip_assume_tac bodyFullTargetRootsTheory.typed_immutable_target_root >>
  qpat_assum `expr_sim_inv cenv cx env es`
    (strip_assume_tac o REWRITE_RULE [expr_sim_inv_def]) >>
  rename1 `FLOOKUP env.bare_global_assignable (owner,id) = SOME root_ty` >>
  qpat_assum `!src id ty. FLOOKUP env.bare_globals _ = SOME _ /\ _ ==> _`
    (qspecl_then [`owner`, `id`, `root_ty`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (strip_assume_tac o CONJUNCT2) >>
  qexistsl_tac [`owner`, `id`, `off`] >> simp[]
QED

Resume body_append_typed_pre[rhs]:
  mp_tac (Q.INST [`tops` |-> `tops`, `ctx` |-> `ctx`, `s` |-> `Append bt e`]
          body_inv_stmt_expr_pre_singleton) >>
  simp[supported_stmt_expr_exists_def] >>
  disch_then irule >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
                   `ctx` |-> `ctx`, `bt` |-> `bt`] body_append_expr_pre_mods) >>
  simp[main_module_def, ALOOKUP_def]
QED

Finalise body_append_typed_pre

Theorem body_append_word_pre:
  is_word_type (expr_type e) /\
  body_inv tops ctx cenv cx /\
  supported_stmt tops bindings (Append bt e) /\
  ~(?id. bt = TopLevelNameTarget id) /\
  expr_sim_inv cenv cx env es /\
  type_stmt env ret_ty (Append bt e) = SOME env' /\
  stmt_exprs_ok cenv (Append bt e) /\
  call_evaluation_safe cx (int_calls_stmt (Append bt e)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append bt e) ==> occurs_abi_decode_target target tops) ==>
  expr_sim_inv cenv cx env es /\
  target_indices_pre cenv cx env bt /\
  (immutable_root cx bt ==>
    ?owner id off. target_root bt = TopLevelNameTarget (owner,id) /\
      cenv.ce_is_ctor /\ cx.in_deploy /\
      FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off)) /\
  expr_body_pre cenv cx env e es /\
  ?cap. type_place_target env bt =
    SOME (Type (ArrayT (expr_type e) (Dynamic cap)))
Proof
  strip_tac >>
  drule_all body_append_typed_pre >> strip_tac >>
  metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq]
QED

Theorem body_append_resolved_pre:
  supported_full_word_type (expr_type e) /\
  body_inv tops ctx cenv cx /\
  supported_stmt tops bindings (Append bt e) /\
  ~(?id. bt = TopLevelNameTarget id) /\
  expr_sim_inv cenv cx env es /\
  type_stmt env ret_ty (Append bt e) = SOME env' /\
  stmt_exprs_ok cenv (Append bt e) /\
  call_evaluation_safe cx (int_calls_stmt (Append bt e)) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
     (Append bt e) ==> occurs_abi_decode_target target tops) ==>
  expr_sim_inv cenv cx env es /\
  target_indices_pre cenv cx env bt /\
  (immutable_root cx bt ==>
    ?owner id off. target_root bt = TopLevelNameTarget (owner,id) /\
      cenv.ce_is_ctor /\ cx.in_deploy /\
      FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off)) /\
  expr_body_pre cenv cx env e es /\
  ?cap. type_place_target env bt =
    SOME (Type (ArrayT (expr_type e) (Dynamic cap)))
Proof
  strip_tac >> irule body_append_word_pre >>
  fs[supported_full_word_type_def, is_word_type_def] >> metis_tac[]
QED

Theorem append_resolved_rhs_body_pre:
  expr_body_pre cenv cx env e es /\ target_pre cenv cx env bt es /\
  eval_target_place cx bt es = (INL p,ee) ==>
  expr_body_pre cenv cx env e ee
Proof
  simp[expr_body_pre_split_def, target_pre_def] >> strip_tac >>
  drule_all_then assume_tac aug_place_target_inv >>
  fs[expr_body_pre_mods_def, expr_sim_inv_split_def] >> first_assum ACCEPT_TAC
QED
