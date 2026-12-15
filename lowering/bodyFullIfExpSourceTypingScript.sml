(* Source typing for the values observed by a linked conditional. *)
Theory bodyFullIfExpSourceTyping
Ancestors
  exprBodyPreProps exprBodyPreTypingProps bodySimStmtFacts
  vyperTypeExprSoundness vyperTypeInvariants vyperAST exprLowering
  vyperInterpreter vyperState compileEnv loweringPosts
  bodyCopyAtomicRhsTypeMods[qualified] vyperTypeEvalCaseProofs[qualified]
  exprBodyPreCallSafetyProps[qualified] vyperTypeEvalStoragePreservation[qualified]

Theorem ifexp_linked_pre_type_env[local]:
  expr_body_pre_mods mods cenv cx env e es ==> env.type_defs = get_tenv cx
Proof
  strip_tac >> drule expr_body_pre_mods_inv >>
  disch_then (irule o MATCH_MP vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv o
    MATCH_MP expr_sim_inv_mods_env)
QED

Theorem ifexp_linked_read_typed:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) ==>
  ?rt. evaluate_type (get_tenv cx) (expr_type e) = SOME rt /\ value_has_type rt v
Proof
  strip_tac >> drule_then assume_tac ifexp_linked_pre_type_env >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >>
  simp[value_runtime_typed_def]
QED

Theorem ifexp_linked_read_post_typed:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME pt ==>
  value_has_type pt v
Proof
  strip_tac >> drule_then assume_tac ifexp_linked_pre_type_env >>
  Cases_on `post_value_type cenv e = expr_type e`
  >- (drule_all ifexp_linked_read_typed >> strip_tac >> gvs[]) >>
  `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv` by
    metis_tac[post_value_type_not_int_call] >> gvs[] >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_all (REWRITE_RULE [ETA_AX] bodyCopyAtomicRhsTypeModsTheory.copy_intcall_read_lowered_mods) >>
  simp[value_runtime_typed_def] >> strip_tac >>
  gvs[post_value_type_def, expr_type_def, AllCaseEqs()]
QED

Theorem ifexp_linked_eval_typed:
  expr_body_pre_mods mods cenv cx env e es /\
  eval_expr cx e es = (INL raw,ee) ==>
  eval_result_typed (env,cx,ee) raw (Type (expr_type e))
Proof
  strip_tac >> drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  drule_then assume_tac exprBodyPreCallSafetyPropsTheory.expr_body_pre_mods_call_evaluation_safe >>
  drule_all vyperTypeEvalStoragePreservationTheory.eval_expr_success_storage_facts >> simp[]
QED
