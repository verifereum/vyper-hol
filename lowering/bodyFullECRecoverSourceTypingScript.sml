(* Source typing at the successful ECRecover argument cut. *)
Theory bodyFullECRecoverSourceTyping
Ancestors
  bodyEvalExprsTypingMods exprBodyPreProps exprBodyPreCallSafetyProps
  exprSimPrecompiles constSubstCorrect vyperTypeBindArguments
  vyperTyping vyperInterpreter vyperTypeSystem vyperTypeCallGraph
  vyperTypeEvalCaseProofs exprSimHypsDefs list

Theorem ecrecover_eval_args_typed_mods:
  expr_body_pre_mods mods cenv cx env (Builtin ann ECRecover args) es /\
  eval_exprs cx args (es with gas_obs := gs) = (INL vals,ee) ==>
  LIST_REL (\e v. ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
                       value_has_type tv v) args vals
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  `env.type_defs = get_tenv cx` by
    metis_tac[expr_sim_inv_mods_env,env_consistent_type_defs_get_tenv] >>
  `well_typed_exprs env args` by
    (drule expr_body_pre_mods_well_typed >>
     simp[well_typed_expr_def,frame_well_typed_exprs_every]) >>
  `call_evaluation_safe cx (int_calls_exprs args)` by
    (drule expr_body_pre_mods_call_evaluation_safe >> simp[int_calls_expr_def]) >>
  `expr_sim_inv_mods mods cenv cx env (es with gas_obs := gs)` by simp[] >>
  drule_all_then strip_assume_tac eval_exprs_typed_mods >>
  drule exprs_runtime_typed_value_expr_LIST_REL >>
  simp[LIST_REL_EL_EQN]
QED
