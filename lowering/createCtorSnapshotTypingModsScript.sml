(* Typing and source replay facts for a linked constructor snapshot. *)
Theory createCtorSnapshotTypingMods
Ancestors
  exprBodyPreProps exprBodyPreTypingProps exprSimIfExpCompat
  exprReasonOperand exprWordOperand bodySimStmtFacts logArgumentTypeEval
  vyperEvalExprPreservesScopesDom exprSimSource vyperState vyperTypeInvariants
  exprSimHypsDefs vyperTypeSystem exprLowering vyperAST compileEnv valueCopyBytes
  finite_map list

Theorem ctor_snapshot_gas_pre_mods[simp]:
  expr_body_pre_mods mods ce cx env e (es with gas_obs := gs) <=>
  expr_body_pre_mods mods ce cx env e es
Proof
  simp[expr_body_pre_mods_def, expr_sim_inv_mods_def, env_consistent_def,
       env_context_consistent_def, state_well_typed_def]
QED
