(* RawLog operands inherit linked readiness at any admissible source state. *)
Theory bodyRawLogArgPreMods
Ancestors
  exprSimHypsDefs supportedExprTraverse allocLimits exprSimSource
  vyperTypeCallGraph vyperTypeSystem vyperAST list

Theorem expr_body_pre_mods_raw_log_arg:
  expr_body_pre_mods mods cenv cx env (Call ann RawLog args dflt) es /\
  MEM e args /\ expr_sim_inv_mods mods cenv cx env es' ==>
  expr_body_pre_mods mods cenv cx env e es'
Proof
  rw[expr_body_pre_mods_def, well_typed_expr_def, int_calls_expr_def,
     byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
     supported_exprs_exists_every, EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem]
QED
