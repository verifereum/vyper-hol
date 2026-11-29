(* Source readiness of an operand of a linked raw call. *)
Theory bodyRawCallOperandPreMods
Ancestors
  exprSimRawCall exprSimSource exprSimHypsDefs exprBodyPreProps
  vyperTypeSystem vyperTypeCallGraph supportedExprTraverse allocLimits list

Theorem expr_body_pre_mods_raw_call_arg:
  expr_body_pre_mods mods cenv cx env (Call ann (RawCallTarget flags) args dflt) es /\
  MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
  expr_body_pre_mods mods cenv cx env e ee
Proof
  strip_tac >>
  gvs[expr_body_pre_mods_def, well_typed_expr_def, int_calls_expr_def,
      byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
      supported_exprs_exists_every, EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem]
QED
