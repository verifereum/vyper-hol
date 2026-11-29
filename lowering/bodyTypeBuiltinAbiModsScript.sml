(* Linked entry inputs for the ABI type builtins. *)
Theory bodyTypeBuiltinAbiMods
Ancestors
  bodyFullPredsMods exprBodyPreProps exprSimHypsDefs exprSimSource exprSimAbiDecodeEntryTyping
  supportedExprTraverse supportedProgram allocLimits vyperTypeBuiltins
  vyperTypeSystem vyperTypeCallGraph vyperContext vyperState vyperAST list

Theorem type_builtin_body_arg_pre_mods:
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann tb ty args) es /\
  MEM e args /\ expr_sim_inv_mods mods ce cx env es' ==>
  expr_body_pre_mods mods ce cx env e es'
Proof
  rw[expr_body_pre_mods_def, Once well_typed_expr_def, int_calls_expr_def,
     byte_widths_expr_def, alloc_limits_expr_def, supported_expr_exists_def,
     supported_exprs_exists_every, EXISTS_MEM] >>
  gvs[expr_has_evm_run_thm, EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem,
            int_calls_exprs_every_mem]
QED
