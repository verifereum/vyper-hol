(* A field inherits the literal's linked source checks at any valid field cut. *)
Theory bodyStructFieldPreMods
Ancestors
  exprSimAggregateSource exprSimHypsDefs supportedExprTraverse allocLimits
  vyperTypeCallGraph vyperTypeCallStackSoundness vyperTypeSystem vyperAST list

Theorem struct_field_pre_mods:
  expr_body_pre_mods mods ce cx env (StructLit ann nsid fields) es /\
  MEM e (MAP SND fields) /\ expr_sim_inv_mods mods ce cx env es' ==>
  expr_body_pre_mods mods ce cx env e es'
Proof
  simp[expr_body_pre_mods_def, well_typed_expr_def, byte_widths_expr_def,
       alloc_limits_expr_def, int_calls_expr_def, expr_has_evm_run_thm] >>
  strip_tac >> drule_all_then strip_assume_tac aggregate_named_child_body_syntax >>
  `!P. supported_expr_exists P e ==>
       supported_expr_exists P (StructLit ann nsid fields)` by
    (rpt strip_tac >>
     simp[supported_expr_exists_def, supported_fields_exists_every, EXISTS_MEM] >>
     disj2_tac >> fs[MEM_MAP] >> metis_tac[]) >>
  simp[] >> rpt conj_tac
  >~ [`call_evaluation_safe cx (int_calls_expr e)`]
  >- (irule call_evaluation_safe_mono >> metis_tac[]) >>
  fs[EVERY_MEM, EXISTS_MEM, MEM_MAP] >> metis_tac[]
QED
