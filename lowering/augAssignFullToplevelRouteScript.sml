(* The whitelist's top-level target alternatives admit a place descriptor. *)
Theory augAssignFullToplevelRoute
Ancestors
  whitelistStorageTargetProps supportedStmts supportedDecls supportedExprForms
  supportedTargets vyperAST option pair

Theorem supported_toplevel_target_info:
  supported_target tops bindings (TopLevelNameTarget id) ==>
  ?pt. supported_target_info tops bindings (TopLevelNameTarget id) = SOME pt
Proof
  strip_tac >>
  `supported_place_root tops id` suffices_by
    metis_tac[supported_place_root_target_info, IS_SOME_EXISTS] >>
  Cases_on `FST id = NONE` >> simp[supported_place_root_def] >>
  qpat_x_assum `supported_target _ _ _` mp_tac >>
  simp[supported_target_def, supported_scalar_target_def,
       supported_immutable_type_def] >>
  Cases_on `supported_variable_decl tops id` >> simp[] >>
  rename1 `SOME vd` >> PairCases_on `vd` >>
  Cases_on `vd1` >> Cases_on `vd3` >> simp[IS_SOME_EXISTS, AllCaseEqs()]
QED
